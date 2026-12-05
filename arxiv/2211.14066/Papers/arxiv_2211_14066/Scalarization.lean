module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Martin
   Kružík, "Global weight optimization of frame structures with polynomial programming",
   arXiv:2211.14066, https://arxiv.org/abs/2211.14066, DOI:
   https://doi.org/10.1007/s00158-023-03715-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2211_14066.ComplianceRange

/-!
# Ray Scalarization and Univariate Feasible Upper Bounds

This module formalizes the positive-ray parametrization `a(δ) = δ • a_tilde` (`δ > 0`), constant
stiffness rank and continuity along rays, exact ray-compliance infimum and supremum conditions,
the univariate upper-bound program, and bisection convergence from Section 3.3 (`sec:upperbound`)
of Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_14066.StructuralFrame.rayCompliance`,
  `Papers.arxiv_2211_14066.StructuralFrame.rayComplianceSet`: univariate compliance
  `c_j(δ • a_tilde)` and attainable positive-ray compliance set.
* `Papers.arxiv_2211_14066.StructuralFrame.range_stiffnessMat_smul`,
  `Papers.arxiv_2211_14066.StructuralFrame.rank_stiffnessMat_smul`,
  `Papers.arxiv_2211_14066.StructuralFrame.quasiconvexOn_rayCompliance`,
  `Papers.arxiv_2211_14066.StructuralFrame.continuousOn_rayCompliance`: constant column space
  and rank, antitonicity, quasiconvexity, and continuity on `(0, ∞)`.
* `Papers.arxiv_2211_14066.StructuralFrame.sInf_rayComplianceSet_eq_iff`,
  `Papers.arxiv_2211_14066.StructuralFrame.tendsto_rayCompliance_atTop`,
  `Papers.arxiv_2211_14066.coupledInfimaFrame`,
  `Papers.arxiv_2211_14066.StructuralFrame.sInf_rayComplianceSet_eq_of_pos`: sharp ray-infimum
  characterization, coupled counterexample, and specializations.
* `Papers.arxiv_2211_14066.StructuralFrame.sSup_rayComplianceSet_eq_of_mem_range`,
  `Papers.arxiv_2211_14066.StructuralFrame.not_bddAbove_rayComplianceSet_of_not_mem_range`:
  invariance of compliance suprema along positive rays.
* `Papers.arxiv_2211_14066.StructuralFrame.optRayScale`,
  `Papers.arxiv_2211_14066.StructuralFrame.isSDPFeasible_optRayScale_smul`,
  `Papers.arxiv_2211_14066.twoDofOverboundFrame`,
  `Papers.arxiv_2211_14066.StructuralFrame.bisectBounds`: univariate upper-bound program,
  overbounded zero-feasible counterexample, and bisection convergence.

## Source correspondence

* Section `sec:upperbound` ray parametrization: `StructuralFrame.rayCompliance`,
  `StructuralFrame.rayComplianceSet`, `StructuralFrame.range_stiffnessMat_smul`,
  `StructuralFrame.inStiffnessRange_smul_iff`, `StructuralFrame.rank_stiffnessMat_smul`,
  `StructuralFrame.antitoneOn_rayCompliance`, `StructuralFrame.quasiconvexOn_rayCompliance`,
  `StructuralFrame.continuousOn_rayCompliance`.
* Proposition `prop:infima` and remarks: `StructuralFrame.sInf_rayComplianceSet_eq_iff`,
  `StructuralFrame.sInf_rayComplianceSet_eq_of_partStiffnessAB_eq_zero`,
  `StructuralFrame.schurForce_mem_range_of_pos`, `StructuralFrame.sInf_rayComplianceSet_eq_of_pos`,
  `StructuralFrame.schurForce_mem_range_iff_inStiffnessRange_of_stiffnessConst_eq_zero`,
  `StructuralFrame.sInf_rayComplianceSet_eq_zero_of_stiffnessConst_eq_zero`,
  `StructuralFrame.stiffnessConst_ne_zero_and_exists_eq_zero_of_sInf_rayComplianceSet_ne`.
* Ray supremum invariance (`document.tex` line 347):
  `StructuralFrame.bddAbove_rayComplianceSet_of_mem_range`,
  `StructuralFrame.sSup_rayComplianceSet_eq_of_mem_range`,
  `StructuralFrame.exists_rayCompliance_gt_of_not_mem_range`,
  `StructuralFrame.not_bddAbove_rayComplianceSet_of_not_mem_range`.
* Proposition `prop:upperbound`, program `eq:uni` (`eq:compl_uni`), and bisection (`document.tex`
  line 368): `StructuralFrame.optRayScale`, `StructuralFrame.nonempty_rayFeasible_of_sInf_lt`,
  `StructuralFrame.isSDPFeasible_optRayScale_smul`,
  `StructuralFrame.optWeight_le_weight_optRayScale_smul`,
  `StructuralFrame.optRayScale_pos_and_exists_eq_of_not_isSDPFeasible_zero`,
  `StructuralFrame.optRayScale_eq_zero_of_isSDPFeasible_zero`, `StructuralFrame.bisectBounds`,
  `StructuralFrame.bisectBounds_mem_and_width`, `StructuralFrame.tendsto_bisectBounds_snd`.

## Formalization Notes

1. In Proposition 4 (`prop:infima`, `document.tex` line 331), `f_{A,j} ∈ Im(M_{A,j}(a_tilde))`
   omits `-K_{AB,j}ᵀ K_{B,j}⁻¹ f_{B,j}` when `K_{AB,j} ≠ 0`: `coupledInfimaFrame_sInf_ne` gives
   an admissible positive-definite frame with `f_{A,0} = 0 ∈ Im(M_{A,0}(a_tilde))` where
   `sInf (rayComplianceSet 0 a_tilde) = 2 ≠ 1 = sInf (complianceSet 0)`.
   `StructuralFrame.sInf_rayComplianceSet_eq_iff` proves `f_{sch,j} ∈ Im(M_{A,j}(a_tilde))`.
2. In Proposition 5 (`prop:upperbound`, `document.tex` lines 351–363), when `IsSDPFeasible 0`
   holds with strict slack, `eq:uni` over `δ > 0` need not attain a minimum or active equality:
   `twoDofOverboundFrame_no_pos_min` has nonempty feasible interior and `sInf = 0 < c̄_0 = 2`, yet
   its `eq:uni` feasible set is `(0, ∞)` with `c_0(δ) < 2` for all `δ > 0`.
   `StructuralFrame.optRayScale_pos_and_exists_eq_of_not_isSDPFeasible_zero` proves positive
   attainment and active equality under `¬ IsSDPFeasible 0`. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2211_14066

section MatrixHelpers

private theorem transpose_eq_of_posSemidef {n : Type*} {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by simpa using hM.isHermitian.eq

private theorem posSemidef_conj_mul {m n : Type*} [Fintype m] [Finite n]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (U : Matrix m n ℝ) : (Uᵀ * M * U).PosSemidef := by
  have := Fintype.ofFinite n; simpa using hM.conjTranspose_mul_mul_same U

private theorem eq_zero_of_forall_two_mul_le_sq {a b : ℝ} (h : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b) :
    a = 0 := by
  by_contra hne
  have h1 : (a / (|b| + 1)) ^ 2 * b ≤ (a / (|b| + 1)) ^ 2 * (|b| + 1) :=
    mul_le_mul_of_nonneg_left ((le_abs_self b).trans (by linarith)) (sq_nonneg _)
  have h2 : (a / (|b| + 1)) ^ 2 * (|b| + 1) = a ^ 2 / (|b| + 1) := by field_simp
  have h3 : 2 * (a / (|b| + 1)) * a = 2 * (a ^ 2 / (|b| + 1)) := by ring
  linarith [h (a / (|b| + 1)), div_pos (sq_pos_of_ne_zero hne) (by positivity : 0 < |b| + 1)]

private theorem min_one_cube_le_pow {δ : ℝ} (hδ : 0 < δ) (k : Fin 3) :
    min 1 (δ ^ 3) ≤ δ ^ (k.1 + 1) := by
  rcases le_total δ 1 with h | h
  · exact (min_le_right 1 (δ ^ 3)).trans (pow_le_pow_of_le_one hδ.le h (by omega))
  · exact (min_le_left 1 (δ ^ 3)).trans (one_le_pow₀ h)

private theorem pow_le_max_one_cube {δ : ℝ} (hδ : 0 < δ) (k : Fin 3) :
    δ ^ (k.1 + 1) ≤ max 1 (δ ^ 3) := by
  rcases le_total δ 1 with h | h
  · exact (pow_le_one₀ hδ.le h).trans (le_max_left 1 (δ ^ 3))
  · exact (pow_le_pow_right₀ h (by omega)).trans (le_max_right 1 (δ ^ 3))

end MatrixHelpers

namespace StructuralFrame

/-! ### 1. Ray Parametrization, Constant Rank, Continuity, and Quasiconvexity -/

/-- Univariate structural compliance `c_j(δ • a_tilde)` along the ray generated by `a_tilde`. -/
noncomputable def rayCompliance (P : StructuralFrame) (j : Fin P.nlc) (a_tilde : Fin P.ne → ℝ)
    (δ : ℝ) : ℝ := P.compliance j (δ • a_tilde)

theorem rayCompliance_def (P : StructuralFrame) (j : Fin P.nlc) (a_tilde : Fin P.ne → ℝ)
    (δ : ℝ) : P.rayCompliance j a_tilde δ = P.compliance j (δ • a_tilde) := by rfl

/-- Set of compliance values `{c_j(δ • a_tilde) | δ > 0}` attainable along a positive ray. -/
def rayComplianceSet (P : StructuralFrame) (j : Fin P.nlc) (a_tilde : Fin P.ne → ℝ) : Set ℝ :=
  {P.rayCompliance j a_tilde δ | (δ : ℝ) (_ : 0 < δ)}

theorem rayComplianceSet_def (P : StructuralFrame) (j : Fin P.nlc) (a_tilde : Fin P.ne → ℝ) :
    P.rayComplianceSet j a_tilde = {P.rayCompliance j a_tilde δ | (δ : ℝ) (_ : 0 < δ)} := by rfl

/-- The positive-ray compliance set is nonempty for every reference design vector. -/
theorem rayComplianceSet_nonempty (P : StructuralFrame) (j : Fin P.nlc)
    (a_tilde : Fin P.ne → ℝ) : (P.rayComplianceSet j a_tilde).Nonempty :=
  ⟨P.rayCompliance j a_tilde 1, 1, zero_lt_one, rfl⟩

private theorem bddBelow_rayComplianceSet (P : StructuralFrame) (j : Fin P.nlc)
    (a_tilde : Fin P.ne → ℝ) : BddBelow (P.rayComplianceSet j a_tilde) :=
  ⟨0, by rintro _ ⟨δ, _, rfl⟩; exact P.compliance_nonneg j (δ • a_tilde)⟩

private theorem stiffnessPolyPart_combo_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) {δ α β : ℝ}
    (hcoeff : ∀ k : Fin 3, 0 ≤ α * δ ^ (k.1 + 1) + β) :
    (α • P.stiffnessPolyPart j (δ • a) + β • P.stiffnessPolyPart j a).PosSemidef := by
  have hrew : α • P.stiffnessPolyPart j (δ • a) + β • P.stiffnessPolyPart j a =
      ∑ e, ∑ k : Fin 3, ((α * δ ^ (k.1 + 1) + β) * a e ^ (k.1 + 1)) • P.stiffnessCoeff j e k := by
    rw [stiffnessPolyPart_def, stiffnessPolyPart_def, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, smul_smul, ← add_smul, add_mul, mul_assoc]
  rw [hrew]
  exact Matrix.posSemidef_sum _ fun e _ ↦ Matrix.posSemidef_sum _ fun k _ ↦
    (hP.stiffnessCoeff_posSemidef j e k).smul (mul_nonneg (hcoeff k) (pow_nonneg (ha e) _))

private theorem range_stiffnessMat_le_smul {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) {δ : ℝ} (hδ : 0 < δ) :
    LinearMap.range (P.stiffnessMat j a).mulVecLin ≤
      LinearMap.range (P.stiffnessMat j (δ • a)).mulVecLin := by
  let m := min 1 (δ ^ 3)
  have hm_pos : 0 < m := lt_min zero_lt_one (pow_pos hδ 3)
  have hsub_psd : (P.stiffnessMat j (δ • a) - m • P.stiffnessMat j a).PosSemidef := by
    rw [show P.stiffnessMat j (δ • a) - m • P.stiffnessMat j a = (1 - m) • P.stiffnessConst j +
        ((1 : ℝ) • P.stiffnessPolyPart j (δ • a) + (-m) • P.stiffnessPolyPart j a) by
      ext r s; simp [stiffnessMat_def]; ring]
    exact ((hP.stiffnessConst_posSemidef j).smul (sub_nonneg.mpr (min_le_left 1 (δ ^ 3)))).add
      (P.stiffnessPolyPart_combo_posSemidef hP j ha fun k ↦ by linarith [min_one_cube_le_pow hδ k])
  have hle := range_mulVecLin_le_of_posSemidef_sub
    ((P.stiffnessMat_posSemidef hP j ha).smul hm_pos.le) hsub_psd
  rintro _ ⟨u, rfl⟩; exact hle ⟨m⁻¹ • u, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]⟩

/-- Scaling a nonnegative design vector by any `δ > 0` preserves the stiffness column space. -/
theorem range_stiffnessMat_smul {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e) {δ : ℝ} (hδ : 0 < δ) :
    LinearMap.range (P.stiffnessMat j (δ • a_tilde)).mulVecLin =
      LinearMap.range (P.stiffnessMat j a_tilde).mulVecLin := by
  refine le_antisymm ?_ (P.range_stiffnessMat_le_smul hP j ha_tilde hδ)
  simpa [inv_smul_smul₀ hδ.ne'] using P.range_stiffnessMat_le_smul hP j (a := δ • a_tilde)
    (fun e ↦ mul_nonneg hδ.le (ha_tilde e)) (inv_pos.mpr hδ)

/-- Static-equilibrium solvability is invariant under positive ray scaling `δ • a_tilde`. -/
theorem inStiffnessRange_smul_iff {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e) {δ : ℝ} (hδ : 0 < δ) :
    P.InStiffnessRange j (δ • a_tilde) ↔ P.InStiffnessRange j a_tilde := by
  rw [inStiffnessRange_def, inStiffnessRange_def, P.range_stiffnessMat_smul hP j ha_tilde hδ]

/-- The rank of `K_j(δ • a_tilde)` is constant across all positive ray scales `δ > 0`. -/
theorem rank_stiffnessMat_smul {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e) {δ : ℝ} (hδ : 0 < δ) :
    (P.stiffnessMat j (δ • a_tilde)).rank = (P.stiffnessMat j a_tilde).rank := by
  rw [Matrix.rank, Matrix.rank, P.range_stiffnessMat_smul hP j ha_tilde hδ]

/-- Along any nonnegative equilibrium-solvable ray, `rayCompliance` is antitone on `(0, ∞)`. -/
theorem antitoneOn_rayCompliance {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : P.InStiffnessRange j a_tilde) :
    AntitoneOn (P.rayCompliance j a_tilde) (Set.Ioi 0) := fun _ hδ₁ _ _ h₁₂ ↦
  P.compliance_anti hP j (fun e ↦ mul_nonneg (Set.mem_Ioi.mp hδ₁).le (ha_tilde e))
    (fun e ↦ mul_le_mul_of_nonneg_right h₁₂ (ha_tilde e))
    ((P.inStiffnessRange_smul_iff hP j ha_tilde hδ₁).mpr hf_tilde)

/-- Along any nonnegative equilibrium-solvable ray, `rayCompliance` is quasiconvex on `(0, ∞)`. -/
theorem quasiconvexOn_rayCompliance {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : P.InStiffnessRange j a_tilde) :
    QuasiconvexOn ℝ (Set.Ioi 0) (P.rayCompliance j a_tilde) :=
  (P.antitoneOn_rayCompliance hP j ha_tilde hf_tilde).quasiconvexOn (convex_Ioi 0)

/-- Along any nonnegative ray `a_tilde ≥ 0`, `rayCompliance` is continuous on `(0, ∞)`. -/
theorem continuousOn_rayCompliance {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e) :
    ContinuousOn (P.rayCompliance j a_tilde) (Set.Ioi 0) := by
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin (P.ndof j))) :=
    LinearMap.range (P.stiffnessMat j a_tilde).toEuclideanLin
  let r := Module.finrank ℝ R
  let bR := stdOrthonormalBasis ℝ R
  let U : Matrix (Fin (P.ndof j)) (Fin r) ℝ :=
    Matrix.of fun i p ↦ ((bR p : EuclideanSpace ℝ (Fin (P.ndof j))).ofLp i)
  have hUtU : Uᵀ * U = 1 := by
    ext p₁ p₂; rw [Matrix.mul_apply, Matrix.one_apply]
    conv_rhs => rw [← orthonormal_iff_ite.mp bR.orthonormal p₁ p₂, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hU_mulVec : ∀ w : Fin r → ℝ,
      U *ᵥ w = (∑ p, w p • (bR p : EuclideanSpace ℝ (Fin (P.ndof j)))).ofLp := fun w ↦ by
    ext i; simp [U, Matrix.mulVec, dotProduct, mul_comm]
  have hUUt_proj : ∀ v : EuclideanSpace ℝ (Fin (P.ndof j)), v ∈ R →
      (U * Uᵀ) *ᵥ v.ofLp = v.ofLp := fun v hv ↦ by
    have hv_coe : ∑ p, bR.repr ⟨v, hv⟩ p • (bR p : EuclideanSpace ℝ (Fin (P.ndof j))) = v := by
      simpa using congrArg Subtype.val (bR.sum_repr ⟨v, hv⟩)
    have hrepr : Uᵀ *ᵥ v.ofLp = (bR.repr ⟨v, hv⟩).ofLp := by
      ext p; rw [bR.repr_apply_apply, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp [U, Matrix.mulVec, dotProduct, mul_comm]
    rw [← Matrix.mulVec_mulVec, hrepr, hU_mulVec, congrArg WithLp.ofLp hv_coe]
  let K : ℝ → Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ := fun δ ↦ P.stiffnessMat j (δ • a_tilde)
  let M : ℝ → Matrix (Fin r) (Fin r) ℝ := fun δ ↦ Uᵀ * K δ * U
  have hK_range : ∀ {δ : ℝ}, 0 < δ → LinearMap.range (K δ).toEuclideanLin = R := fun {δ} hδ ↦ by
    ext x; have hr := Submodule.ext_iff.mp (P.range_stiffnessMat_smul hP j ha_tilde hδ) x.ofLp
    exact ⟨fun ⟨y, hy⟩ ↦ let ⟨z, hz⟩ := hr.mp ⟨y.ofLp, congrArg WithLp.ofLp hy⟩
        ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 hz⟩,
      fun ⟨y, hy⟩ ↦ let ⟨z, hz⟩ := hr.mpr ⟨y.ofLp, congrArg WithLp.ofLp hy⟩
        ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 hz⟩⟩
  have hK_decomp : ∀ {δ : ℝ}, 0 < δ → K δ = U * M δ * Uᵀ := fun {δ} hδ ↦ by
    have hleft : (U * Uᵀ) * K δ = K δ := by
      ext i l; have hcol : WithLp.toLp 2 (fun s ↦ K δ s l) ∈ R := by
        rw [← hK_range hδ]; refine ⟨WithLp.toLp 2 (Pi.single l 1), ?_⟩
        ext s; simp [Matrix.toLpLin_apply, Matrix.mulVec_single]
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hUUt_proj _ hcol) i
    have ht := congrArg Matrix.transpose hleft
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_eq_of_posSemidef (P.stiffnessMat_posSemidef hP j (a := δ • a_tilde)
        fun e ↦ mul_nonneg hδ.le (ha_tilde e))] at ht
    calc K δ = (U * Uᵀ) * K δ * (U * Uᵀ) := by rw [hleft, ht]
      _ = U * M δ * Uᵀ := by simp only [M, Matrix.mul_assoc]
  have hM_pd : ∀ {δ : ℝ}, 0 < δ → (M δ).PosDef := fun {δ} hδ ↦ by
    have hK_psd := P.stiffnessMat_posSemidef hP j (a := δ • a_tilde)
      fun e ↦ mul_nonneg hδ.le (ha_tilde e)
    have hpsd := posSemidef_conj_mul hK_psd U
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd.isHermitian, fun w hw ↦ ?_⟩
    rw [star_trivial]; refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg w) fun heq ↦ ?_
    have hquad0 : dotProduct (star (U *ᵥ w)) (K δ *ᵥ (U *ᵥ w)) = 0 := by
      rw [star_trivial]; dsimp only [M] at heq
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm] at heq
      exact heq.symm
    have hKw0 := hK_psd.dotProduct_mulVec_zero_iff.mp hquad0
    let x : EuclideanSpace ℝ (Fin (P.ndof j)) := WithLp.toLp 2 (U *ᵥ w)
    have hxR : x ∈ R := by
      rw [show x = ∑ p, w p • (bR p : EuclideanSpace ℝ (Fin (P.ndof j))) from
        WithLp.ofLp_injective 2 (hU_mulVec w)]
      exact Submodule.sum_mem R fun p _ ↦ Submodule.smul_mem R _ (bR p).2
    have hx_orth : x ∈ Rᗮ := by
      rw [← hK_range hδ]; rintro _ ⟨y, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        ← Matrix.dotProduct_transpose_mulVec, transpose_eq_of_posSemidef hK_psd, hKw0,
        dotProduct_zero]
    have hx0 : U *ᵥ w = 0 :=
      congrArg WithLp.ofLp (Submodule.disjoint_def.mp R.orthogonal_disjoint x hxR hx_orth)
    exact hw (by
      rw [← Matrix.one_mulVec w, ← hUtU, ← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero])
  have hpinv : ∀ δ ∈ Set.Ioi (0 : ℝ), (K δ).covariancePseudoInverse = U * (M δ)⁻¹ * Uᵀ := by
    intro δ hδ
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (hM_pd hδ).isUnit
    let D := U * (M δ)⁻¹ * Uᵀ
    have hCD : K δ * D = U * Uᵀ := by
      rw [hK_decomp hδ, show (U * M δ * Uᵀ) * D = U * (M δ * ((Uᵀ * U) * (M δ)⁻¹)) * Uᵀ by
        simp only [D, Matrix.mul_assoc], hUtU, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit,
        Matrix.mul_one]
    have hDC : D * K δ = U * Uᵀ := by
      rw [hK_decomp hδ, show D * (U * M δ * Uᵀ) = U * ((M δ)⁻¹ * ((Uᵀ * U) * M δ)) * Uᵀ by
        simp only [D, Matrix.mul_assoc], hUtU, Matrix.one_mul, Matrix.nonsing_inv_mul _ hunit,
        Matrix.mul_one]
    have hUUt_herm : (U * Uᵀ).IsHermitian := by
      ext i l; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    refine (Matrix.eq_covariancePseudoInverse_of_penrose
      (P.stiffnessMat_posSemidef hP j (a := δ • a_tilde)
        fun e ↦ mul_nonneg (Set.mem_Ioi.mp hδ).le (ha_tilde e))
      ?_ ?_ (hCD ▸ hUUt_herm) (hDC ▸ hUUt_herm)).symm
    · change K δ * D * K δ = K δ
      rw [hCD, hK_decomp hδ, show (U * Uᵀ) * (U * M δ * Uᵀ) = U * ((Uᵀ * U) * M δ) * Uᵀ by
        simp only [Matrix.mul_assoc], hUtU, Matrix.one_mul]
    · rw [hDC, show (U * Uᵀ) * D = U * ((Uᵀ * U) * (M δ)⁻¹) * Uᵀ by simp only [D, Matrix.mul_assoc],
        hUtU, Matrix.one_mul]
  have hK_cont : Continuous K :=
    (P.continuous_stiffnessMat j).comp (continuous_id.smul continuous_const)
  have hM_cont : Continuous M := continuous_matrix fun p q ↦ by
    simp only [M, Matrix.mul_apply]
    have hentry : ∀ x y, Continuous (fun δ ↦ K δ x y) := fun x y ↦ hK_cont.matrix_elem x y
    fun_prop
  have hMinv_cont : ContinuousOn (fun δ ↦ (M δ)⁻¹) (Set.Ioi 0) :=
    ((hM_cont.matrix_det.continuousOn.inv₀ fun δ hδ ↦
        ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pd hδ).isUnit).ne_zero).smul
      hM_cont.matrix_adjugate.continuousOn).congr fun δ _ ↦ by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have hquad_cont : Continuous (fun X : Matrix (Fin r) (Fin r) ℝ ↦
      dotProduct (P.force j) ((U * X * Uᵀ).mulVec (P.force j))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
    have hentry : ∀ p q, Continuous (fun X : Matrix (Fin r) (Fin r) ℝ ↦ X p q) :=
      fun p q ↦ continuous_id.matrix_elem p q
    fun_prop
  exact (hquad_cont.comp_continuousOn hMinv_cont).congr fun δ hδ ↦ by
    rw [Function.comp_apply, rayCompliance_def, compliance_def, hpinv δ hδ]

/-! ### 2. Ray Compliance Infimum and Specializations -/

private theorem rayComplianceSet_subset_complianceSet {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : P.InStiffnessRange j a_tilde) :
    P.rayComplianceSet j a_tilde ⊆ P.complianceSet j := by
  rintro _ ⟨δ, hδ, rfl⟩
  exact ⟨δ • a_tilde, fun e ↦ mul_nonneg hδ.le (ha_tilde e),
    (P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr hf_tilde, rfl⟩

private theorem partStiffnessPolyA_zero (P : StructuralFrame) (j : Fin P.nlc) :
    P.partStiffnessPolyA j 0 = 0 := by
  have h := P.schurStiffnessMat_eq_add j 0; rw [P.schurStiffnessMat_zero j] at h; simpa using h.symm

private theorem orthPartMat_conj_stiffnessPolyPart {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    (P.orthPartMat j)ᵀ * P.stiffnessPolyPart j a * P.orthPartMat j =
      Matrix.fromBlocks (P.partStiffnessPolyA j a) 0 0 0 := by
  have hAsub : P.partStiffnessA j a - P.partStiffnessA j 0 = P.partStiffnessPolyA j a := by
    rw [P.partStiffnessA_eq_add j 0, P.partStiffnessPolyA_zero j, add_zero,
      P.partStiffnessA_eq_add j a, add_sub_cancel_left]
  rw [show P.stiffnessPolyPart j a = P.stiffnessMat j a - P.stiffnessMat j 0 by
      rw [stiffnessMat_def, stiffnessMat_zero, add_sub_cancel_left],
    Matrix.mul_sub, Matrix.sub_mul, P.orthPartMat_conj_stiffnessMat hP j a,
    P.orthPartMat_conj_stiffnessMat hP j 0]
  ext (_ | p) (_ | q) <;> simp [← hAsub]

private theorem partStiffnessPolyA_combo_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) {δ α β : ℝ}
    (hcoeff : ∀ k : Fin 3, 0 ≤ α * δ ^ (k.1 + 1) + β) :
    (α • P.partStiffnessPolyA j (δ • a) + β • P.partStiffnessPolyA j a).PosSemidef := by
  have hconj := posSemidef_conj_mul
    (P.stiffnessPolyPart_combo_posSemidef hP j ha hcoeff) (P.orthPartMat j)
  have hblk : (P.orthPartMat j)ᵀ *
      (α • P.stiffnessPolyPart j (δ • a) + β • P.stiffnessPolyPart j a) * P.orthPartMat j =
      Matrix.fromBlocks
        (α • P.partStiffnessPolyA j (δ • a) + β • P.partStiffnessPolyA j a) 0 0 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, P.orthPartMat_conj_stiffnessPolyPart hP j (δ • a),
      P.orthPartMat_conj_stiffnessPolyPart hP j a]
    ext (_ | p) (_ | q) <;> simp
  rw [hblk] at hconj; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext p q; simpa using hconj.isHermitian.apply (Sum.inl p) (Sum.inl q), fun w ↦ ?_⟩
  simpa [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] using
    hconj.dotProduct_mulVec_nonneg (Sum.elim w 0)

/-- Whenever `f_{sch,j} ∈ Im(M_{A,j}(a_tilde))`, `rayCompliance j a_tilde δ` converges to
`compConstLowerBound j` as `δ → ∞`. -/
theorem tendsto_rayCompliance_atTop {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde)
    (hmem : P.schurForce j ∈ LinearMap.range (P.partStiffnessPolyA j a_tilde).mulVecLin) :
    Filter.Tendsto (P.rayCompliance j a_tilde) Filter.atTop (nhds (P.compConstLowerBound j)) := by
  let fsch := P.schurForce j
  let MA := P.partStiffnessPolyA j a_tilde
  let C := dotProduct fsch (MA.covariancePseudoInverse.mulVec fsch)
  have hlim_upper : Filter.Tendsto (fun δ : ℝ ↦ P.compConstLowerBound j + δ⁻¹ * C) Filter.atTop
      (nhds (P.compConstLowerBound j)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with δ hδ1
    have hδ : 0 < δ := lt_of_lt_of_le zero_lt_one hδ1
    rw [rayCompliance_def, P.compliance_eq_const_add_schur hP hpos j (a := δ • a_tilde)
      (fun e ↦ mul_nonneg hδ.le (ha_tilde e))
      ((P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr hf_tilde)]
    have hnn := (Matrix.posSemidef_covariancePseudoInverse
      (P.schurStiffnessMat j (δ • a_tilde))).dotProduct_mulVec_nonneg fsch
    simp only [star_trivial] at hnn; linarith
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with δ hδ1
    have hδ : 0 < δ := lt_of_lt_of_le zero_lt_one hδ1
    rw [rayCompliance_def, P.compliance_eq_const_add_schur hP hpos j (a := δ • a_tilde)
      (fun e ↦ mul_nonneg hδ.le (ha_tilde e))
      ((P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr hf_tilde)]
    have hpoly_sub : (P.partStiffnessPolyA j (δ • a_tilde) - δ • MA).PosSemidef := by
      simpa [sub_eq_add_neg, neg_smul] using
        P.partStiffnessPolyA_combo_posSemidef hP j ha_tilde (δ := δ) (α := 1) (β := -δ) fun k ↦ by
          linarith [show δ ≤ δ ^ (k.1 + 1) by
            simpa using pow_le_pow_right₀ hδ1 (Nat.succ_le_succ (Nat.zero_le k.1))]
    have hsub_psd : (P.schurStiffnessMat j (δ • a_tilde) - δ • MA).PosSemidef := by
      rw [show P.schurStiffnessMat j (δ • a_tilde) - δ • MA =
        P.schurStiffnessMat0 j + (P.partStiffnessPolyA j (δ • a_tilde) - δ • MA) by
        rw [P.schurStiffnessMat_eq_add j (δ • a_tilde)]; abel]
      exact (P.schurStiffnessMat0_posSemidef hP hpos j).add hpoly_sub
    obtain ⟨v, hv⟩ := hmem
    have hmem_δ : fsch ∈ LinearMap.range (δ • MA).mulVecLin := ⟨δ⁻¹ • v, by
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        mul_inv_cancel₀ hδ.ne', one_smul]; exact hv⟩
    have hanti := dotProduct_covariancePseudoInverse_anti
      ((P.partStiffnessPolyA_posSemidef hP j ha_tilde).smul hδ.le) hsub_psd hmem_δ
    rw [Matrix.covariancePseudoInverse_smul _ hδ.le, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hanti
    linarith

/-- Sharp equivalence for positive-ray compliance infima: the ray compliance infimum equals the
global compliance infimum if and only if `f_{sch,j} ∈ Im(M_{A,j}(a_tilde))`. -/
theorem sInf_rayComplianceSet_eq_iff {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde) :
    sInf (P.rayComplianceSet j a_tilde) = sInf (P.complianceSet j) ↔
      P.schurForce j ∈ LinearMap.range (P.partStiffnessPolyA j a_tilde).mulVecLin := by
  rw [P.sInf_complianceSet_eq hP hpos j]
  refine ⟨fun hsInf ↦ ?_, fun hmem ↦ ?_⟩
  · let MA := P.partStiffnessPolyA j a_tilde
    have hMA_psd := P.partStiffnessPolyA_posSemidef hP j ha_tilde
    have horth : ∀ w, MA *ᵥ w = 0 → dotProduct (P.schurForce j) w = 0 := fun w hw ↦ by
      have hw_all : ∀ {δ : ℝ}, 0 < δ → P.partStiffnessPolyA j (δ • a_tilde) *ᵥ w = 0 := by
        intro δ hδ
        have hle_psd :
            ((max 1 (δ ^ 3)) • MA - P.partStiffnessPolyA j (δ • a_tilde)).PosSemidef := by
          simpa [MA, sub_eq_add_neg, neg_smul, add_comm] using
            P.partStiffnessPolyA_combo_posSemidef hP j ha_tilde (δ := δ) (α := -1)
              (β := max 1 (δ ^ 3)) fun k ↦ by linarith [pow_le_max_one_cube hδ k]
        have hδ_psd := P.partStiffnessPolyA_posSemidef hP j (a := δ • a_tilde)
          fun e ↦ mul_nonneg hδ.le (ha_tilde e)
        have h1 := hle_psd.dotProduct_mulVec_nonneg w
        have h2 := hδ_psd.dotProduct_mulVec_nonneg w
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub] at h1 h2
        rw [show max 1 (δ ^ 3) • (MA *ᵥ w) = 0 by rw [hw, smul_zero], dotProduct_zero] at h1
        exact hδ_psd.dotProduct_mulVec_zero_iff.mp
          (by rw [star_trivial]; exact le_antisymm (by linarith) h2)
      refine eq_zero_of_forall_two_mul_le_sq (b := dotProduct w (P.schurStiffnessMat0 j *ᵥ w))
        fun t ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨δ, hδ, rfl⟩, hδ_lt⟩ := exists_lt_of_csInf_lt
        (P.rayComplianceSet_nonempty j a_tilde)
        (show sInf (P.rayComplianceSet j a_tilde) < P.compConstLowerBound j + ε by
          rw [hsInf]; linarith)
      have hfa := (P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr hf_tilde
      obtain ⟨u, hu⟩ := (P.inStiffnessRange_iff_schur hP hpos j (δ • a_tilde)).mp hfa
      change P.schurStiffnessMat j (δ • a_tilde) *ᵥ u = P.schurForce j at hu
      have hK_psd := P.schurStiffnessMat_posSemidef hP hpos j
        (a := δ • a_tilde) (fun e ↦ mul_nonneg hδ.le (ha_tilde e))
      rw [rayCompliance_def, P.compliance_eq_const_add_schur hP hpos j (a := δ • a_tilde)
        (fun e ↦ mul_nonneg hδ.le (ha_tilde e)) hfa,
        dotProduct_covariancePseudoInverse_eq_of_mulVec hK_psd hu] at hδ_lt
      have hKw : P.schurStiffnessMat j (δ • a_tilde) *ᵥ w = P.schurStiffnessMat0 j *ᵥ w := by
        rw [P.schurStiffnessMat_eq_add j (δ • a_tilde), Matrix.add_mulVec, hw_all hδ, add_zero]
      have h0 := hK_psd.dotProduct_mulVec_nonneg (u - t • w)
      have huKw : dotProduct u (P.schurStiffnessMat j (δ • a_tilde) *ᵥ w) =
          dotProduct (P.schurForce j) w := by
        rw [← Matrix.dotProduct_transpose_mulVec, transpose_eq_of_posSemidef hK_psd, hu,
          dotProduct_comm]
      simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, huKw] at h0
      rw [hu, dotProduct_comm w (P.schurForce j), dotProduct_comm u (P.schurForce j), hKw] at h0
      linarith
    let S := LinearMap.range MA.toEuclideanLin
    have hmem_orth : WithLp.toLp 2 (P.schurForce j) ∈ Sᗮᗮ := fun y hy ↦ by
      have hy_ker : MA *ᵥ y.ofLp = 0 := by
        have hy_inner : ∀ x, inner ℝ x (MA.toEuclideanLin y) = 0 := fun x ↦ by
          have h := hy (MA.toEuclideanLin x) ⟨x, rfl⟩
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
            ← Matrix.dotProduct_transpose_mulVec, transpose_eq_of_posSemidef hMA_psd,
            dotProduct_comm] at h
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
        exact congrArg WithLp.ofLp (inner_self_eq_zero.mp (hy_inner (MA.toEuclideanLin y)))
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simpa [dotProduct_comm] using horth y.ofLp hy_ker
    rw [S.orthogonal_orthogonal] at hmem_orth
    obtain ⟨x, hx⟩ := hmem_orth
    exact ⟨x.ofLp, congrArg WithLp.ofLp hx⟩
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
    · obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp
        (P.tendsto_rayCompliance_atTop hP hpos j ha_tilde hf_tilde hmem) ε hε
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hT (max 1 T) (le_max_right _ _))
      linarith [csInf_le (P.bddBelow_rayComplianceSet j a_tilde)
        ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), rfl⟩]
    · rw [← P.sInf_complianceSet_eq hP hpos j]
      exact csInf_le_csInf ⟨P.compConstLowerBound j, by
        rintro _ ⟨a, ha, hfa, rfl⟩; rw [P.compliance_eq_const_add_schur hP hpos j ha hfa]
        have hnn := (Matrix.posSemidef_covariancePseudoInverse
          (P.schurStiffnessMat j a)).dotProduct_mulVec_nonneg (P.schurForce j)
        simp only [star_trivial] at hnn; linarith⟩
        (P.rayComplianceSet_nonempty j a_tilde)
        (P.rayComplianceSet_subset_complianceSet hP j ha_tilde hf_tilde)

/-- When the coupling block `K_{AB,j}` vanishes, `f_{A,j} ∈ Im(M_{A,j}(a_tilde))` suffices for the
ray compliance infimum to equal the global compliance infimum. -/
theorem sInf_rayComplianceSet_eq_of_partStiffnessAB_eq_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde)
    (hAB : P.partStiffnessAB j = 0)
    (hfA : P.partForceA j ∈ LinearMap.range (P.partStiffnessPolyA j a_tilde).mulVecLin) :
    sInf (P.rayComplianceSet j a_tilde) = sInf (P.complianceSet j) := by
  rw [P.sInf_rayComplianceSet_eq_iff hP hpos j ha_tilde hf_tilde]
  have hsch : P.schurForce j = P.partForceA j := by
    change P.partForceA j -
      (P.partStiffnessAB j)ᵀ.mulVec ((P.partStiffnessB j)⁻¹.mulVec (P.partForceB j)) = _
    simp [hAB]
  rwa [hsch]

/-- For any strictly positive reference design `a_tilde > 0`, `f_{sch,j}` automatically belongs to
`Im(M_{A,j}(a_tilde))`. -/
theorem schurForce_mem_range_of_pos {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 < a_tilde e) :
    P.schurForce j ∈ LinearMap.range (P.partStiffnessPolyA j a_tilde).mulVecLin := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
    (P.partStiffnessPolyA_posDef hP j ha_tilde).isUnit
  exact ⟨(P.partStiffnessPolyA j a_tilde)⁻¹.mulVec (P.schurForce j), by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]⟩

/-- For any strictly positive reference design `a_tilde > 0`, the positive-ray compliance infimum
equals the global compliance infimum. -/
theorem sInf_rayComplianceSet_eq_of_pos {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 < a_tilde e) :
    sInf (P.rayComplianceSet j a_tilde) = sInf (P.complianceSet j) :=
  (P.sInf_rayComplianceSet_eq_iff hP hpos j (fun e ↦ (ha_tilde e).le)
    (P.inStiffnessRange_of_posDef hpos ha_tilde j)).mpr
    (P.schurForce_mem_range_of_pos hP j ha_tilde)

private theorem partBlocks_zero_of_stiffnessConst_eq_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) (j : Fin P.nlc) (hK0 : P.stiffnessConst j = 0) :
    P.partStiffnessA0 j = 0 ∧ P.partStiffnessAB j = 0 ∧ P.partStiffnessB j = 0 := by
  have hconj0 : Matrix.fromBlocks (P.partStiffnessA j 0) (P.partStiffnessAB j)ᵀ
      (P.partStiffnessAB j) (P.partStiffnessB j) = 0 := by
    rw [← P.orthPartMat_conj_stiffnessMat hP j 0, P.stiffnessMat_zero j, hK0, Matrix.mul_zero,
      Matrix.zero_mul]
  have hA0 : P.partStiffnessA j 0 = 0 := by
    ext p q; simpa using congrFun (congrFun hconj0 (Sum.inl p)) (Sum.inl q)
  rw [P.partStiffnessA_eq_add j 0, P.partStiffnessPolyA_zero j, add_zero] at hA0
  exact ⟨hA0, by ext q p; simpa using congrFun (congrFun hconj0 (Sum.inr q)) (Sum.inl p),
    by ext p q; simpa using congrFun (congrFun hconj0 (Sum.inr p)) (Sum.inr q)⟩

/-- When the design-independent stiffness `K_{j,0}` vanishes, `f_{sch,j} ∈ Im(M_{A,j}(a_tilde))`
is equivalent to `f_j ∈ Im(K_j(a_tilde))`. -/
theorem schurForce_mem_range_iff_inStiffnessRange_of_stiffnessConst_eq_zero
    {P : StructuralFrame} (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hK0 : P.stiffnessConst j = 0) (a_tilde : Fin P.ne → ℝ) :
    P.schurForce j ∈ LinearMap.range (P.partStiffnessPolyA j a_tilde).mulVecLin ↔
      P.InStiffnessRange j a_tilde := by
  obtain ⟨hA0, hAB0, _⟩ := P.partBlocks_zero_of_stiffnessConst_eq_zero hP j hK0
  have hsch0 : P.schurStiffnessMat0 j = 0 := by
    change P.partStiffnessA0 j -
      (P.partStiffnessAB j)ᵀ * (P.partStiffnessB j)⁻¹ * P.partStiffnessAB j = 0
    simp [hA0, hAB0]
  rw [P.inStiffnessRange_iff_schur hP hpos j a_tilde, P.schurStiffnessMat_eq_add j a_tilde,
    hsch0, zero_add]

/-- When `K_{j,0} = 0` and `f_j ∈ Im(K_j(a_tilde))` on `a_tilde ≥ 0`, the positive-ray compliance
infimum equals `0`. -/
theorem sInf_rayComplianceSet_eq_zero_of_stiffnessConst_eq_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hK0 : P.stiffnessConst j = 0) {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : P.InStiffnessRange j a_tilde) :
    sInf (P.rayComplianceSet j a_tilde) = 0 := by
  rw [(P.sInf_rayComplianceSet_eq_iff hP hpos j ha_tilde hf_tilde).mpr
    ((P.schurForce_mem_range_iff_inStiffnessRange_of_stiffnessConst_eq_zero hP hpos j hK0
      a_tilde).mpr hf_tilde)]
  obtain ⟨_, _, hB0⟩ := P.partBlocks_zero_of_stiffnessConst_eq_zero hP j hK0
  refine P.sInf_complianceSet_eq_zero_of_finrank_kernel_eq_zero hP hpos j ?_
  by_contra hk
  let q : Fin (Module.finrank ℝ (P.kernelSubspace j)) := ⟨0, Nat.pos_of_ne_zero hk⟩
  let v : Fin (Module.finrank ℝ (P.kernelSubspace j)) → ℝ := Pi.single q (1 : ℝ)
  have hne : v ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h q)
  have hpd := (P.partStiffnessB_posDef hpos j).dotProduct_mulVec_pos hne
  simp [hB0] at hpd

/-- A discrepancy between the ray compliance infimum and global compliance infimum on an
equilibrium-solvable nonnegative ray can occur only if `K_{j,0} ≠ 0` and `∃ e, a_tilde e = 0`. -/
theorem stiffnessConst_ne_zero_and_exists_eq_zero_of_sInf_rayComplianceSet_ne
    {P : StructuralFrame} (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : P.InStiffnessRange j a_tilde)
    (hne : sInf (P.rayComplianceSet j a_tilde) ≠ sInf (P.complianceSet j)) :
    P.stiffnessConst j ≠ 0 ∧ ∃ e, a_tilde e = 0 := by
  refine ⟨fun hK0 ↦ hne ((P.sInf_rayComplianceSet_eq_iff hP hpos j ha_tilde hf_tilde).mpr
    ((P.schurForce_mem_range_iff_inStiffnessRange_of_stiffnessConst_eq_zero hP hpos j hK0
      a_tilde).mpr hf_tilde)), ?_⟩
  by_contra! hne0
  exact hne (P.sInf_rayComplianceSet_eq_of_pos hP hpos j fun e ↦
    lt_of_le_of_ne (ha_tilde e) (hne0 e).symm)

/-! ### 3. Ray Supremum Invariance -/

/-- Boundedness above of `rayComplianceSet` when `f_{sch,j} ∈ Im(K_{sch,j,0})`. -/
theorem bddAbove_rayComplianceSet_of_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde)
    (hsch0 : P.schurForce j ∈ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) :
    BddAbove (P.rayComplianceSet j a_tilde) :=
  (P.bddAbove_complianceSet_of_mem_range hP hpos j hsch0).mono
    (P.rayComplianceSet_subset_complianceSet hP j ha_tilde hf_tilde)

/-- When `f_{sch,j} ∈ Im(K_{sch,j,0})`, the supremum of compliance along any nonnegative
equilibrium-solvable ray equals the global compliance supremum. -/
theorem sSup_rayComplianceSet_eq_of_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde)
    (hsch0 : P.schurForce j ∈ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) :
    sSup (P.rayComplianceSet j a_tilde) = sSup (P.complianceSet j) := by
  have hbdd := P.bddAbove_rayComplianceSet_of_mem_range hP hpos j ha_tilde hf_tilde hsch0
  refine le_antisymm (csSup_le_csSup (P.bddAbove_complianceSet_of_mem_range hP hpos j hsch0)
    (P.rayComplianceSet_nonempty j a_tilde)
    (P.rayComplianceSet_subset_complianceSet hP j ha_tilde hf_tilde)) ?_
  obtain ⟨u₀, hu₀⟩ := (P.inStiffnessRange_iff_schur hP hpos j 0).mpr
    (by rwa [schurStiffnessMat_zero])
  change P.stiffnessMat j 0 *ᵥ u₀ = P.force j at hu₀
  rw [P.sSup_complianceSet_eq_of_mem_range hP hpos j hsch0,
    ← P.schurStiffnessMat_zero j,
    ← P.compliance_eq_const_add_schur hP hpos j (a := 0) (fun _ ↦ le_rfl) ⟨u₀, hu₀⟩]
  have hc0_dot : P.compliance j 0 = dotProduct (P.force j) u₀ :=
    P.compliance_eq_dotProduct_of_mulVec hP j (fun _ ↦ le_rfl) hu₀
  have hpoly_cont : Continuous (fun δ : ℝ ↦
      dotProduct u₀ ((P.stiffnessPolyPart j (δ • a_tilde)).mulVec u₀)) := by
    simp only [dotProduct, Matrix.mulVec]
    have hp : Continuous (fun δ : ℝ ↦ P.stiffnessPolyPart j (δ • a_tilde)) :=
      (P.continuous_stiffnessPolyPart j).comp (continuous_id.smul continuous_const)
    have hentry : ∀ x y, Continuous (fun δ ↦ P.stiffnessPolyPart j (δ • a_tilde) x y) :=
      fun x y ↦ hp.matrix_elem x y
    fun_prop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hpoly_cont.continuousAt (x := 0)) ε hε
  have hlt_r : r / 2 < r := half_lt_self hr_pos
  set δ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hdist : |dotProduct u₀ ((P.stiffnessPolyPart j (δ • a_tilde)).mulVec u₀)| < ε := by
    simpa [Real.dist_eq, zero_smul] using hr (x := δ)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hlt_r)
  obtain ⟨u, hu⟩ := (P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr hf_tilde
  change P.stiffnessMat j (δ • a_tilde) *ᵥ u = P.force j at hu
  have hK_psd := P.stiffnessMat_posSemidef hP j (a := δ • a_tilde)
    fun e ↦ mul_nonneg hδ.le (ha_tilde e)
  have hc_dot : P.rayCompliance j a_tilde δ = dotProduct (P.force j) u :=
    P.compliance_eq_dotProduct_of_mulVec hP j (fun e ↦ mul_nonneg hδ.le (ha_tilde e)) hu
  have hK_u₀ : P.stiffnessMat j (δ • a_tilde) *ᵥ u₀ =
      P.force j + P.stiffnessPolyPart j (δ • a_tilde) *ᵥ u₀ := by
    rw [stiffnessMat_def, Matrix.add_mulVec, ← stiffnessMat_zero, hu₀]
  have hquad := hK_psd.dotProduct_mulVec_nonneg (u - u₀)
  have huKu₀ : dotProduct u (P.stiffnessMat j (δ • a_tilde) *ᵥ u₀) =
      dotProduct (P.force j) u₀ := by
    rw [← Matrix.dotProduct_transpose_mulVec, transpose_eq_of_posSemidef hK_psd, hu,
      dotProduct_comm]
  simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, huKu₀] at hquad
  rw [hu, dotProduct_comm u₀ (P.force j), dotProduct_comm u (P.force j), hK_u₀, dotProduct_add,
    dotProduct_comm u₀ (P.force j), ← hc_dot, ← hc0_dot] at hquad
  linarith [abs_lt.mp hdist, le_csSup hbdd ⟨δ, hδ, rfl⟩]

/-- When `f_{sch,j} ∉ Im(K_{sch,j,0})`, `rayCompliance` exceeds any bound as `δ → 0⁺`. -/
theorem exists_rayCompliance_gt_of_not_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde)
    (hsch0 : P.schurForce j ∉ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) (M : ℝ) :
    ∃ δ > 0, M < P.rayCompliance j a_tilde δ := by
  by_contra! hle
  have hpsd_seq : ∀ n : ℕ,
      (P.pmiMatrix j M ((1 / ((n : ℝ) + 1)) • a_tilde)).PosSemidef := fun n ↦ by
    have hδ : 0 < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    exact (P.pmiMatrix_posSemidef_iff_compliance hP j M
      (fun e ↦ mul_nonneg hδ.le (ha_tilde e))).mpr
      ⟨(P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr hf_tilde, hle _ hδ⟩
  have hsmul : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • a_tilde) Filter.atTop
      (nhds 0) := by
    simpa [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a_tilde
  have hpsd0 := isClosed_setOfPred_posSemidef.isSeqClosed hpsd_seq
    ((P.continuous_pmiMatrix j M).tendsto 0 |>.comp hsmul)
  have hf0 := ((P.pmiMatrix_posSemidef_iff_compliance hP j M (a := 0) (fun _ ↦ le_rfl)).mp hpsd0).1
  rw [P.inStiffnessRange_iff_schur hP hpos j 0, schurStiffnessMat_zero] at hf0
  exact hsch0 hf0

/-- When `f_{sch,j} ∉ Im(K_{sch,j,0})`, `rayComplianceSet` is unbounded above. -/
theorem not_bddAbove_rayComplianceSet_of_not_mem_range {P : StructuralFrame}
    (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a_tilde : Fin P.ne → ℝ}
    (ha_tilde : ∀ e, 0 ≤ a_tilde e) (hf_tilde : P.InStiffnessRange j a_tilde)
    (hsch0 : P.schurForce j ∉ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) :
    ¬ BddAbove (P.rayComplianceSet j a_tilde) := by
  rintro ⟨M, hM⟩
  obtain ⟨δ, hδ, hgt⟩ := P.exists_rayCompliance_gt_of_not_mem_range hP hpos j ha_tilde hf_tilde
    hsch0 M
  linarith [hM ⟨δ, hδ, rfl⟩]

/-! ### 4. Univariate Upper-Bound Program and Bisection Convergence -/

/-- Infimal positive ray scaling factor `inf {δ > 0 | ∀ j, c_j(δ • a_tilde) ≤ c̄_j}`. -/
noncomputable def optRayScale (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}

theorem optRayScale_def (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) :
    P.optRayScale a_tilde =
      sInf {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j} := by rfl

/-- Strict dominance of all compliance bounds over positive-ray compliance infima guarantees a
positive ray scale `δ > 0` such that `δ • a_tilde` is semidefinite-feasible. -/
theorem nonempty_rayFeasible_of_sInf_lt {P : StructuralFrame} (hP : P.IsAdmissible)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : ∀ j, P.InStiffnessRange j a_tilde)
    (hbound : ∀ j, sInf (P.rayComplianceSet j a_tilde) < P.compBound j) :
    ∃ δ > 0, (∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j) ∧
      P.IsSDPFeasible (δ • a_tilde) := by
  have hex : ∀ j, ∃ δ > 0, P.rayCompliance j a_tilde δ ≤ P.compBound j := fun j ↦ by
    obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (P.rayComplianceSet_nonempty j a_tilde) (hbound j)
    exact ⟨δ, hδ, hlt.le⟩
  choose δ_fn hδ_pos hδ_le using hex
  let δ : ℝ := 1 + ∑ j : Fin P.nlc, δ_fn j
  have hδ : 0 < δ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ ↦ (hδ_pos j).le)
  have hcomp : ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j := fun j ↦
    (P.antitoneOn_rayCompliance hP j ha_tilde (hf_tilde j) (hδ_pos j) hδ
      (by linarith [Finset.single_le_sum (fun i _ ↦ (hδ_pos i).le) (Finset.mem_univ j)])).trans
      (hδ_le j)
  exact ⟨δ, hδ, hcomp, (P.isSDPFeasible_iff_compliance hP (δ • a_tilde)).mpr
    ⟨fun e ↦ mul_nonneg hδ.le (ha_tilde e), fun j ↦
      ⟨(P.inStiffnessRange_smul_iff hP j ha_tilde hδ).mpr (hf_tilde j), hcomp j⟩⟩⟩

/-- Nonnegativity of `optRayScale` whenever the positive-ray feasible set is nonempty. -/
theorem optRayScale_nonneg {P : StructuralFrame} {a_tilde : Fin P.ne → ℝ}
    (hne : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}.Nonempty) :
    0 ≤ P.optRayScale a_tilde := le_csInf hne fun _ h ↦ h.1.le

/-- `optRayScale` is a lower bound on every positive ray-feasible scaling factor. -/
theorem optRayScale_le {P : StructuralFrame} {a_tilde : Fin P.ne → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcomp : ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j) : P.optRayScale a_tilde ≤ δ :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hδ, hcomp⟩

/-- Whenever the positive-ray feasible set is nonempty, `(optRayScale a_tilde) • a_tilde` is
semidefinite-feasible and `optRayScale a_tilde` bounds all positive ray-feasible scales below. -/
theorem isSDPFeasible_optRayScale_smul {P : StructuralFrame} (hP : P.IsAdmissible)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : ∀ j, P.InStiffnessRange j a_tilde)
    (hne : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}.Nonempty) :
    0 ≤ P.optRayScale a_tilde ∧ P.IsSDPFeasible ((P.optRayScale a_tilde) • a_tilde) ∧
      ∀ δ > 0, (∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j) →
        P.optRayScale a_tilde ≤ δ := by
  refine ⟨P.optRayScale_nonneg hne, ?_, fun δ hδ hcomp ↦ P.optRayScale_le hδ hcomp⟩
  let δ_opt := P.optRayScale a_tilde
  have hex : ∀ n : ℕ, ∃ δ, (0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j) ∧
      δ_opt ≤ δ ∧ δ < δ_opt + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨δ, hδ_mem, hδ_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right δ_opt (one_div_pos.mpr (Nat.cast_add_one_pos n)))
    exact ⟨δ, hδ_mem, P.optRayScale_le hδ_mem.1 hδ_mem.2, hδ_lt⟩
  choose δ_seq hδ_mem hδ_ge hδ_lt using hex
  have hfeas_seq : ∀ n : ℕ, P.IsSDPFeasible ((δ_seq n) • a_tilde) := fun n ↦
    (P.isSDPFeasible_iff_compliance hP ((δ_seq n) • a_tilde)).mpr
      ⟨fun e ↦ mul_nonneg (hδ_mem n).1.le (ha_tilde e), fun j ↦
        ⟨(P.inStiffnessRange_smul_iff hP j ha_tilde (hδ_mem n).1).mpr (hf_tilde j),
          (hδ_mem n).2 j⟩⟩
  have hupper : Filter.Tendsto (fun n : ℕ ↦ δ_opt + 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhds δ_opt) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact P.isClosed_isSDPFeasible.isSeqClosed hfeas_seq
    ((tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hδ_ge
      fun n ↦ (hδ_lt n).le).smul_const a_tilde)

/-- Feasible weight upper bound obtained by scaling `a_tilde` by `optRayScale a_tilde`. -/
theorem optWeight_le_weight_optRayScale_smul {P : StructuralFrame} (hP : P.IsAdmissible)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : ∀ j, P.InStiffnessRange j a_tilde)
    (hne : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}.Nonempty) :
    P.optWeight ≤ P.weight ((P.optRayScale a_tilde) • a_tilde) :=
  P.optWeight_le_of_isSDPFeasible hP
    (P.isSDPFeasible_optRayScale_smul hP ha_tilde hf_tilde hne).2.1

/-- When `0` is not semidefinite-feasible and the positive-ray feasible set is nonempty,
`optRayScale` is strictly positive, uniquely minimizes the univariate ray program, and attains at
least one compliance upper bound with equality. -/
theorem optRayScale_pos_and_exists_eq_of_not_isSDPFeasible_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : ∀ j, P.InStiffnessRange j a_tilde)
    (hne : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}.Nonempty)
    (h0 : ¬ P.IsSDPFeasible 0) :
    0 < P.optRayScale a_tilde ∧
      P.optRayScale a_tilde ∈
        {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j} ∧
      ∃ j, P.rayCompliance j a_tilde (P.optRayScale a_tilde) = P.compBound j := by
  obtain ⟨hnn, hfeas, hmin⟩ := P.isSDPFeasible_optRayScale_smul hP ha_tilde hf_tilde hne
  have hpos : 0 < P.optRayScale a_tilde := lt_of_le_of_ne hnn fun heq ↦
    h0 (by rw [← zero_smul ℝ a_tilde, heq]; exact hfeas)
  have hcomp_le : ∀ j, P.rayCompliance j a_tilde (P.optRayScale a_tilde) ≤ P.compBound j :=
    fun j ↦ (((P.isSDPFeasible_iff_compliance hP ((P.optRayScale a_tilde) • a_tilde)).mp
      hfeas).2 j).2
  refine ⟨hpos, ⟨hpos, hcomp_le⟩, ?_⟩
  by_contra! hne_eq
  have hnhds : (Set.Ioi (0 : ℝ) ∩
      ⋂ j : Fin P.nlc, {δ : ℝ | P.rayCompliance j a_tilde δ < P.compBound j}) ∈
        nhds (P.optRayScale a_tilde) :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hpos) (Filter.iInter_mem.mpr fun j ↦
      ((P.continuousOn_rayCompliance hP j ha_tilde).continuousAt
        (isOpen_Ioi.mem_nhds hpos)).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (lt_of_le_of_ne (hcomp_le j) (hne_eq j))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ' := P.optRayScale a_tilde - r / 2
  have hmem_ball : δ' ∈ Metric.ball (P.optRayScale a_tilde) r := by
    rw [Metric.mem_ball, Real.dist_eq, show δ' - P.optRayScale a_tilde = -(r / 2) by ring,
      abs_neg, abs_of_pos (half_pos hr_pos)]; linarith
  obtain ⟨hδ'_pos, hδ'_lt⟩ := hr_sub hmem_ball
  have hle := hmin δ' hδ'_pos fun j ↦ (Set.mem_iInter.mp hδ'_lt j).le
  dsimp only [δ'] at hle; linarith

/-- When `0` is already semidefinite-feasible, `optRayScale a_tilde = 0`. -/
theorem optRayScale_eq_zero_of_isSDPFeasible_zero {P : StructuralFrame} (hP : P.IsAdmissible)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e) (h0 : P.IsSDPFeasible 0) :
    P.optRayScale a_tilde = 0 := by
  have h0_comp := ((P.isSDPFeasible_iff_compliance hP 0).mp h0).2
  have hset : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j} = Set.Ioi 0 := by
    ext δ; exact ⟨fun h ↦ h.1, fun hδ ↦ ⟨hδ, fun j ↦
      (P.compliance_anti hP j (fun _ ↦ le_rfl) (fun e ↦ mul_nonneg (Set.mem_Ioi.mp hδ).le
        (ha_tilde e)) (h0_comp j).1).trans (h0_comp j).2⟩⟩
  rw [optRayScale_def, hset, csInf_Ioi]

/-- `n`-step bisection bracket `(lo_n, hi_n)` for `optRayScale a_tilde` starting from `(lo, hi)`. -/
noncomputable def bisectBounds (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ)
    (lo hi : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lo, hi)
  | n + 1 =>
    let b := P.bisectBounds a_tilde lo hi n
    let mid := (b.1 + b.2) / 2
    @ite _ (∀ j, P.rayCompliance j a_tilde mid ≤ P.compBound j) (Classical.propDecidable _)
      (b.1, mid) (mid, b.2)

@[simp]
theorem bisectBounds_zero (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) (lo hi : ℝ) :
    P.bisectBounds a_tilde lo hi 0 = (lo, hi) := by rfl

theorem bisectBounds_succ (P : StructuralFrame) (a_tilde : Fin P.ne → ℝ) (lo hi : ℝ) (n : ℕ) :
    P.bisectBounds a_tilde lo hi (n + 1) =
      let b := P.bisectBounds a_tilde lo hi n
      let mid := (b.1 + b.2) / 2
      @ite _ (∀ j, P.rayCompliance j a_tilde mid ≤ P.compBound j) (Classical.propDecidable _)
        (b.1, mid) (mid, b.2) := by rfl

private theorem bisectBounds_inv {P : StructuralFrame} {a_tilde : Fin P.ne → ℝ}
    {lo hi : ℝ} (hlo_nn : 0 ≤ lo) (hlohi : lo < hi)
    (hlo : (lo = 0 ∧ ¬ P.IsSDPFeasible 0) ∨
      (0 < lo ∧ ¬ ∀ j, P.rayCompliance j a_tilde lo ≤ P.compBound j))
    (hhi : ∀ j, P.rayCompliance j a_tilde hi ≤ P.compBound j) (n : ℕ) :
    let b := P.bisectBounds a_tilde lo hi n
    0 ≤ b.1 ∧ b.1 < b.2 ∧
      ((b.1 = 0 ∧ ¬ P.IsSDPFeasible 0) ∨
        (0 < b.1 ∧ ¬ ∀ j, P.rayCompliance j a_tilde b.1 ≤ P.compBound j)) ∧
      (∀ j, P.rayCompliance j a_tilde b.2 ≤ P.compBound j) ∧
      b.2 - b.1 = (hi - lo) / 2 ^ n := by
  induction n with
  | zero => exact ⟨hlo_nn, hlohi, hlo, hhi, by simp⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    dsimp only; rw [bisectBounds_succ]; dsimp only
    set b := P.bisectBounds a_tilde lo hi n
    have hmid_gt : b.1 < (b.1 + b.2) / 2 := by linarith
    have hmid_lt : (b.1 + b.2) / 2 < b.2 := by linarith
    have hmid_pos : 0 < (b.1 + b.2) / 2 := lt_of_le_of_lt h1 hmid_gt
    split_ifs with hfeas
    · exact ⟨h1, hmid_gt, h3, hfeas, by
        rw [show (b.1 + b.2) / 2 - b.1 = (b.2 - b.1) / 2 by ring, h5, div_div, pow_succ]⟩
    · exact ⟨hmid_pos.le, hmid_lt, Or.inr ⟨hmid_pos, hfeas⟩, h4, by
        rw [show b.2 - (b.1 + b.2) / 2 = (b.2 - b.1) / 2 by ring, h5, div_div, pow_succ]⟩

/-- Every bisection step brackets `optRayScale a_tilde`, maintains semidefinite feasibility of its
upper endpoint, and halves the bracket width `(hi - lo) / 2 ^ n`. -/
theorem bisectBounds_mem_and_width {P : StructuralFrame} (hP : P.IsAdmissible)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : ∀ j, P.InStiffnessRange j a_tilde) {lo hi : ℝ} (hlo_nn : 0 ≤ lo)
    (hlohi : lo < hi)
    (hlo : (lo = 0 ∧ ¬ P.IsSDPFeasible 0) ∨
      (0 < lo ∧ ¬ ∀ j, P.rayCompliance j a_tilde lo ≤ P.compBound j))
    (hhi : ∀ j, P.rayCompliance j a_tilde hi ≤ P.compBound j) (n : ℕ) :
    ((P.bisectBounds a_tilde lo hi n).1 ≤ P.optRayScale a_tilde ∧
      P.optRayScale a_tilde ≤ (P.bisectBounds a_tilde lo hi n).2) ∧
      P.IsSDPFeasible ((P.bisectBounds a_tilde lo hi n).2 • a_tilde) ∧
      (P.bisectBounds a_tilde lo hi n).2 - (P.bisectBounds a_tilde lo hi n).1 =
        (hi - lo) / 2 ^ n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := P.bisectBounds_inv hlo_nn hlohi hlo hhi n
  set b := P.bisectBounds a_tilde lo hi n
  have hb2_pos : 0 < b.2 := lt_of_le_of_lt h1 h2
  have hne : {δ : ℝ | 0 < δ ∧ ∀ j, P.rayCompliance j a_tilde δ ≤ P.compBound j}.Nonempty :=
    ⟨b.2, hb2_pos, h4⟩
  have hle_opt : b.1 ≤ P.optRayScale a_tilde := by
    rcases h3 with ⟨hb1_0, _⟩ | ⟨hb1_pos, hb1_infeas⟩
    · rw [hb1_0]; exact P.optRayScale_nonneg hne
    · refine le_csInf hne fun δ ⟨hδ_pos, hδ_comp⟩ ↦ ?_
      by_contra! hlt
      exact hb1_infeas fun j ↦
        (P.antitoneOn_rayCompliance hP j ha_tilde (hf_tilde j) hδ_pos hb1_pos hlt.le).trans
          (hδ_comp j)
  exact ⟨⟨hle_opt, P.optRayScale_le hb2_pos h4⟩,
    (P.isSDPFeasible_iff_compliance hP (b.2 • a_tilde)).mpr
      ⟨fun e ↦ mul_nonneg hb2_pos.le (ha_tilde e), fun j ↦
        ⟨(P.inStiffnessRange_smul_iff hP j ha_tilde hb2_pos).mpr (hf_tilde j), h4 j⟩⟩, h5⟩

/-- The upper bisection endpoint `(bisectBounds n).2` converges to `optRayScale a_tilde`. -/
theorem tendsto_bisectBounds_snd {P : StructuralFrame} (hP : P.IsAdmissible)
    {a_tilde : Fin P.ne → ℝ} (ha_tilde : ∀ e, 0 ≤ a_tilde e)
    (hf_tilde : ∀ j, P.InStiffnessRange j a_tilde) {lo hi : ℝ} (hlo_nn : 0 ≤ lo)
    (hlohi : lo < hi)
    (hlo : (lo = 0 ∧ ¬ P.IsSDPFeasible 0) ∨
      (0 < lo ∧ ¬ ∀ j, P.rayCompliance j a_tilde lo ≤ P.compBound j))
    (hhi : ∀ j, P.rayCompliance j a_tilde hi ≤ P.compBound j) :
    Filter.Tendsto (fun n ↦ (P.bisectBounds a_tilde lo hi n).2) Filter.atTop
      (nhds (P.optRayScale a_tilde)) := by
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ P.optRayScale a_tilde + (hi - lo) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds (P.optRayScale a_tilde)) := by
    simpa using tendsto_const_nhds.add (hpow0.const_mul (hi - lo))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ (P.bisectBounds_mem_and_width hP ha_tilde hf_tilde hlo_nn hlohi hlo hhi n).1.2)
    fun n ↦ ?_
  obtain ⟨⟨hl, _⟩, _, hw⟩ :=
    P.bisectBounds_mem_and_width hP ha_tilde hf_tilde hlo_nn hlohi hlo hhi n
  linarith [show (hi - lo) / 2 ^ n = (hi - lo) * (1 / 2 : ℝ) ^ n by
    rw [one_div, inv_pow, div_eq_mul_inv]]

end StructuralFrame

/-! ### 5. Counterexamples for Coupled Ray Infima and Zero-Feasible Overbounding -/

/-- Three-DOF two-element coupled frame with `K_0 = [0,0,0; 0,2,1; 0,1,1]`,
`K_{0,0}^{(1)} = diag(1,0,0)`, `K_{0,1}^{(1)} = diag(0,1,0)`, and `f = (0,0,1)ᵀ`. -/
@[expose] def coupledInfimaFrame : StructuralFrame where
  ne := 2; nlc := 1; ndof := fun _ ↦ 3; density := fun _ ↦ 1; volMult := fun _ ↦ 1
  compBound := fun _ ↦ 1; force := fun _ ↦ ![0, 0, 1]
  stiffnessConst := fun _ ↦ Matrix.of ![![0, 0, 0], ![0, 2, 1], ![0, 1, 1]]
  stiffnessCoeff := fun _ e k ↦
    if k = 0 then
      if e = ⟨0, Nat.zero_lt_two⟩ then Matrix.diagonal ![1, 0, 0] else Matrix.diagonal ![0, 1, 0]
    else 0

private theorem coupled_lt0 : 0 < coupledInfimaFrame.ne := Nat.zero_lt_two
private theorem coupled_lt1 : 1 < coupledInfimaFrame.ne := Nat.one_lt_two

private theorem coupledInfimaFrame_stiffnessMat_mulVec (j : Fin coupledInfimaFrame.nlc)
    (a : Fin coupledInfimaFrame.ne → ℝ) (u : Fin (coupledInfimaFrame.ndof j) → ℝ) :
    coupledInfimaFrame.stiffnessMat j a *ᵥ u =
      let v : Fin 3 → ℝ := u
      ![a ⟨0, coupled_lt0⟩ * v 0, (2 + a ⟨1, coupled_lt1⟩) * v 1 + v 2, v 1 + v 2] := by
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def]
  let v : Fin 3 → ℝ := u; let a' : Fin 2 → ℝ := a
  change ((Matrix.of ![![(0 : ℝ), 0, 0], ![0, 2, 1], ![0, 1, 1]] +
    ∑ e : Fin 2, ∑ k : Fin 3, (a' e ^ (k.1 + 1)) •
      (if k = 0 then if e = 0 then Matrix.diagonal ![1, 0, 0] else Matrix.diagonal ![0, 1, 0]
       else (0 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ v : Fin 3 → ℝ) =
    ![a' 0 * v 0, (2 + a' 1) * v 1 + v 2, v 1 + v 2]
  ext i; fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mulVec, dotProduct]

/-- `coupledInfimaFrame` satisfies all standing admissibility hypotheses. -/
theorem coupledInfimaFrame_isAdmissible : coupledInfimaFrame.IsAdmissible := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ h ↦ one_ne_zero (congrFun h ⟨2, Nat.lt_succ_self 2⟩), fun _ ↦ ?_, fun _ e k ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext r s; fin_cases r <;> fin_cases s <;> simp [coupledInfimaFrame], fun x ↦ ?_⟩
    let y : Fin 3 → ℝ := x
    change 0 ≤ dotProduct y ((Matrix.of ![![(0 : ℝ), 0, 0], ![0, 2, 1], ![0, 1, 1]]).mulVec y)
    rw [show dotProduct y ((Matrix.of ![![(0 : ℝ), 0, 0], ![0, 2, 1], ![0, 1, 1]]).mulVec y) =
        y 1 ^ 2 + (y 1 + y 2) ^ 2 by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring]
    positivity
  · dsimp only [coupledInfimaFrame]
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero

/-- `coupledInfimaFrame` satisfies `IsPosDefOnPos`. -/
theorem coupledInfimaFrame_isPosDefOnPos : coupledInfimaFrame.IsPosDefOnPos := by
  intro a ha j
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(coupledInfimaFrame.stiffnessMat_posSemidef coupledInfimaFrame_isAdmissible j
    fun e ↦ (ha e).le).isHermitian, fun x hx ↦ ?_⟩
  rw [star_trivial, coupledInfimaFrame_stiffnessMat_mulVec j a x]
  let y : Fin 3 → ℝ := x
  let e₀ : Fin coupledInfimaFrame.ne := ⟨0, coupled_lt0⟩
  let e₁ : Fin coupledInfimaFrame.ne := ⟨1, coupled_lt1⟩
  change 0 < dotProduct y ![a e₀ * y 0, (2 + a e₁) * y 1 + y 2, y 1 + y 2]
  rw [show dotProduct y ![a e₀ * y 0, (2 + a e₁) * y 1 + y 2, y 1 + y 2] =
      a e₀ * y 0 ^ 2 + (1 + a e₁) * y 1 ^ 2 + (y 1 + y 2) ^ 2 by
    simp [dotProduct, Fin.sum_univ_three]; ring]
  have ha0 := ha e₀; have ha1 := ha e₁
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ hx ?_
  have ht0 : 0 ≤ a e₀ * y 0 ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
  have ht1 : 0 ≤ (1 + a e₁) * y 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have ht2 : 0 ≤ (y 1 + y 2) ^ 2 := sq_nonneg _
  have hy0 : y 0 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : a e₀ * y 0 ^ 2 = 0)).resolve_left ha0.ne')
  have hy1 : y 1 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : (1 + a e₁) * y 1 ^ 2 = 0)).resolve_left (by linarith))
  have hy2 : y 2 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (y 1 + y 2) ^ 2 = 0)]
  ext i; change y i = 0; fin_cases i <;> assumption

/-- On `coupledInfimaFrame` with `a_tilde = (1, 0)ᵀ`, `f_0 ∈ Im(K_0(a_tilde))` and
`f_{A,0} ∈ Im(M_{A,0}(a_tilde))`, yet `sInf (rayComplianceSet 0 a_tilde) = 2` whereas
`sInf (complianceSet 0) = 1`. -/
theorem coupledInfimaFrame_sInf_ne :
    let j₀ : Fin coupledInfimaFrame.nlc := ⟨0, Nat.zero_lt_one⟩
    let a_tilde : Fin coupledInfimaFrame.ne → ℝ := ![(1 : ℝ), 0]
    coupledInfimaFrame.InStiffnessRange j₀ a_tilde ∧
      coupledInfimaFrame.partForceA j₀ ∈
        LinearMap.range (coupledInfimaFrame.partStiffnessPolyA j₀ a_tilde).mulVecLin ∧
      sInf (coupledInfimaFrame.rayComplianceSet j₀ a_tilde) = 2 ∧
      sInf (coupledInfimaFrame.complianceSet j₀) = 1 := by
  intro j₀ a_tilde
  let e₁ : Fin coupledInfimaFrame.ne := ⟨1, coupled_lt1⟩
  let u_ray : Fin (coupledInfimaFrame.ndof j₀) → ℝ := fun i ↦ (![0, -1, 2] : Fin 3 → ℝ) ⟨i.1, i.2⟩
  have hf : coupledInfimaFrame.force j₀ = ![0, 0, 1] := rfl
  have hmul_ray : ∀ δ : ℝ,
      coupledInfimaFrame.stiffnessMat j₀ (δ • a_tilde) *ᵥ u_ray =
        coupledInfimaFrame.force j₀ := fun δ ↦ by
    rw [coupledInfimaFrame_stiffnessMat_mulVec, hf]
    change ![δ * 1 * 0, (2 + δ * 0) * (-1) + 2, -1 + 2] = (![0, 0, 1] : Fin 3 → ℝ)
    ext i; fin_cases i <;> norm_num
  have hfa_tilde : coupledInfimaFrame.InStiffnessRange j₀ a_tilde :=
    (coupledInfimaFrame.inStiffnessRange_iff j₀ a_tilde).mpr
      ⟨u_ray, by simpa [one_smul] using hmul_ray 1⟩
  have hpoly_f0 : coupledInfimaFrame.stiffnessPolyPart j₀ (fun _ ↦ 1) *ᵥ
      coupledInfimaFrame.force j₀ = 0 := by
    rw [show coupledInfimaFrame.stiffnessPolyPart j₀ (fun _ ↦ 1) =
        coupledInfimaFrame.stiffnessMat j₀ (fun _ ↦ 1) - coupledInfimaFrame.stiffnessMat j₀ 0 by
      rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessMat_zero, add_sub_cancel_left],
      Matrix.sub_mulVec, coupledInfimaFrame_stiffnessMat_mulVec,
      coupledInfimaFrame_stiffnessMat_mulVec, hf]
    change (![(1 : ℝ) * 0, (2 + 1) * 0 + 1, 0 + 1] : Fin 3 → ℝ) -
      ![(0 : ℝ) * 0, (2 + 0) * 0 + 1, 0 + 1] = 0
    ext i; fin_cases i <;> norm_num
  have hfA_zero : coupledInfimaFrame.partForceA j₀ = 0 := by
    let Q := coupledInfimaFrame.orthPartMat j₀
    have h0 : Qᵀ *ᵥ (coupledInfimaFrame.stiffnessPolyPart j₀ (fun _ ↦ 1) *ᵥ
        ((Q * Qᵀ) *ᵥ coupledInfimaFrame.force j₀)) = 0 := by
      rw [coupledInfimaFrame.orthPartMat_mul_transpose_self j₀, Matrix.one_mulVec, hpoly_f0,
        Matrix.mulVec_zero]
    have h1 : ((Qᵀ * coupledInfimaFrame.stiffnessPolyPart j₀ (fun _ ↦ 1)) * Q) *ᵥ
        (Qᵀ *ᵥ coupledInfimaFrame.force j₀) = 0 := by
      simpa only [Q, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h0
    rw [coupledInfimaFrame.orthPartMat_conj_stiffnessPolyPart coupledInfimaFrame_isAdmissible j₀
      (fun _ ↦ 1), coupledInfimaFrame.orthPartMat_transpose_mulVec_force j₀,
      Matrix.fromBlocks_mulVec] at h1
    have hMA_fA : coupledInfimaFrame.partStiffnessPolyA j₀ (fun _ ↦ 1) *ᵥ
        coupledInfimaFrame.partForceA j₀ = 0 := by simpa using congrArg (· ∘ Sum.inl) h1
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
      (coupledInfimaFrame.partStiffnessPolyA_posDef coupledInfimaFrame_isAdmissible j₀
        (fun _ ↦ zero_lt_one)).isUnit
    have hinv := congrArg (coupledInfimaFrame.partStiffnessPolyA j₀ (fun _ ↦ 1))⁻¹.mulVec hMA_fA
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hray_eq : ∀ {δ : ℝ}, 0 < δ → coupledInfimaFrame.rayCompliance j₀ a_tilde δ = 2 := by
    intro δ hδ
    have haδ : ∀ e, 0 ≤ (δ • a_tilde) e := fun e ↦ by
      fin_cases e
      · exact mul_nonneg hδ.le zero_le_one
      · change 0 ≤ δ * 0; simp
    rw [StructuralFrame.rayCompliance_def,
      coupledInfimaFrame.compliance_eq_dotProduct_of_mulVec coupledInfimaFrame_isAdmissible j₀ haδ
        (hmul_ray δ), hf]
    change dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![0, -1, 2] = 2
    simp [dotProduct, Fin.sum_univ_three]
  have hray_inf : sInf (coupledInfimaFrame.rayComplianceSet j₀ a_tilde) = 2 := by
    rw [show coupledInfimaFrame.rayComplianceSet j₀ a_tilde = {2} from Set.ext fun c ↦
      ⟨by rintro ⟨δ, hδ, rfl⟩; exact hray_eq hδ,
        fun hc ↦ ⟨1, zero_lt_one, (hray_eq zero_lt_one).trans hc.symm⟩⟩, csInf_singleton]
  have hglob_inf : sInf (coupledInfimaFrame.complianceSet j₀) = 1 := by
    have hlb : ∀ c ∈ coupledInfimaFrame.complianceSet j₀, 1 ≤ c := by
      rintro _ ⟨a, ha, ⟨u, hu⟩, rfl⟩
      rw [coupledInfimaFrame.compliance_eq_dotProduct_of_mulVec coupledInfimaFrame_isAdmissible j₀
        ha hu, hf]
      rw [Matrix.mulVecLin_apply, coupledInfimaFrame_stiffnessMat_mulVec j₀ a u, hf] at hu
      let v : Fin 3 → ℝ := u
      have hu1 : (2 + a e₁) * v 1 + v 2 = 0 := by simpa using congrFun hu 1
      have hu2 : v 1 + v 2 = 1 := by simpa using congrFun hu 2
      have hv1_neg : v 1 ≤ 0 := by nlinarith [ha e₁]
      change 1 ≤ dotProduct (![0, 0, 1] : Fin 3 → ℝ) v
      simp [dotProduct, Fin.sum_univ_three]; linarith
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (coupledInfimaFrame.complianceSet_nonempty coupledInfimaFrame_isPosDefOnPos j₀) hlb)
    let t := ε⁻¹; have ht : 0 < t := inv_pos.mpr hε; have hpos1 : 0 < 1 + t := by linarith
    let a : Fin coupledInfimaFrame.ne → ℝ := fun e ↦ (![1, t] : Fin 2 → ℝ) ⟨e.1, e.2⟩
    have ha_nn : ∀ e, 0 ≤ a e := fun e ↦ by
      fin_cases e
      · exact zero_le_one
      · exact ht.le
    let u : Fin (coupledInfimaFrame.ndof j₀) → ℝ :=
      fun i ↦ (![0, -(1 + t)⁻¹, 1 + (1 + t)⁻¹] : Fin 3 → ℝ) ⟨i.1, i.2⟩
    have hu : coupledInfimaFrame.stiffnessMat j₀ a *ᵥ u = coupledInfimaFrame.force j₀ := by
      rw [coupledInfimaFrame_stiffnessMat_mulVec j₀ a u, hf]
      change ![(1 : ℝ) * 0, (2 + t) * -(1 + t)⁻¹ + (1 + (1 + t)⁻¹),
        -(1 + t)⁻¹ + (1 + (1 + t)⁻¹)] = (![0, 0, 1] : Fin 3 → ℝ)
      ext i; fin_cases i
      · simp
      · dsimp; field_simp [hpos1.ne']; ring
      · simp
    have hc_eq : coupledInfimaFrame.compliance j₀ a = 1 + (1 + t)⁻¹ := by
      rw [coupledInfimaFrame.compliance_eq_dotProduct_of_mulVec coupledInfimaFrame_isAdmissible j₀
        ha_nn hu, hf]
      change dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![0, -(1 + t)⁻¹, 1 + (1 + t)⁻¹] = 1 + (1 + t)⁻¹
      simp [dotProduct, Fin.sum_univ_three]
    have hcs := csInf_le ⟨1, hlb⟩ ⟨a, ha_nn, (coupledInfimaFrame.inStiffnessRange_iff j₀ a).mpr
      ⟨u, hu⟩, rfl⟩
    linarith [(inv_anti₀ ht (show t ≤ 1 + t by linarith)).trans_eq (inv_inv ε)]
  exact ⟨hfa_tilde, hfA_zero ▸ ⟨0, map_zero _⟩, hray_inf, hglob_inf⟩

/-- Two-DOF single-element frame with `K_0 = I_2`, `K^{(1)} = I_2`, `f = (1, 0)ᵀ`, and `c̄ = 2`. -/
@[expose] def twoDofOverboundFrame : StructuralFrame where
  ne := 1; nlc := 1; ndof := fun _ ↦ 2; density := fun _ ↦ 1; volMult := fun _ ↦ 1
  compBound := fun _ ↦ 2; force := fun _ ↦ ![1, 0]; stiffnessConst := fun _ ↦ 1
  stiffnessCoeff := fun _ _ k ↦ if k = 0 then 1 else 0

private theorem overbound_lt0 : 0 < twoDofOverboundFrame.ne := Nat.zero_lt_one

private theorem twoDofOverboundFrame_stiffnessMat (j : Fin twoDofOverboundFrame.nlc)
    (a : Fin twoDofOverboundFrame.ne → ℝ) :
    twoDofOverboundFrame.stiffnessMat j a = (1 + a ⟨0, overbound_lt0⟩) • 1 := by
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def]
  let a' : Fin 1 → ℝ := a
  change (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ∑ e : Fin 1, ∑ k : Fin 3, (a' e ^ (k.1 + 1)) •
      (if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0) =
    (1 + a' 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ext r s; fin_cases r <;> fin_cases s <;> simp

/-- `twoDofOverboundFrame` satisfies all standing admissibility hypotheses. -/
theorem twoDofOverboundFrame_isAdmissible : twoDofOverboundFrame.IsAdmissible := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_two,
    fun _ h ↦ one_ne_zero (congrFun h ⟨0, Nat.zero_lt_two⟩),
    fun _ ↦ Matrix.PosSemidef.one, fun _ _ k ↦ ?_⟩
  fin_cases k <;> simp [twoDofOverboundFrame, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]

/-- `twoDofOverboundFrame` satisfies `IsPosDefOnPos`. -/
theorem twoDofOverboundFrame_isPosDefOnPos : twoDofOverboundFrame.IsPosDefOnPos := by
  intro a ha j; rw [twoDofOverboundFrame_stiffnessMat j a]
  exact Matrix.PosDef.one.smul (by linarith [ha ⟨0, overbound_lt0⟩])

/-- On `twoDofOverboundFrame`, the feasible interior is nonempty and
`sInf (rayComplianceSet 0 1) = 0 < 2`, yet the positive-ray feasible set is `(0, ∞)` with no
minimum in `(0, ∞)` and strict slack `rayCompliance 0 1 δ < 2` for all `δ > 0`. -/
theorem twoDofOverboundFrame_no_pos_min :
    let j₀ : Fin twoDofOverboundFrame.nlc := ⟨0, Nat.zero_lt_one⟩
    (interior {a | twoDofOverboundFrame.IsSDPFeasible a}).Nonempty ∧
      twoDofOverboundFrame.InStiffnessRange j₀ 1 ∧
      sInf (twoDofOverboundFrame.rayComplianceSet j₀ 1) = 0 ∧
      {δ : ℝ | 0 < δ ∧ twoDofOverboundFrame.rayCompliance j₀ 1 δ ≤
        twoDofOverboundFrame.compBound j₀} = Set.Ioi 0 ∧
      (∀ δ > 0, twoDofOverboundFrame.rayCompliance j₀ 1 δ <
        twoDofOverboundFrame.compBound j₀) ∧
      ¬ ∃ δ ∈ {δ : ℝ | 0 < δ ∧ ∀ j, twoDofOverboundFrame.rayCompliance j 1 δ ≤
          twoDofOverboundFrame.compBound j},
        ∀ δ' ∈ {δ : ℝ | 0 < δ ∧ ∀ j, twoDofOverboundFrame.rayCompliance j 1 δ ≤
          twoDofOverboundFrame.compBound j}, δ ≤ δ' := by
  intro j₀
  let e₀ : Fin twoDofOverboundFrame.ne := ⟨0, overbound_lt0⟩
  have hj_eq : ∀ j : Fin twoDofOverboundFrame.nlc, j = j₀ := fun j ↦
    Fin.ext (by have hj2 := j.2; change j.1 < 1 at hj2; change j.1 = 0; omega)
  have hcbar : twoDofOverboundFrame.compBound j₀ = 2 := rfl
  have hcomp_eq : ∀ {a : Fin twoDofOverboundFrame.ne → ℝ}, (∀ e, 0 ≤ a e) →
      twoDofOverboundFrame.InStiffnessRange j₀ a ∧
        twoDofOverboundFrame.compliance j₀ a = (1 + a e₀)⁻¹ := fun {a} ha ↦ by
    have hpos : 0 < 1 + a e₀ := by linarith [ha e₀]
    let u_sol : Fin (twoDofOverboundFrame.ndof j₀) → ℝ :=
      fun i ↦ (![(1 + a e₀)⁻¹, 0] : Fin 2 → ℝ) ⟨i.1, i.2⟩
    have hu : twoDofOverboundFrame.stiffnessMat j₀ a *ᵥ u_sol =
        twoDofOverboundFrame.force j₀ := by
      rw [twoDofOverboundFrame_stiffnessMat j₀ a, Matrix.smul_mulVec, Matrix.one_mulVec]
      change (1 + a e₀) • (![(1 + a e₀)⁻¹, 0] : Fin 2 → ℝ) = ![1, 0]
      ext i; fin_cases i <;> simp [mul_inv_cancel₀ hpos.ne']
    refine ⟨(twoDofOverboundFrame.inStiffnessRange_iff j₀ a).mpr ⟨u_sol, hu⟩, ?_⟩
    rw [twoDofOverboundFrame.compliance_eq_dotProduct_of_mulVec twoDofOverboundFrame_isAdmissible
      j₀ ha hu]
    change dotProduct (![1, 0] : Fin 2 → ℝ) ![(1 + a e₀)⁻¹, 0] = (1 + a e₀)⁻¹
    simp [dotProduct]
  have hint : (interior {a | twoDofOverboundFrame.IsSDPFeasible a}).Nonempty := by
    have hsub : {a : Fin twoDofOverboundFrame.ne → ℝ | 0 < a e₀} ⊆
        interior {a | twoDofOverboundFrame.IsSDPFeasible a} :=
      interior_maximal (fun a haU ↦ by
        have ha_nn : ∀ e, 0 ≤ a e := fun e ↦ by fin_cases e; exact le_of_lt haU
        refine (twoDofOverboundFrame.isSDPFeasible_iff_compliance twoDofOverboundFrame_isAdmissible
          a).mpr ⟨ha_nn, fun j ↦ hj_eq j ▸ ⟨(hcomp_eq ha_nn).1, ?_⟩⟩
        rw [(hcomp_eq ha_nn).2, hcbar]
        linarith [inv_le_one_of_one_le₀ (by linarith [ha_nn e₀] : 1 ≤ 1 + a e₀)])
      (isOpen_lt continuous_const (continuous_apply e₀))
    exact ⟨1, hsub (show (0 : ℝ) < (1 : Fin twoDofOverboundFrame.ne → ℝ) e₀ from zero_lt_one)⟩
  have hray_val : ∀ {δ : ℝ}, 0 < δ → twoDofOverboundFrame.rayCompliance j₀ 1 δ = (1 + δ)⁻¹ :=
    fun {δ} hδ ↦ by
      simpa [StructuralFrame.rayCompliance_def] using
        (hcomp_eq (a := δ • (1 : Fin twoDofOverboundFrame.ne → ℝ))
          fun _ ↦ mul_nonneg hδ.le zero_le_one).2
  have hray_lt : ∀ δ > 0,
      twoDofOverboundFrame.rayCompliance j₀ 1 δ < twoDofOverboundFrame.compBound j₀ := fun δ hδ ↦ by
    rw [hray_val hδ, hcbar]; linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + δ)]
  have hset_eq : {δ : ℝ | 0 < δ ∧ twoDofOverboundFrame.rayCompliance j₀ 1 δ ≤
      twoDofOverboundFrame.compBound j₀} = Set.Ioi 0 := by
    ext δ; exact ⟨fun h ↦ h.1, fun hδ ↦ ⟨hδ, (hray_lt δ hδ).le⟩⟩
  have hinf0 : sInf (twoDofOverboundFrame.rayComplianceSet j₀ 1) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (twoDofOverboundFrame.rayComplianceSet_nonempty j₀ 1) fun _ ⟨δ, _, h⟩ ↦
        h ▸ twoDofOverboundFrame.compliance_nonneg j₀ (δ • 1))
    have hcs : sInf (twoDofOverboundFrame.rayComplianceSet j₀ 1) ≤
        twoDofOverboundFrame.rayCompliance j₀ 1 ε⁻¹ :=
      csInf_le ⟨0, fun _ ⟨δ, _, h⟩ ↦ h ▸ twoDofOverboundFrame.compliance_nonneg j₀ (δ • 1)⟩
        ⟨ε⁻¹, inv_pos.mpr hε, rfl⟩
    rw [hray_val (inv_pos.mpr hε)] at hcs
    have hinv_pos := inv_pos.mpr hε
    linarith [(inv_anti₀ hinv_pos (show ε⁻¹ ≤ 1 + ε⁻¹ by linarith)).trans_eq (inv_inv ε)]
  have hno_min : ¬ ∃ δ ∈ {δ : ℝ | 0 < δ ∧ ∀ j, twoDofOverboundFrame.rayCompliance j 1 δ ≤
        twoDofOverboundFrame.compBound j},
      ∀ δ' ∈ {δ : ℝ | 0 < δ ∧ ∀ j, twoDofOverboundFrame.rayCompliance j 1 δ ≤
        twoDofOverboundFrame.compBound j}, δ ≤ δ' := by
    rintro ⟨δ, ⟨hδ, _⟩, hmin⟩
    linarith [hmin (δ / 2) ⟨half_pos hδ, fun j ↦ hj_eq j ▸ (hray_lt (δ / 2) (half_pos hδ)).le⟩]
  exact ⟨hint, (hcomp_eq fun _ ↦ zero_le_one).1, hinf0, hset_eq, hray_lt, hno_min⟩

end Papers.arxiv_2211_14066
