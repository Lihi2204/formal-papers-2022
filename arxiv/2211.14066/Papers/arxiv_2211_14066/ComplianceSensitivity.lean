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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_14066.Compliance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Instances.Matrix

/-!
# Sensitivity Calculus of the Structural Compliance Function

This module formalizes the Moore–Penrose pseudoinverse sensitivity calculus for the structural
compliance function `c_j(a) = f_jᵀ K_j(a)† f_j` and analyzes its boundary behavior when an
element cross-section variable vanishes, following Appendix A (`app:sensitivity`) and the
derivative discussion in Section 3.2 (`sec:complprop`, proof of Proposition `prop:quasiconvex`) of
Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v2`) under standard Lean axioms.

Whenever `a ≥ 0` and `a_e > 0` for an admissible frame, the column space `Im(K_j(a))` is locally
constant along variations of `a_e` even when `K_j(a)` is singular. Projecting onto an orthonormal
basis of `Im(K_j(a))` reduces `K_j(a)†` to the inverse of a compressed positive-definite matrix,
yielding exact differentiability of `s ↦ K_j(update a e s)†` and `s ↦ c_j(update a e s)` at `a_e`
together with the chain-rule and range-inclusion identities of Appendix A. At a boundary point
with `a_e = 0`, however, the rank of `K_j` can drop; we construct a two-degree-of-freedom frame
`rankJumpFrame` witnessing that `Im(∂K_j/∂a_e) ⊆ Im(K_j(a))` and the printed compliance-gradient
formula can fail at `a_e = 0` even when `f_j ∈ Im(K_j(0))`.

## Main declarations

* `Papers.arxiv_2211_14066.StructuralFrame.stiffnessMatDeriv`,
  `Papers.arxiv_2211_14066.StructuralFrame.stiffnessMatDeriv_posSemidef`, and
  `Papers.arxiv_2211_14066.StructuralFrame.hasDerivAt_stiffnessMat_update`: partial derivative
  `∂K_j(a)/∂a_e` of the polynomial stiffness matrix and its positive semidefiniteness on `a ≥ 0`.
* `Papers.arxiv_2211_14066.StructuralFrame.range_stiffnessMat_update_eq`: constancy of the
  stiffness column space `Im(K_j(update a e s))` across strictly positive `s > 0`.
* `Papers.arxiv_2211_14066.StructuralFrame.hasDerivAt_covariancePseudoInverse_stiffnessMat_update`
  — exact derivative `-K_j(a)† (∂K_j(a)/∂a_e) K_j(a)†` of the Moore–Penrose pseudoinverse at
  `a_e > 0`, without requiring `K_j(a)` to be nonsingular.
* `Papers.arxiv_2211_14066.StructuralFrame.range_stiffnessMatDeriv_le`,
  `Papers.arxiv_2211_14066.StructuralFrame.range_deriv_covariancePseudoInverse_le`, and
  `Papers.arxiv_2211_14066.StructuralFrame.chain_rule_covariancePseudoInverse_stiffnessMat`:
  range-inclusion and Penrose projector chain-rule identities.
* `Papers.arxiv_2211_14066.StructuralFrame.hasDerivAt_compliance_update`,
  `Papers.arxiv_2211_14066.StructuralFrame.neg_dotProduct_stiffnessMatDeriv_nonpos`, and
  `Papers.arxiv_2211_14066.StructuralFrame.deriv_compliance_update_nonpos`: compliance partial
  derivative formula at `a_e > 0` and nonpositivity of the sensitivity quadratic form on `a ≥ 0`.
* `Papers.arxiv_2211_14066.rankJumpFrame`,
  `Papers.arxiv_2211_14066.rankJumpFrame_compliance_eq_one`,
  `Papers.arxiv_2211_14066.rankJumpFrame_hasDerivWithinAt_compliance_zero`,
  `Papers.arxiv_2211_14066.rankJumpFrame_not_range_stiffnessMatDeriv_le`, and
  `Papers.arxiv_2211_14066.rankJumpFrame_sensitivity_formula_eq_neg_one`: boundary rank-jump
  counterexample at `a_e = 0`.

## Source correspondence

* Section `sec:complprop`, proof of Proposition `prop:quasiconvex` (`document.tex` lines 204–212):
  `StructuralFrame.stiffnessMatDeriv`, `StructuralFrame.stiffnessMatDeriv_posSemidef`,
  `StructuralFrame.hasDerivAt_compliance_update`,
  `StructuralFrame.neg_dotProduct_stiffnessMatDeriv_nonpos`, and
  `StructuralFrame.deriv_compliance_update_nonpos`.
* Appendix `app:sensitivity`, equation `eq:compl`: `StructuralFrame.compliance` (imported from
  `Compliance.lean`) and `StructuralFrame.hasDerivAt_compliance_update`.
* Appendix `app:sensitivity`, equation `eq:chaineq`:
  `StructuralFrame.chain_rule_covariancePseudoInverse_stiffnessMat`.
* Appendix `app:sensitivity`, equations `eq:diffimage2` and `eq:diffimage`:
  `StructuralFrame.range_deriv_covariancePseudoInverse_le`,
  `StructuralFrame.range_stiffnessMatDeriv_le`, and
  `StructuralFrame.hasDerivAt_covariancePseudoInverse_stiffnessMat_update`.

## Formalization Notes

1. In Appendix A (`app:sensitivity`, `document.tex` lines 803–823), equation `eq:diffimage`
   (`∂K_j/∂a_e ∈ Im(K_j(a))`) and the resulting compliance partial derivative formula
   `∂c_j(a)/∂a_e = -f_jᵀ K_j(a)† (∂K_j(a)/∂a_e) K_j(a)† f_j` are derived under `a ≥ 0` and
   `f_j ∈ Im(K_j(a))` by equating `Span(K_j(a))` with
   `⋃_{e, i} Span(K^{(i)}_{j,e}) ∪ Span(K_{j,0})` (line 811). When `a_e = 0`, the element terms
   `a_e^i K^{(i)}_{j,e}` vanish in `K_j(a)` while `K^{(1)}_{j,e}` persists in `∂K_j(a)/∂a_e`.
   On `rankJumpFrame` (which satisfies `IsAdmissible`, `IsPosDefOnPos`, and `f_0 ∈ Im(K_0(0))`),
   `c_0(a) = 1` is identically constant for all `a ≥ 0` (right-hand derivative `0` at `a_0 = 0`),
   whereas `Im(∂K_0(0)/∂a_0) ⊈ Im(K_0(0))` and `-f_0ᵀ K_0(0)† (∂K_0(0)/∂a_0) K_0(0)† f_0 = -1`.
   Adding the interior coordinate condition `0 < a e` repairs both `eq:diffimage` and the
   pseudoinverse / compliance derivative formulas (`range_stiffnessMatDeriv_le`,
   `hasDerivAt_covariancePseudoInverse_stiffnessMat_update`, `hasDerivAt_compliance_update`), even
   when `K_j(a)` is singular due to other design variables or structural modes.
2. In the proof of Proposition 1 (`prop:quasiconvex`, `document.tex` line 208), the printed
   partial derivative formula writes an extraneous outer sum `-∑_{e=1}^{n_e} [...]` on the right
   of `∂c_j(a)/∂a_i` (a typo for the single `i`-th partial derivative of Appendix A line 821; the
   next sentence also writes `∀ j ∈ {1, ..., n_e}`). Global nonincreasingness of `c_j` across the
   entire nonnegative orthant (including boundary points `a_e = 0`) is proved unconditionally via
   Loewner monotonicity in `Compliance.lean`. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2211_14066

section MatrixCalculusHelpers

private theorem transpose_eq_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by simpa using hM.isHermitian.eq

private theorem tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem hasDerivAt_matrix_iff {m n : Type*} {F : ℝ → Matrix m n ℝ}
    {F' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact (Asymptotics.isLittleOTVS_pi (E := fun _ : m ↦ n → ℝ)).trans
    (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi (E := fun _ : n ↦ ℝ))

private theorem hasDerivAt_matrix_continuousAt {m n : Type*} {F : ℝ → Matrix m n ℝ}
    {F' : Matrix m n ℝ} {t : ℝ} (hF : HasDerivAt F F' t) : ContinuousAt F t := by
  have hentry := hasDerivAt_matrix_iff.mp hF
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hentry i j).continuousAt

private theorem hasDerivAt_matrix_congr_of_eventuallyEq {m n : Type*}
    {F F₁ : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hev : F₁ =ᶠ[nhds t] F) : HasDerivAt F₁ F' t := by
  rw [hasDerivAt_matrix_iff] at hF ⊢
  exact fun i j ↦ (hF i j).congr_of_eventuallyEq (hev.mono fun _ hs ↦ congrFun (congrFun hs i) j)

private theorem hasDerivAt_const_mul_mul_const {l m n : Type*} [Fintype m]
    (L : Matrix l m ℝ) (R : Matrix m n ℝ) {G : ℝ → Matrix m m ℝ}
    {G' : Matrix m m ℝ} {t : ℝ} (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ L * G s * R) (L * G' * R) t := by
  rw [hasDerivAt_matrix_iff] at hG ⊢; intro i j; simp only [Matrix.mul_apply]
  have hrew : (fun s ↦ ∑ q, (∑ p, L i p * G s p q) * R q j) =
      fun s ↦ ∑ q, ∑ p, L i p * G s p q * R q j := by
    ext s; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
  rw [hrew, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _]
  exact HasDerivAt.fun_sum fun q _ ↦ HasDerivAt.fun_sum fun p _ ↦
    ((hG p q).const_mul (L i p)).mul_const (R q j)

private theorem matrix_inv_sub_inv_eq {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) : A⁻¹ - B⁻¹ = -(A⁻¹ * (A - B) * B⁻¹) := by
  have hcalc : A⁻¹ * (A - B) * B⁻¹ = B⁻¹ - A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hA, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
  rw [hcalc, neg_sub]

private theorem hasDerivAt_matrix_inv_of_posDef {r : ℕ} {M : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {M' : Matrix (Fin r) (Fin r) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hpd : (M t).PosDef) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) t := by
  have hdet_t : (M t).det ≠ 0 := hpd.det_pos.ne'
  have hunit_t : IsUnit (M t).det := isUnit_iff_ne_zero.mpr hdet_t
  have hcont_M : ContinuousAt M t := hasDerivAt_matrix_continuousAt hM
  have hshift : Filter.Tendsto (fun h : ℝ ↦ t + h) (nhdsWithin 0 {0}ᶜ) (nhds t) :=
    ((by fun_prop : Continuous fun h : ℝ ↦ t + h).tendsto' 0 t (add_zero t)).mono_left
      nhdsWithin_le_nhds
  have hev_h : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ, (M (t + h)).det ≠ 0 :=
    hshift.eventually (((Continuous.matrix_det continuous_id).continuousAt.comp
      hcont_M).eventually_ne hdet_t)
  rw [hasDerivAt_matrix_iff] at hM ⊢; intro p q
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Filter.Tendsto
      (fun h : ℝ ↦ -(∑ l, ∑ k,
        (M (t + h))⁻¹ p k * (h⁻¹ * (M (t + h) k l - M t k l)) * (M t)⁻¹ l q))
      (nhdsWithin 0 {0}ᶜ) (nhds (-((M t)⁻¹ * M' * (M t)⁻¹) p q)) := by
    have htarget : -((M t)⁻¹ * M' * (M t)⁻¹) p q =
        -(∑ l, ∑ k, (M t)⁻¹ p k * M' k l * (M t)⁻¹ l q) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [htarget]
    refine Filter.Tendsto.neg
      (tendsto_finset_sum_real _ fun l _ ↦ tendsto_finset_sum_real _ fun k _ ↦ ?_)
    have hinv_cont : Filter.Tendsto (fun h : ℝ ↦ (M (t + h))⁻¹ p k)
        (nhdsWithin 0 {0}ᶜ) (nhds ((M t)⁻¹ p k)) :=
      (hcont_M.matrix_inv_apply hdet_t p k).tendsto.comp hshift
    have hslope : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (M (t + h) k l - M t k l))
        (nhdsWithin 0 {0}ᶜ) (nhds (M' k l)) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (hM k l)
    exact (hinv_cont.mul hslope).mul tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hev_h] with h hh
  have hsub := congrFun (congrFun (matrix_inv_sub_inv_eq (isUnit_iff_ne_zero.mpr hh) hunit_t) p) q
  change (M (t + h))⁻¹ p q - (M t)⁻¹ p q =
    -(((M (t + h))⁻¹ * (M (t + h) - M t) * (M t)⁻¹) p q) at hsub
  simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul, smul_eq_mul] at hsub ⊢
  rw [hsub, mul_neg]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private noncomputable def subspaceBasisMat {n : ℕ}
    (R : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin (Module.finrank ℝ R)) ℝ :=
  Matrix.of fun i p ↦ ((stdOrthonormalBasis ℝ R p : EuclideanSpace ℝ (Fin n)).ofLp i)

private theorem subspaceBasisMat_transpose_mul_self {n : ℕ}
    (R : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (subspaceBasisMat R)ᵀ * subspaceBasisMat R = 1 := by
  let bR := stdOrthonormalBasis ℝ R
  ext p₁ p₂; rw [Matrix.mul_apply, Matrix.one_apply]
  conv_rhs =>
    rw [← orthonormal_iff_ite.mp bR.orthonormal p₁ p₂, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct]
  simp only [subspaceBasisMat, Matrix.transpose_apply, Matrix.of_apply, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem subspaceBasisMat_proj_mulVec_of_mem {n : ℕ}
    (R : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {v : Fin n → ℝ}
    (hv : WithLp.toLp 2 v ∈ R) :
    (subspaceBasisMat R * (subspaceBasisMat R)ᵀ).mulVec v = v := by
  let y : R := ⟨WithLp.toLp 2 v, hv⟩
  have hsum : ∑ p, (stdOrthonormalBasis ℝ R).repr y p • stdOrthonormalBasis ℝ R p = y :=
    (stdOrthonormalBasis ℝ R).sum_repr y
  have hrepr : ∀ p, ((subspaceBasisMat R)ᵀ.mulVec v) p = (stdOrthonormalBasis ℝ R).repr y p :=
    fun p ↦ by
      rw [(stdOrthonormalBasis ℝ R).repr_apply_apply, Submodule.coe_inner,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [subspaceBasisMat, Matrix.mulVec, dotProduct, star_trivial, y, mul_comm]
  rw [← Matrix.mulVec_mulVec]; ext i
  have hi := congrFun (congrArg (fun z : R ↦ (z : EuclideanSpace ℝ (Fin n)).ofLp) hsum) i
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y] at hi
  rw [← hi]
  change (∑ p, subspaceBasisMat R i p * ((subspaceBasisMat R)ᵀ *ᵥ v) p) = _
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hrepr p, subspaceBasisMat, Matrix.of_apply, mul_comm]

private theorem subspaceBasisMat_conj_eq_self {n : ℕ}
    {R : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hR : LinearMap.range A.toEuclideanLin = R) :
    let U := subspaceBasisMat R
    U * (Uᵀ * A * U) * Uᵀ = A := by
  intro U
  have hleft : (U * Uᵀ) * A = A := by
    ext i j
    have hmem : WithLp.toLp 2 (A.mulVec (Pi.single j 1)) ∈ R :=
      hR ▸ ⟨WithLp.toLp 2 (Pi.single j 1), rfl⟩
    have hmv := congrFun (subspaceBasisMat_proj_mulVec_of_mem R hmem) i
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hmv
  have hright : A * (U * Uᵀ) = A := by
    have ht := congrArg Matrix.transpose hleft
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_eq_of_posSemidef hA] at ht
  calc
    U * (Uᵀ * A * U) * Uᵀ = ((U * Uᵀ) * A) * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hleft, hright]

private theorem subspaceBasisMat_conj_posDef {n : ℕ}
    {R : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hR : LinearMap.range A.toEuclideanLin = R) :
    ((subspaceBasisMat R)ᵀ * A * subspaceBasisMat R).PosDef := by
  let U := subspaceBasisMat R; let bR := stdOrthonormalBasis ℝ R
  have hpsd : (Uᵀ * A * U).PosSemidef := by simpa using hA.conjTranspose_mul_mul_same U
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun w hw ↦ ?_⟩
  rw [star_trivial]; refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg w) fun heq ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := ∑ p, w p • (bR p : EuclideanSpace ℝ (Fin n))
  have hUw : U.mulVec w = x.ofLp := by
    ext i; simp [U, x, bR, subspaceBasisMat, Matrix.mulVec, dotProduct, mul_comm]
  have hAx_zero : A *ᵥ (U *ᵥ w) = 0 := by
    have hrew : dotProduct w ((Uᵀ * A * U).mulVec w) = dotProduct (U *ᵥ w) (A *ᵥ (U *ᵥ w)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm]
    have hquad0 : star (U *ᵥ w) ⬝ᵥ A *ᵥ (U *ᵥ w) = 0 := by
      rw [star_trivial, ← hrew, ← heq]
    exact (hA.dotProduct_mulVec_zero_iff).mp hquad0
  have hx_mem : x ∈ LinearMap.range A.toEuclideanLin :=
    hR ▸ Submodule.sum_mem R fun p _ ↦ Submodule.smul_mem R (w p) (bR p).2
  obtain ⟨z, hz⟩ := hx_mem
  have hx_zero : x = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc
      x.ofLp ⬝ᵥ x.ofLp = (A *ᵥ z.ofLp) ⬝ᵥ (U *ᵥ w) :=
            congrArg₂ dotProduct (congrArg WithLp.ofLp hz.symm) hUw.symm
      _ = z.ofLp ⬝ᵥ (A *ᵥ (U *ᵥ w)) := by
            rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
              transpose_eq_of_posSemidef hA, dotProduct_comm]
      _ = 0 := by rw [hAx_zero, dotProduct_zero]
  have hx_sub : (∑ p, w p • bR p) = 0 := Subtype.ext (by simpa [x] using hx_zero)
  exact hw (funext fun p ↦ Fintype.linearIndependent_iff.mp bR.toBasis.linearIndependent w hx_sub p)

private theorem covariancePseudoInverse_eq_subspaceBasisMat_conj_inv {n : ℕ}
    {R : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hR : LinearMap.range A.toEuclideanLin = R) :
    let U := subspaceBasisMat R
    A.covariancePseudoInverse = U * (Uᵀ * A * U)⁻¹ * Uᵀ := by
  intro U; set M := Uᵀ * A * U
  have hM : M.PosDef := subspaceBasisMat_conj_posDef hA hR
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hUU : Uᵀ * U = 1 := subspaceBasisMat_transpose_mul_self R
  have hA_eq : U * M * Uᵀ = A := subspaceBasisMat_conj_eq_self hA hR
  have hUUt_herm : (U * Uᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine (Matrix.eq_covariancePseudoInverse_of_penrose hA ?_ ?_ ?_ ?_).symm
  · calc
      A * (U * M⁻¹ * Uᵀ) * A
          = U * (M * ((Uᵀ * U) * (M⁻¹ * ((Uᵀ * U) * M)))) * Uᵀ := by
            rw [← hA_eq]; simp only [Matrix.mul_assoc]
      _ = A := by
            rw [hUU, Matrix.one_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hunit,
              Matrix.mul_one, hA_eq]
  · calc
      (U * M⁻¹ * Uᵀ) * A * (U * M⁻¹ * Uᵀ)
          = U * (M⁻¹ * ((Uᵀ * U) * (M * ((Uᵀ * U) * M⁻¹)))) * Uᵀ := by
            rw [← hA_eq]; simp only [Matrix.mul_assoc]
      _ = U * M⁻¹ * Uᵀ := by
            rw [hUU, Matrix.one_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  · have hprod : A * (U * M⁻¹ * Uᵀ) = U * Uᵀ := by
      calc
        A * (U * M⁻¹ * Uᵀ) = U * (M * ((Uᵀ * U) * M⁻¹)) * Uᵀ := by
          rw [← hA_eq]; simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hUU, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    rwa [hprod]
  · have hprod : (U * M⁻¹ * Uᵀ) * A = U * Uᵀ := by
      calc
        (U * M⁻¹ * Uᵀ) * A = U * (M⁻¹ * ((Uᵀ * U) * M)) * Uᵀ := by
          rw [← hA_eq]; simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hUU, Matrix.one_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
    rwa [hprod]

private theorem range_toEuclideanLin_eq_of_range_mulVecLin_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  have hmem : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ LinearMap.range C.toEuclideanLin ↔ y.ofLp ∈ LinearMap.range C.mulVecLin := fun C y ↦
    ⟨by rintro ⟨x, rfl⟩; exact ⟨x.ofLp, rfl⟩,
      by rintro ⟨v, hv⟩; exact ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 hv⟩⟩
  ext y; rw [hmem A y, h, ← hmem B y]

private theorem range_smul_mulVecLin {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨c • x, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, ← Matrix.smul_mulVec]; rfl⟩
  · rintro ⟨x, rfl⟩; refine ⟨c⁻¹ • x, ?_⟩
    change (c • A).mulVec (c⁻¹ • x) = A.mulVec x
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end MatrixCalculusHelpers

namespace StructuralFrame

/-! ### 1. Stiffness Partial Derivative -/

/-- Partial derivative `∂K_j(a)/∂a_e = ∑_{k=0}^2 (k + 1) a_e^k K^{(k+1)}_{j,e}` of the assembled
stiffness matrix for load case `j` with respect to cross-section variable `a_e`. -/
def stiffnessMatDeriv (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ)
    (e : Fin P.ne) : Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ :=
  ∑ k : Fin 3, (((k.1 + 1 : ℕ) : ℝ) * a e ^ k.1) • P.stiffnessCoeff j e k

theorem stiffnessMatDeriv_def (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ)
    (e : Fin P.ne) :
    P.stiffnessMatDeriv j a e =
      ∑ k : Fin 3, (((k.1 + 1 : ℕ) : ℝ) * a e ^ k.1) • P.stiffnessCoeff j e k := by rfl

/-- For an admissible frame, `stiffnessMatDeriv` is Hermitian at every design vector. -/
theorem stiffnessMatDeriv_isHermitian {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) (e : Fin P.ne) :
    (P.stiffnessMatDeriv j a e).IsHermitian := by
  rw [stiffnessMatDeriv_def, Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun k _ ↦
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) (hP.stiffnessCoeff_posSemidef j e k).isHermitian

/-- For an admissible frame, `stiffnessMatDeriv` is symmetric at every design vector. -/
theorem stiffnessMatDeriv_isSymm {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) (e : Fin P.ne) :
    (P.stiffnessMatDeriv j a e).IsSymm := by
  simpa only [← Matrix.isHermitian_iff_isSymm] using P.stiffnessMatDeriv_isHermitian hP j a e

/-- For an admissible frame, the stiffness partial derivative `∂K_j(a)/∂a_e` is positive
semidefinite on the nonnegative orthant `a ≥ 0`. -/
theorem stiffnessMatDeriv_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') (e : Fin P.ne) :
    (P.stiffnessMatDeriv j a e).PosSemidef := by
  rw [stiffnessMatDeriv_def]; apply Matrix.posSemidef_sum; intro k _
  exact (hP.stiffnessCoeff_posSemidef j e k).smul
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha e) _))

/-- Differentiating `s ↦ K_j(Function.update a e s)` at any `t : ℝ` yields
`stiffnessMatDeriv j (Function.update a e t) e`. -/
theorem hasDerivAt_stiffnessMat_update (P : StructuralFrame) (j : Fin P.nlc)
    (a : Fin P.ne → ℝ) (e : Fin P.ne) (t : ℝ) :
    HasDerivAt (fun s ↦ P.stiffnessMat j (Function.update a e s))
      (P.stiffnessMatDeriv j (Function.update a e t) e) t := by
  classical
  rw [hasDerivAt_matrix_iff]; intro p q
  simp only [stiffnessMat_def, stiffnessPolyPart_def, stiffnessMatDeriv_def, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Function.update_self]
  have htarget : (∑ k : Fin 3, ((k.1 + 1 : ℕ) : ℝ) * t ^ k.1 * P.stiffnessCoeff j e k p q) =
      0 + ∑ e' : Fin P.ne, if e' = e then
        ∑ k : Fin 3, ((k.1 + 1 : ℕ) : ℝ) * t ^ k.1 * P.stiffnessCoeff j e' k p q else 0 := by
    simp
  rw [htarget]
  refine (hasDerivAt_const t (P.stiffnessConst j p q)).add (HasDerivAt.fun_sum fun e' _ ↦ ?_)
  by_cases he' : e' = e
  · subst he'; simp only [↓reduceIte, Function.update_self]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (k.1 + 1)) (((k.1 + 1 : ℕ) : ℝ) * t ^ k.1) t := by
      simpa using hasDerivAt_pow (k.1 + 1) t
    exact hpow.mul_const (P.stiffnessCoeff j e' k p q)
  · simp only [he', ↓reduceIte, Function.update_of_ne he']; exact hasDerivAt_const t _

/-- Differentiating `s ↦ K_j(Function.update a e s)` at `s = a e` yields `stiffnessMatDeriv j a e`.
-/
theorem hasDerivAt_stiffnessMat_update_self (P : StructuralFrame) (j : Fin P.nlc)
    (a : Fin P.ne → ℝ) (e : Fin P.ne) :
    HasDerivAt (fun s ↦ P.stiffnessMat j (Function.update a e s))
      (P.stiffnessMatDeriv j a e) (a e) := by
  simpa [Function.update_eq_self] using P.hasDerivAt_stiffnessMat_update j a e (a e)

/-! ### 2. Constant-Range Pseudoinverse and Compliance Sensitivity Calculus -/

private theorem update_nonneg_of_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ e', 0 ≤ a e')
    (e : Fin n) {s : ℝ} (hs : 0 ≤ s) : ∀ e', 0 ≤ Function.update a e s e' := by
  classical
  intro e'; by_cases h : e' = e
  · subst h; simpa using hs
  · simpa [Function.update_of_ne h] using ha e'

private theorem range_stiffnessMat_update_le {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') (e : Fin P.ne)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    LinearMap.range (P.stiffnessMat j (Function.update a e s₁)).mulVecLin ≤
      LinearMap.range (P.stiffnessMat j (Function.update a e s₂)).mulVecLin := by
  classical
  let r : ℝ := s₁ / s₂; have hr_pos : 0 < r := div_pos hs₁ hs₂
  let c : ℝ := 1 + ∑ k : Fin 3, r ^ (k.1 + 1)
  have hc_ge_one : 1 ≤ c :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_pos.le _)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
  have hsub_psd :
      (c • P.stiffnessMat j (Function.update a e s₂) -
        P.stiffnessMat j (Function.update a e s₁)).PosSemidef := by
    have hrew : c • P.stiffnessMat j (Function.update a e s₂) -
        P.stiffnessMat j (Function.update a e s₁) =
        (c - 1) • P.stiffnessConst j +
          ∑ e' : Fin P.ne, ∑ k : Fin 3,
            (c * Function.update a e s₂ e' ^ (k.1 + 1) -
              Function.update a e s₁ e' ^ (k.1 + 1)) • P.stiffnessCoeff j e' k := by
      rw [stiffnessMat_def, stiffnessMat_def, stiffnessPolyPart_def, stiffnessPolyPart_def,
        smul_add, sub_add_eq_sub_sub, add_sub_right_comm, sub_smul, one_smul, add_sub_assoc,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, sub_smul]
    rw [hrew]
    refine ((hP.stiffnessConst_posSemidef j).smul (sub_nonneg.mpr hc_ge_one)).add ?_
    apply Matrix.posSemidef_sum; intro e' _; apply Matrix.posSemidef_sum; intro k _
    refine (hP.stiffnessCoeff_posSemidef j e' k).smul (sub_nonneg.mpr ?_)
    by_cases he' : e' = e
    · subst he'; simp only [Function.update_self]
      have hrk_le : r ^ (k.1 + 1) ≤ c := by
        have := Finset.single_le_sum (f := fun k' : Fin 3 ↦ r ^ (k'.1 + 1))
          (fun _ _ ↦ pow_nonneg hr_pos.le _) (Finset.mem_univ k)
        linarith
      calc
        s₁ ^ (k.1 + 1) = (r * s₂) ^ (k.1 + 1) := by rw [div_mul_cancel₀ s₁ hs₂.ne']
        _ = r ^ (k.1 + 1) * s₂ ^ (k.1 + 1) := mul_pow r s₂ (k.1 + 1)
        _ ≤ c * s₂ ^ (k.1 + 1) := mul_le_mul_of_nonneg_right hrk_le (pow_nonneg hs₂.le _)
    · simp only [Function.update_of_ne he']
      exact le_mul_of_one_le_left (pow_nonneg (ha e') _) hc_ge_one
  have hK₁_psd := P.stiffnessMat_posSemidef hP j (update_nonneg_of_nonneg ha e hs₁.le)
  rw [← range_smul_mulVecLin hc_pos.ne' (P.stiffnessMat j (Function.update a e s₂))]
  exact range_mulVecLin_le_of_posSemidef_sub hK₁_psd hsub_psd

/-- For an admissible frame and a nonnegative design `a`, varying cross-section `a_e` across
strictly positive values preserves the column space of `K_j`. -/
theorem range_stiffnessMat_update_eq {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') (e : Fin P.ne)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    LinearMap.range (P.stiffnessMat j (Function.update a e s₁)).mulVecLin =
      LinearMap.range (P.stiffnessMat j (Function.update a e s₂)).mulVecLin :=
  le_antisymm (P.range_stiffnessMat_update_le hP j ha e hs₁ hs₂)
    (P.range_stiffnessMat_update_le hP j ha e hs₂ hs₁)

/-- When `a ≥ 0` and `0 < a e` for an admissible frame, the column space of `∂K_j(a)/∂a_e` is
contained in the column space of `K_j(a)`. -/
theorem range_stiffnessMatDeriv_le {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') {e : Fin P.ne} (hae : 0 < a e) :
    LinearMap.range (P.stiffnessMatDeriv j a e).mulVecLin ≤
      LinearMap.range (P.stiffnessMat j a).mulVecLin := by
  classical
  let c : ℝ := 3 / a e; have hc_pos : 0 < c := div_pos (by norm_num) hae
  have hsub_psd : (c • P.stiffnessMat j a - P.stiffnessMatDeriv j a e).PosSemidef := by
    have hrew : c • P.stiffnessMat j a - P.stiffnessMatDeriv j a e =
        c • P.stiffnessConst j +
          ((∑ k : Fin 3, (c * a e ^ (k.1 + 1) - ((k.1 + 1 : ℕ) : ℝ) * a e ^ k.1) •
              P.stiffnessCoeff j e k) +
            ∑ e' ∈ Finset.univ.erase e,
              ∑ k : Fin 3, (c * a e' ^ (k.1 + 1)) • P.stiffnessCoeff j e' k) := by
      rw [stiffnessMat_def, stiffnessPolyPart_def, smul_add,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e), smul_add, Finset.smul_sum,
        Finset.smul_sum, stiffnessMatDeriv_def]
      simp_rw [Finset.smul_sum, smul_smul, sub_smul]
      rw [Finset.sum_sub_distrib]; abel
    rw [hrew]
    refine ((hP.stiffnessConst_posSemidef j).smul hc_pos.le).add (Matrix.PosSemidef.add ?_ ?_)
    · apply Matrix.posSemidef_sum; intro k _
      refine (hP.stiffnessCoeff_posSemidef j e k).smul (sub_nonneg.mpr ?_)
      have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast k.2
      have hpow : c * a e ^ (k.1 + 1) = 3 * a e ^ k.1 := by dsimp [c]; rw [pow_succ]; field_simp
      rw [hpow]; exact mul_le_mul_of_nonneg_right hk_le (pow_nonneg hae.le _)
    · apply Matrix.posSemidef_sum; intro e' _; apply Matrix.posSemidef_sum; intro k _
      exact (hP.stiffnessCoeff_posSemidef j e' k).smul
        (mul_nonneg hc_pos.le (pow_nonneg (ha e') _))
  rw [← range_smul_mulVecLin hc_pos.ne' (P.stiffnessMat j a)]
  exact range_mulVecLin_le_of_posSemidef_sub (P.stiffnessMatDeriv_posSemidef hP j ha e) hsub_psd

/-- The column space of `-K_j(a)† (∂K_j(a)/∂a_e) K_j(a)†` is always contained in the column space
of `K_j(a)†`. -/
theorem range_deriv_covariancePseudoInverse_le (P : StructuralFrame) (j : Fin P.nlc)
    (a : Fin P.ne → ℝ) (e : Fin P.ne) :
    LinearMap.range (-((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMatDeriv j a e *
        (P.stiffnessMat j a).covariancePseudoInverse)).mulVecLin ≤
      LinearMap.range (P.stiffnessMat j a).covariancePseudoInverse.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  refine ⟨-((P.stiffnessMatDeriv j a e).mulVec
    ((P.stiffnessMat j a).covariancePseudoInverse.mulVec x)), ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- For an admissible frame with `a ≥ 0` and `0 < a e`, the Moore–Penrose pseudoinverse map
`s ↦ (K_j(Function.update a e s))†` is differentiable at `a e` with derivative
`-K_j(a)† (∂K_j(a)/∂a_e) K_j(a)†`, even when `K_j(a)` is singular. -/
theorem hasDerivAt_covariancePseudoInverse_stiffnessMat_update {P : StructuralFrame}
    (hP : P.IsAdmissible) (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e')
    {e : Fin P.ne} (hae : 0 < a e) :
    HasDerivAt (fun s ↦ (P.stiffnessMat j (Function.update a e s)).covariancePseudoInverse)
      (-((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMatDeriv j a e *
        (P.stiffnessMat j a).covariancePseudoInverse)) (a e) := by
  let R := LinearMap.range (P.stiffnessMat j a).toEuclideanLin; let U := subspaceBasisMat R
  let K : ℝ → Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ :=
    fun s ↦ P.stiffnessMat j (Function.update a e s)
  let M : ℝ → Matrix (Fin (Module.finrank ℝ R)) (Fin (Module.finrank ℝ R)) ℝ :=
    fun s ↦ Uᵀ * K s * U
  have hK_ae : K (a e) = P.stiffnessMat j a := by simp [K, Function.update_eq_self]
  have hR_eq : ∀ {s : ℝ}, 0 < s → LinearMap.range (K s).toEuclideanLin = R := fun hs ↦
    range_toEuclideanLin_eq_of_range_mulVecLin_eq (by
      simpa [K, Function.update_eq_self] using P.range_stiffnessMat_update_eq hP j ha e hs hae)
  have hpinv_eq : ∀ {s : ℝ}, 0 < s → (K s).covariancePseudoInverse = U * (M s)⁻¹ * Uᵀ :=
    fun hs ↦ covariancePseudoInverse_eq_subspaceBasisMat_conj_inv
      (P.stiffnessMat_posSemidef hP j (update_nonneg_of_nonneg ha e hs.le)) (hR_eq hs)
  have hM_deriv : HasDerivAt M (Uᵀ * P.stiffnessMatDeriv j a e * U) (a e) :=
    hasDerivAt_const_mul_mul_const Uᵀ U (P.hasDerivAt_stiffnessMat_update_self j a e)
  have hM_pd : (M (a e)).PosDef := subspaceBasisMat_conj_posDef
    (P.stiffnessMat_posSemidef hP j (update_nonneg_of_nonneg ha e hae.le)) (hR_eq hae)
  have hconj_deriv : HasDerivAt (fun s ↦ U * (M s)⁻¹ * Uᵀ)
      (U * (-((M (a e))⁻¹ * (Uᵀ * P.stiffnessMatDeriv j a e * U) * (M (a e))⁻¹)) * Uᵀ) (a e) :=
    hasDerivAt_const_mul_mul_const U Uᵀ (hasDerivAt_matrix_inv_of_posDef hM_deriv hM_pd)
  have htarget_eq :
      U * (-((M (a e))⁻¹ * (Uᵀ * P.stiffnessMatDeriv j a e * U) * (M (a e))⁻¹)) * Uᵀ =
        -((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMatDeriv j a e *
          (P.stiffnessMat j a).covariancePseudoInverse) := by
    have hae_pinv : (P.stiffnessMat j a).covariancePseudoInverse = U * (M (a e))⁻¹ * Uᵀ :=
      hK_ae ▸ hpinv_eq hae
    rw [hae_pinv, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
  rw [htarget_eq] at hconj_deriv
  refine hasDerivAt_matrix_congr_of_eventuallyEq hconj_deriv ?_
  filter_upwards [Ioi_mem_nhds hae] with s hs using hpinv_eq hs

/-- Penrose projector identity `(2 K_j(a)† K_j(a) - I) (-K_j(a)† (∂K_j(a)/∂a_e) K_j(a)†) =
-K_j(a)† (∂K_j(a)/∂a_e) K_j(a)†`. -/
theorem chain_rule_covariancePseudoInverse_stiffnessMat (P : StructuralFrame) (j : Fin P.nlc)
    (a : Fin P.ne → ℝ) (e : Fin P.ne) :
    (2 • ((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMat j a) - 1) *
        (-((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMatDeriv j a e *
          (P.stiffnessMat j a).covariancePseudoInverse)) =
      -((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMatDeriv j a e *
        (P.stiffnessMat j a).covariancePseudoInverse) := by
  set K := P.stiffnessMat j a; set K' := P.stiffnessMatDeriv j a e
  have hpen : (K.covariancePseudoInverse * K) * (K.covariancePseudoInverse * K' *
      K.covariancePseudoInverse) = K.covariancePseudoInverse * K' * K.covariancePseudoInverse := by
    calc
      (K.covariancePseudoInverse * K) * (K.covariancePseudoInverse * K' *
          K.covariancePseudoInverse)
          = (K.covariancePseudoInverse * K * K.covariancePseudoInverse) * K' *
              K.covariancePseudoInverse := by simp only [Matrix.mul_assoc]
      _ = K.covariancePseudoInverse * K' * K.covariancePseudoInverse := by
            rw [Matrix.covariancePseudoInverse_mul_self_mul]
  rw [Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul, hpen, Matrix.one_mul, two_smul,
    add_sub_cancel_right]

/-- For an admissible frame with `a ≥ 0` and `0 < a e`, the structural compliance map
`s ↦ c_j(Function.update a e s)` is differentiable at `a e` with derivative
`-f_jᵀ K_j(a)† (∂K_j(a)/∂a_e) K_j(a)† f_j`. -/
theorem hasDerivAt_compliance_update {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') {e : Fin P.ne} (hae : 0 < a e) :
    HasDerivAt (fun s ↦ P.compliance j (Function.update a e s))
      (-(dotProduct (P.force j) ((P.stiffnessMat j a).covariancePseudoInverse.mulVec
        ((P.stiffnessMatDeriv j a e).mulVec
          ((P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j)))))) (a e) := by
  have hG := hasDerivAt_matrix_iff.mp
    (P.hasDerivAt_covariancePseudoInverse_stiffnessMat_update hP j ha hae)
  let D := -((P.stiffnessMat j a).covariancePseudoInverse * P.stiffnessMatDeriv j a e *
    (P.stiffnessMat j a).covariancePseudoInverse)
  have hquad : HasDerivAt (fun s ↦ dotProduct (P.force j)
      ((P.stiffnessMat j (Function.update a e s)).covariancePseudoInverse.mulVec (P.force j)))
      (dotProduct (P.force j) (D.mulVec (P.force j))) (a e) := by
    simp only [dotProduct, Matrix.mulVec]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_mul (P.force j i)
      (HasDerivAt.fun_sum fun k _ ↦ (hG i k).mul_const (P.force j k))
  have hD_eq : dotProduct (P.force j) (D.mulVec (P.force j)) =
      -(dotProduct (P.force j) ((P.stiffnessMat j a).covariancePseudoInverse.mulVec
        ((P.stiffnessMatDeriv j a e).mulVec
          ((P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j))))) := by
    simp only [D, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← hD_eq]; simpa only [compliance_def] using hquad

/-- For an admissible frame, the formal compliance sensitivity expression
`-(f_jᵀ K_j(a)† (∂K_j(a)/∂a_e) K_j(a)† f_j)` is nonpositive at every nonnegative design `a ≥ 0`. -/
theorem neg_dotProduct_stiffnessMatDeriv_nonpos {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') (e : Fin P.ne) :
    -(dotProduct (P.force j) ((P.stiffnessMat j a).covariancePseudoInverse.mulVec
      ((P.stiffnessMatDeriv j a e).mulVec
        ((P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j))))) ≤ 0 := by
  set w := (P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j)
  have hsymm : (P.stiffnessMat j a).covariancePseudoInverseᵀ =
      (P.stiffnessMat j a).covariancePseudoInverse :=
    transpose_eq_of_posSemidef (Matrix.posSemidef_covariancePseudoInverse _)
  have hquad : dotProduct (P.force j)
      ((P.stiffnessMat j a).covariancePseudoInverse.mulVec
        ((P.stiffnessMatDeriv j a e).mulVec w)) =
      dotProduct w ((P.stiffnessMatDeriv j a e).mulVec w) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hsymm, dotProduct_comm]
  rw [hquad, neg_nonpos]
  simpa using (P.stiffnessMatDeriv_posSemidef hP j ha e).dotProduct_mulVec_nonneg w

/-- For an admissible frame with `a ≥ 0` and `0 < a e`, the partial derivative of compliance with
respect to `a_e` is nonpositive. -/
theorem deriv_compliance_update_nonpos {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e', 0 ≤ a e') {e : Fin P.ne} (hae : 0 < a e) :
    deriv (fun s ↦ P.compliance j (Function.update a e s)) (a e) ≤ 0 := by
  rw [(P.hasDerivAt_compliance_update hP j ha hae).deriv]
  exact P.neg_dotProduct_stiffnessMatDeriv_nonpos hP j ha e

end StructuralFrame

/-! ### 3. Boundary Rank-Jump Counterexample at `a_e = 0` -/

/-- Single-element, single-load-case, two-DOF frame with `K_0 = diag(1, 0)`,
`K^{(1)} = [[1, 1], [1, 1]]`, `f = (1, 0)ᵀ`, and compliance bound `c̄ = 2`, exhibiting a stiffness
rank jump at the boundary `a = 0`. -/
def rankJumpFrame : StructuralFrame where
  ne := 1
  nlc := 1
  ndof := fun _ ↦ 2
  density := fun _ ↦ 1
  volMult := fun _ ↦ 1
  compBound := fun _ ↦ 2
  force := fun _ ↦ ![1, 0]
  stiffnessConst := fun _ ↦ Matrix.diagonal ![1, 0]
  stiffnessCoeff := fun _ _ k ↦ if k = 0 then Matrix.of ![![1, 1], ![1, 1]] else 0

@[simp]
theorem rankJumpFrame_ne : rankJumpFrame.ne = 1 := by rfl

@[simp]
theorem rankJumpFrame_nlc : rankJumpFrame.nlc = 1 := by rfl

private theorem rankJumpFrame_ne_pos : 0 < rankJumpFrame.ne := Nat.zero_lt_one

private theorem rankJumpFrame_ones_posSemidef :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v ↦ ?_⟩
  rw [star_trivial]
  have hsq : dotProduct v ((Matrix.of ![![(1 : ℝ), 1], ![1, 1]]).mulVec v) = (v 0 + v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hsq]; exact sq_nonneg _

private theorem rankJumpFrame_stiffnessMat (j : Fin rankJumpFrame.nlc)
    (a : Fin rankJumpFrame.ne → ℝ) :
    rankJumpFrame.stiffnessMat j a =
      Matrix.of ![![1 + a ⟨0, rankJumpFrame_ne_pos⟩, a ⟨0, rankJumpFrame_ne_pos⟩],
        ![a ⟨0, rankJumpFrame_ne_pos⟩, a ⟨0, rankJumpFrame_ne_pos⟩]] := by
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def]
  have hsum1 : ∀ g : Fin rankJumpFrame.ne → Matrix (Fin (rankJumpFrame.ndof j))
      (Fin (rankJumpFrame.ndof j)) ℝ,
      (∑ x : Fin rankJumpFrame.ne, g x) = g ⟨0, rankJumpFrame_ne_pos⟩ := fun g ↦
    Finset.sum_eq_single (⟨0, rankJumpFrame_ne_pos⟩ : Fin rankJumpFrame.ne)
      (fun b _ hb ↦ False.elim (hb (Fin.ext (Nat.lt_one_iff.mp (b.isLt : b.1 < 1)))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  simp only [hsum1, Fin.sum_univ_three, Fin.isValue]
  let s := a ⟨0, rankJumpFrame_ne_pos⟩
  change (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
    (s ^ 1 • (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) +
      s ^ 2 • (0 : Matrix (Fin 2) (Fin 2) ℝ) + s ^ 3 • (0 : Matrix (Fin 2) (Fin 2) ℝ)) =
    (Matrix.of ![![1 + s, s], ![s, s]] : Matrix (Fin 2) (Fin 2) ℝ)
  ext r c; fin_cases r <;> fin_cases c <;> simp

private theorem rankJumpFrame_diag_posSemidef :
    (Matrix.diagonal ![(1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp

/-- `rankJumpFrame` satisfies all standing admissibility hypotheses. -/
theorem rankJumpFrame_isAdmissible : rankJumpFrame.IsAdmissible := by
  rw [StructuralFrame.isAdmissible_iff]
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_two,
    fun _ h ↦ one_ne_zero (congrFun h ⟨0, Nat.zero_lt_two⟩),
    fun _ ↦ rankJumpFrame_diag_posSemidef, fun _ _ k ↦ ?_⟩
  by_cases hk : k = 0
  · simpa [rankJumpFrame, hk] using rankJumpFrame_ones_posSemidef
  · simp [rankJumpFrame, hk, Matrix.PosSemidef.zero]

/-- `rankJumpFrame` has positive-definite stiffness matrices on strictly positive designs. -/
theorem rankJumpFrame_isPosDefOnPos : rankJumpFrame.IsPosDefOnPos := by
  rw [StructuralFrame.isPosDefOnPos_iff]; intro a ha j
  let e₀ : Fin rankJumpFrame.ne := ⟨0, rankJumpFrame_ne_pos⟩
  have hs : 0 < a e₀ := ha e₀
  have hpsd := rankJumpFrame.stiffnessMat_posSemidef rankJumpFrame_isAdmissible j
    (fun e ↦ (ha e).le)
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hpsd.isHermitian, ?_⟩
  change ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < star v ⬝ᵥ (rankJumpFrame.stiffnessMat j a).mulVec v
  intro v hv
  have hquad : star v ⬝ᵥ (rankJumpFrame.stiffnessMat j a).mulVec v =
      v 0 ^ 2 + a e₀ * (v 0 + v 1) ^ 2 := by
    rw [star_trivial, rankJumpFrame_stiffnessMat j a]
    change dotProduct v ((Matrix.of ![![1 + a e₀, a e₀], ![a e₀, a e₀]] :
      Matrix (Fin 2) (Fin 2) ℝ).mulVec v) = v 0 ^ 2 + a e₀ * (v 0 + v 1) ^ 2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hquad]
  refine lt_of_le_of_ne (by positivity) fun heq ↦ hv ?_
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + v 1)]
  have hv1 : v 1 = 0 := by
    rw [hv0, zero_pow two_ne_zero, zero_add, zero_add] at heq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq.symm).resolve_left hs.ne')
  ext i; fin_cases i <;> [exact hv0; exact hv1]

/-- At the boundary design `a = 0`, the force vector of `rankJumpFrame` lies in the range of
`K_{j₀}(0)`. -/
theorem rankJumpFrame_inStiffnessRange_zero (j₀ : Fin rankJumpFrame.nlc) :
    rankJumpFrame.InStiffnessRange j₀ 0 := by
  rw [StructuralFrame.inStiffnessRange_iff]; refine ⟨![1, 0], ?_⟩
  rw [rankJumpFrame_stiffnessMat j₀ 0]
  change (Matrix.of ![![1 + (0 : ℝ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0] =
    (![1, 0] : Fin 2 → ℝ)
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For every nonnegative design `a ≥ 0`, the compliance of `rankJumpFrame` equals `1`. -/
theorem rankJumpFrame_compliance_eq_one (j₀ : Fin rankJumpFrame.nlc)
    {a : Fin rankJumpFrame.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    rankJumpFrame.compliance j₀ a = 1 := by
  let e₀ : Fin rankJumpFrame.ne := ⟨0, rankJumpFrame_ne_pos⟩
  have heq : (rankJumpFrame.stiffnessMat j₀ a).mulVec ![1, -1] = rankJumpFrame.force j₀ := by
    rw [rankJumpFrame_stiffnessMat j₀ a]
    change (Matrix.of ![![1 + a e₀, a e₀], ![a e₀, a e₀]] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ![1, -1] = (![1, 0] : Fin 2 → ℝ)
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [rankJumpFrame.compliance_eq_dotProduct_of_mulVec rankJumpFrame_isAdmissible j₀ ha heq]
  change dotProduct (![(1 : ℝ), 0] : Fin 2 → ℝ) ![1, -1] = 1
  simp [dotProduct, Fin.sum_univ_two]

/-- On `[0, ∞)`, `s ↦ rankJumpFrame.compliance j₀ (Function.update 0 e₀ s)` has right-hand
derivative `0` at `s = 0`. -/
theorem rankJumpFrame_hasDerivWithinAt_compliance_zero (j₀ : Fin rankJumpFrame.nlc)
    (e₀ : Fin rankJumpFrame.ne) :
    HasDerivWithinAt (fun s ↦ rankJumpFrame.compliance j₀ (Function.update 0 e₀ s))
      0 (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_const 0 (Set.Ici 0) (1 : ℝ)).congr (fun s hs ↦ ?_) ?_
  · refine rankJumpFrame_compliance_eq_one j₀ fun e ↦ ?_
    have he : e = e₀ := Fin.ext (by
      have h1 : e.1 < 1 := e.isLt
      have h2 : e₀.1 < 1 := e₀.isLt
      omega)
    rw [he]; simpa using hs
  · have hupd0 : Function.update (0 : Fin rankJumpFrame.ne → ℝ) e₀ 0 = 0 := by ext e; simp
    rw [hupd0]; exact rankJumpFrame_compliance_eq_one j₀ (fun _ ↦ le_rfl)

private theorem rankJumpFrame_stiffnessMatDeriv_zero (j₀ : Fin rankJumpFrame.nlc)
    (e₀ : Fin rankJumpFrame.ne) :
    rankJumpFrame.stiffnessMatDeriv j₀ 0 e₀ =
      (Matrix.of ![![1, 1], ![1, 1]] :
        Matrix (Fin (rankJumpFrame.ndof j₀)) (Fin (rankJumpFrame.ndof j₀)) ℝ) := by
  rw [StructuralFrame.stiffnessMatDeriv_def, Fin.sum_univ_three]
  change ((((0 : ℕ) + 1 : ℕ) : ℝ) * (0 : ℝ) ^ 0) •
      (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) +
    ((((1 : ℕ) + 1 : ℕ) : ℝ) * (0 : ℝ) ^ 1) • (0 : Matrix (Fin 2) (Fin 2) ℝ) +
    ((((2 : ℕ) + 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2) • (0 : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of ![![1, 1], ![1, 1]]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem rankJumpFrame_ndof_zero_pos (j : Fin rankJumpFrame.nlc) :
    0 < rankJumpFrame.ndof j := Nat.zero_lt_two

private theorem rankJumpFrame_ndof_one_lt (j : Fin rankJumpFrame.nlc) :
    1 < rankJumpFrame.ndof j := Nat.one_lt_two

/-- At `a = 0`, the column space of `∂K_{j₀}(0)/∂a_{e₀}` for `rankJumpFrame` is not contained in
the column space of `K_{j₀}(0)`. -/
theorem rankJumpFrame_not_range_stiffnessMatDeriv_le (j₀ : Fin rankJumpFrame.nlc)
    (e₀ : Fin rankJumpFrame.ne) :
    ¬ (LinearMap.range (rankJumpFrame.stiffnessMatDeriv j₀ 0 e₀).mulVecLin ≤
        LinearMap.range (rankJumpFrame.stiffnessMat j₀ 0).mulVecLin) := by
  intro hle
  have hmem : (fun _ : Fin (rankJumpFrame.ndof j₀) ↦ (1 : ℝ)) ∈
      LinearMap.range (rankJumpFrame.stiffnessMatDeriv j₀ 0 e₀).mulVecLin := by
    refine ⟨Pi.single ⟨0, rankJumpFrame_ndof_zero_pos j₀⟩ 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, rankJumpFrame_stiffnessMatDeriv_zero]
    change (Matrix.of ![![(1 : ℝ), 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ).col 0 =
      fun _ : Fin 2 ↦ (1 : ℝ)
    ext i; fin_cases i <;> simp
  obtain ⟨u, hu⟩ := hle hmem
  have hu1 := congrFun hu ⟨1, rankJumpFrame_ndof_one_lt j₀⟩
  rw [Matrix.mulVecLin_apply, StructuralFrame.stiffnessMat_zero] at hu1
  change ((Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec u) 1 = 1 at hu1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hu1

private theorem rankJumpFrame_diag_mul_self :
    (Matrix.diagonal ![(1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal ![1, 0] = Matrix.diagonal ![1, 0] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

/-- At `a = 0`, the formal sensitivity quadratic form
`-f_{j₀}ᵀ K_{j₀}(0)† (∂K_{j₀}(0)/∂a_{e₀}) K_{j₀}(0)† f_{j₀}` for `rankJumpFrame` evaluates to
`-1 ≠ 0`, disagreeing with the actual right-hand compliance derivative `0`. -/
theorem rankJumpFrame_sensitivity_formula_eq_neg_one (j₀ : Fin rankJumpFrame.nlc)
    (e₀ : Fin rankJumpFrame.ne) :
    -(dotProduct (rankJumpFrame.force j₀)
      ((rankJumpFrame.stiffnessMat j₀ 0).covariancePseudoInverse.mulVec
        ((rankJumpFrame.stiffnessMatDeriv j₀ 0 e₀).mulVec
          ((rankJumpFrame.stiffnessMat j₀ 0).covariancePseudoInverse.mulVec
            (rankJumpFrame.force j₀))))) = -1 := by
  let K0 := rankJumpFrame.stiffnessConst j₀
  have hK0_psd : K0.PosSemidef := rankJumpFrame_diag_posSemidef
  have hK0_idem : K0 * K0 = K0 := rankJumpFrame_diag_mul_self
  have hK0_pinv : K0.covariancePseudoInverse = K0 := by
    refine (Matrix.eq_covariancePseudoInverse_of_penrose hK0_psd ?_ ?_ ?_ ?_).symm
    · rw [hK0_idem, hK0_idem]
    · rw [hK0_idem, hK0_idem]
    · rw [hK0_idem]; exact hK0_psd.isHermitian
    · rw [hK0_idem]; exact hK0_psd.isHermitian
  rw [StructuralFrame.stiffnessMat_zero, hK0_pinv, rankJumpFrame_stiffnessMatDeriv_zero j₀ e₀]
  change -(dotProduct (![(1 : ℝ), 0] : Fin 2 → ℝ)
    ((Matrix.diagonal ![(1 : ℝ), 0]).mulVec
      ((Matrix.of ![![(1 : ℝ), 1], ![1, 1]]).mulVec
        ((Matrix.diagonal ![(1 : ℝ), 0]).mulVec ![1, 0])))) = -1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2211_14066
