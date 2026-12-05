module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Singh, Oinam Nilbir Singh, "k^{th}
   order Slant Hankel Operators on the Polydisk", arXiv:2202.09366,
   https://arxiv.org/abs/2202.09366, DOI: https://doi.org/10.1063/5.0137024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2202_09366.Definitions

import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Structural and Spectral Properties of Slant Hankel Operators on the Polydisk

This module establishes the structural, algebraic, compactness, hyponormality, commutation,
and non-isometry properties of `k`-th order slant Hankel operators `S_φ^{k,n}` on `L²(𝕋ⁿ)` for
`2 ≤ k` and `1 ≤ n`.

## Main declarations

* `slantFlipOp_comp_mul_adjoint_eq` and `slantFlipOp_comp_mul_adjoint_eq_zero`: compression of
  monomial multiplication operators by `V_k^n` and `(V_k^n)*`.
* `isSlantHankel_slantFlipOp_comp_slantHankel_iff`: `V_k^n S_φ^{k,n}` is a `k`-th order slant
  Hankel operator if and only if `φ = 0`.
* `slantHankel_comp_tfae` and `slantHankel_sq_eq_self_iff`: equivalence between
  `IsSlantHankel k n hk (S_φ^{k,n} S_ψ^{k,n})`, `(φ ∘ z ↦ (-k) • z) * ψ = 0`, and
  `S_φ^{k,n} S_ψ^{k,n} = 0`, together with triviality of idempotent slant Hankel operators.
* `isSlantHankel_adjoint_slantHankel_iff`: `(S_φ^{k,n})*` is a `k`-th order slant Hankel operator
  if and only if `φ = 0`.
* `isHyponormal_slantHankel_iff` and `counterexample_thm6_case2_norm_ne_zero`: `S_φ^{k,n}` is
  hyponormal if and only if `φ = 0`, together with a concrete witness on `L²(𝕋)` showing that
  `‖S_z^{2,1} e_1‖₂ = 1 ≠ 0` even though `2 ∤ 1`.
* `isCompactOperator_slantHankel_iff` and `eq_zero_of_isSlantHankel_of_isCompactOperator`: `0` is
  the unique compact `k`-th order slant Hankel operator on `L²(𝕋ⁿ)`.
* `slantHankel_comm_iff`, `isCompactOperator_slantHankel_comp_iff`,
  `slantHankel_one_comp_eq_zero_iff`, `isCompactOperator_slantHankel_one_comp_iff`, and
  `slantHankel_comm_tfae`: commutation, compact products, and equivalence of commutativity with
  essential commutativity for slant Hankel operators.
* `not_isometry_slantHankel` and `witness_nontrivial_slantHankel`: no `k`-th order slant Hankel
  operator on `L²(𝕋ⁿ)` (`1 ≤ n`) is an isometry, with an explicit nontrivial witness on `L²(𝕋²)`.

## Source correspondence

Formalizes Section 3 (all theorems and corollaries from the compression identities through the
non-isometry theorem) of M. P. Singh and O. N. Singh,
*k^{th} order Slant Hankel Operators on the Polydisk*, arXiv:2202.09366.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace ComplexInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2202_09366

/-! ### Private Helper Lemmas -/

private theorem continuousLinearMap_ext_torusFourierBasis {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [T2Space E]
    {A B : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ] E}
    (h : ∀ m : Fin n → ℤ, A (torusFourierBasis n m) = B (torusFourierBasis n m)) :
    A = B := by
  ext x
  have hmem : x ∈ (Submodule.span ℂ (Set.range (torusFourierBasis n))).topologicalClosure := by
    rw [(torusFourierBasis n).dense_span]
    trivial
  have hle : (Submodule.span ℂ (Set.range (torusFourierBasis n))).topologicalClosure ≤
      LinearMap.eqLocus A.toLinearMap B.toLinearMap := by
    refine Submodule.topologicalClosure_minimal
      (Submodule.span ℂ (Set.range (torusFourierBasis n)))
      (Submodule.span_le.mpr ?_) (isClosed_eq A.continuous B.continuous)
    rintro _ ⟨m, rfl⟩
    exact h m
  exact hle hmem

private theorem multiplicationOperator_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    MeasureTheory.Lp.multiplicationOperator (E := ℂ) (∑ i ∈ s, g i) =
      ∑ i ∈ s, MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, MeasureTheory.Lp.multiplicationOperator_zero (E := ℂ)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      MeasureTheory.Lp.multiplicationOperator_add (E := ℂ), ih]

private theorem hasSum_norm_inner_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  refine (h.congr_fun fun i ↦ ?_).trans_eq ?_
  · simp only [Complex.reCLM_apply, ← inner_conj_symm (b i) x, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.norm_conj]
  · rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast

private theorem slantFlipOp_comp_mul_adjoint_eq_mul (k n : ℕ) (hk : 2 ≤ k)
    (ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    ∃ χ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))),
      slantFlipOp k n hk ∘L MeasureTheory.Lp.multiplicationOperator ψ ∘L
        (slantFlipOp k n hk).adjoint =
        MeasureTheory.Lp.multiplicationOperator χ ∧
      ∀ m : Fin n → ℤ,
        ⟪torusFourierBasis n m,
          MeasureTheory.Lp.multiplicationOperator χ (torusFourierBasis n 0)⟫_ℂ =
        ⟪torusFourierBasis n ((-k : ℤ) • m),
          MeasureTheory.Lp.multiplicationOperator ψ (torusFourierBasis n 0)⟫_ℂ := by
  classical
  let χ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    slantFlipOp k n hk (MeasureTheory.Lp.multiplicationOperator ψ (torusFourierBasis n 0))
  have hχ₂_coeff : ∀ m : Fin n → ℤ,
      ⟪torusFourierBasis n m, χ₂⟫_ℂ =
        ⟪torusFourierBasis n ((-k : ℤ) • m),
          MeasureTheory.Lp.multiplicationOperator ψ (torusFourierBasis n 0)⟫_ℂ := by
    intro m
    dsimp only [χ₂]
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis]
  have hmul_bound : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))),
      eLpNorm (⇑χ₂ * ⇑q) 2 volume ≤ (‖ψ‖₊ : ℝ≥0∞) * eLpNorm (⇑q) 2 volume := by
    intro q hq
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq
    obtain ⟨c, rfl⟩ := hq
    let F : Finset (Fin n → ℤ) := c.support
    change eLpNorm (⇑χ₂ * ⇑(∑ r ∈ F, c r • UnitAddTorus.mFourier r)) 2 volume ≤
      (‖ψ‖₊ : ℝ≥0∞) * eLpNorm (⇑(∑ r ∈ F, c r • UnitAddTorus.mFourier r)) 2 volume
    let q_inf : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
      ∑ r ∈ F, c r • torusMonomialLInf n r
    let q_2 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      ∑ r ∈ F, c r • torusFourierBasis n r
    have hq_inf_ae : (q_inf : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
        ⇑(∑ r ∈ F, c r • UnitAddTorus.mFourier r) := by
      have htoLp : q_inf =
          ContinuousMap.toLp (E := ℂ) ∞ (volume : Measure (UnitAddTorus (Fin n))) ℂ
            (∑ r ∈ F, c r • UnitAddTorus.mFourier r) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul]
        rfl
      rw [htoLp]
      exact ContinuousMap.coeFn_toLp volume _
    have hq_2_ae : (q_2 : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
        ⇑(∑ r ∈ F, c r • UnitAddTorus.mFourier r) := by
      have htoLp : q_2 =
          ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin n))) ℂ
            (∑ r ∈ F, c r • UnitAddTorus.mFourier r) := by
        simp only [q_2, torusFourierBasis_apply, map_sum, map_smul]
      rw [htoLp]
      exact ContinuousMap.coeFn_toLp volume _
    let h : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      MeasureTheory.Lp.multiplicationOperator q_inf χ₂
    have hh_ae : (h : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
        ⇑χ₂ * ⇑(∑ r ∈ F, c r • UnitAddTorus.mFourier r) := by
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae q_inf χ₂, hq_inf_ae]
        with z hmul hq'
      rw [hmul, hq', Pi.mul_apply, smul_eq_mul, mul_comm]
    have hh_eq_op : h = slantFlipOp k n hk
        (MeasureTheory.Lp.multiplicationOperator ψ ((slantFlipOp k n hk).adjoint q_2)) := by
      apply (torusFourierBasis n).repr.injective
      ext m
      rw [(torusFourierBasis n).repr_apply_apply, (torusFourierBasis n).repr_apply_apply]
      have hh_sum : h = ∑ r ∈ F, c r •
          MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) χ₂ := by
        simp only [h, q_inf, multiplicationOperator_sum,
          MeasureTheory.Lp.multiplicationOperator_smul, sum_apply, smul_apply]
      rw [hh_sum, inner_sum]
      have hterm : ∀ r ∈ F,
          ⟪torusFourierBasis n m,
            c r • MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) χ₂⟫_ℂ =
            c r * ⟪torusFourierBasis n ((-k : ℤ) • m),
              MeasureTheory.Lp.multiplicationOperator ψ
                ((slantFlipOp k n hk).adjoint (torusFourierBasis n r))⟫_ℂ := by
        intro r _
        rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
          MeasureTheory.Lp.adjoint_multiplicationOperator, torusMonomialLInf_star,
          torusMonomialLInf_smul_torusFourierBasis, hχ₂_coeff, adjoint_slantFlipOp_basis]
        conv_rhs => rw [inner_torusFourierBasis_mul]
        have hidx : (-k : ℤ) • (-r + m) = (-k : ℤ) • m - (-k : ℤ) • r := by
          ext j
          simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [hidx]
      rw [Finset.sum_congr rfl hterm]
      simp only [q_2, map_sum, map_smul, inner_sum, inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis]
    have hnorm_le : ‖h‖ ≤ ‖ψ‖ * ‖q_2‖ := by
      rw [hh_eq_op]
      calc ‖slantFlipOp k n hk (MeasureTheory.Lp.multiplicationOperator ψ
              ((slantFlipOp k n hk).adjoint q_2))‖
          ≤ ‖slantFlipOp k n hk‖ * ‖MeasureTheory.Lp.multiplicationOperator ψ
              ((slantFlipOp k n hk).adjoint q_2)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖ψ‖ * ‖(slantFlipOp k n hk).adjoint q_2‖) := by
          rw [norm_slantFlipOp]
          gcongr
          exact MeasureTheory.Lp.norm_multiplicationOperator_apply_le _ _
        _ ≤ 1 * (‖ψ‖ * (‖(slantFlipOp k n hk).adjoint‖ * ‖q_2‖)) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖ψ‖ * ‖q_2‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, norm_slantFlipOp]
          simp only [one_mul]
    have hh_eq : eLpNorm (⇑h) 2 volume = ↑‖h‖₊ := by
      rw [Lp.nnNorm_def, ENNReal.coe_toNNReal (Lp.eLpNorm_ne_top _)]
    have hq_eq : eLpNorm (⇑q_2) 2 volume = ↑‖q_2‖₊ := by
      rw [Lp.nnNorm_def, ENNReal.coe_toNNReal (Lp.eLpNorm_ne_top _)]
    rw [eLpNorm_congr_ae hh_ae.symm, ← eLpNorm_congr_ae hq_2_ae, hh_eq, hq_eq,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact_mod_cast hnorm_le
  have hmem_inf : MemLp (⇑χ₂) ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
    (memLp_iff (f := (χ₂ : UnitAddTorus (Fin n) → ℂ)) (p := ∞) (μ := volume)).mpr
      (lt_of_le_of_lt
        (eLpNorm_top_le_of_forall_mem_span_mFourier (Lp.aestronglyMeasurable χ₂) hmul_bound)
        ENNReal.coe_lt_top)
  let χ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) := hmem_inf.toLp (⇑χ₂)
  have hχ_ae : (χ : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] χ₂ := hmem_inf.coeFn_toLp
  have hmul0 : MeasureTheory.Lp.multiplicationOperator χ (torusFourierBasis n 0) = χ₂ := by
    ext
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae χ (torusFourierBasis n 0),
      hχ_ae, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier 0)]
      with z hmul hχ' he0
    rw [hmul, smul_eq_mul, hχ', torusFourierBasis_apply, he0, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, mul_one]
  refine ⟨χ, continuousLinearMap_ext_torusFourierBasis fun r ↦ ?_, fun m ↦ ?_⟩
  · apply (torusFourierBasis n).repr.injective
    ext m
    rw [(torusFourierBasis n).repr_apply_apply, (torusFourierBasis n).repr_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis,
      adjoint_slantFlipOp_basis]
    conv_lhs => rw [inner_torusFourierBasis_mul]
    conv_rhs => rw [inner_torusFourierBasis_mul, hmul0, hχ₂_coeff, smul_sub]
  · rw [hmul0, hχ₂_coeff]

private theorem sum_norm_slantHankel_basis_sq (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    (∑ m : Fin n → Fin k,
      ‖slantHankel k n hk φ (torusFourierBasis n (fun j ↦ (m j : ℤ)))‖ ^ 2) =
      ‖MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)‖ ^ 2 := by
  let φ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)
  let remVec : (Fin n → Fin k) → (Fin n → ℤ) := fun m j ↦ (m j : ℤ)
  let e : (Fin n → Fin k) × (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    (Equiv.prodComm (Fin n → Fin k) (Fin n → ℤ)).trans
      ((piIntDivModEquiv k (by omega) n).symm.trans (Equiv.neg (Fin n → ℤ)))
  have he_apply : ∀ (m : Fin n → Fin k) (r : Fin n → ℤ),
      e (m, r) = (-k : ℤ) • r - remVec m := by
    intro m r
    ext j
    change -((piIntDivModEquiv k (by omega) n).symm (r, m) j) = (-k : ℤ) * r j - (m j : ℤ)
    rw [piIntDivModEquiv_symm_apply]
    ring
  let f : (Fin n → ℤ) → ℝ := fun s ↦ ‖⟪torusFourierBasis n s, φ₂⟫_ℂ‖ ^ 2
  have hf : HasSum f (‖φ₂‖ ^ 2) := hasSum_norm_inner_sq (torusFourierBasis n) φ₂
  have he_sum : HasSum (fun p : (Fin n → Fin k) × (Fin n → ℤ) ↦ f (e p)) (‖φ₂‖ ^ 2) :=
    e.hasSum_iff.mpr hf
  have hprod := he_sum.summable.tsum_prod'
    (fun m ↦ he_sum.summable.comp_injective fun r₁ r₂ h ↦ (Prod.ext_iff.mp h).2)
  have hbasis_sq : ∀ m : Fin n → Fin k,
      ‖slantHankel k n hk φ (torusFourierBasis n (remVec m))‖ ^ 2 =
        ∑' r : Fin n → ℤ, f ((-k : ℤ) • r - remVec m) := by
    intro m
    rw [← (hasSum_norm_inner_sq (torusFourierBasis n)
      (slantHankel k n hk φ (torusFourierBasis n (remVec m)))).tsum_eq]
    refine tsum_congr fun r ↦ ?_
    rw [slantHankel_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis,
      inner_torusFourierBasis_mul]
  calc (∑ m : Fin n → Fin k, ‖slantHankel k n hk φ (torusFourierBasis n (remVec m))‖ ^ 2)
      = ∑ m : Fin n → Fin k, ∑' r : Fin n → ℤ, f (e (m, r)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hbasis_sq m]
        exact tsum_congr fun r ↦ by rw [he_apply m r]
    _ = ∑' m : Fin n → Fin k, ∑' r : Fin n → ℤ, f (e (m, r)) :=
        (tsum_fintype _).symm
    _ = ∑' p : (Fin n → Fin k) × (Fin n → ℤ), f (e p) := hprod.symm
    _ = ‖φ₂‖ ^ 2 := he_sum.tsum_eq

/-! ### Compression Identities for `slantFlipOp` -/

/-- Compressing `M_{z^{-k • m}}` by `slantFlipOp k n hk` and `(slantFlipOp k n hk).adjoint`
recovers `M_{z^m}`. -/
theorem slantFlipOp_comp_mul_adjoint_eq (k n : ℕ) (hk : 2 ≤ k) (m : Fin n → ℤ) :
    slantFlipOp k n hk ∘L
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n ((-k : ℤ) • m)) ∘L
      (slantFlipOp k n hk).adjoint =
    MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) := by
  refine continuousLinearMap_ext_torusFourierBasis fun r ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, adjoint_slantFlipOp_basis,
    torusMonomialLInf_smul_torusFourierBasis, ← smul_add]
  rw [← adjoint_slantFlipOp_basis k n hk (m + r), ← ContinuousLinearMap.comp_apply,
    slantFlipOp_comp_adjoint, one_apply_eq_self]

/-- Compressing `M_{z^{-l}}` by `slantFlipOp k n hk` and `(slantFlipOp k n hk).adjoint` vanishes
whenever `l` has at least one coordinate not divisible by `k`. -/
theorem slantFlipOp_comp_mul_adjoint_eq_zero (k n : ℕ) (hk : 2 ≤ k) {l : Fin n → ℤ}
    (hl : ¬ ∀ j : Fin n, (k : ℤ) ∣ l j) :
    slantFlipOp k n hk ∘L
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (-l)) ∘L
      (slantFlipOp k n hk).adjoint = 0 := by
  refine continuousLinearMap_ext_torusFourierBasis fun r ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, zero_apply,
    adjoint_slantFlipOp_basis, torusMonomialLInf_smul_torusFourierBasis, slantFlipOp_basis]
  split_ifs with hdiv
  · exfalso
    apply hl
    intro j
    have hj : (k : ℤ) ∣ -l j + (-k : ℤ) * r j := hdiv j
    have hmul : (k : ℤ) ∣ (-k : ℤ) * r j := ⟨-r j, by ring⟩
    exact dvd_neg.mp ((Int.dvd_add_left hmul).mp hj)
  · rfl

/-! ### Algebraic and Product Characterizations -/

/-- Left composition `slantFlipOp k n hk ∘L slantHankel k n hk φ` is a `k`-th order slant Hankel
operator if and only if `φ = 0`. -/
theorem isSlantHankel_slantFlipOp_comp_slantHankel_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk (slantFlipOp k n hk ∘L slantHankel k n hk φ) ↔ φ = 0 := by
  constructor
  · intro hS
    rw [isSlantHankel_iff_coordShift] at hS
    let i₀ : Fin n := ⟨0, hn⟩
    let ε₀ : Fin n → ℤ := Pi.single i₀ 1
    let φ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)
    have hsingle : Pi.single i₀ (-k : ℤ) = (-k : ℤ) • ε₀ := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hcoord := hS i₀
    have hinner_eval : ∀ m' m : Fin n → ℤ,
        ⟪torusFourierBasis n m',
          (slantFlipOp k n hk ∘L slantHankel k n hk φ) (torusFourierBasis n m)⟫_ℂ =
        ⟪torusFourierBasis n ((k : ℤ) ^ 2 • m' - m), φ₂⟫_ℂ := by
      intro m' m
      rw [ContinuousLinearMap.comp_apply, slantHankel_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis,
        inner_torusFourierBasis_mul]
      congr 2
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hper : ∀ r : Fin n → ℤ,
        ⟪torusFourierBasis n (r + ((k : ℤ) ^ 2 + (k : ℤ)) • ε₀), φ₂⟫_ℂ =
          ⟪torusFourierBasis n r, φ₂⟫_ℂ := by
      intro r
      have heq := ContinuousLinearMap.ext_iff.mp hcoord
        (torusFourierBasis n (-(r + (k : ℤ) ^ 2 • ε₀)))
      simp only [ContinuousLinearMap.comp_apply] at heq
      have h0 := congr_arg (fun x ↦ ⟪torusFourierBasis n 0, x⟫_ℂ) heq
      have hlhs : ⟪torusFourierBasis n 0,
          MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (Pi.single i₀ 1))
            ((slantFlipOp k n hk) ((slantHankel k n hk φ)
              (torusFourierBasis n (-(r + (k : ℤ) ^ 2 • ε₀)))))⟫_ℂ =
          ⟪torusFourierBasis n r, φ₂⟫_ℂ := by
        have hidx1 : (k : ℤ) ^ 2 • (-ε₀) - -(r + (k : ℤ) ^ 2 • ε₀) = r := by
          ext j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [← ContinuousLinearMap.adjoint_inner_left,
          MeasureTheory.Lp.adjoint_multiplicationOperator, torusMonomialLInf_star,
          torusMonomialLInf_smul_torusFourierBasis, add_zero,
          ← ContinuousLinearMap.comp_apply, hinner_eval, hidx1]
      have hrhs : ⟪torusFourierBasis n 0,
          (slantFlipOp k n hk) ((slantHankel k n hk φ)
            (MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (Pi.single i₀ (-k : ℤ)))
              (torusFourierBasis n (-(r + (k : ℤ) ^ 2 • ε₀)))))⟫_ℂ =
          ⟪torusFourierBasis n (r + ((k : ℤ) ^ 2 + (k : ℤ)) • ε₀), φ₂⟫_ℂ := by
        have hidx2 : (k : ℤ) ^ 2 • (0 : Fin n → ℤ) -
            (Pi.single i₀ (-k : ℤ) + -(r + (k : ℤ) ^ 2 • ε₀)) =
            r + ((k : ℤ) ^ 2 + (k : ℤ)) • ε₀ := by
          rw [hsingle]
          ext j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply]
          ring
        rw [torusMonomialLInf_smul_torusFourierBasis, ← ContinuousLinearMap.comp_apply,
          hinner_eval, hidx2]
      rw [hlhs, hrhs] at h0
      exact h0.symm
    have hv : ((k : ℤ) ^ 2 + (k : ℤ)) • ε₀ ≠ 0 := by
      intro hv0
      have hi := congr_fun hv0 i₀
      simp only [ε₀, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.zero_apply] at hi
      nlinarith
    have hφ₂_zero : φ₂ = 0 := eq_zero_of_fourierInner_shift_periodic hn φ₂ hv hper
    refine eq_zero_of_forall_inner_mul_basis fun m ↦ ?_
    change ⟪torusFourierBasis n m, φ₂⟫_ℂ = 0
    rw [hφ₂_zero, inner_zero_right]
  · rintro rfl
    rw [slantHankel_zero, ContinuousLinearMap.comp_zero, ← slantHankel_zero k n hk]
    exact isSlantHankel_slantHankel k n hk 0

/-- Three equivalent characterizations for the product
`slantHankel k n hk φ ∘L slantHankel k n hk ψ` of two `k`-th order slant Hankel operators. -/
theorem slantHankel_comp_tfae (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    List.TFAE
      [IsSlantHankel k n hk (slantHankel k n hk φ ∘L slantHankel k n hk ψ),
       koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ = 0,
       slantHankel k n hk φ ∘L slantHankel k n hk ψ = 0] := by
  have hcomp : slantHankel k n hk φ ∘L slantHankel k n hk ψ =
      slantFlipOp k n hk ∘L
        slantHankel k n hk (koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ) := by
    rw [slantHankel_def, ContinuousLinearMap.comp_assoc, multiplicationOperator_comp_slantHankel]
  tfae_have 1 ↔ 2 := by
    rw [hcomp]
    exact isSlantHankel_slantFlipOp_comp_slantHankel_iff k n hk hn _
  tfae_have 2 → 3 := fun h0 ↦ by
    rw [hcomp, h0, slantHankel_zero, ContinuousLinearMap.comp_zero]
  tfae_have 3 → 1 := fun h0 ↦ by
    rw [h0, ← slantHankel_zero k n hk]
    exact isSlantHankel_slantHankel k n hk 0
  tfae_finish

/-- A `k`-th order slant Hankel operator `slantHankel k n hk φ` is idempotent if and only if
`φ = 0`. -/
theorem slantHankel_sq_eq_self_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk φ ^ 2 = slantHankel k n hk φ ↔ φ = 0 := by
  constructor
  · intro hsq
    have hcomp_eq : slantHankel k n hk φ ∘L slantHankel k n hk φ = slantHankel k n hk φ := by
      simpa only [sq, ContinuousLinearMap.mul_def] using hsq
    have his : IsSlantHankel k n hk (slantHankel k n hk φ ∘L slantHankel k n hk φ) := by
      rw [hcomp_eq]
      exact isSlantHankel_slantHankel k n hk φ
    have hzero : slantHankel k n hk φ ∘L slantHankel k n hk φ = 0 :=
      ((slantHankel_comp_tfae k n hk hn φ φ).out 1 3).mp his
    rw [hcomp_eq, ← slantHankel_zero k n hk] at hzero
    exact slantHankel_injective k n hk hzero
  · rintro rfl
    rw [slantHankel_zero, zero_pow (by omega)]

/-- The adjoint `(slantHankel k n hk φ).adjoint` is a `k`-th order slant Hankel operator if and
only if `φ = 0`. -/
theorem isSlantHankel_adjoint_slantHankel_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk (slantHankel k n hk φ).adjoint ↔ φ = 0 := by
  constructor
  · intro hadj
    rw [isSlantHankel_iff_coordShift] at hadj
    let i₀ : Fin n := ⟨0, hn⟩
    let ε₀ : Fin n → ℤ := Pi.single i₀ 1
    let φ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)
    have hsingle : Pi.single i₀ (-k : ℤ) = (-k : ℤ) • ε₀ := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hcoord := hadj i₀
    have hinner_eval : ∀ m' m : Fin n → ℤ,
        ⟪torusFourierBasis n m',
          (slantHankel k n hk φ).adjoint (torusFourierBasis n m)⟫_ℂ =
        starRingEnd ℂ ⟪torusFourierBasis n ((-k : ℤ) • m - m'), φ₂⟫_ℂ := by
      intro m' m
      rw [ContinuousLinearMap.adjoint_inner_right, slantHankel_def,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
        adjoint_slantFlipOp_basis, ← inner_conj_symm, inner_torusFourierBasis_mul]
    have hper : ∀ r : Fin n → ℤ,
        ⟪torusFourierBasis n (r + ((k : ℤ) ^ 2 - 1) • ε₀), φ₂⟫_ℂ =
          ⟪torusFourierBasis n r, φ₂⟫_ℂ := by
      intro r
      have heq := ContinuousLinearMap.ext_iff.mp hcoord
        (torusFourierBasis n (0 : Fin n → ℤ))
      simp only [ContinuousLinearMap.comp_apply] at heq
      have h0 := congr_arg (fun x ↦ ⟪torusFourierBasis n (-r + ε₀), x⟫_ℂ) heq
      have hlhs : ⟪torusFourierBasis n (-r + ε₀),
          MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (Pi.single i₀ 1))
            ((slantHankel k n hk φ).adjoint (torusFourierBasis n 0))⟫_ℂ =
          starRingEnd ℂ ⟪torusFourierBasis n r, φ₂⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          MeasureTheory.Lp.adjoint_multiplicationOperator, torusMonomialLInf_star,
          torusMonomialLInf_smul_torusFourierBasis, hinner_eval]
        congr 3
        change (-k : ℤ) • (0 : Fin n → ℤ) - (-ε₀ + (-r + ε₀)) = r
        ext j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply]
        ring
      have hrhs : ⟪torusFourierBasis n (-r + ε₀),
          (slantHankel k n hk φ).adjoint
            (MeasureTheory.Lp.multiplicationOperator
              (torusMonomialLInf n (Pi.single i₀ (-k : ℤ)))
              (torusFourierBasis n 0))⟫_ℂ =
          starRingEnd ℂ ⟪torusFourierBasis n (r + ((k : ℤ) ^ 2 - 1) • ε₀), φ₂⟫_ℂ := by
        rw [torusMonomialLInf_smul_torusFourierBasis, add_zero, hinner_eval, hsingle]
        congr 3
        ext j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlhs, hrhs] at h0
      exact (starRingEnd ℂ).injective h0.symm
    have hv : ((k : ℤ) ^ 2 - 1) • ε₀ ≠ 0 := by
      intro hv0
      have hi := congr_fun hv0 i₀
      simp only [ε₀, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.zero_apply] at hi
      nlinarith
    have hφ₂_zero : φ₂ = 0 := eq_zero_of_fourierInner_shift_periodic hn φ₂ hv hper
    refine eq_zero_of_forall_inner_mul_basis fun m ↦ ?_
    change ⟪torusFourierBasis n m, φ₂⟫_ℂ = 0
    rw [hφ₂_zero, inner_zero_right]
  · rintro rfl
    rw [slantHankel_zero, map_zero, ← slantHankel_zero k n hk]
    exact isSlantHankel_slantHankel k n hk 0

/-! ### Hyponormality and Compactness -/

/-- `slantHankel k n hk φ` is hyponormal if and only if `φ = 0`. -/
theorem isHyponormal_slantHankel_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    (slantHankel k n hk φ).IsHyponormal ↔ φ = 0 := by
  constructor
  · intro hhyp
    rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le] at hhyp
    let φ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)
    have hadj_norm : ∀ m : Fin n → ℤ,
        ‖(slantHankel k n hk φ).adjoint (torusFourierBasis n m)‖ ^ 2 = ‖φ₂‖ ^ 2 := by
      intro m
      rw [← (hasSum_norm_inner_sq (torusFourierBasis n)
        ((slantHankel k n hk φ).adjoint (torusFourierBasis n m))).tsum_eq]
      have hterm : ∀ r : Fin n → ℤ,
          ‖⟪torusFourierBasis n r,
            (slantHankel k n hk φ).adjoint (torusFourierBasis n m)⟫_ℂ‖ ^ 2 =
            ‖⟪torusFourierBasis n ((-k : ℤ) • m - r), φ₂⟫_ℂ‖ ^ 2 := by
        intro r
        rw [ContinuousLinearMap.adjoint_inner_right, slantHankel_def,
          ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
          adjoint_slantFlipOp_basis, ← inner_conj_symm, inner_torusFourierBasis_mul,
          Complex.norm_conj]
      rw [tsum_congr hterm]
      let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.subLeft ((-k : ℤ) • m)
      exact (e.hasSum_iff.mpr (hasSum_norm_inner_sq (torusFourierBasis n) φ₂)).tsum_eq
    have hsum_le : (k ^ n : ℝ) * ‖φ₂‖ ^ 2 ≤ ‖φ₂‖ ^ 2 := by
      calc (k ^ n : ℝ) * ‖φ₂‖ ^ 2
          = ∑ _m : Fin n → Fin k, ‖φ₂‖ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ m : Fin n → Fin k,
              ‖slantHankel k n hk φ (torusFourierBasis n (fun j ↦ (m j : ℤ)))‖ ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [← hadj_norm]
            exact pow_le_pow_left₀ (norm_nonneg _) (hhyp _) 2
        _ = ‖φ₂‖ ^ 2 := sum_norm_slantHankel_basis_sq k n hk φ
    have hkn : (2 : ℝ) ≤ (k ^ n : ℝ) := by
      exact_mod_cast (show 2 ≤ k ^ n by
        calc 2 ≤ k := hk
          _ = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ n := Nat.pow_le_pow_right (by omega) hn)
    have h2le : (2 : ℝ) * ‖φ₂‖ ^ 2 ≤ ‖φ₂‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hkn (sq_nonneg _)).trans hsum_le
    have hφ₂_norm : ‖φ₂‖ = 0 := by nlinarith [sq_nonneg ‖φ₂‖]
    have hφ₂_zero : φ₂ = 0 := norm_eq_zero.mp hφ₂_norm
    refine eq_zero_of_forall_inner_mul_basis fun m ↦ ?_
    change ⟪torusFourierBasis n m, φ₂⟫_ℂ = 0
    rw [hφ₂_zero, inner_zero_right]
  · rintro rfl
    rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
    intro x
    simp [slantHankel_zero]

/-- Witness on `L²(𝕋)` (`k = 2`, `n = 1`) with symbol `φ(z) = z` and basis vector `e₁`
(`2 ∤ 1`), showing that `‖S_z^{2,1} e₁‖₂ = 1 ≠ 0`. -/
theorem counterexample_thm6_case2_norm_ne_zero :
    ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 1))),
      ‖slantHankel 2 1 (by omega) φ (torusFourierBasis 1 (fun _ ↦ 1))‖ = 1 := by
  refine ⟨torusMonomialLInf 1 (fun _ ↦ 1), ?_⟩
  rw [slantHankel_def, ContinuousLinearMap.comp_apply, torusMonomialLInf_smul_torusFourierBasis,
    slantFlipOp_basis]
  split_ifs with h
  · exact (torusFourierBasis 1).orthonormal.norm_eq_one _
  · exact absurd (fun _ ↦ ⟨1, rfl⟩) h

/-- `slantHankel k n hk φ` is a compact operator if and only if `φ = 0`. -/
theorem isCompactOperator_slantHankel_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsCompactOperator (slantHankel k n hk φ) ↔ φ = 0 := by
  constructor
  · intro hcomp
    refine eq_zero_of_forall_inner_mul_basis fun r ↦ ?_
    let T := slantHankel k n hk φ ∘L
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (-r))
    have hT_comp : IsCompactOperator T := hcomp.comp_clm _
    have hTadj_comp : IsCompactOperator (T.adjoint) := IsCompactOperator.adjoint hT_comp
    have hleft_comp : IsCompactOperator (slantFlipOp k n hk ∘L T.adjoint) :=
      hTadj_comp.clm_comp _
    have hT_eq : T = slantFlipOp k n hk ∘L
        MeasureTheory.Lp.multiplicationOperator (φ * torusMonomialLInf n (-r)) := by
      dsimp only [T]
      rw [slantHankel_def, ContinuousLinearMap.comp_assoc,
        MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
    have hop_eq : slantFlipOp k n hk ∘L T.adjoint =
        slantFlipOp k n hk ∘L
          MeasureTheory.Lp.multiplicationOperator (star (φ * torusMonomialLInf n (-r))) ∘L
          (slantFlipOp k n hk).adjoint := by
      rw [hT_eq, ContinuousLinearMap.adjoint_comp,
        MeasureTheory.Lp.adjoint_multiplicationOperator]
    obtain ⟨χ, hχ_op, hχ_coeff⟩ :=
      slantFlipOp_comp_mul_adjoint_eq_mul k n hk (star (φ * torusMonomialLInf n (-r)))
    rw [hop_eq, hχ_op] at hleft_comp
    have hχ_zero : χ = 0 := eq_zero_of_isCompactOperator_multiplicationOperator hn hleft_comp
    have h0 := hχ_coeff 0
    rw [hχ_zero, MeasureTheory.Lp.multiplicationOperator_zero, zero_apply,
      inner_zero_right, smul_zero, eq_comm,
      ← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.Lp.adjoint_multiplicationOperator,
      star_star, ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
      ContinuousLinearMap.comp_apply, torusMonomialLInf_smul_torusFourierBasis, add_zero,
      ← inner_conj_symm, inner_torusFourierBasis_mul, zero_sub, neg_neg] at h0
    exact (starRingEnd ℂ).injective (h0.trans (map_zero (starRingEnd ℂ)).symm)
  · rintro rfl
    rw [slantHankel_zero]
    exact isCompactOperator_zero

/-- The zero operator is the only compact `k`-th order slant Hankel operator on `L²(𝕋ⁿ)`. -/
theorem eq_zero_of_isSlantHankel_of_isCompactOperator (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    {S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))}
    (hS : IsSlantHankel k n hk S) (hcomp : IsCompactOperator S) : S = 0 := by
  obtain ⟨φ, rfl⟩ := hS
  have hφ : φ = 0 := (isCompactOperator_slantHankel_iff k n hk hn φ).mp hcomp
  rw [hφ, slantHankel_zero]

/-! ### Commutativity, Essential Commutativity, and Compact Products -/

/-- `slantHankel k n hk 1 ∘L slantHankel k n hk φ = 0` if and only if `φ = 0`. -/
theorem slantHankel_one_comp_eq_zero_iff (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk 1 ∘L slantHankel k n hk φ = 0 ↔ φ = 0 := by
  constructor
  · intro h0
    refine eq_zero_of_forall_inner_mul_basis fun r ↦ ?_
    have heval := ContinuousLinearMap.ext_iff.mp h0 (torusFourierBasis n (-r))
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at heval
    have hinner : ⟪torusFourierBasis n 0,
        slantHankel k n hk 1 (slantHankel k n hk φ (torusFourierBasis n (-r)))⟫_ℂ = 0 := by
      rw [heval, inner_zero_right]
    rw [slantHankel_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis, smul_zero,
      ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul,
      ContinuousLinearMap.id_apply, slantHankel_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis, smul_zero,
      inner_torusFourierBasis_mul, zero_sub, neg_neg] at hinner
    exact hinner
  · rintro rfl
    rw [slantHankel_zero, ContinuousLinearMap.comp_zero]

/-- Two `k`-th order slant Hankel operators `slantHankel k n hk φ` and `slantHankel k n hk ψ`
commute if and only if `(φ ∘ z ↦ (-k) • z) * ψ = (ψ ∘ z ↦ (-k) • z) * φ`. -/
theorem slantHankel_comm_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk φ ∘L slantHankel k n hk ψ =
      slantHankel k n hk ψ ∘L slantHankel k n hk φ ↔
      koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ =
        koopmanTorusLInf (-k : ℤ) (by omega) n ψ * φ := by
  let K := koopmanTorusLInf (-k : ℤ) (by omega) n
  have h1 : slantHankel k n hk 1 = slantFlipOp k n hk := by
    rw [slantHankel_def,
      ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul,
      ContinuousLinearMap.comp_id]
  have hdiff : slantHankel k n hk φ ∘L slantHankel k n hk ψ -
      slantHankel k n hk ψ ∘L slantHankel k n hk φ =
      slantFlipOp k n hk ∘L slantHankel k n hk (K φ * ψ - K ψ * φ) := by
    rw [sub_eq_add_neg (K φ * ψ), ← neg_one_smul ℂ (K ψ * φ), slantHankel_add,
      slantHankel_smul, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ← multiplicationOperator_comp_slantHankel, ← multiplicationOperator_comp_slantHankel,
      ← ContinuousLinearMap.comp_assoc, ← slantHankel_def,
      ← ContinuousLinearMap.comp_assoc, ← slantHankel_def, neg_one_smul, ← sub_eq_add_neg]
  constructor
  · intro hcomm
    have h0 : slantFlipOp k n hk ∘L slantHankel k n hk (K φ * ψ - K ψ * φ) = 0 := by
      rw [← hdiff, hcomm, sub_self]
    have his : IsSlantHankel k n hk
        (slantFlipOp k n hk ∘L slantHankel k n hk (K φ * ψ - K ψ * φ)) := by
      rw [h0, ← slantHankel_zero k n hk]
      exact isSlantHankel_slantHankel k n hk 0
    exact sub_eq_zero.mp ((isSlantHankel_slantFlipOp_comp_slantHankel_iff k n hk hn _).mp his)
  · intro hsym
    have hsub : K φ * ψ - K ψ * φ = 0 := sub_eq_zero.mpr hsym
    have h0 : slantHankel k n hk φ ∘L slantHankel k n hk ψ -
        slantHankel k n hk ψ ∘L slantHankel k n hk φ = 0 := by
      rw [hdiff, hsub, slantHankel_zero, ContinuousLinearMap.comp_zero]
    exact sub_eq_zero.mp h0

/-- The product `slantHankel k n hk φ ∘L slantHankel k n hk ψ` is compact if and only if
`(φ ∘ z ↦ (-k) • z) * ψ = 0`. -/
theorem isCompactOperator_slantHankel_comp_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsCompactOperator (slantHankel k n hk φ ∘L slantHankel k n hk ψ) ↔
      koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ = 0 := by
  let η : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
    koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ
  have hcomp : slantHankel k n hk φ ∘L slantHankel k n hk ψ =
      slantFlipOp k n hk ∘L slantHankel k n hk η := by
    rw [slantHankel_def, ContinuousLinearMap.comp_assoc, multiplicationOperator_comp_slantHankel]
  rw [hcomp]
  constructor
  · intro hcmp
    refine eq_zero_of_forall_inner_mul_basis fun r ↦ ?_
    let T := (slantFlipOp k n hk ∘L slantHankel k n hk η) ∘L
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (-r))
    have hT_comp : IsCompactOperator T := hcmp.comp_clm _
    have hTadj_comp : IsCompactOperator (T.adjoint) := IsCompactOperator.adjoint hT_comp
    have hleft_comp :
        IsCompactOperator ((slantFlipOp k n hk ∘L slantFlipOp k n hk) ∘L T.adjoint) :=
      hTadj_comp.clm_comp (slantFlipOp k n hk ∘L slantFlipOp k n hk)
    let Ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
      star (η * torusMonomialLInf n (-r))
    have hT_eq : T = (slantFlipOp k n hk ∘L slantFlipOp k n hk) ∘L
        MeasureTheory.Lp.multiplicationOperator (η * torusMonomialLInf n (-r)) := by
      dsimp only [T]
      rw [slantHankel_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
        ← ContinuousLinearMap.comp_assoc]
    have hop_eq : (slantFlipOp k n hk ∘L slantFlipOp k n hk) ∘L T.adjoint =
        slantFlipOp k n hk ∘L
          (slantFlipOp k n hk ∘L MeasureTheory.Lp.multiplicationOperator Ψ ∘L
            (slantFlipOp k n hk).adjoint) ∘L
          (slantFlipOp k n hk).adjoint := by
      rw [hT_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        MeasureTheory.Lp.adjoint_multiplicationOperator]
      simp only [Ψ, ContinuousLinearMap.comp_assoc]
    obtain ⟨χ₁, hχ₁_op, hχ₁_coeff⟩ := slantFlipOp_comp_mul_adjoint_eq_mul k n hk Ψ
    obtain ⟨χ₂, hχ₂_op, hχ₂_coeff⟩ := slantFlipOp_comp_mul_adjoint_eq_mul k n hk χ₁
    rw [hop_eq, hχ₁_op, hχ₂_op] at hleft_comp
    have hχ₂_zero : χ₂ = 0 := eq_zero_of_isCompactOperator_multiplicationOperator hn hleft_comp
    have h0 := hχ₂_coeff 0
    rw [hχ₂_zero, MeasureTheory.Lp.multiplicationOperator_zero, zero_apply,
      inner_zero_right, smul_zero, hχ₁_coeff 0, smul_zero, eq_comm,
      ← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.Lp.adjoint_multiplicationOperator]
      at h0
    simp only [Ψ, star_star, ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
      ContinuousLinearMap.comp_apply, torusMonomialLInf_smul_torusFourierBasis, add_zero] at h0
    rw [← inner_conj_symm, inner_torusFourierBasis_mul, zero_sub, neg_neg] at h0
    exact (starRingEnd ℂ).injective (h0.trans (map_zero (starRingEnd ℂ)).symm)
  · intro hη
    change koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ = 0 at hη
    dsimp only [η]
    rw [hη, slantHankel_zero, ContinuousLinearMap.comp_zero]
    exact isCompactOperator_zero

/-- `slantHankel k n hk 1 ∘L slantHankel k n hk φ` is compact if and only if `φ = 0`. -/
theorem isCompactOperator_slantHankel_one_comp_iff (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsCompactOperator (slantHankel k n hk 1 ∘L slantHankel k n hk φ) ↔ φ = 0 := by
  rw [isCompactOperator_slantHankel_comp_iff k n hk hn 1 φ, koopmanTorusLInf_one, one_mul]

/-- Two `k`-th order slant Hankel operators commute if and only if they essentially commute (their
commutator is compact), if and only if `(φ ∘ z ↦ (-k) • z) * ψ = (ψ ∘ z ↦ (-k) • z) * φ`. -/
theorem slantHankel_comm_tfae (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    List.TFAE
      [slantHankel k n hk φ ∘L slantHankel k n hk ψ =
        slantHankel k n hk ψ ∘L slantHankel k n hk φ,
       IsCompactOperator (slantHankel k n hk φ ∘L slantHankel k n hk ψ -
        slantHankel k n hk ψ ∘L slantHankel k n hk φ),
       koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ =
        koopmanTorusLInf (-k : ℤ) (by omega) n ψ * φ] := by
  let K := koopmanTorusLInf (-k : ℤ) (by omega) n
  have h1 : slantHankel k n hk 1 = slantFlipOp k n hk := by
    rw [slantHankel_def,
      ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul,
      ContinuousLinearMap.comp_id]
  have hdiff : slantHankel k n hk φ ∘L slantHankel k n hk ψ -
      slantHankel k n hk ψ ∘L slantHankel k n hk φ =
      slantHankel k n hk 1 ∘L slantHankel k n hk (K φ * ψ - K ψ * φ) := by
    rw [h1, sub_eq_add_neg (K φ * ψ), ← neg_one_smul ℂ (K ψ * φ), slantHankel_add,
      slantHankel_smul, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ← multiplicationOperator_comp_slantHankel, ← multiplicationOperator_comp_slantHankel,
      ← ContinuousLinearMap.comp_assoc, ← slantHankel_def,
      ← ContinuousLinearMap.comp_assoc, ← slantHankel_def, neg_one_smul, ← sub_eq_add_neg]
  tfae_have 1 ↔ 3 := slantHankel_comm_iff k n hk hn φ ψ
  tfae_have 1 → 2 := fun h ↦ by
    rw [h, sub_self]
    exact isCompactOperator_zero
  tfae_have 2 → 3 := fun hcmp ↦ by
    rw [hdiff] at hcmp
    exact sub_eq_zero.mp ((isCompactOperator_slantHankel_one_comp_iff k n hk hn _).mp hcmp)
  tfae_finish

/-! ### Non-Isometry and Nontrivial Domain Witness -/

/-- No `k`-th order slant Hankel operator on `L²(𝕋ⁿ)` (`2 ≤ k`, `1 ≤ n`) is an isometry. -/
theorem not_isometry_slantHankel (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    ¬ Isometry (slantHankel k n hk φ) := by
  intro hiso
  have hn1 : ∀ x : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))),
      ‖slantHankel k n hk φ x‖ = ‖x‖ := fun x ↦ by
    simpa only [map_zero, dist_zero_right] using hiso.dist_eq x 0
  let φ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)
  have hφ₂_sq : ‖φ₂‖ ^ 2 = (k ^ n : ℝ) := by
    rw [← sum_norm_slantHankel_basis_sq k n hk φ]
    simp [hn1, (torusFourierBasis n).orthonormal.norm_eq_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  let T := slantHankel k n hk φ
  have hnormT : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, hn1 x]
  have hop_eq : T ∘L T.adjoint = slantFlipOp k n hk ∘L
      MeasureTheory.Lp.multiplicationOperator (φ * star φ) ∘L (slantFlipOp k n hk).adjoint := by
    dsimp only [T]
    rw [slantHankel_def, ContinuousLinearMap.adjoint_comp,
      MeasureTheory.Lp.adjoint_multiplicationOperator, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (MeasureTheory.Lp.multiplicationOperator φ),
      MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
  obtain ⟨Υ, hΥ_op, hΥ_coeff⟩ := slantFlipOp_comp_mul_adjoint_eq_mul k n hk (φ * star φ)
  rw [hΥ_op] at hop_eq
  have : Nontrivial (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :=
    nontrivial_of_ne (torusFourierBasis n 0) 0
      (norm_ne_zero_iff.mp
        (by rw [(torusFourierBasis n).orthonormal.norm_eq_one 0]; exact one_ne_zero))
  have hΥ_norm : ‖Υ‖ ≤ 1 := by
    rw [← MeasureTheory.Lp.norm_multiplicationOperator (E := ℂ) (μ := volume) Υ, ← hop_eq]
    calc ‖T ∘L T.adjoint‖
        ≤ ‖T‖ * ‖T.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul hnormT hnormT (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hMΥ_le : ‖MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)‖ ≤ 1 := by
    calc ‖MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)‖
        ≤ ‖Υ‖ * ‖torusFourierBasis n 0‖ :=
          MeasureTheory.Lp.norm_multiplicationOperator_apply_le _ _
      _ ≤ 1 * 1 := by
        rw [(torusFourierBasis n).orthonormal.norm_eq_one 0]
        exact mul_le_mul hΥ_norm le_rfl zero_le_one zero_le_one
      _ = 1 := one_mul 1
  have hinner_le :
      ‖⟪torusFourierBasis n 0,
        MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪torusFourierBasis n 0,
          MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)⟫_ℂ‖
        ≤ ‖torusFourierBasis n 0‖ *
            ‖MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * 1 := by
        rw [(torusFourierBasis n).orthonormal.norm_eq_one 0]
        exact mul_le_mul le_rfl hMΥ_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hinner_eq :
      ⟪torusFourierBasis n 0,
        MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)⟫_ℂ =
        ((‖φ₂‖ ^ 2 : ℝ) : ℂ) := by
    have hadj_mul : MeasureTheory.Lp.multiplicationOperator (E := ℂ) (star φ) =
        (MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ).adjoint :=
      (MeasureTheory.Lp.adjoint_multiplicationOperator (E := ℂ) φ).symm
    rw [hΥ_coeff 0, smul_zero, mul_comm,
      ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
      ContinuousLinearMap.comp_apply, hadj_mul, ContinuousLinearMap.adjoint_inner_right]
    change ⟪φ₂, φ₂⟫_ℂ = ((‖φ₂‖ ^ 2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ₂, Complex.ofReal_pow]
    rfl
  have hkn_le : (k ^ n : ℝ) ≤ 1 := by
    rw [← hφ₂_sq]
    have hnorm_inner :
        ‖⟪torusFourierBasis n 0,
          MeasureTheory.Lp.multiplicationOperator Υ (torusFourierBasis n 0)⟫_ℂ‖ =
          ‖φ₂‖ ^ 2 := by
      rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rwa [← hnorm_inner]
  have hkn_ge : (2 : ℝ) ≤ (k ^ n : ℝ) := by
    exact_mod_cast (show 2 ≤ k ^ n by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ n := Nat.pow_le_pow_right (by omega) hn)
  linarith

/-- Non-degenerate intended-domain witness on `L²(𝕋²)` (`k = 2`, `n = 2`, `φ(z) = z₁`)
confirming joint consistency of the operator predicates: `φ ≠ 0`, `S_φ^{2,2} ≠ 0`, `S_φ^{2,2}` is
neither compact, nor hyponormal, nor an isometry. -/
theorem witness_nontrivial_slantHankel :
    ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 2))),
      φ ≠ 0 ∧ slantHankel 2 2 (by omega) φ ≠ 0 ∧
      ¬ IsCompactOperator (slantHankel 2 2 (by omega) φ) ∧
      ¬ (slantHankel 2 2 (by omega) φ).IsHyponormal ∧
      ¬ Isometry (slantHankel 2 2 (by omega) φ) := by
  let φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 2))) :=
    torusMonomialLInf 2 (Pi.single 0 1)
  have hφ : φ ≠ 0 := by
    intro h0
    have hev := congr_arg
      (fun ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 2))) ↦
        ‖MeasureTheory.Lp.multiplicationOperator ψ (torusFourierBasis 2 0)‖) h0
    dsimp only [φ] at hev
    rw [torusMonomialLInf_smul_torusFourierBasis, add_zero,
      (torusFourierBasis 2).orthonormal.norm_eq_one,
      MeasureTheory.Lp.multiplicationOperator_zero, zero_apply,
      norm_zero] at hev
    exact one_ne_zero hev
  refine ⟨φ, hφ, ?_, ?_, ?_, not_isometry_slantHankel 2 2 (by omega) (by omega) φ⟩
  · intro hS0
    rw [← slantHankel_zero 2 2 (by omega)] at hS0
    exact hφ (slantHankel_injective 2 2 (by omega) hS0)
  · intro hcmp
    exact hφ ((isCompactOperator_slantHankel_iff 2 2 (by omega) (by omega) φ).mp hcmp)
  · intro hhyp
    exact hφ ((isHyponormal_slantHankel_iff 2 2 (by omega) (by omega) φ).mp hhyp)

end Papers.arxiv_2202_09366
