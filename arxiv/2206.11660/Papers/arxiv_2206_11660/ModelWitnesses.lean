module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.MultiGeneratorClasses

/-!
# Non-Degenerate Model-Space Joint Satisfiability Witnesses

Constructs concrete non-degenerate witnesses on the intended canonical model spaces
$L^2(\mathbb{T}, H^2)$, $L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\,2)})$,
$L^2(\mathbb{T}^2)$, and $L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,2))$ for the basic-subspace,
single-generator uniqueness, and multi-generator infinite-class theorems of Aguilera, Cabrelli,
Carbajal, and Paternostro, *Frames by orbits of two operators that commute* (`arXiv:2206.11660`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.exists_nontrivial_proper_unilateralBasicSubspaceScalar`: nontrivial
  proper scalar unilateral basic subspace on $L^2(\mathbb{T}, H^2)$.
* `Papers.arxiv_2206_11660.exists_nontrivial_proper_bilateralBasicSubspaceScalar`: nontrivial
  proper scalar bilateral basic subspace on $L^2(\mathbb{T}^2)$.
* `Papers.arxiv_2206_11660.witness_unilateral_single_and_multi`: joint intended-domain
  witness for single-generator uniqueness and multi-generator non-similarity / infinite classes in
  the unilateral case.
* `Papers.arxiv_2206_11660.witness_bilateral_single_and_multi`: joint intended-domain witness
  for single-generator uniqueness and multi-generator non-similarity / infinite classes in the
  bilateral case.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * Non-degenerate joint witnesses for `\label{characterization_vectors}`, and
    `\label{rem:final-remark}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open RangeFunction HardyModel UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### Non-Degenerate Intended-Domain Joint Satisfiability Witnesses -/

section IntendedDomainWitnesses

/-- Non-degenerate proper scalar unilateral basic subspace of $L^2(\mathbb{T}, H^2)$ given by the
constant model-space range function $\lambda \mapsto (z H^2)^\perp \simeq \mathbb{C}$. -/
theorem exists_nontrivial_proper_unilateralBasicSubspaceScalar :
    ∃ N : ClosedSubmodule ℂ L2Hardy, N ≠ ⊥ ∧ N ≠ ⊤ ∧ IsUnilateralBasicSubspaceScalar N := by
  let θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1
  have hθ : IsInnerMultiplier θ := by
    simpa only [θ, Nat.cast_one] using isInnerMultiplier_fourierLp_natCast 1
  let Q : ClosedSubmodule ℂ HardySpace := hardyModelSubmodule θ
  let J : UnitAddCircle → ClosedSubmodule ℂ HardySpace := fun _ ↦ Q
  have _ : IsMeasurableRangeFunction J := isMeasurableRangeFunction_const Q
  let N : ClosedSubmodule ℂ L2Hardy :=
    ⟨rangeFunctionSubmodule J, isClosed_rangeFunctionSubmodule J⟩
  have hQ_eq : (Q.toSubmoduleᗮ : Submodule ℂ HardySpace) =
      LinearMap.range (toeplitz θ).toLinearMap := by
    rw [← ClosedSubmodule.toSubmodule_orthogonal_eq]
    dsimp only [Q]
    exact orthogonal_toSubmodule_hardyModelSubmodule_eq_range hθ
  have h0_mem : hardyBasis 0 ∈ Q := by
    have hmem : hardyBasis 0 ∈ Q.toSubmoduleᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [hQ_eq] at hu
      rcases hu with ⟨g, rfl⟩
      change ⟪toeplitz θ g, hardyBasis 0⟫_ℂ = 0
      dsimp only [θ]
      rw [← hardyShift_def, ← ContinuousLinearMap.adjoint_inner_right, ← hardyBackwardShift_def,
        hardyBackwardShift_hardyBasis_zero, inner_zero_right]
    rwa [← ClosedSubmodule.mem_toSubmodule_iff, ← Q.toSubmodule.orthogonal_orthogonal]
  have h1_not : hardyBasis 1 ∉ Q := by
    intro h1
    have h1_orth : hardyBasis 1 ∈ Q.toSubmoduleᗮ := by
      rw [hQ_eq]
      refine ⟨hardyBasis 0, ?_⟩
      change toeplitz θ (hardyBasis 0) = hardyBasis 1
      dsimp only [θ]
      rw [← hardyShift_def]
      exact hardyShift_hardyBasis 0
    have hbot : hardyBasis 1 ∈ Q.toSubmodule ⊓ Q.toSubmoduleᗮ := ⟨h1, h1_orth⟩
    rw [inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    have hnorm := congrArg norm hbot
    rw [hardyBasis.orthonormal.norm_eq_one, norm_zero] at hnorm
    exact one_ne_zero hnorm
  have hN_red : N.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _) :=
    isReducing_bilateralShift_rangeFunctionSubmodule J
  have hN_adj : ∀ f ∈ N, scalarPointwiseShift.adjoint f ∈ N := fun f hf ↦ by
    change scalarPointwiseShift.adjoint f ∈ rangeFunctionSubmodule J
    rw [adjoint_scalarPointwiseShift_eq_opValuedMul, mem_rangeFunctionSubmodule_iff]
    have _ := separableSpace_scalarHardySpace
    have hSym := isOperatorValuedSymbol_const hardyBackwardShift
    filter_upwards [opValuedMul_ae hSym f, (mem_rangeFunctionSubmodule_iff J f).mp hf]
      with t ht1 ht2
    rw [ht1]
    exact hardyBackwardShift_mem_hardyModelSubmodule hθ.mem_hardyMultiplierAlgebra ht2
  have h_c0_mem : constCircleLp (hardyBasis 0) ∈ N := by
    change constCircleLp (hardyBasis 0) ∈ rangeFunctionSubmodule J
    rw [mem_rangeFunctionSubmodule_iff]
    filter_upwards [coeFn_constCircleLp (hardyBasis 0)] with t ht
    rw [ht]
    exact h0_mem
  have h_c0_ne : constCircleLp (hardyBasis 0) ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_constCircleLp, hardyBasis.orthonormal.norm_eq_one, norm_zero] at hnorm
    exact one_ne_zero hnorm
  have h_c1_not : constCircleLp (hardyBasis 1) ∉ N := by
    intro hc1
    have hae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (constCircleLp (hardyBasis 1) t) ∈ Q ∧ constCircleLp (hardyBasis 1) t = hardyBasis 1 :=
      ((mem_rangeFunctionSubmodule_iff J _).mp hc1).and (coeFn_constCircleLp (hardyBasis 1))
    obtain ⟨t, ht1, ht2⟩ := hae.exists
    exact h1_not (ht2 ▸ ht1)
  refine ⟨N, ?_, ?_, isUnilateralBasicSubspaceScalar_iff.mpr ⟨hN_red, hN_adj⟩⟩
  · intro hbot
    rw [hbot, ClosedSubmodule.mem_bot] at h_c0_mem
    exact h_c0_ne h_c0_mem
  · intro htop
    exact h_c1_not (by rw [htop]; trivial)

/-- Non-degenerate proper scalar bilateral basic subspace of $L^2(\mathbb{T}^2)$ given by the
indicator subspace $\chi_E L^2(\mathbb{T}^2)$ on the open half-circle set
$E = \{(z_0, z_1) : \mathrm{Re}(e_1(z_0)) > 0\}$. -/
theorem exists_nontrivial_proper_bilateralBasicSubspaceScalar :
    ∃ M : ClosedSubmodule ℂ L2TorusScalar, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsBilateralBasicSubspaceScalar M := by
  let E : Set (UnitAddTorus (Fin 2)) :=
    { z | 0 < (fourier (T := (1 : ℝ)) 1 (z 0)).re }
  let E' : Set (UnitAddTorus (Fin 2)) :=
    { z | (fourier (T := (1 : ℝ)) 1 (z 0)).re < 0 }
  have hcont : Continuous fun z : UnitAddTorus (Fin 2) ↦
      (fourier (T := (1 : ℝ)) 1 (z 0)).re :=
    Complex.continuous_re.comp ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply 0))
  have hE_open : IsOpen E := isOpen_Ioi.preimage hcont
  have hE'_open : IsOpen E' := isOpen_Iio.preimage hcont
  have hE_meas : MeasurableSet E := hE_open.measurableSet
  have hE_ne : E.Nonempty := by
    refine ⟨0, ?_⟩
    rw [Set.mem_ofPred_eq, show (0 : UnitAddTorus (Fin 2)) 0 = ((0 : ℝ) : UnitAddCircle) by rfl,
      fourier_coe_apply]
    norm_num
  have hE'_ne : E'.Nonempty := by
    refine ⟨fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    rw [Set.mem_ofPred_eq, fourier_coe_apply]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    norm_num
  have hE_pos : 0 < (volume : Measure (UnitAddTorus (Fin 2))) E :=
    hE_open.measure_pos volume hE_ne
  have hE'_pos : 0 < (volume : Measure (UnitAddTorus (Fin 2))) E' :=
    hE'_open.measure_pos volume hE'_ne
  have hE'_sub : E' ⊆ Eᶜ := fun z hz hmem ↦
    lt_asymm (Set.mem_ofPred_eq.mp hz) (Set.mem_ofPred_eq.mp hmem)
  have hEc_pos : 0 < (volume : Measure (UnitAddTorus (Fin 2))) Eᶜ :=
    hE'_pos.trans_le (measure_mono hE'_sub)
  let M : ClosedSubmodule ℂ L2TorusScalar :=
    ⟨UnitAddTorus.indicatorSubmodule E, UnitAddTorus.isClosed_indicatorSubmodule E⟩
  refine ⟨M, ?_, ?_, (isBilateralBasicSubspaceScalar_iff M).mpr
    ⟨UnitAddTorus.isReducing_torusShift_indicatorSubmodule E 0,
      UnitAddTorus.isReducing_torusShift_indicatorSubmodule E 1⟩⟩
  · intro hbot
    have hsub : UnitAddTorus.indicatorSubmodule E = UnitAddTorus.indicatorSubmodule ∅ := by
      have hM : M.toSubmodule = ⊥ := by rw [hbot]; rfl
      refine hM.trans (le_antisymm bot_le fun f hf ↦ ?_)
      rw [UnitAddTorus.mem_indicatorSubmodule_iff] at hf
      rw [Submodule.mem_bot]
      apply Lp.ext
      filter_upwards [hf, Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))]
        with z hfz h0
      rw [h0, Pi.zero_apply]
      exact hfz (Set.notMem_empty z)
    have hvol := (UnitAddTorus.indicatorSubmodule_eq_iff_ae_symmDiff hE_meas
      MeasurableSet.empty).mp hsub
    have h_empty : symmDiff E ∅ = E := by ext x; simp [Set.symmDiff_def]
    rw [h_empty] at hvol
    exact hE_pos.ne' hvol
  · intro htop
    have hsub : UnitAddTorus.indicatorSubmodule E = UnitAddTorus.indicatorSubmodule Set.univ := by
      have hM : M.toSubmodule = ⊤ := by rw [htop]; rfl
      refine hM.trans (le_antisymm (fun f _ ↦ by
        rw [UnitAddTorus.mem_indicatorSubmodule_iff]
        exact Eventually.of_forall fun z hz ↦ (hz (Set.mem_univ z)).elim) le_top)
    have hvol := (UnitAddTorus.indicatorSubmodule_eq_iff_ae_symmDiff hE_meas
      MeasurableSet.univ).mp hsub
    have h_univ : symmDiff E Set.univ = Eᶜ := by ext x; simp [Set.symmDiff_def]
    rw [h_univ] at hvol
    exact hEc_pos.ne' hvol

private lemma isUnilateralFrame_canonical_model (I : Type*) :
    IsUnilateralFrame
      (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2))) isUnit_bilateralShift
      (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2))
      (fun i : I ↦ constHardyCircleLp (seqBasis I i)) := by
  have horb :
      unilateralOrbit (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)))
          isUnit_bilateralShift (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2))
          (fun i : I ↦ constHardyCircleLp (seqBasis I i)) =
        ⇑(pointwiseShiftHilbertBasis (seqBasis I)) := by
    funext ⟨k, j, i⟩
    rw [unilateralOrbit_apply,
      zpowCLM_bilateralShift_eq_bilateralShiftPow
        (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) k]
    exact (pointwiseShiftHilbertBasis_apply (seqBasis I) k j i).symm
  refine isUnilateralFrame_iff.mpr ⟨1, 1, ?_⟩
  rw [horb]
  exact isParsevalFrame_iff.mp (pointwiseShiftHilbertBasis (seqBasis I)).isParsevalFrame

private lemma isBilateralFrame_canonical_model (I : Type*) :
    IsBilateralFrame
      (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0) (isUnit_torusShift 0)
      (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1) (isUnit_torusShift 1)
      (fun i : I ↦ constTorusLp (d := Fin 2) (seqBasis I i)) := by
  have horb :
      bilateralOrbit
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0) (isUnit_torusShift 0)
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1) (isUnit_torusShift 1)
          (fun i : I ↦ constTorusLp (d := Fin 2) (seqBasis I i)) =
        ⇑(torusHilbertBasis I) := by
    funext p
    exact (torusHilbertBasis_eq_bilateralOrbit I p).symm
  refine isBilateralFrame_iff.mpr ⟨1, 1, ?_⟩
  rw [horb]
  exact isParsevalFrame_iff.mp (torusHilbertBasis I).isParsevalFrame

private lemma isUnilateralFrame_constCircleLp_hardyBasis_zero :
    constCircleLp (hardyBasis 0) ∈
      unilateralFrameSet (bilateralShift (K := HardySpace)) isUnit_bilateralShift
        scalarPointwiseShift := by
  have hSim₁ : AreSimilar
      (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)))
      (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2))
      (fun i : Fin 1 ↦ constHardyCircleLp (seqBasis (Fin 1) i))
      (bilateralShift (K := HardySpace)) scalarPointwiseShift
      (fun _ : Fin 1 ↦ constCircleLp (hardyBasis 0)) := by
    refine areSimilar_iff.mpr ⟨scalarHardSeqEquiv.toContinuousLinearEquiv, fun i ↦ ?_, ?_, ?_⟩
    · rw [Fin.eq_zero i]
      exact scalarHardSeqEquiv_constHardyCircleLp
    · apply ContinuousLinearMap.ext
      intro f
      exact (scalarHardSeqEquiv_bilateralShift f).symm
    · apply ContinuousLinearMap.ext
      intro f
      exact (scalarHardSeqEquiv_pointwiseShift f).symm
  exact mem_unilateralFrameSet_iff.mpr
    ((hSim₁.isUnilateralFrame_iff (hT₁ := isUnit_bilateralShift)
      (hT₂ := isUnit_bilateralShift)).mp (isUnilateralFrame_canonical_model (Fin 1)))

private lemma nontrivial_l2Hardy : Nontrivial L2Hardy :=
  ⟨⟨constCircleLp (hardyBasis 0), 0, fun h0 ↦ by
    have hnorm := congrArg norm h0
    rw [norm_constCircleLp, hardyBasis.orthonormal.norm_eq_one, norm_zero] at hnorm
    exact one_ne_zero hnorm⟩⟩

private lemma witness_unilateral_multi :
    let T₂ : L2HardSeq (Fin 2) →L[ℂ] L2HardSeq (Fin 2) :=
      bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : Fin 2 ↦ ℂ) 2))
    let L₂ : L2HardSeq (Fin 2) →L[ℂ] L2HardSeq (Fin 2) :=
      pointwiseShift (K := lp (fun _ : Fin 2 ↦ ℂ) 2)
    let v : Fin 2 → L2HardSeq (Fin 2) := fun i ↦ constHardyCircleLp (seqBasis (Fin 2) i)
    v ∈ unilateralFrameTupleSet (Fin 2) T₂ isUnit_bilateralShift L₂ ∧
      LinearIndependent ℂ ![v 0, v 1] ∧
      Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 + v 1) ∈
        unilateralFrameTupleSet (Fin 3) T₂ isUnit_bilateralShift L₂ ∧
      Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 - v 1) ∈
        unilateralFrameTupleSet (Fin 3) T₂ isUnit_bilateralShift L₂ ∧
      ¬ AreSimilar T₂ L₂
          (Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 + v 1))
          T₂ L₂ (Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 - v 1)) ∧
      Infinite (Quotient (unilateralFrameClassSetoid (Fin 3) T₂ isUnit_bilateralShift L₂)) := by
  intro T₂ L₂ v
  have hv : v ∈ unilateralFrameTupleSet (Fin 2) T₂ isUnit_bilateralShift L₂ :=
    mem_unilateralFrameTupleSet_iff.mpr (isUnilateralFrame_canonical_model (Fin 2))
  let fIso : lp (fun _ : Fin 2 ↦ ℂ) 2 →ₗᵢ[ℂ] L2HardSeq (Fin 2) :=
    ⟨constHardyCircleLp.toLinearMap, norm_constHardyCircleLp⟩
  have hv_orth : Orthonormal ℂ v := (seqBasis (Fin 2)).orthonormal.comp_linearIsometry fIso
  have hv_ind : LinearIndependent ℂ ![v 0, v 1] := by
    have heq : (![v 0, v 1] : Fin 2 → L2HardSeq (Fin 2)) = v := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact hv_orth.linearIndependent
  have hv_add :
      Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 + v 1) ∈
        unilateralFrameTupleSet (Fin 3) T₂ isUnit_bilateralShift L₂ := by
    have hraw := isUnilateralFrame_snoc_linearComb (mem_unilateralFrameTupleSet_iff.mp hv)
      0 1 (1 : ℂ) (1 : ℂ)
    have hsum : (1 : ℂ) • v 0 + (1 : ℂ) • v 1 = v 0 + v 1 := by module
    have heq := congrArg (Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v) hsum
    exact mem_unilateralFrameTupleSet_iff.mpr
      ((congrArg (IsUnilateralFrame T₂ isUnit_bilateralShift L₂) heq).mp hraw)
  have hv_sub :
      Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 - v 1) ∈
        unilateralFrameTupleSet (Fin 3) T₂ isUnit_bilateralShift L₂ := by
    have hraw := isUnilateralFrame_snoc_linearComb (mem_unilateralFrameTupleSet_iff.mp hv)
      0 1 (1 : ℂ) (-1 : ℂ)
    have hsub : (1 : ℂ) • v 0 + (-1 : ℂ) • v 1 = v 0 - v 1 := by module
    have heq := congrArg (Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v) hsub
    exact mem_unilateralFrameTupleSet_iff.mpr
      ((congrArg (IsUnilateralFrame T₂ isUnit_bilateralShift L₂) heq).mp hraw)
  exact ⟨hv, hv_ind, hv_add, hv_sub,
    not_areSimilar_snoc_add_sub T₂ L₂ v hv_ind,
    infinite_quotient_unilateralFrameClassSetoid_snoc hv hv_ind⟩

/-- Joint intended-domain witness for single- and multi-generator unilateral frame-tuples on
$L^2(\mathbb{T}, H^2)$ and $L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\,2)})$, witnessing
nonempty unique single-generator class (`Fin 1`) and infinitely many classes for `Fin 2` and
`Fin 3`, as well as the explicit non-similar pair `Fin.snoc v (v 0 + v 1)` vs
`Fin.snoc v (v 0 - v 1)`. -/
theorem witness_unilateral_single_and_multi :
    let T₁ : L2Hardy →L[ℂ] L2Hardy := bilateralShift (K := HardySpace)
    let L₁ : L2Hardy →L[ℂ] L2Hardy := scalarPointwiseShift
    let w : L2Hardy := constCircleLp (hardyBasis 0)
    let T₂ : L2HardSeq (Fin 2) →L[ℂ] L2HardSeq (Fin 2) :=
      bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : Fin 2 ↦ ℂ) 2))
    let L₂ : L2HardSeq (Fin 2) →L[ℂ] L2HardSeq (Fin 2) :=
      pointwiseShift (K := lp (fun _ : Fin 2 ↦ ℂ) 2)
    let v : Fin 2 → L2HardSeq (Fin 2) := fun i ↦ constHardyCircleLp (seqBasis (Fin 2) i)
    w ∈ unilateralFrameSet T₁ isUnit_bilateralShift L₁ ∧
      Subsingleton (Quotient (unilateralFrameClassSetoid (Fin 1) T₁ isUnit_bilateralShift L₁)) ∧
      Nonempty (Quotient (unilateralFrameClassSetoid (Fin 1) T₁ isUnit_bilateralShift L₁)) ∧
      Infinite (Quotient (unilateralFrameClassSetoid (Fin 2) T₁ isUnit_bilateralShift L₁)) ∧
      v ∈ unilateralFrameTupleSet (Fin 2) T₂ isUnit_bilateralShift L₂ ∧
      LinearIndependent ℂ ![v 0, v 1] ∧
      Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 + v 1) ∈
        unilateralFrameTupleSet (Fin 3) T₂ isUnit_bilateralShift L₂ ∧
      Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 - v 1) ∈
        unilateralFrameTupleSet (Fin 3) T₂ isUnit_bilateralShift L₂ ∧
      ¬ AreSimilar T₂ L₂
          (Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 + v 1))
          T₂ L₂ (Fin.snoc (α := fun _ ↦ L2HardSeq (Fin 2)) v (v 0 - v 1)) ∧
      Infinite (Quotient (unilateralFrameClassSetoid (Fin 3) T₂ isUnit_bilateralShift L₂)) := by
  intro T₁ L₁ w _ _ _
  have hw : w ∈ unilateralFrameSet T₁ isUnit_bilateralShift L₁ :=
    isUnilateralFrame_constCircleLp_hardyBasis_zero
  have hw1 : (fun _ : Fin 1 ↦ w) ∈ unilateralFrameTupleSet (Fin 1) T₁ isUnit_bilateralShift L₁ :=
    mem_unilateralFrameTupleSet_iff.mpr (mem_unilateralFrameSet_iff.mp hw)
  have _ : Nontrivial L2Hardy := nontrivial_l2Hardy
  have hsub : Subsingleton
      (Quotient (unilateralFrameClassSetoid (Fin 1) T₁ isUnit_bilateralShift L₁)) :=
    subsingleton_quotient_unilateralFrameClassSetoid commute_bilateralShift_scalarPointwiseShift
  have hne : Nonempty
      (Quotient (unilateralFrameClassSetoid (Fin 1) T₁ isUnit_bilateralShift L₁)) :=
    ⟨Quotient.mk (unilateralFrameClassSetoid (Fin 1) T₁ isUnit_bilateralShift L₁)
      ⟨fun _ ↦ w, hw1⟩⟩
  have hinf2 : Infinite
      (Quotient (unilateralFrameClassSetoid (Fin 2) T₁ isUnit_bilateralShift L₁)) :=
    infinite_quotient_unilateralFrameClassSetoid_finTwo ⟨fun _ ↦ w, hw1⟩
  rcases witness_unilateral_multi with ⟨hv, hv_ind, hv_add, hv_sub, hnsim, hinf3⟩
  exact ⟨hw, hsub, hne, hinf2, hv, hv_ind, hv_add, hv_sub, hnsim, hinf3⟩

/-- Joint intended-domain witness for single- and multi-generator bilateral frame-tuples on
$L^2(\mathbb{T}^2)$ and $L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,2))$, witnessing nonempty unique
single-generator class (`Fin 1`) and infinitely many classes for `Fin 2` and `Fin 3`, as well as
the explicit non-similar pair `Fin.snoc v (v 0 + v 1)` vs `Fin.snoc v (v 0 - v 1)`. -/
theorem witness_bilateral_single_and_multi :
    let U₀ : L2TorusScalar →L[ℂ] L2TorusScalar := torusShift (d := Fin 2) (K := ℂ) 0
    let U₁ : L2TorusScalar →L[ℂ] L2TorusScalar := torusShift (d := Fin 2) (K := ℂ) 1
    let w : L2TorusScalar := constTorusLp (d := Fin 2) (1 : ℂ)
    let V₀ : L2TorusSeq (Fin 2) →L[ℂ] L2TorusSeq (Fin 2) :=
      torusShift (d := Fin 2) (K := lp (fun _ : Fin 2 ↦ ℂ) 2) 0
    let V₁ : L2TorusSeq (Fin 2) →L[ℂ] L2TorusSeq (Fin 2) :=
      torusShift (d := Fin 2) (K := lp (fun _ : Fin 2 ↦ ℂ) 2) 1
    let v : Fin 2 → L2TorusSeq (Fin 2) := fun i ↦ constTorusLp (d := Fin 2) (seqBasis (Fin 2) i)
    w ∈ bilateralFrameSet U₀ (isUnit_torusShift 0) U₁ (isUnit_torusShift 1) ∧
      Subsingleton (Quotient (bilateralFrameClassSetoid (Fin 1) U₀ (isUnit_torusShift 0)
        U₁ (isUnit_torusShift 1))) ∧
      Nonempty (Quotient (bilateralFrameClassSetoid (Fin 1) U₀ (isUnit_torusShift 0)
        U₁ (isUnit_torusShift 1))) ∧
      Infinite (Quotient (bilateralFrameClassSetoid (Fin 2) U₀ (isUnit_torusShift 0)
        U₁ (isUnit_torusShift 1))) ∧
      v ∈ bilateralFrameTupleSet (Fin 2) V₀ (isUnit_torusShift 0) V₁ (isUnit_torusShift 1) ∧
      LinearIndependent ℂ ![v 0, v 1] ∧
      Fin.snoc (α := fun _ ↦ L2TorusSeq (Fin 2)) v (v 0 + v 1) ∈
        bilateralFrameTupleSet (Fin 3) V₀ (isUnit_torusShift 0) V₁ (isUnit_torusShift 1) ∧
      Fin.snoc (α := fun _ ↦ L2TorusSeq (Fin 2)) v (v 0 - v 1) ∈
        bilateralFrameTupleSet (Fin 3) V₀ (isUnit_torusShift 0) V₁ (isUnit_torusShift 1) ∧
      ¬ AreSimilar V₀ V₁
          (Fin.snoc (α := fun _ ↦ L2TorusSeq (Fin 2)) v (v 0 + v 1))
          V₀ V₁ (Fin.snoc (α := fun _ ↦ L2TorusSeq (Fin 2)) v (v 0 - v 1)) ∧
      Infinite (Quotient (bilateralFrameClassSetoid (Fin 3) V₀ (isUnit_torusShift 0)
        V₁ (isUnit_torusShift 1))) := by
  intro U₀ U₁ w V₀ V₁ v
  have hSim₁ : AreSimilar
      (torusShift (d := Fin 2) (K := lp (fun _ : Fin 1 ↦ ℂ) 2) 0)
      (torusShift (d := Fin 2) (K := lp (fun _ : Fin 1 ↦ ℂ) 2) 1)
      (fun i : Fin 1 ↦ constTorusLp (d := Fin 2) (seqBasis (Fin 1) i))
      U₀ U₁ (fun _ : Fin 1 ↦ w) := by
    refine areSimilar_iff.mpr ⟨scalarTorusEquiv.toContinuousLinearEquiv, fun i ↦ ?_, ?_, ?_⟩
    · change scalarTorusEquiv (constTorusLp (d := Fin 2) (seqBasis (Fin 1) i)) = w
      rw [scalarTorusEquiv_constTorusLp, seqBasis_apply, lpUniqueEquiv_apply,
        show (default : Fin 1) = 0 from rfl, Fin.eq_zero i, lp.single_apply_self]
    · apply ContinuousLinearMap.ext
      intro f
      exact (scalarTorusEquiv_torusShift 0 f).symm
    · apply ContinuousLinearMap.ext
      intro f
      exact (scalarTorusEquiv_torusShift 1 f).symm
  have hw : w ∈ bilateralFrameSet U₀ (isUnit_torusShift 0) U₁ (isUnit_torusShift 1) :=
    mem_bilateralFrameSet_iff.mpr
      ((hSim₁.isBilateralFrame_iff (hT₁ := isUnit_torusShift 0) (hL₁ := isUnit_torusShift 1)
        (hT₂ := isUnit_torusShift 0) (hL₂ := isUnit_torusShift 1)).mp
          (isBilateralFrame_canonical_model (Fin 1)))
  have hw1 : (fun _ : Fin 1 ↦ w) ∈
      bilateralFrameTupleSet (Fin 1) U₀ (isUnit_torusShift 0) U₁ (isUnit_torusShift 1) :=
    mem_bilateralFrameTupleSet_iff.mpr (mem_bilateralFrameSet_iff.mp hw)
  have _ : Nontrivial L2TorusScalar := ⟨⟨w, 0, fun h0 ↦ by
    have hnorm := congrArg norm h0
    rw [norm_constTorusLp, norm_one, norm_zero] at hnorm
    exact one_ne_zero hnorm⟩⟩
  have hv : v ∈
      bilateralFrameTupleSet (Fin 2) V₀ (isUnit_torusShift 0) V₁ (isUnit_torusShift 1) :=
    mem_bilateralFrameTupleSet_iff.mpr (isBilateralFrame_canonical_model (Fin 2))
  let fIso : lp (fun _ : Fin 2 ↦ ℂ) 2 →ₗᵢ[ℂ] L2TorusSeq (Fin 2) :=
    ⟨constTorusLp.toLinearMap, norm_constTorusLp⟩
  have hv_orth : Orthonormal ℂ v := (seqBasis (Fin 2)).orthonormal.comp_linearIsometry fIso
  have hv_ind : LinearIndependent ℂ ![v 0, v 1] := by
    have heq : (![v 0, v 1] : Fin 2 → L2TorusSeq (Fin 2)) = v := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact hv_orth.linearIndependent
  have hv_add :
      Fin.snoc (α := fun _ ↦ L2TorusSeq (Fin 2)) v (v 0 + v 1) ∈
        bilateralFrameTupleSet (Fin 3) V₀ (isUnit_torusShift 0) V₁ (isUnit_torusShift 1) := by
    have hraw := isBilateralFrame_snoc_linearComb (mem_bilateralFrameTupleSet_iff.mp hv)
      0 1 (1 : ℂ) (1 : ℂ)
    rw [one_smul, one_smul] at hraw
    exact mem_bilateralFrameTupleSet_iff.mpr hraw
  have hv_sub :
      Fin.snoc (α := fun _ ↦ L2TorusSeq (Fin 2)) v (v 0 - v 1) ∈
        bilateralFrameTupleSet (Fin 3) V₀ (isUnit_torusShift 0) V₁ (isUnit_torusShift 1) := by
    have hraw := isBilateralFrame_snoc_linearComb (mem_bilateralFrameTupleSet_iff.mp hv)
      0 1 (1 : ℂ) (-1 : ℂ)
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at hraw
    exact mem_bilateralFrameTupleSet_iff.mpr hraw
  exact ⟨hw,
    subsingleton_quotient_bilateralFrameClassSetoid (commute_torusShift 0 1),
    ⟨Quotient.mk _ ⟨fun _ ↦ w, hw1⟩⟩,
    infinite_quotient_bilateralFrameClassSetoid_finTwo ⟨_, hw1⟩,
    hv, hv_ind, hv_add, hv_sub,
    not_areSimilar_snoc_add_sub V₀ V₁ v hv_ind,
    infinite_quotient_bilateralFrameClassSetoid_snoc hv hv_ind⟩

end IntendedDomainWitnesses

end Papers.arxiv_2206_11660
