module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdeněk Průša, Nicki Holighaus, Peter
   Balazs, "Fast Matching Pursuit with Multi-Gabor Dictionaries", arXiv:2202.12380 (v1),
   https://arxiv.org/abs/2202.12380, DOI: https://doi.org/10.1145/3447958. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12380.Defs
public import Papers.arxiv_2202_12380.Convergence
public import Papers.arxiv_2202_12380.GaborDictionary
public import Papers.arxiv_2202_12380.MultiGabor
public import Papers.arxiv_2202_12380.RealSignals

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Intended-Domain Witnesses and Source-Discrepancy Counterexamples

This module provides:
1. A concrete non-degenerate two-dictionary multi-Gabor system on `ℂ^4` verifying joint
   satisfiability of all hypotheses of Theorems 1 and 2, Corollary 3, and the compatible-grid
   cross-kernel framework.
2. Concrete counterexamples on genuine normalized Gabor dictionaries documenting four discrepancies
   in `arXiv:2202.12380v1`:
   - Strict inequality `<` in Theorem 2 (`main.tex`, `thm:Resdecrease2`) when `r_k = 0` is reached
     in finite steps (even for a nonzero input signal).
   - Sign-flipped exponent `(k^{out} - k)/2` in the intermediate bound of Appendix A.2
     (`appendix.tex`, `eq:exponentialEst`).
   - Unconjugated `⟨d, d̄⟩` in the conjugate-pair coefficient formula (`main.tex`, `eq:dualatprod`)
     for an asymmetric real Gabor window.
   - Worst-case bottom-up comparison count `Q + d` for a partial tournament tree (`main.tex`,
     Section 5.1) when modified leaves straddle a subtree boundary.

## Main declarations

- `witnessMultiGaborDict`: concrete compatible two-dictionary multi-Gabor system on `ℂ^4`.
- `witnessMultiGabor_joint_nonvacuity`: verifies joint satisfiability of Theorems 1–2 and
  Corollary 3 on `witnessMultiGaborDict` with a non-aligned signal.
- `erratum_thm2_strict_at_zero_residual`: refutes strict `<` in `thm:Resdecrease2` at `k = 1` on a
  normalized Gabor dictionary for `ℂ^2` with a nonzero unit signal.
- `erratum_appendix_exp_sign`: refutes `q ^ ((kOut - k) / 2) * ‖rOut‖ ≤ q ^ (k / 2) * ‖x‖` when
  `k > kOut`.
- `erratum_dualatprod_conjugation`: refutes the printed `eq:dualatprod` formula on a normalized
  length-8 Gabor atom with an asymmetric real window and proves the repaired formula is exact.
- `erratum_tournament_update_bound`: refutes the `Q + d` comparison bound at `d = 3, Q = 2`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and verifies joint non-vacuity for Theorems 1–2,
Corollary 3, and Sections 4–5 of `arXiv:2202.12380v1`.

## Formalization Notes

Documents and provides compiling counterexamples for the four discrepancies listed in
`README.md#formalization-notes`.
-/

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_12380

public section

section JointNonVacuity

/-- Standard basis vector `e_0 ∈ ℝ^4`. -/
noncomputable def stdBasisReal4 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun l : Fin 4 ↦ if l.val = 0 then (1 : ℝ) else 0)

/-- Two-sample localized real normalized window `(1/√2, 1/√2, 0, 0) ∈ ℝ^4`. -/
noncomputable def twoTapReal4 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun l : Fin 4 ↦ if l.val < 2 then (Real.sqrt 2)⁻¹ else 0)

theorem norm_stdBasisReal4 : ‖stdBasisReal4‖ = 1 := by
  have hsq : ‖stdBasisReal4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [stdBasisReal4]
  nlinarith [norm_nonneg stdBasisReal4]

theorem norm_twoTapReal4 : ‖twoTapReal4‖ = 1 := by
  have hsq : ‖twoTapReal4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [twoTapReal4, WithLp.ofLp_toLp, Fin.sum_univ_four]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_nonneg twoTapReal4]

/-- First Gabor sub-dictionary on `ℂ^4`: `a₁ = 2`, `M₁ = 4`, window `twoTapReal4`. -/
noncomputable def witnessGaborSub1 : GaborSubdict 4 where
  window := twoTapReal4
  timeStep := 2
  freqBins := 4
  window_norm := norm_twoTapReal4
  timeStep_pos := by omega
  freqBins_pos := by omega
  timeStep_dvd := by decide
  freqBins_dvd := by decide

/-- Second Gabor sub-dictionary on `ℂ^4`: `a₂ = 1`, `M₂ = 2`, window `stdBasisReal4`. -/
noncomputable def witnessGaborSub2 : GaborSubdict 4 where
  window := stdBasisReal4
  timeStep := 1
  freqBins := 2
  window_norm := norm_stdBasisReal4
  timeStep_pos := by omega
  freqBins_pos := by omega
  timeStep_dvd := by decide
  freqBins_dvd := by decide

/-- Two-component compatible multi-Gabor dictionary family on `ℂ^4`. -/
noncomputable def witnessMultiGaborSpecs : Fin 2 → GaborSubdict 4 :=
  fun w ↦ if w.val = 0 then witnessGaborSub1 else witnessGaborSub2

private theorem witnessMultiGaborSpecs_one_eq :
    witnessMultiGaborSpecs 1 = witnessGaborSub2 := by
  simp [witnessMultiGaborSpecs]

private def witnessIdx2 (j : Fin 4) : MultiGaborIdx witnessMultiGaborSpecs :=
  ⟨1,
    (⟨0, by rw [witnessMultiGaborSpecs_one_eq]; exact witnessGaborSub2.freqBins_pos⟩,
     ⟨j.val, by
       change j.val < 4 / (witnessMultiGaborSpecs 1).timeStep
       have hts : (witnessMultiGaborSpecs 1).timeStep = 1 := by
         rw [witnessMultiGaborSpecs_one_eq]; rfl
       rw [hts, Nat.div_one]
       exact j.isLt⟩)⟩

local instance instNonemptyWitnessMultiGaborIdx :
    Nonempty (MultiGaborIdx witnessMultiGaborSpecs) :=
  ⟨witnessIdx2 0⟩

/-- The multi-Gabor dictionary generated by `witnessMultiGaborSpecs` on `ℂ^4`. -/
noncomputable def witnessMultiGaborDict :
    MultiGaborIdx witnessMultiGaborSpecs → EuclideanSpace ℂ (Fin 4) :=
  multiGaborDict (by omega : 0 < 4) witnessMultiGaborSpecs

theorem witnessGabor_compatible : IsGridCompatible witnessGaborSub1 witnessGaborSub2 := by
  rw [isGridCompatible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The `(0, j)` atoms of `witnessGaborSub2` in `witnessMultiGaborDict` coincide with the standard
basis of `ℂ^4`. -/
private theorem witnessMultiGaborDict_idx2_apply (j l : Fin 4) :
    witnessMultiGaborDict (witnessIdx2 j) l = if l = j then (1 : ℂ) else 0 := by
  have hdict : witnessMultiGaborDict (witnessIdx2 j) l =
      gaborAtom (by omega : 0 < 4) 1 2 stdBasisReal4 ⟨0, by omega⟩ ⟨j.val, j.isLt⟩ l := by
    rw [witnessMultiGaborDict, witnessIdx2, multiGaborDict_apply, GaborSubdict.dict_apply]
    simp [witnessMultiGaborSpecs_one_eq, witnessGaborSub2]
  rw [hdict, gaborAtom_apply]
  simp only [stdBasisReal4, WithLp.ofLp_toLp, Nat.cast_zero, zero_mul, gaborPhase_zero,
    Nat.cast_one, mul_one]
  have hval : (circIdx (by omega : 0 < 4) ((l.val : ℤ) - (j.val : ℤ))).val = 0 ↔ l = j := by
    rw [circIdx_val, Fin.ext_iff]
    have hl := l.isLt
    have hj := j.isLt
    omega
  simp only [hval]
  split_ifs <;> simp

theorem witnessMultiGaborDict_span_eq_top :
    Submodule.span ℂ (Set.range witnessMultiGaborDict) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hdecomp : x = ∑ j : Fin 4, x j • witnessMultiGaborDict (witnessIdx2 j) := by
    ext l
    have hsum_apply :
        (∑ j : Fin 4, x j • witnessMultiGaborDict (witnessIdx2 j)) l =
          ∑ j : Fin 4, x j * witnessMultiGaborDict (witnessIdx2 j) l := by simp
    rw [hsum_apply]
    have hterm : ∀ j : Fin 4,
        x j * witnessMultiGaborDict (witnessIdx2 j) l = if l = j then x l else 0 := by
      intro j
      rw [witnessMultiGaborDict_idx2_apply]
      split_ifs with hlj
      · subst hlj; ring
      · ring
    simp_rw [hterm]
    simp
  rw [hdecomp]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem witnessMultiGaborDict_lambdaMin_ge :
    (1 / 4 : ℝ) ≤ dictLambdaMin witnessMultiGaborDict := by
  rw [dictLambdaMin_def]
  have hne : ((fun y : EuclideanSpace ℂ (Fin 4) ↦ dictMaxInnerSq witnessMultiGaborDict y) ''
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1).Nonempty := by
    refine ⟨dictMaxInnerSq witnessMultiGaborDict (ofRealVec stdBasisReal4),
      ofRealVec stdBasisReal4, ?_, rfl⟩
    simp [norm_ofRealVec, norm_stdBasisReal4]
  apply le_csInf hne
  rintro _ ⟨u, hu, rfl⟩
  have hunorm : ‖u‖ ^ 2 = 1 := by
    have h1 : ‖u‖ = 1 := by simpa using hu
    rw [h1, one_pow]
  have hsum : ∑ j : Fin 4, ‖u j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq u, hunorm]
  have hle : ∀ j : Fin 4, ‖u j‖ ^ 2 ≤ dictMaxInnerSq witnessMultiGaborDict u := by
    intro j
    have hinner : ⟪witnessMultiGaborDict (witnessIdx2 j), u⟫_ℂ = u j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Pi.star_apply]
      have hterm : ∀ l : Fin 4,
          u.ofLp l * star ((witnessMultiGaborDict (witnessIdx2 j)).ofLp l) =
            if l = j then u.ofLp j else 0 := by
        intro l
        rw [witnessMultiGaborDict_idx2_apply]
        split_ifs with hlj
        · subst hlj; simp
        · simp
      simp_rw [hterm]
      simp
    rw [← hinner]
    exact norm_inner_sq_le_dictMaxInnerSq witnessMultiGaborDict u (witnessIdx2 j)
  have h4 : ∑ j : Fin 4, ‖u j‖ ^ 2 ≤ 4 * dictMaxInnerSq witnessMultiGaborDict u := by
    calc ∑ j : Fin 4, ‖u j‖ ^ 2
        ≤ ∑ _j : Fin 4, dictMaxInnerSq witnessMultiGaborDict u :=
          Finset.sum_le_sum fun j _ ↦ hle j
      _ = 4 * dictMaxInnerSq witnessMultiGaborDict u := by simp
  linarith

/-- Joint intended-domain non-vacuity witness: on the genuine two-dictionary multi-Gabor system
`witnessMultiGaborDict` over `ℂ^4` with non-aligned signal `x = (1, 1, 1, 1)`, all hypotheses of
Theorems 1–2 and Corollary 3 hold simultaneously with `ε = 1/10`, `δ = 1/10`, `η = 1/10`, and
`tol = 1/2`, producing a strict single-step decrease at `k = 0` and finite termination in
Algorithm 2. -/
theorem witnessMultiGabor_joint_nonvacuity :
    let d := witnessMultiGaborDict
    let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℂ))
    let ε : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let η : ℝ := 1 / 10
    let tol : ℝ := 1 / 2
    let sel := chooseMaxIndex (ι := MultiGaborIdx witnessMultiGaborSpecs)
    let q := decayFactor δ η (dictLambdaMin d)
    let K := ⌊Real.log tol / Real.log q⌋₊ + 1
    let shouldStop : ResetCdmpState (MultiGaborIdx witnessMultiGaborSpecs)
        (EuclideanSpace ℂ (Fin 4)) → Prop := fun s ↦ s.errOut ≤ tol * ‖x‖ ^ 2
    let shouldReset : ResetCdmpState (MultiGaborIdx witnessMultiGaborSpecs)
        (EuclideanSpace ℂ (Fin 4)) → Prop :=
      fun s ↦
        resetCritAccum ε δ sel s ∨
          resetCritPrinted δ η (dictLambdaMin d) sel s ∨
          resetCritStep δ η (dictLambdaMin d) tol s
    IsNormalizedDict d ∧
      Submodule.span ℂ (Set.range d) = ⊤ ∧
      0 < dictLambdaMin d ∧
      2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d) ∧
      ‖trueResidual d x (approxCdmpSeq ε d sel x 1).coeff‖ ^ 2 < ‖x‖ ^ 2 ∧
      ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel
        (fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s)
        x 1))‖ ^ 2 < q * ‖x‖ ^ 2 ∧
      ∃ l ≤ K,
        let s := alg2OuterSeq ε d sel shouldStop shouldReset x l
        s.errOut ≤ tol * ‖x‖ ^ 2 ∧ s.step ≤ K := by
  intro d x ε δ η tol sel q K shouldStop shouldReset
  have hd : IsNormalizedDict d := multiGaborDict_isNormalized (by omega : 0 < 4) _
  have hspan : Submodule.span ℂ (Set.range d) = ⊤ := witnessMultiGaborDict_span_eq_top
  have hlam_ge : (1 / 4 : ℝ) ≤ dictLambdaMin d := witnessMultiGaborDict_lambdaMin_ge
  have hlam_pos : 0 < dictLambdaMin d := lt_of_lt_of_le (by norm_num) hlam_ge
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (dictLambdaMin d) := by
    have h : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h]
    exact Real.sqrt_le_sqrt hlam_ge
  have hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d) := by
    have hnum : 2 * δ / (1 - (2 * δ + η)) = 2 / 7 := by norm_num [δ, η]
    linarith
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v ⟨0, by omega⟩) hx0
    simp [x] at h0
  have hx_norm_sq : ‖x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
  have hx_norm : ‖x‖ = 2 := by nlinarith [norm_nonneg x]
  have hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ) := chooseMaxIndex_spec
  have hstep0_ge : (1 : ℝ) ≤ ‖approxCdmpStepCoeff ε d sel x 0‖ := by
    rw [approxCdmpStepCoeff_def, approxCdmpSelected_def, approxCdmpSeq_zero, cdmpInit_coeffRes]
    have h0 : ‖TauCeti.analysisMap ℂ d x (witnessIdx2 0)‖ ≤
        ‖TauCeti.analysisMap ℂ d x (sel _)‖ :=
      isMaxCoeffIndex_iff.mp (hsel _) (witnessIdx2 0)
    have hval : ⟪d (witnessIdx2 0), x⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Pi.star_apply]
      have hterm : ∀ l : Fin 4,
          x.ofLp l * star ((d (witnessIdx2 0)).ofLp l) =
            if l = 0 then (1 : ℂ) else 0 := by
        intro l
        change x l * star (witnessMultiGaborDict (witnessIdx2 0) l) =
          if l = 0 then 1 else 0
        rw [witnessMultiGaborDict_idx2_apply]
        split_ifs <;> simp [x]
      simp_rw [hterm]
      simp
    have hnorm0 : ‖TauCeti.analysisMap ℂ d x (witnessIdx2 0)‖ = 1 := by
      rw [TauCeti.analysisMap_apply, hval, norm_one]
    linarith
  have hthm1 : ‖trueResidual d x (approxCdmpSeq ε d sel x 1).coeff‖ ^ 2 < ‖x‖ ^ 2 := by
    have h := approx_cdmp_residual_decrease hd sel x (ε := ε) (δ := δ)
      (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ]) 0
      (by simp only [approxCdmpSumNorm_zero, mul_zero]; linarith)
      (by
        simp only [approxCdmpSeq_zero, cdmpInit_coeff, trueResidual_zero, hx_norm]
        norm_num [δ]
        linarith)
    simpa [approxCdmpSeq_zero, cdmpInit_coeff, trueResidual_zero] using h
  have hthm2 :
      ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel
        (fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s)
        x 1))‖ ^ 2 < q * ‖x‖ ^ 2 := by
    have h := resetCdmp_residual_decrease_printed_lt hd hspan hsel x (ε := ε) (δ := δ) (η := η)
      (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ]) (by norm_num [η])
      (by norm_num [δ, η]) hparam 0
      (by simpa [resetCdmpSeq_zero, totalCoeff_def, resetCdmpInit_coeffOut,
        resetCdmpInit_coeffIn, trueResidual_zero] using hx_ne)
    simpa [q, resetCdmpSeq_zero, totalCoeff_def, resetCdmpInit_coeffOut,
      resetCdmpInit_coeffIn, trueResidual_zero] using h
  have hcor3 := alg2_terminates_with_error_bound hd hspan hsel x (ε := ε) (δ := δ) (η := η)
    (tol := tol) (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ]) (by norm_num [η])
    (by norm_num [δ, η]) hparam (by norm_num [tol]) (by norm_num [tol])
  obtain ⟨l, hlK, herr, hstep, -⟩ := hcor3
  exact ⟨hd, hspan, hlam_pos, hparam, hthm1, hthm2, l, hlK, herr, hstep⟩

end JointNonVacuity

section ErrataCounterexamples

/-! ### Counterexample 1: Strict Inequality in Theorem 2 (`thm:Resdecrease2`, `main.tex:774`) -/

/-- Unit window `(1, 0) ∈ ℝ^2` generating the standard orthonormal basis as a Gabor dictionary
with `L = 2, a = 1, M = 1`. -/
noncomputable def stdWin2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun l : Fin 2 ↦ if l.val = 0 then (1 : ℝ) else 0)

theorem norm_stdWin2 : ‖stdWin2‖ = 1 := by
  have hsq : ‖stdWin2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [stdWin2]
  nlinarith [norm_nonneg stdWin2]

/-- Standard-basis Gabor dictionary on `ℂ^2` (`L = 2, a = 1, M = 1, g = (1, 0)`). -/
noncomputable def gaborStd2 : Fin 1 × Fin (2 / 1) → EuclideanSpace ℂ (Fin 2) :=
  gaborDict (by omega : 0 < 2) 1 1 stdWin2

private theorem gaborStd2_apply (p : Fin 1 × Fin (2 / 1)) (l : Fin 2) :
    gaborStd2 p l = if l.val = p.2.val then (1 : ℂ) else 0 := by
  rcases p with ⟨m, n⟩
  have hm : m = ⟨0, by omega⟩ := Subsingleton.elim m ⟨0, by omega⟩
  subst hm
  rw [gaborStd2, gaborDict_apply, gaborAtom_apply]
  have hmul : (n.val : ℤ) * ((1 : ℕ) : ℤ) = (n.val : ℤ) := by simp
  have hph : gaborPhase 1 (((0 : ℕ) : ℤ) * ((l.val : ℤ) - (n.val : ℤ) * ((1 : ℕ) : ℤ))) = 1 := by
    simp [gaborPhase_zero]
  rw [hph, mul_one, hmul]
  simp only [stdWin2, WithLp.ofLp_toLp]
  have hval : (circIdx (by omega : 0 < 2) ((l.val : ℤ) - (n.val : ℤ))).val = 0 ↔
      l.val = n.val := by
    rw [circIdx_val]
    have hl := l.isLt
    have hn : n.val < 2 := n.isLt
    omega
  simp only [hval]
  split_ifs <;> simp

theorem gaborStd2_span_eq_top : Submodule.span ℂ (Set.range gaborStd2) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hdecomp : x = x ⟨0, by omega⟩ • gaborStd2 (⟨0, by omega⟩, ⟨0, by omega⟩) +
      x ⟨1, by omega⟩ • gaborStd2 (⟨0, by omega⟩, ⟨1, by omega⟩) := by
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gaborStd2_apply]
    fin_cases l <;> simp
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

theorem gaborStd2_lambdaMin_ge : (1 / 2 : ℝ) ≤ dictLambdaMin gaborStd2 := by
  rw [dictLambdaMin_def]
  have hne : ((fun y : EuclideanSpace ℂ (Fin 2) ↦ dictMaxInnerSq gaborStd2 y) ''
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).Nonempty := by
    refine ⟨dictMaxInnerSq gaborStd2 (ofRealVec stdWin2), ofRealVec stdWin2, ?_, rfl⟩
    simp [norm_ofRealVec, norm_stdWin2]
  apply le_csInf hne
  rintro _ ⟨u, hu, rfl⟩
  have hsum : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
    have h1 : ‖u‖ = 1 := by simpa using hu
    have h2 : ‖u‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    exact h2
  have h0 : ‖u 0‖ ^ 2 ≤ dictMaxInnerSq gaborStd2 u := by
    have hi : ⟪gaborStd2 (0, 0), u⟫_ℂ = u 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Pi.star_apply]
      rw [gaborStd2_apply (0, 0) 0, gaborStd2_apply (0, 0) 1]
      simp
    rw [← hi]
    exact norm_inner_sq_le_dictMaxInnerSq gaborStd2 u _
  have h1 : ‖u 1‖ ^ 2 ≤ dictMaxInnerSq gaborStd2 u := by
    have hi : ⟪gaborStd2 (0, 1), u⟫_ℂ = u 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Pi.star_apply]
      rw [gaborStd2_apply (0, 1) 0, gaborStd2_apply (0, 1) 1]
      simp
    rw [← hi]
    exact norm_inner_sq_le_dictMaxInnerSq gaborStd2 u _
  linarith

/-- Counterexample to the strict inequality `‖r_{k+1}‖^2 < (1 - ε(1+δ)^{-2}λ_min) ‖r_k‖^2` for
all `k ≥ 0` in Theorem 2 (`main.tex`, `thm:Resdecrease2`): on the normalized Gabor dictionary
`gaborStd2` spanning `ℂ^2`, with nonzero unit signal `x = (1, 0)` and valid parameters
`ε = 1/2`, `δ = 1/10`, `η = 1/10`, exact recovery `r_1 = 0` occurs after one step, so at `k = 1`
both sides vanish and strict `<` fails. -/
theorem erratum_thm2_strict_at_zero_residual :
    let d := gaborStd2
    let x := ofRealVec stdWin2
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 10
    let η : ℝ := 1 / 10
    let sel := chooseMaxIndex (ι := Fin 1 × Fin (2 / 1))
    let shouldReset := fun s ↦
      resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s
    IsNormalizedDict d ∧
      Submodule.span ℂ (Set.range d) = ⊤ ∧
      x ≠ 0 ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < η ∧ η < 1 - 2 * δ ∧
      2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d) ∧
      trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x 1)) = 0 ∧
      ¬ (‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x 2))‖ ^ 2 <
        decayFactor δ η (dictLambdaMin d) *
          ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x 1))‖ ^ 2) := by
  intro d x ε δ η sel shouldReset
  have hd : IsNormalizedDict d := gaborDict_isNormalized (by omega : 0 < 2) norm_stdWin2
  have hspan : Submodule.span ℂ (Set.range d) = ⊤ := gaborStd2_span_eq_top
  have hx_ne : x ≠ 0 := by
    intro h0
    have hnorm : ‖x‖ = 1 := by rw [norm_ofRealVec, norm_stdWin2]
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hlam_ge : (1 / 2 : ℝ) ≤ dictLambdaMin d := gaborStd2_lambdaMin_ge
  have hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d) := by
    have h1 : (2 / 7 : ℝ) < Real.sqrt (1 / 2 : ℝ) := by
      have hsq : ((2 / 7 : ℝ)) ^ 2 < 1 / 2 := by norm_num
      calc (2 / 7 : ℝ) = Real.sqrt ((2 / 7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) hsq
    have h2 : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (dictLambdaMin d) := Real.sqrt_le_sqrt hlam_ge
    have h3 : 2 * δ / (1 - (2 * δ + η)) = 2 / 7 := by norm_num [δ, η]
    linarith
  have hd_eq : ∀ p l, (d p).ofLp l = if l.val = p.2.val then (1 : ℂ) else 0 := gaborStd2_apply
  have hv0 : ⟪d (0, 0), x⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [hd_eq, x, ofRealVec_apply, stdWin2]
  have hv1 : ⟪d (0, 1), x⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [hd_eq, x, ofRealVec_apply, stdWin2]
  have hnot_reset0 : ¬ shouldReset (resetCdmpInit d x) := by
    rintro (h1 | h2)
    · rw [resetCritAccum_def, resetCdmpInit_sumNorm, mul_zero] at h1
      exact not_lt.mpr (norm_nonneg _) h1
    · rw [resetCritPrinted_def] at h2
      simp only [resetCdmpInit_kOut, resetCdmpInit_step, sub_self, zero_div, Real.rpow_zero,
        mul_one, resetCdmpInit_resOut, resetCdmpInit_coeffRes] at h2
      have hxnorm : ‖x‖ = 1 := by rw [norm_ofRealVec, norm_stdWin2]
      have hmax : (1 : ℝ) ≤ ‖TauCeti.analysisMap ℂ d x (sel (TauCeti.analysisMap ℂ d x))‖ := by
        have hle := isMaxCoeffIndex_iff.mp (chooseMaxIndex_spec (TauCeti.analysisMap ℂ d x))
          (0, 0)
        rw [TauCeti.analysisMap_apply, hv0, norm_one] at hle
        exact hle
      rw [hxnorm, mul_one] at h2
      have hnum : 2 * δ / (1 - (2 * δ + η)) = 2 / 7 := by norm_num [δ, η]
      linarith
  have hsel0 : sel (TauCeti.analysisMap ℂ d x) = (0, 0) := by
    have hmax : ‖TauCeti.analysisMap ℂ d x (0, 0)‖ ≤
        ‖TauCeti.analysisMap ℂ d x (sel (TauCeti.analysisMap ℂ d x))‖ :=
      isMaxCoeffIndex_iff.mp (chooseMaxIndex_spec (TauCeti.analysisMap ℂ d x)) (0, 0)
    set p := sel (TauCeti.analysisMap ℂ d x)
    rcases p with ⟨m, n⟩
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    by_cases hn : n = 0
    · subst hn; rfl
    · have hn1 : n = 1 := by
        fin_cases n
        · exact absurd rfl hn
        · rfl
      subst hn1
      rw [TauCeti.analysisMap_apply, TauCeti.analysisMap_apply, hv0, hv1, norm_one,
        norm_zero] at hmax
      norm_num at hmax
  have hr1 : trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x 1)) = 0 := by
    have hstep1 : resetCdmpSeq ε d sel shouldReset x 1 =
        resetCdmpInnerStep ε d sel (resetCdmpInit d x) := by
      rw [resetCdmpSeq_succ, resetCdmpSeq_zero, resetCdmpStep_of_not_reset _ _ _ hnot_reset0]
    rw [hstep1, trueResidual_totalCoeff_innerStep]
    simp only [resetCdmpInit_coeffRes, hsel0, totalCoeff_def, resetCdmpInit_coeffOut,
      resetCdmpInit_coeffIn, add_zero, trueResidual_zero]
    rw [TauCeti.analysisMap_apply, hv0, one_smul]
    ext l
    simp only [PiLp.sub_apply, PiLp.zero_apply, hd_eq, x, ofRealVec_apply, stdWin2]
    fin_cases l <;> simp
  have hnot_lt : ¬ (‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x 2))‖ ^ 2 <
      decayFactor δ η (dictLambdaMin d) *
        ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x 1))‖ ^ 2) := by
    rw [hr1, norm_zero, zero_pow (by norm_num), mul_zero]
    exact not_lt.mpr (sq_nonneg _)
  exact ⟨hd, hspan, hx_ne, by norm_num [ε], by norm_num [ε], by norm_num [δ], by norm_num [δ],
    by norm_num [η], by norm_num [δ, η], hparam, hr1, hnot_lt⟩

/-! ### Counterexample 2: Exponent Sign in Appendix A.2 (`eq:exponentialEst`, `appendix.tex:114`) -/

/-- Counterexample to the printed intermediate step
`q ^ ((kOut - k) / 2) * ‖rOut‖ ≤ q ^ (k / 2) * ‖x‖` in `appendix.tex` (`eq:exponentialEst`):
for any `0 < q < 1`, `kOut = 0`, `k = 1`, and `‖rOut‖ = ‖x‖ = 1 > 0`, the left-hand side strictly
exceeds the right-hand side (`q ^ (-1/2) > q ^ (1/2)`). The intended exponent is
`(k - kOut) / 2`. -/
theorem erratum_appendix_exp_sign {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ (q ^ (((0 : ℝ) - (1 : ℝ)) / 2) * 1 ≤ q ^ ((1 : ℝ) / 2) * 1) := by
  rw [mul_one, mul_one, not_le]
  exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 (by norm_num)

/-! ### Counterexample 3: Conjugation in `eq:dualatprod` (`main.tex:1018-1023`) -/

/-- Asymmetric two-sample normalized real window `(1/√2, 1/√2, 0, ..., 0) ∈ ℝ^8`. -/
noncomputable def asymWin8 : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun l : Fin 8 ↦ if l.val < 2 then (Real.sqrt 2)⁻¹ else 0)

theorem norm_asymWin8 : ‖asymWin8‖ = 1 := by
  have hsq : ‖asymWin8‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [asymWin8, WithLp.ofLp_toLp, Fin.sum_univ_eight]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_nonneg asymWin8]

/-- Real signal `e_1 = (0, 1, 0, ..., 0) ∈ ℂ^8`. -/
noncomputable def sigUnit1Of8 : EuclideanSpace ℂ (Fin 8) :=
  WithLp.toLp 2 (fun l : Fin 8 ↦ if l.val = 1 then (1 : ℂ) else 0)

theorem sigUnit1Of8_isReal : IsRealVec sigUnit1Of8 := by
  rw [isRealVec_iff]
  ext l
  simp only [conjVec_apply, sigUnit1Of8, WithLp.ofLp_toLp]
  split_ifs <;> simp

theorem norm_sigUnit1Of8 : ‖sigUnit1Of8‖ = 1 := by
  have hsq : ‖sigUnit1Of8‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sigUnit1Of8, Fin.sum_univ_eight]
  nlinarith [norm_nonneg sigUnit1Of8]

private theorem exp_pi_div_four_I :
    Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos, hsin]

/-- Selected asymmetric Gabor atom `d_{1, 0} ∈ ℂ^8` for Counterexample 3. -/
noncomputable def asymGaborAtom8 : EuclideanSpace ℂ (Fin 8) :=
  gaborAtom (by omega : 0 < 8) 1 8 asymWin8 ⟨1, by omega⟩ ⟨0, by omega⟩

private theorem asymGaborAtom8_apply (l : Fin 8) :
    asymGaborAtom8.ofLp l =
      if l.val = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if l.val = 1 then ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
      else 0 := by
  rw [asymGaborAtom8, gaborAtom_apply]
  have hidx : circIdx (by omega : 0 < 8) ((l.val : ℤ) - ((0 : ℕ) * (1 : ℕ) : ℤ)) = l := by
    simp [circIdx_of_fin]
  rw [hidx]
  fin_cases l
  · simp [asymWin8, gaborPhase_zero]
  · change (((asymWin8 1 : ℝ) : ℂ) * gaborPhase 8 ((1 : ℤ) * ((1 : ℤ) - 0))) =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
    have hw1 : asymWin8 1 = (Real.sqrt 2)⁻¹ := by simp [asymWin8]
    rw [hw1, gaborPhase_def]
    have harg : 2 * ↑Real.pi * Complex.I * ↑((1 : ℤ) * ((1 : ℤ) - 0)) / ↑(8 : ℕ) =
        (Real.pi / 4 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, exp_pi_div_four_I]
    have hs : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity)]
      norm_num
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      linarith
  all_goals
    simp [asymWin8]

/-- Counterexample to the as-printed conjugate-pair formula `eq:dualatprod` (`main.tex:1018-1023`):
on the genuine length-8 Gabor dictionary (`a = 1, M = 8`) with asymmetric normalized real window
`asymWin8`, atom `d = asymGaborAtom8`, and real signal `r = sigUnit1Of8`, the printed formula
`conjPairCoeffPrinted` yields `1 - 2i`, which violates orthogonality and increases the squared
residual norm from `1` to `6`, whereas the repaired formula `conjPairCoeff` (using
`⟨d̄, d⟩ = ⟪d, conjVec d⟫_ℂ`) yields `-i` with exact zero residual and energy decrease `1`. -/
theorem erratum_dualatprod_conjugation :
    let d := asymGaborAtom8
    let r := sigUnit1Of8
    let cPrinted := conjPairCoeffPrinted r d
    let cRepaired := conjPairCoeff r d
    ‖d‖ = 1 ∧
      IsRealVec r ∧
      ‖⟪d, conjVec d⟫_ℂ‖ < 1 ∧
      cPrinted = 1 - 2 * Complex.I ∧
      ⟪d, r - (cPrinted • d + star cPrinted • conjVec d)⟫_ℂ ≠ 0 ∧
      ‖r - (cPrinted • d + star cPrinted • conjVec d)‖ ^ 2 = 6 ∧
      ‖r‖ ^ 2 = 1 ∧
      cRepaired = -Complex.I ∧
      r - (cRepaired • d + star cRepaired • conjVec d) = 0 ∧
      conjPairEnergyDecrease d cRepaired = 1 := by
  intro d r cPrinted cRepaired
  have hd_norm : ‖d‖ = 1 := by
    rw [show d = asymGaborAtom8 from rfl, asymGaborAtom8, gaborAtom_norm, norm_asymWin8]
  have hr_real : IsRealVec r := sigUnit1Of8_isReal
  have hr_norm_sq : ‖r‖ ^ 2 = 1 := by rw [norm_sigUnit1Of8, one_pow]
  have hsqrt2_sq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num)]
  have hd_val : ∀ l : Fin 8, d.ofLp l =
      if l.val = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if l.val = 1 then ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
      else 0 := asymGaborAtom8_apply
  have hr_val : ∀ l : Fin 8, r.ofLp l = if l.val = 1 then (1 : ℂ) else 0 := by
    intro l; simp [r, sigUnit1Of8]
  have h_dr : ⟪d, r⟫_ℂ = ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_eight]
    simp only [Pi.star_apply]
    rw [hr_val 0, hr_val 1, hr_val 2, hr_val 3, hr_val 4, hr_val 5, hr_val 6, hr_val 7, hd_val 1]
    simp only [Fin.val_zero, Fin.val_one, Fin.isValue, ↓reduceIte, zero_ne_one]
    have h2 : (2 : Fin 8).val ≠ 1 := by decide
    have h3 : (3 : Fin 8).val ≠ 1 := by decide
    have h4 : (4 : Fin 8).val ≠ 1 := by decide
    have h5 : (5 : Fin 8).val ≠ 1 := by decide
    have h6 : (6 : Fin 8).val ≠ 1 := by decide
    have h7 : (7 : Fin 8).val ≠ 1 := by decide
    simp only [h2, h3, h4, h5, h6, h7, ↓reduceIte, one_ne_zero]
    apply Complex.ext <;> norm_num
  have h_d_conjd : ⟪d, conjVec d⟫_ℂ = ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_eight]
    simp only [Pi.star_apply]
    have hzero : ∀ l : Fin 8, 2 ≤ l.val → (conjVec d).ofLp l * star (d.ofLp l) = 0 := by
      intro l hl
      have h0 : l.val ≠ 0 := by omega
      have h1 : l.val ≠ 1 := by omega
      have hcl : (conjVec d).ofLp l = star (d.ofLp l) := conjVec_apply d l
      rw [hcl, hd_val l]
      simp [h0, h1]
    rw [hzero 2 (by decide), hzero 3 (by decide), hzero 4 (by decide),
      hzero 5 (by decide), hzero 6 (by decide), hzero 7 (by decide)]
    have hc0_eq : (conjVec d).ofLp 0 = star (d.ofLp 0) := conjVec_apply d 0
    have hc1_eq : (conjVec d).ofLp 1 = star (d.ofLp 1) := conjVec_apply d 1
    rw [hc0_eq, hc1_eq, hd_val 0, hd_val 1]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, add_zero]
    have hc0 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsqrt2_sq]
    rw [hc0]
    apply Complex.ext <;> norm_num
  have h_conjd_d : ⟪conjVec d, d⟫_ℂ = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [← inner_conj_symm, h_d_conjd]
    apply Complex.ext <;> norm_num
  have hnorm_sq_inner : ‖⟪d, conjVec d⟫_ℂ‖ ^ 2 = 1 / 2 := by
    rw [h_d_conjd, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hnorm_sq_conj : ‖⟪conjVec d, d⟫_ℂ‖ ^ 2 = 1 / 2 := by
    rw [h_conjd_d, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hnd : ‖⟪d, conjVec d⟫_ℂ‖ < 1 := by
    nlinarith [norm_nonneg ⟪d, conjVec d⟫_ℂ, hnorm_sq_inner]
  have hcPrinted : cPrinted = 1 - 2 * Complex.I := by
    rw [show cPrinted = conjPairCoeffPrinted r d from rfl, conjPairCoeffPrinted_def,
      hnorm_sq_conj, h_dr, h_conjd_d]
    have hden : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    rw [hden, div_eq_iff (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    apply Complex.ext <;> norm_num
  have hcRepaired : cRepaired = -Complex.I := by
    rw [show cRepaired = conjPairCoeff r d from rfl, conjPairCoeff_def,
      hnorm_sq_inner, h_dr, h_d_conjd]
    have hden : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    rw [hden, div_eq_iff (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    apply Complex.ext <;> norm_num
  have hres_repaired : r - (cRepaired • d + star cRepaired • conjVec d) = 0 := by
    ext l
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjVec_apply,
      PiLp.zero_apply, hr_val l, hd_val l, hcRepaired]
    by_cases h0 : l.val = 0
    · simp only [h0, ↓reduceIte, zero_ne_one]
      apply Complex.ext <;> norm_num
    · by_cases h1 : l.val = 1
      · simp only [h1, ↓reduceIte, one_ne_zero]
        apply Complex.ext <;> norm_num
      · simp [h0, h1]
  have hres_printed_norm : ‖r - (cPrinted • d + star cPrinted • conjVec d)‖ ^ 2 = 6 := by
    set v := r - (cPrinted • d + star cPrinted • conjVec d)
    have hv_apply : ∀ l : Fin 8, v.ofLp l =
        r.ofLp l - (cPrinted * d.ofLp l + star cPrinted * star (d.ofLp l)) := by
      intro l
      simp [v, conjVec_apply]
    have hv0_eq : v.ofLp 0 = -((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
      rw [hv_apply 0, hr_val 0, hd_val 0, hcPrinted]
      simp only [Fin.val_zero, ↓reduceIte, zero_ne_one]
      have hstar0 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hstar1 : star (1 - 2 * Complex.I) = 1 + 2 * Complex.I := by
        apply Complex.ext <;> norm_num
      rw [hstar0, hstar1]
      ring
    have hv1_eq : v.ofLp 1 = -2 := by
      rw [hv_apply 1, hr_val 1, hd_val 1, hcPrinted]
      simp only [Fin.val_one, ↓reduceIte, one_ne_zero]
      apply Complex.ext <;> norm_num
    have hv_ge2 : ∀ l : Fin 8, 2 ≤ l.val → v.ofLp l = 0 := by
      intro l hl
      have h0 : l.val ≠ 0 := by omega
      have h1 : l.val ≠ 1 := by omega
      rw [hv_apply l, hr_val l, hd_val l]
      simp [h0, h1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight,
      hv0_eq, hv1_eq, hv_ge2 2 (by decide), hv_ge2 3 (by decide), hv_ge2 4 (by decide),
      hv_ge2 5 (by decide), hv_ge2 6 (by decide), hv_ge2 7 (by decide)]
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹), norm_zero]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2]
    nlinarith [hsqrt2_sq]
  have hres_printed_nonorth :
      ⟪d, r - (cPrinted • d + star cPrinted • conjVec d)⟫_ℂ ≠ 0 := by
    intro horth
    have h0 : ⟪d, cPrinted • d + star cPrinted • conjVec d⟫_ℂ = ⟪d, r⟫_ℂ := by
      have := sub_eq_zero.mp (by rwa [inner_sub_right] at horth)
      exact this.symm
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      show ⟪d, d⟫_ℂ = 1 by rw [inner_self_eq_norm_sq_to_K, hd_norm]; simp,
      mul_one, h_d_conjd, h_dr, hcPrinted] at h0
    have him := congr_arg Complex.im h0
    norm_num at him
  have henergy : conjPairEnergyDecrease d cRepaired = 1 := by
    rw [conjPairEnergyDecrease_def, h_conjd_d, hcRepaired]
    norm_num
  exact ⟨hd_norm, hr_real, hnd, hcPrinted, hres_printed_nonorth, hres_printed_norm,
    hr_norm_sq, hcRepaired, hres_repaired, henergy⟩

/-! ### Counterexample 4: Tournament Tree Update Bound (`sec:max`, `main.tex:1092-1093`) -/

/-- Counterexample to the `Q + d` worst-case bottom-up update comparison bound stated in
Section 5.1 (`main.tex`, lines 1092–1093): for depth `d = 3` (as in `fig:ttree`), modifying `Q = 2`
consecutive leaves straddling a subtree boundary (`a = 7`, leaves `7` and `8`) touches `2` nodes
at each of the `3` levels, requiring `6 > 2 + 3` comparisons. -/
theorem erratum_tournament_update_bound :
    tournamentUpdateCost 3 7 2 = 6 ∧ 2 + 3 < tournamentUpdateCost 3 7 2 := by
  have h : tournamentUpdateCost 3 7 2 = 6 := by
    rw [tournamentUpdateCost_def]
    decide
  exact ⟨h, by omega⟩

end ErrataCounterexamples

end

end Papers.arxiv_2202_12380
