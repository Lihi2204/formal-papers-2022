module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13159.SRWADisproofHelpers

/-!
# Refutations of Finite-Case and Combined Expected-Runtime Claims

Standard-Lean-axiom disproofs of the finite-case and combined expected-runtime claims in
Section 4.3 and Appendix A (`eq:FirstIntroQ`, `sec:CaseSk0`, `recap:Finite`,
`recap:FiniteCaseDone`, `recap:expectation_distribution`), together with the direct
`Sel(c + 1) = 1` form of `ex:SelectFalsifyBeob`.

## Main declarations

- `srwaPathLaw_cond_selInd_walkAt_eq_zero`: `ex:SelectFalsifyBeob` conditional probability zero
  when `evalCNF L β = true`.
- `eqFirstIntroQ_disproof`: refutation of `eq:FirstIntroQ` (and `sec:CaseSc1`).
- `caseSk0_disproof`: refutation of `sec:CaseSk0`.
- `recapFinite_disproof`: refutation of `recap:Finite` (Appendix A.3).
- `recapFiniteCaseDone_disproof`: refutation of `recap:FiniteCaseDone` (both exact equality and
  equality up to a constant scaling map `Φ`).
- `recapExpectationDistribution_disproof`: refutation of `recap:expectation_distribution` (both
  exact equality and affine `a · RHS + b` scaling, since `LHS < ⊤` while `RHS = ⊤`).

## Source correspondence

`main.tex`: `\label{ex:SelectFalsifyBeob}`,
`\label{eq:FirstIntroQ}`, `\label{sec:CaseSk0}`, `\label{recap:Finite}`,
`\label{recap:FiniteCaseDone}`, `\label{recap:expectation_distribution}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section FiniteCaseDisproofs

private abbrev F0 : CNFFormula 2 := exampleBaseFormula
private abbrev L1 : CNFFormula 2 := witnessLy
private abbrev L2 : CNFFormula 2 := witnessLxy
private abbrev L0 : CNFFormula 2 := witnessLempty
private abbrev G1 : CNFFormula 2 := F0 ∪ L1
private abbrev G2 : CNFFormula 2 := F0 ∪ L2
private abbrev U0 : CNFFormula 2 := unitElimFormula
private abbrev U1 : CNFFormula 2 := U0 ∪ L1
private abbrev cl00 : Clause 2 := {⟨0, true⟩, ⟨1, true⟩}
private abbrev cl10 : Clause 2 := {⟨0, false⟩, ⟨1, true⟩}
private abbrev cl01 : Clause 2 := {⟨0, true⟩, ⟨1, false⟩}
private abbrev cly : Clause 2 := {⟨1, true⟩}

lemma hU0_sat : SatisfiableCNF unitElimFormula :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma hEnt_U0_L1 : EntailsSet unitElimFormula witnessLy :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma hEnt_U0_L0 : EntailsSet unitElimFormula witnessLempty :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma hU1_sat : SatisfiableCNF U1 := satisfiableCNF_union_of_entailsSet hU0_sat hEnt_U0_L1

private lemma evalCNF_G2_FF : evalCNF G2 assignFF = false := by
  rw [evalCNF_union, evalCNF_F0_FF]; rfl
private lemma evalCNF_U1_FF : evalCNF U1 assignFF = false := by
  rw [evalCNF_union]; dsimp only [U0, L1]
  rw [evalCNF_apply, evalCNF_apply, unitElimFormula_def, witnessLy_def, assignFF_def]; decide

/-- Direct `Sel(c + 1) = 1` statement of `ex:SelectFalsifyBeob`: whenever `evalCNF L β = true`,
the probability of being at `β` after `c` flips given `A(α)` and `Sel(c + 1) = 1` is `0`. -/
theorem srwaPathLaw_cond_selInd_walkAt_eq_zero {n : ℕ} {F L : CNFFormula n}
    (hFL : SatisfiableCNF (F ∪ L)) (α β : Fin n → Bool) (c : ℕ) (hβ : evalCNF L β = true) :
    (srwaPathLaw (F ∪ L) hFL α)[walkAtEvent c β | {p | selInd L (c + 1) p = 1}] = 0 := by
  rw [ProbabilityTheory.cond_apply (measurableSet_selInd_eq L (c + 1) 1)]
  have h0 : srwaPathLaw (F ∪ L) hFL α ({p | selInd L (c + 1) p = 1} ∩ walkAtEvent c β) = 0 := by
    rw [srwaPathLaw_def]
    refine measure_mono_null ?_
      (ae_iff.mp (ae_srwa_chosen_some_mem_unsat hFL (srwaInitLaw α)))
    rintro ω ⟨hsel, hwa⟩ hω
    rw [Set.mem_ofPred_eq, selInd_apply] at hsel
    have hex : ∃ K ∈ L, (ω (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
    rcases hex with ⟨K, hKL, hch⟩
    have huns := hω c K hch; rw [mem_walkAtEvent_iff.mp hwa, mem_unsatClauses_iff] at huns
    exact absurd (evalCNF_eq_true_iff.mp hβ K hKL) (by simp [huns.2])
  rw [h0, mul_zero]

private lemma firstSel_term_ge {n : ℕ} (F L : CNFFormula n) (hF : SatisfiableCNF F)
    (hEnt : EntailsSet F L) (α β : Fin n → Bool) (c : ℕ) (x : Fin n)
    (hpos : srwaPathLaw (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) α
      (firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x) ≠ 0) :
    srwaPathLaw (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) α
        (firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x) *
      ((c + 1 : ℝ≥0∞) +
        srwaER (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) (flipVar β x)) ≤
      probLCond F hF (fun _ : Unit ↦ L) (fun _ ↦ hEnt) (fun L' ↦ firstSelEvent L' c)
          (fun _ ↦ initEvent α) () *
        ERLCond F hF (fun _ : Unit ↦ L) (fun _ ↦ hEnt)
          (fun L' ↦ initEvent α ∩ firstSelEvent L' c) () := by
  let hFL := satisfiableCNF_union_of_entailsSet hF hEnt
  let μ := srwaPathLaw (F ∪ L) hFL α
  let E := firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x
  have hsub : E ⊆ firstSelEvent L c := Set.inter_subset_left.trans Set.inter_subset_left
  have hpos_fs : μ (firstSelEvent L c) ≠ 0 := fun h0 ↦
    hpos (le_antisymm ((measure_mono hsub).trans h0.le) zero_le)
  simp only [probLCond_apply, ERLCond_apply, srwaERCond_apply]
  rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) (measurableSet_firstSelEvent L c),
    srwaUniformPathLaw_cond_initEvent]
  change μ E * ((c + 1 : ℝ≥0∞) + srwaER (F ∪ L) hFL (flipVar β x)) ≤
    μ (firstSelEvent L c) * ∫⁻ ω, srwaFlipsReal (F ∪ L) ω ∂(μ[|firstSelEvent L c])
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hpos_fs (measure_ne_top _ _), one_mul]
  have hcondE : μ E * ((c + 1 : ℝ≥0∞) + srwaER (F ∪ L) hFL (flipVar β x)) =
      ∫⁻ ω in E, srwaFlipsReal (F ∪ L) ω ∂μ := by
    rw [← srwaERCond_firstSel_walkAt_flipAt F L hFL α β c x hpos,
      ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), one_mul]
  exact hcondE ▸ lintegral_mono_set hsub

private lemma selInd_eq_one_of_mem {n : ℕ} {L : CNFFormula n} {t : ℕ} {p : ℕ → SRWAState n}
    {K : Clause n} (hKL : K ∈ L) (hch : (p t).chosen = some K) : selInd L t p = 1 := by
  rw [selInd_apply, ite_eq_left_iff]; intro nh; exact absurd ⟨K, hKL, hch⟩ nh

private lemma selInd_eq_zero_of_eq_some {n : ℕ} {L : CNFFormula n} {t : ℕ}
    {p : ℕ → SRWAState n} {K : Clause n} (hKL : K ∉ L) (hch : (p t).chosen = some K) :
    selInd L t p = 0 := by
  rw [selInd_apply, ite_eq_right_iff]; rintro ⟨K', hK', hch'⟩
  exact False.elim (hKL (Option.some.inj (hch'.symm.trans hch) ▸ hK'))

private lemma srwaPathLaw_congr {n : ℕ} {G₁ G₂ : CNFFormula n} (h : G₁ = G₂)
    (hG₁ : SatisfiableCNF G₁) (hG₂ : SatisfiableCNF G₂) (α : Fin n → Bool) :
    srwaPathLaw G₁ hG₁ α = srwaPathLaw G₂ hG₂ α := by subst h; rfl

private lemma mcLaw_step_event_ge {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G)
    (s₀ : SRWAState n) (hunsat : evalCNF G s₀.assign = false) {K : Clause n}
    (hK : K ∈ unsatClauses G s₀.assign) {u : Literal n} (hu : u ∈ K)
    {E : Set (ℕ → SRWAState n)} (hE : MeasurableSet E) :
    ((unsatClauses G s₀.assign).card : ℝ≥0∞)⁻¹ * (K.card : ℝ≥0∞)⁻¹ *
      mcLaw G hG ⟨flipVar s₀.assign u.var, some K⟩ (consPath s₀ ⁻¹' E) ≤ mcLaw G hG s₀ E := by
  rw [mcLaw_unfold_evalCNF_false G hG hunsat hE, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let g : Clause n → Literal n → ℝ≥0∞ := fun K' u' ↦
    mcLaw G hG ⟨flipVar s₀.assign u'.var, some K'⟩ (consPath s₀ ⁻¹' E)
  let φ : Clause n → ℝ≥0∞ := fun K' ↦ (K'.card : ℝ≥0∞)⁻¹ * ∑ u' ∈ K', g K' u'
  have h1 : (K.card : ℝ≥0∞)⁻¹ * g K u ≤ φ K :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := g K) (fun _ _ ↦ zero_le) hu) zero_le
  have h2 : φ K ≤ ∑ K' ∈ unsatClauses G s₀.assign, φ K' :=
    Finset.single_le_sum (f := φ) (fun _ _ ↦ zero_le) hK
  exact h1.trans h2

private lemma inv2_mul_inv2 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private lemma mcLaw_dirac_eval_zero_eq_one {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G)
    (s₀ : SRWAState n) : mcLaw G hG s₀ {p | p 0 = s₀} = 1 := by
  have hm : MeasurableSet {p : ℕ → SRWAState n | p 0 = s₀} :=
    (measurableSet_singleton s₀).preimage (measurable_evalState 0)
  by_cases hsat : evalCNF G s₀.assign = true
  · rw [mcLaw_evalCNF_true G hG hsat, Measure.dirac_apply' _ hm,
      Set.indicator_of_mem (show (consPath s₀ fun _ ↦ ⟨s₀.assign, none⟩) 0 = s₀ from
        consPath_zero _ _)]
    rfl
  · have hunsat : evalCNF G s₀.assign = false := Bool.eq_false_iff.mpr hsat
    rw [mcLaw_unfold_evalCNF_false G hG hunsat hm]
    have hpre : consPath s₀ ⁻¹' {p : ℕ → SRWAState n | p 0 = s₀} = Set.univ := by ext p'; simp
    simp_rw [hpre, mcLaw_chosen_congr G hG _ _ MeasurableSet.univ indepChosenZero_univ,
      ← mcLaw_init, measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hK_mul : ∀ K ∈ unsatClauses G s₀.assign,
        (K.card : ℝ≥0∞)⁻¹ * (K.card : ℝ≥0∞) = 1 := fun K hK ↦
      ENNReal.inv_mul_cancel
        (Nat.cast_ne_zero.mpr (clauseNonempty_of_mem_unsatClauses hG hK).card_ne_zero)
        (ENNReal.natCast_ne_top _)
    rw [Finset.sum_congr rfl hK_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr
        ((evalCNF_eq_false_iff_unsatClauses_nonempty G s₀.assign).mp hunsat).card_ne_zero)
      (ENNReal.natCast_ne_top _)

private lemma G1_er_vals :
    srwaER G1 hG1_sat assignTT = 0 ∧ srwaER G1 hG1_sat assignTF = 17 / 9 ∧
    srwaER G1 hG1_sat assignFT = 25 / 9 ∧ srwaER G1 hG1_sat assignFF = 32 / 9 := by
  have hTT : srwaER G1 hG1_sat assignTT = 0 :=
    srwaER_eq_zero_of_evalCNF_true G1 hG1_sat evalCNF_G1_TT
  have hnt : ∀ β, srwaER G1 hG1_sat β ≠ ⊤ := fun β ↦ by
    rw [srwaER_apply]; exact (srwaPathLaw_expectedFlips_lt_top G1 hG1_sat β).ne
  have h1 := hnt assignTF; have h2 := hnt assignFT; have h3 := hnt assignFF
  have hTF_eq : srwaER G1 hG1_sat assignTF = 1 + 4⁻¹ * srwaER G1 hG1_sat assignFF := by
    rw [srwaER_apply, srwaPathLaw_expectedFlips_bellman G1 hG1_sat evalCNF_G1_TF,
      unsatClauses_G1_TF, Finset.card_pair (by decide : cl10 ≠ cly),
      Finset.sum_pair (by decide : cl10 ≠ cly), show cl10.card = 2 from by decide,
      show cly.card = 1 from by decide,
      Finset.sum_pair (by decide : (⟨0, false⟩ : Literal 2) ≠ ⟨1, true⟩), Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, ← srwaER_apply, flipVar_TF_0,
      flipVar_TF_1, hTT, add_zero, ← mul_assoc, inv2_mul_inv2]
  have hFT_eq : srwaER G1 hG1_sat assignFT = 1 + 2⁻¹ * srwaER G1 hG1_sat assignFF := by
    rw [srwaER_apply, srwaPathLaw_expectedFlips_bellman G1 hG1_sat evalCNF_G1_FT,
      unsatClauses_G1_FT, Finset.card_singleton, Finset.sum_singleton,
      show cl01.card = 2 from by decide,
      Finset.sum_pair (by decide : (⟨0, true⟩ : Literal 2) ≠ ⟨1, false⟩)]
    simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, ← srwaER_apply, flipVar_FT_0,
      flipVar_FT_1, hTT, zero_add]
  have hFF_eq : srwaER G1 hG1_sat assignFF = 1 + 2⁻¹ * (2⁻¹ *
      (srwaER G1 hG1_sat assignTF + srwaER G1 hG1_sat assignFT) + srwaER G1 hG1_sat assignFT) := by
    rw [srwaER_apply, srwaPathLaw_expectedFlips_bellman G1 hG1_sat evalCNF_G1_FF,
      unsatClauses_G1_FF, Finset.card_pair (by decide : cl00 ≠ cly),
      Finset.sum_pair (by decide : cl00 ≠ cly), show cl00.card = 2 from by decide,
      show cly.card = 1 from by decide,
      Finset.sum_pair (by decide : (⟨0, true⟩ : Literal 2) ≠ ⟨1, true⟩), Finset.sum_singleton]
    simp only [Nat.cast_ofNat, Nat.cast_one, inv_one, one_mul, ← srwaER_apply, flipVar_FF_0,
      flipVar_FF_1]
  have hr1 : (srwaER G1 hG1_sat assignTF).toReal = 1 + 4⁻¹ * (srwaER G1 hG1_sat assignFF).toReal :=
    by have h := congrArg ENNReal.toReal hTF_eq
       rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul] at h
       simpa only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using h
  have hr2 : (srwaER G1 hG1_sat assignFT).toReal = 1 + 2⁻¹ * (srwaER G1 hG1_sat assignFF).toReal :=
    by have h := congrArg ENNReal.toReal hFT_eq
       rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul] at h
       simpa only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using h
  have hr3 : (srwaER G1 hG1_sat assignFF).toReal = 1 + 2⁻¹ * (2⁻¹ *
      ((srwaER G1 hG1_sat assignTF).toReal + (srwaER G1 hG1_sat assignFT).toReal) +
        (srwaER G1 hG1_sat assignFT).toReal) := by
    have h := congrArg ENNReal.toReal hFF_eq
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    simpa only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using h
  refine ⟨hTT, enn_eq (ha := h1) (hb := by finiteness) ?_,
    enn_eq (ha := h2) (hb := by finiteness) ?_, enn_eq (ha := h3) (hb := by finiteness) ?_⟩ <;>
    · simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; linarith

private lemma ae_parity_G1_TF :
    ∀ᵐ ω ∂(srwaPathLaw G1 hG1_sat assignTF), ∀ t : ℕ,
      (Even t → (ω t).assign ≠ assignFF) ∧
      (Odd t → (ω t).assign ≠ assignTF ∧ (ω t).assign ≠ assignFT) := by
  have heq : ∀ β : Fin 2 → Bool, evalCNF G1 β = true ↔ β = assignTT := fun β ↦ by
    rcases fin2_assign_cases β with rfl | rfl | rfl | rfl <;>
      simp [evalCNF_G1_TT, evalCNF_G1_TF, evalCNF_G1_FT, evalCNF_G1_FF, ne_TT_TF.symm,
        ne_TT_FT.symm, ne_TT_FF.symm]
  have fin2_or : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rw [srwaPathLaw_def, srwaInitLaw_def]
  filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (srwaKernel G1 hG1_sat)
    ⟨assignTF, none⟩, ae_srwa_step_support hG1_sat (Measure.dirac ⟨assignTF, none⟩)]
    with ω h0 hstep
  have hinv : ∀ t : ℕ,
      (Even t → (ω t).assign = assignTT ∨ (ω t).assign = assignTF ∨ (ω t).assign = assignFT) ∧
      (Odd t → (ω t).assign = assignTT ∨ (ω t).assign = assignFF) := by
    intro t; induction t with
    | zero => exact ⟨fun _ ↦ Or.inr (Or.inl (congrArg SRWAState.assign h0)), fun h ↦ by simp at h⟩
    | succ t ih =>
      have ht := hstep t
      have hsat_step : (ω t).assign = assignTT → (ω (t + 1)).assign = assignTT := fun hTT ↦ by
        rw [ite_eq_left_iff.mpr fun nh ↦ (nh ((heq _).mpr hTT)).elim] at ht
        exact (congrArg SRWAState.assign ht).trans hTT
      have hunsat_step : ∀ {β}, β ≠ assignTT → (ω t).assign = β →
          ∃ u : Literal 2, (ω (t + 1)).assign = flipVar β u.var := fun hne hβ ↦ by
        have hu : evalCNF G1 (ω t).assign = false :=
          Bool.eq_false_iff.mpr fun h ↦ hne (hβ ▸ (heq _).mp h)
        rw [ite_eq_right_iff.mpr fun hh ↦ by simp [hu] at hh] at ht
        rcases ht with ⟨_, _, u, _, h'⟩
        exact ⟨u, (congrArg SRWAState.assign h').trans (hβ ▸ rfl)⟩
      constructor
      · intro hte
        rcases ih.2 ((Nat.even_or_odd t).resolve_left (Nat.even_add_one.mp hte)) with hTT | hFF
        · exact Or.inl (hsat_step hTT)
        · obtain ⟨u, hu⟩ := hunsat_step ne_TT_FF.symm hFF
          rcases fin2_or u.var with hv | hv <;> rw [hv] at hu <;>
            simp [flipVar_FF_0, flipVar_FF_1] at hu <;> simp [hu]
      · intro hto
        rcases ih.1 ((Nat.even_or_odd t).resolve_right (Nat.odd_add_one.mp hto))
            with hTT | hTF | hFT
        · exact Or.inl (hsat_step hTT)
        · obtain ⟨u, hu⟩ := hunsat_step ne_TT_TF.symm hTF
          rcases fin2_or u.var with hv | hv <;> rw [hv] at hu <;>
            simp [flipVar_TF_0, flipVar_TF_1] at hu <;> simp [hu]
        · obtain ⟨u, hu⟩ := hunsat_step ne_TT_FT.symm hFT
          rcases fin2_or u.var with hv | hv <;> rw [hv] at hu <;>
            simp [flipVar_FT_0, flipVar_FT_1] at hu <;> simp [hu]
  intro t; refine ⟨fun hte ↦ ?_, fun hto ↦ ?_⟩
  · rcases (hinv t).1 hte with h | h | h <;> rw [h]; exacts [ne_TT_FF, ne_TF_FF, ne_FT_FF]
  · rcases (hinv t).2 hto with h | h <;> rw [h]
    exacts [⟨ne_TT_TF, ne_TT_FT⟩, ⟨ne_TF_FF.symm, ne_FT_FF.symm⟩]

private lemma probLCond_walkAt_zero_left {F L : CNFFormula 2} (hF : SatisfiableCNF F)
    (hEnt : EntailsSet F L) (α γ : Fin 2 → Bool) (t : ℕ)
    (E : CNFFormula 2 → Set (ℕ → SRWAState 2))
    (h0 : srwaPathLaw (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) α
      (walkAtEvent t γ) = 0) :
    probLCond F hF (fun _ : Unit ↦ L) (fun _ ↦ hEnt) E
      (fun _ ↦ initEvent α ∩ walkAtEvent t γ) () = 0 := by
  rw [probLCond_init_eq F hF (fun _ ↦ L) (fun _ ↦ hEnt) α _ _ () (measurableSet_walkAtEvent t γ),
    ← mcLaw_init]
  exact cond_eq_zero_of_inter_eq_zero _ (measurableSet_walkAtEvent t γ)
    (le_antisymm ((measure_mono Set.inter_subset_left).trans h0.le) zero_le)

private lemma probLCond_walkAt_zero_right {F L : CNFFormula 2} (hF : SatisfiableCNF F)
    (hEnt : EntailsSet F L) (α γ : Fin 2 → Bool) (t : ℕ)
    (B : CNFFormula 2 → Set (ℕ → SRWAState 2)) (hBm : MeasurableSet (B L))
    (h0 : srwaPathLaw (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) α
      (walkAtEvent t γ) = 0) :
    probLCond F hF (fun _ : Unit ↦ L) (fun _ ↦ hEnt) (fun _ ↦ walkAtEvent t γ)
      (fun L' ↦ initEvent α ∩ B L') () = 0 := by
  rw [probLCond_init_eq F hF (fun _ ↦ L) (fun _ ↦ hEnt) α _ _ () hBm, ← mcLaw_init]
  exact cond_eq_zero_of_inter_eq_zero _ hBm
    (le_antisymm ((measure_mono Set.inter_subset_right).trans h0.le) zero_le)

private lemma firstSel_zero_cly_ge (F : CNFFormula 2) (hF : SatisfiableCNF F)
    (hEnt : EntailsSet F L1) (α : Fin 2 → Bool) (hunsat : evalCNF (F ∪ L1) α = false)
    (hcly : cly ∈ unsatClauses (F ∪ L1) α) :
    ((unsatClauses (F ∪ L1) α).card : ℝ≥0∞)⁻¹ ≤
      srwaPathLaw (F ∪ L1) (satisfiableCNF_union_of_entailsSet hF hEnt) α
        (firstSelEvent L1 0 ∩ walkAtEvent 0 α ∩ flipAtEvent 0 α 1) := by
  let hFL := satisfiableCNF_union_of_entailsSet hF hEnt
  let S : Set (ℕ → SRWAState 2) := {ω | ω 0 = ⟨α, none⟩ ∧ ω 1 = ⟨flipVar α 1, some cly⟩}
  have hclyL1 : cly ∈ L1 := by dsimp only [L1]; rw [witnessLy_def]; decide
  have hsub : S ⊆ firstSelEvent L1 0 ∩ walkAtEvent 0 α ∩ flipAtEvent 0 α 1 := fun ω ⟨h0, h1⟩ ↦
    ⟨⟨mem_firstSelEvent_iff.mpr ⟨selInd_eq_one_of_mem hclyL1 (congrArg SRWAState.chosen h1),
        fun j hj ↦ by simp at hj⟩, mem_walkAtEvent_iff.mpr (congrArg SRWAState.assign h0)⟩,
      mem_flipAtEvent_iff.mpr ⟨congrArg SRWAState.assign h0, congrArg SRWAState.assign h1⟩⟩
  have hmS : MeasurableSet S :=
    ((measurableSet_singleton _).preimage (measurable_evalState 0)).inter
      ((measurableSet_singleton _).preimage (measurable_evalState 1))
  have hstep := mcLaw_step_event_ge (F ∪ L1) hFL ⟨α, none⟩ hunsat hcly
    (by decide : (⟨1, true⟩ : Literal 2) ∈ cly) hmS
  have hpre : consPath (⟨α, none⟩ : SRWAState 2) ⁻¹' S =
      {ω' | ω' 0 = ⟨flipVar α 1, some cly⟩} := by ext ω'; simp [S]
  rw [show cly.card = 1 from by decide, show (⟨1, true⟩ : Literal 2).var = 1 from rfl,
    ← mcLaw_init, hpre, mcLaw_dirac_eval_zero_eq_one] at hstep
  simp only [Nat.cast_one, inv_one, mul_one] at hstep
  exact hstep.trans (measure_mono hsub)

private lemma f0_L2_FF_vals :
    srwaUniformPathLaw G2 hG2_sat
        (initEvent assignFF ∩ walkAtEvent 0 assignFF ∩ noSelUpTo L2 0) = 4⁻¹ ∧
      paperR F0 hF0_sat (fun _ : Unit ↦ L2) (fun _ ↦ hEnt_F0_Lxy) assignFF 0 assignFF () =
        2 / 3 ∧
      paperQ F0 hF0_sat (fun _ : Unit ↦ L2) (fun _ ↦ hEnt_F0_Lxy) assignFF 1 assignFF () =
        1 / 3 := by
  have hcond : srwaUniformPathLaw G2 hG2_sat
      (initEvent assignFF ∩ walkAtEvent 0 assignFF ∩ noSelUpTo L2 0) = 4⁻¹ := by
    rw [noSelUpTo_zero, Set.inter_univ, show initEvent assignFF ∩ walkAtEvent 0 assignFF =
        initEvent assignFF by ext p; simp, srwaUniformPathLaw_initEvent]
    norm_num
  have hwalk0 : srwaPathLaw G2 hG2_sat assignFF (walkAtEvent 0 assignFF) = 1 := by
    rw [srwaPathLaw_walkAt_zero]; simp
  have hcardL2 : (unsatClauses L2 assignFF).card = 2 := by
    dsimp only [L2]; rw [unsatClauses_def, witnessLxy_def, assignFF_def]; decide
  have hcardG2 : (unsatClauses G2 assignFF).card = 3 := by
    dsimp only [G2, F0, L2]; rw [unsatClauses_def, exampleBaseFormula_def, witnessLxy_def,
      assignFF_def]; decide
  have hR := paperR_eq_div F0 L2 hF0_sat hEnt_F0_Lxy hDisj_F0_Lxy assignFF assignFF evalCNF_G2_FF 0
    (by simp [hwalk0])
  rw [hcardL2, hcardG2] at hR
  have hQ := paperQ_eq_div F0 L2 hF0_sat hEnt_F0_Lxy hDisj_F0_Lxy assignFF assignFF evalCNF_G2_FF
    le_rfl (by simp [hwalk0])
  rw [unsatClauses_F0_FF, Finset.card_singleton, hcardG2] at hQ
  exact ⟨hcond, by simpa using hR, by simpa using hQ⟩

/-- Disproof of `eq:FirstIntroQ`: `P_L[Sel(1) = 1 | From_α To_α In_0, A(α)] = 2 / 3 ≠ 1 / 3 = Q`. -/
theorem eqFirstIntroQ_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLxy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.1
    let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ())
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLxy) hFL
        (initEvent assignFF ∩ walkAtEvent 0 assignFF ∩
          ⋂ j ∈ Finset.Icc 1 0, {p | selInd witnessLxy j p = 0}) ≠ 0 ∧
      probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLxy) hEnt
          (fun L ↦ {p | selInd L 1 p = 1})
          (fun L ↦ initEvent assignFF ∩ walkAtEvent 0 assignFF ∩
            ⋂ j ∈ Finset.Icc 1 0, {p | selInd L j p = 0}) () ≠
        probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLxy) hEnt
          (fun L ↦ {p | selInd L 1 p = 0})
          (fun _ ↦ initEvent assignFF ∩ walkAtEvent 0 assignFF) () := by
  refine ⟨?_, ?_⟩
  · rw [← noSelUpTo_def]
    change srwaUniformPathLaw G2 hG2_sat
      (initEvent assignFF ∩ walkAtEvent 0 assignFF ∩ noSelUpTo L2 0) ≠ 0
    rw [f0_L2_FF_vals.1]; norm_num
  · simp_rw [← noSelUpTo_def, noSelUpTo_zero, Set.inter_univ]
    rw [← paperR_apply, ← paperQ_apply, f0_L2_FF_vals.2.1, f0_L2_FF_vals.2.2]
    intro h; have h' := congrArg ENNReal.toReal h; simp [ENNReal.toReal_div] at h'; norm_num at h'

/-- Disproof of `sec:CaseSk0`: `P_L[Sel(1) = 0 | From_α To_α In_0, A(α)] = 1 / 3 ≠ 2 / 3 = R`. -/
theorem caseSk0_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLxy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.1
    let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ())
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLxy) hFL
        (initEvent assignFF ∩ walkAtEvent (1 - 1) assignFF ∩
          ⋂ j ∈ Finset.Icc 1 (1 - 1), {p | selInd witnessLxy j p = 0}) ≠ 0 ∧
      probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLxy) hEnt
          (fun L ↦ {p | selInd L 1 p = 0})
          (fun L ↦ initEvent assignFF ∩ walkAtEvent (1 - 1) assignFF ∩
            ⋂ j ∈ Finset.Icc 1 (1 - 1), {p | selInd L j p = 0}) () ≠
        probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLxy) hEnt
          (fun L ↦ {p | selInd L 1 p = 1})
          (fun _ ↦ initEvent assignFF ∩ walkAtEvent 0 assignFF) () := by
  refine ⟨eqFirstIntroQ_disproof.1, ?_⟩
  simp_rw [← noSelUpTo_def, Nat.sub_self, noSelUpTo_zero, Set.inter_univ]
  rw [← paperQ_apply, ← paperR_apply, f0_L2_FF_vals.2.2, f0_L2_FF_vals.2.1]
  intro h; have h' := congrArg ENNReal.toReal h; simp [ENNReal.toReal_div] at h'; norm_num at h'

/-- Disproof of `recap:Finite` (Appendix A.3): `ER_L(A(α)) = 17 / 9 > 43 / 24 ≥ recapFiniteRHS`. -/
theorem recapFinite_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.1
    let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ())
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLy) hFL (initEvent assignTF) ≠ 0 ∧
      ERLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun _ ↦ initEvent assignTF) () ≠
        recapFiniteRHS exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt assignTF () := by
  have hinit_pos : srwaUniformPathLaw G1 hG1_sat (initEvent assignTF) ≠ 0 := by
    rw [srwaUniformPathLaw_initEvent]; simp
  have hcly : cly ∈ unsatClauses G1 assignTF := by
    rw [unsatClauses_G1_TF]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcl10 : cl10 ∈ unsatClauses G1 assignTF := by
    rw [unsatClauses_G1_TF]; exact Finset.mem_insert_self _ _
  have hcly_ff : cly ∈ unsatClauses G1 assignFF := by
    rw [unsatClauses_G1_FF]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hu1_cly : (⟨1, true⟩ : Literal 2) ∈ cly := by decide
  have hu0_cl10 : (⟨0, false⟩ : Literal 2) ∈ cl10 := by decide
  have hclyL1 : cly ∈ L1 := by change cly ∈ witnessLy; rw [witnessLy_def]; decide
  have hcl10L1 : cl10 ∉ L1 := by change cl10 ∉ witnessLy; rw [witnessLy_def]; decide
  let E0 := firstSelEvent L1 0 ∩ walkAtEvent 0 assignTF ∩ flipAtEvent 0 assignTF 1
  have hE0_ge : 2⁻¹ ≤ srwaPathLaw G1 hG1_sat assignTF E0 := by
    have hge := firstSel_zero_cly_ge F0 hF0_sat hEnt_F0_Ly assignTF evalCNF_G1_TF hcly
    rwa [unsatClauses_G1_TF, Finset.card_pair (by decide : cl10 ≠ cly), Nat.cast_ofNat] at hge
  let E1 := firstSelEvent L1 1 ∩ walkAtEvent 1 assignFF ∩ flipAtEvent 1 assignFF 1
  have hS1_sub :
      {ω : ℕ → SRWAState 2 | ω 1 = ⟨assignFF, some cl10⟩ ∧ ω 2 = ⟨assignFT, some cly⟩} ⊆
        E1 := fun ω ⟨h1, h2⟩ ↦
    ⟨⟨mem_firstSelEvent_iff.mpr ⟨selInd_eq_one_of_mem hclyL1 (congrArg SRWAState.chosen h2),
        fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j = 1 by omega]
                      exact selInd_eq_zero_of_eq_some hcl10L1 (congrArg SRWAState.chosen h1)⟩,
      mem_walkAtEvent_iff.mpr (congrArg SRWAState.assign h1)⟩,
      mem_flipAtEvent_iff.mpr ⟨congrArg SRWAState.assign h1,
        (congrArg SRWAState.assign h2).trans flipVar_FF_1.symm⟩⟩
  have hE1_ge : 8⁻¹ ≤ srwaPathLaw G1 hG1_sat assignTF E1 := by
    have hmS1 : MeasurableSet {ω : ℕ → SRWAState 2 |
        ω 1 = ⟨assignFF, some cl10⟩ ∧ ω 2 = ⟨assignFT, some cly⟩} :=
      ((measurableSet_singleton _).preimage (measurable_evalState 1)).inter
        ((measurableSet_singleton _).preimage (measurable_evalState 2))
    have hmT1 : MeasurableSet {ω' : ℕ → SRWAState 2 |
        ω' 0 = ⟨assignFF, some cl10⟩ ∧ ω' 1 = ⟨assignFT, some cly⟩} :=
      ((measurableSet_singleton _).preimage (measurable_evalState 0)).inter
        ((measurableSet_singleton _).preimage (measurable_evalState 1))
    have hstep1 :=
      mcLaw_step_event_ge G1 hG1_sat ⟨assignTF, none⟩ evalCNF_G1_TF hcl10 hu0_cl10 hmS1
    have hstep2 :=
      mcLaw_step_event_ge G1 hG1_sat ⟨assignFF, some cl10⟩ evalCNF_G1_FF hcly_ff hu1_cly hmT1
    rw [unsatClauses_G1_FF, Finset.card_pair (by decide : cl00 ≠ cly),
      show cly.card = 1 from by decide, show (⟨1, true⟩ : Literal 2).var = 1 from rfl,
      flipVar_FF_1, show consPath (⟨assignFF, some cl10⟩ : SRWAState 2) ⁻¹'
        {ω' | ω' 0 = ⟨assignFF, some cl10⟩ ∧ ω' 1 = ⟨assignFT, some cly⟩} =
        {ω'' | ω'' 0 = ⟨assignFT, some cly⟩} by ext ω''; simp,
      mcLaw_dirac_eval_zero_eq_one] at hstep2
    simp only [Nat.cast_ofNat, Nat.cast_one, inv_one, mul_one] at hstep2
    rw [unsatClauses_G1_TF, Finset.card_pair (by decide : cl10 ≠ cly),
      show cl10.card = 2 from by decide, show (⟨0, false⟩ : Literal 2).var = 0 from rfl,
      flipVar_TF_0, ← mcLaw_init, show consPath (⟨assignTF, none⟩ : SRWAState 2) ⁻¹'
        {ω | ω 1 = ⟨assignFF, some cl10⟩ ∧ ω 2 = ⟨assignFT, some cly⟩} =
        {ω' | ω' 0 = ⟨assignFF, some cl10⟩ ∧ ω' 1 = ⟨assignFT, some cly⟩} by ext ω'; simp] at hstep1
    simp only [Nat.cast_ofNat, inv2_mul_inv2] at hstep1
    have h42 : (8 : ℝ≥0∞)⁻¹ = 4⁻¹ * 2⁻¹ := enn_eq (by simp; norm_num)
    exact (h42 ▸ (mul_le_mul_of_nonneg_left hstep2 zero_le).trans hstep1).trans
      (measure_mono hS1_sub)
  have hfin_ge : 79 / 72 ≤ finiteCaseLHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      assignTF () := by
    have hpos0 : srwaPathLaw G1 hG1_sat assignTF E0 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) hE0_ge)
    have hpos1 : srwaPathLaw G1 hG1_sat assignTF E1 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) hE1_ge)
    have ht0 := (mul_le_mul_of_nonneg_right hE0_ge zero_le).trans
      (firstSel_term_ge F0 L1 hF0_sat hEnt_F0_Ly assignTF assignTF 0 1 hpos0)
    have ht1 := (mul_le_mul_of_nonneg_right hE1_ge zero_le).trans
      (firstSel_term_ge F0 L1 hF0_sat hEnt_F0_Ly assignTF assignFF 1 1 hpos1)
    rw [flipVar_TF_1, G1_er_vals.1, Nat.cast_zero, zero_add, add_zero, mul_one] at ht0
    rw [flipVar_FF_1, G1_er_vals.2.2.1, Nat.cast_one] at ht1
    have hsum := sum_le_tsum ({0, 1} : Finset ℕ) (f := fun c : ℕ ↦
      probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) (fun L' ↦ firstSelEvent L' c)
        (fun _ ↦ initEvent assignTF) () *
      ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L' ↦ initEvent assignTF ∩ firstSelEvent L' c) ())
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
    rw [finiteCaseLHS_apply]
    refine le_trans (le_of_eq (enn_eq (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp [ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num))) ((add_le_add ht0 ht1).trans hsum)
  have hsplit := erLCond_alpha_eq_tsum_firstSel_add_neverSel F0 hF0_sat (fun _ : Unit ↦ L1)
    (fun _ ↦ hEnt_F0_Ly) assignTF ()
  rw [← finiteCaseLHS_apply] at hsplit
  have hER_TF : ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      (fun _ ↦ initEvent assignTF) () = 17 / 9 := by
    rw [ERLCond_apply, srwaERCond_initEvent]; exact G1_er_vals.2.1
  have hinf_le : probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
      ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () ≤ 19 / 24 := by
    have hnt_inf : probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
        ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () ≠ ⊤ := fun htop ↦ by
      rw [hER_TF, htop, add_top] at hsplit
      have h' := congrArg ENNReal.toReal hsplit; simp [ENNReal.toReal_div] at h'
    have hnt_fin : finiteCaseLHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        assignTF () ≠ ⊤ := fun htop ↦ by
      rw [hER_TF, htop, top_add] at hsplit
      have h' := congrArg ENNReal.toReal hsplit; simp [ENNReal.toReal_div] at h'
    refine (ENNReal.toReal_le_toReal hnt_inf (by finiteness)).mp ?_
    have h1 := congrArg ENNReal.toReal hsplit
    rw [hER_TF, ENNReal.toReal_add hnt_fin hnt_inf] at h1
    have h2 := (ENNReal.toReal_le_toReal (by finiteness) hnt_fin).mpr hfin_ge
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at h1 h2 ⊢; linarith
  have hwa0 : ∀ γ, γ ≠ assignTF → srwaPathLaw G1 hG1_sat assignTF (walkAtEvent 0 γ) = 0 :=
    fun γ hne ↦ by rw [srwaPathLaw_walkAt_zero]; simp [hne]
  have hwalk0_even_FF :
      ∀ t, Even t → srwaPathLaw G1 hG1_sat assignTF (walkAtEvent t assignFF) = 0 :=
    fun t ht ↦ by
      refine measure_mono_null ?_ (ae_iff.mp ae_parity_G1_TF)
      intro ω hω h; exact (h t).1 ht (mem_walkAtEvent_iff.mp hω)
  have hwalk0_odd_TF :
      ∀ t, Odd t → srwaPathLaw G1 hG1_sat assignTF (walkAtEvent t assignTF) = 0 :=
    fun t ht ↦ by
      refine measure_mono_null ?_ (ae_iff.mp ae_parity_G1_TF)
      intro ω hω h; exact ((h t).2 ht).1 (mem_walkAtEvent_iff.mp hω)
  have hwalk0_odd_FT :
      ∀ t, Odd t → srwaPathLaw G1 hG1_sat assignTF (walkAtEvent t assignFT) = 0 :=
    fun t ht ↦ by
      refine measure_mono_null ?_ (ae_iff.mp ae_parity_G1_TF)
      intro ω hω h; exact ((h t).2 ht).2 (mem_walkAtEvent_iff.mp hω)
  let C3 := paperC3 F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF
  let C4 := paperC4 F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF
  let R := paperR F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF
  let Q := paperQ F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF
  let P := paperP F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF
  have hsum_pos : ∀ c : ℕ, 1 ≤ c → (∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF L1 β = false),
      C3 c β () * (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false), C4 c γ () * R c γ ()) *
        (∏ k ∈ Finset.Icc 1 c,
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false), C4 c γ () * Q k γ ()) *
        ∑ x ∈ (unsatClauses L1 β).biUnion clauseVars, P c β x () *
          ((c + 1 : ℝ≥0∞) + ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
            (fun _ ↦ initEvent (flipVar β x)) ())) = 0 := fun c hc ↦ by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hprod0 : (∏ k ∈ Finset.Icc 1 c,
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false), C4 c γ () * Q k γ ()) = 0 := by
      rcases Nat.even_or_odd c with hce | hco
      · have hc2 : 2 ≤ c := by obtain ⟨m, hm⟩ := hce; omega
        refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, hc2⟩) ?_
        rw [filter_evalCNF_F0_false, Finset.sum_insert (by simp [ne_TF_FT, ne_TF_FF]),
          Finset.sum_pair ne_FT_FF]
        have hqTF : Q 2 assignTF () = 0 := by
          dsimp only [Q]; rw [paperQ_apply]
          exact probLCond_walkAt_zero_left hF0_sat hEnt_F0_Ly assignTF assignTF (2 - 1) _
            (hwalk0_odd_TF (2 - 1) (by decide))
        have hqFT : Q 2 assignFT () = 0 := by
          dsimp only [Q]; rw [paperQ_apply]
          exact probLCond_walkAt_zero_left hF0_sat hEnt_F0_Ly assignTF assignFT (2 - 1) _
            (hwalk0_odd_FT (2 - 1) (by decide))
        have hcFF : C4 c assignFF () = 0 := by
          dsimp only [C4]; rw [paperC4_apply]; simp_rw [← noSelUpTo_def]
          exact probLCond_walkAt_zero_right hF0_sat hEnt_F0_Ly assignTF assignFF c _
            (measurableSet_noSelUpTo L1 c) (hwalk0_even_FF c hce)
        rw [hqTF, hqFT, hcFF, mul_zero, mul_zero, zero_mul, add_zero, add_zero]
      · refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hc⟩) ?_
        rw [filter_evalCNF_F0_false, Finset.sum_insert (by simp [ne_TF_FT, ne_TF_FF]),
          Finset.sum_pair ne_FT_FF]
        have hcTF : C4 c assignTF () = 0 := by
          dsimp only [C4]; rw [paperC4_apply]; simp_rw [← noSelUpTo_def]
          exact probLCond_walkAt_zero_right hF0_sat hEnt_F0_Ly assignTF assignTF c _
            (measurableSet_noSelUpTo L1 c) (hwalk0_odd_TF c hco)
        have hcFT : C4 c assignFT () = 0 := by
          dsimp only [C4]; rw [paperC4_apply]; simp_rw [← noSelUpTo_def]
          exact probLCond_walkAt_zero_right hF0_sat hEnt_F0_Ly assignTF assignFT c _
            (measurableSet_noSelUpTo L1 c) (hwalk0_odd_FT c hco)
        have hqFF : Q 1 assignFF () = 0 := by
          dsimp only [Q]; rw [paperQ_apply]
          exact probLCond_walkAt_zero_left hF0_sat hEnt_F0_Ly assignTF assignFF (1 - 1) _
            (hwalk0_even_FF 0 (by decide))
        rw [hcTF, hcFT, hqFF, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
    rw [hprod0, mul_zero, zero_mul]
  have hsum0_le : (∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF L1 β = false),
      C3 0 β () * (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false), C4 0 γ () * R 0 γ ()) *
        (∏ k ∈ Finset.Icc 1 0,
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false), C4 0 γ () * Q k γ ()) *
        ∑ x ∈ (unsatClauses L1 β).biUnion clauseVars, P 0 β x () *
          (((0 : ℕ) : ℝ≥0∞) + 1 + ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
            (fun _ ↦ initEvent (flipVar β x)) ())) ≤ 1 := by
    rw [filter_evalCNF_Ly_false, Finset.sum_pair ne_TF_FF]
    have hc3_ff : C3 0 assignFF () = 0 := by
      dsimp only [C3]; rw [paperC3_apply]
      exact probLCond_walkAt_zero_right hF0_sat hEnt_F0_Ly assignTF assignFF 0 _
        (measurableSet_firstSelEvent L1 0) (hwa0 assignFF ne_TF_FF.symm)
    rw [hc3_ff, zero_mul, zero_mul, zero_mul, add_zero]
    have hc3_le : C3 0 assignTF () ≤ 1 := by
      dsimp only [C3]; rw [paperC3_apply]
      exact probLCond_le_one F0 hF0_sat (fun _ ↦ L1) (fun _ ↦ hEnt_F0_Ly) _ _ ()
        ((measurableSet_initEvent assignTF).inter (measurableSet_firstSelEvent L1 0))
    have hgam_le : (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false),
        C4 0 γ () * R 0 γ ()) ≤ 1 := by
      rw [filter_evalCNF_F0_false, Finset.sum_insert (by simp [ne_TF_FT, ne_TF_FF]),
        Finset.sum_pair ne_FT_FF]
      have hc4_ft : C4 0 assignFT () = 0 := by
        dsimp only [C4]; rw [paperC4_apply]; simp_rw [← noSelUpTo_def]
        exact probLCond_walkAt_zero_right hF0_sat hEnt_F0_Ly assignTF assignFT 0 _
          (measurableSet_noSelUpTo L1 0) (hwa0 assignFT ne_TF_FT.symm)
      have hc4_ff : C4 0 assignFF () = 0 := by
        dsimp only [C4]; rw [paperC4_apply]; simp_rw [← noSelUpTo_def]
        exact probLCond_walkAt_zero_right hF0_sat hEnt_F0_Ly assignTF assignFF 0 _
          (measurableSet_noSelUpTo L1 0) (hwa0 assignFF ne_TF_FF.symm)
      rw [hc4_ft, hc4_ff, zero_mul, zero_mul, add_zero, add_zero]
      have hc4_le : C4 0 assignTF () ≤ 1 := by
        dsimp only [C4]; rw [paperC4_apply]; simp_rw [← noSelUpTo_def]
        exact probLCond_le_one F0 hF0_sat (fun _ ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun _ ↦ walkAtEvent 0 assignTF) (fun L ↦ initEvent assignTF ∩ noSelUpTo L 0) ()
          ((measurableSet_initEvent assignTF).inter (measurableSet_noSelUpTo L1 0))
      have hr_le : R 0 assignTF () ≤ 1 := by
        dsimp only [R]; rw [paperR_apply]
        exact probLCond_le_one F0 hF0_sat (fun _ ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun L ↦ {p | selInd L (0 + 1) p =
            1}) (fun _ ↦ initEvent assignTF ∩ walkAtEvent 0 assignTF)
          () ((measurableSet_initEvent assignTF).inter (measurableSet_walkAtEvent 0 assignTF))
      exact (mul_le_mul' hc4_le hr_le).trans_eq (mul_one 1)
    have hvars : (unsatClauses L1 assignTF).biUnion clauseVars = {1} := by
      have hu : unsatClauses L1 assignTF = {cly} := by
        dsimp only [L1]; rw [unsatClauses_def, witnessLy_def, assignTF_def]; decide
      rw [hu, Finset.singleton_biUnion, clauseVars_def]; decide
    have hx_le : (∑ x ∈ (unsatClauses L1 assignTF).biUnion clauseVars, P 0 assignTF x () *
        (((0 : ℕ) : ℝ≥0∞) + 1 + ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun _ ↦ initEvent (flipVar assignTF x)) ())) ≤ 1 := by
      rw [hvars, Finset.sum_singleton, flipVar_TF_1, ERLCond_apply, srwaERCond_initEvent,
        G1_er_vals.1, Nat.cast_zero, zero_add, add_zero, mul_one]
      dsimp only [P]; rw [paperP_apply]
      exact probLCond_le_one F0 hF0_sat (fun _ ↦ L1) (fun _ ↦ hEnt_F0_Ly) _ _ ()
        (((measurableSet_initEvent assignTF).inter (measurableSet_firstSelEvent L1 0)).inter
          (measurableSet_walkAtEvent 0 assignTF))
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
    exact (mul_le_mul' (mul_le_mul' hc3_le hgam_le) hx_le).trans_eq (by norm_num)
  have hrhs_le : recapFiniteRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF () ≤
      43 / 24 := by
    rw [recapFiniteRHS_apply, tsum_eq_zero_add' CompleteLattice.summable,
      tsum_congr (fun c ↦ hsum_pos (c + 1) (Nat.succ_pos c)), tsum_zero, add_zero]
    refine (add_le_add hsum0_le hinf_le).trans_eq ?_
    exact enn_eq (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; simp [ENNReal.toReal_div]; norm_num)
  refine ⟨hinit_pos, fun heq ↦ ?_⟩
  change ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      (fun _ ↦ initEvent assignTF) () =
    recapFiniteRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF () at heq
  rw [hER_TF] at heq
  have h' := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr (heq ▸ hrhs_le)
  simp [ENNReal.toReal_div] at h'; norm_num at h'

/-- Disproof of `recap:FiniteCaseDone`: dropping `c + 1` makes `recapFiniteCaseDoneRHS = 0` on
`(unitElimFormula, witnessLy)` while `finiteCaseLHS ≥ 1 / 2`, refuting both `=` and `Φ`-scaling. -/
theorem recapFiniteCaseDone_disproof :
    (¬ ∃ Φ : ℝ≥0∞ → ℝ≥0∞,
        finiteCaseLHS unitElimFormula hU0_sat (fun _ : Unit ↦ witnessLy) (fun _ ↦ hEnt_U0_L1)
            assignFF () =
          Φ (recapFiniteCaseDoneRHS unitElimFormula hU0_sat (fun _ : Unit ↦ witnessLy)
            (fun _ ↦ hEnt_U0_L1) assignFF ()) ∧
        finiteCaseLHS unitElimFormula hU0_sat (fun _ : Unit ↦ witnessLempty) (fun _ ↦ hEnt_U0_L0)
            assignFF () =
          Φ (recapFiniteCaseDoneRHS unitElimFormula hU0_sat (fun _ : Unit ↦ witnessLempty)
            (fun _ ↦ hEnt_U0_L0) assignFF ())) ∧
      finiteCaseLHS unitElimFormula hU0_sat (fun _ : Unit ↦ witnessLy) (fun _ ↦ hEnt_U0_L1)
          assignFF () ≠
        recapFiniteCaseDoneRHS unitElimFormula hU0_sat (fun _ : Unit ↦ witnessLy)
          (fun _ ↦ hEnt_U0_L1) assignFF () := by
  have hU1_TT : evalCNF U1 assignTT = true := by
    dsimp only [U1, U0, L1]
    rw [evalCNF_union, evalCNF_apply, evalCNF_apply, unitElimFormula_def, witnessLy_def,
      assignTT_def]
    decide
  have hU1_FT : evalCNF U1 assignFT = true := by
    dsimp only [U1, U0, L1]
    rw [evalCNF_union, evalCNF_apply, evalCNF_apply, unitElimFormula_def, witnessLy_def,
      assignFT_def]
    decide
  have hER_TT : srwaER U1 hU1_sat assignTT = 0 := srwaER_eq_zero_of_evalCNF_true U1 hU1_sat hU1_TT
  have hER_FT : srwaER U1 hU1_sat assignFT = 0 := srwaER_eq_zero_of_evalCNF_true U1 hU1_sat hU1_FT
  have hrhs1 : recapFiniteCaseDoneRHS U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1)
      assignFF () = 0 := by
    rw [recapFiniteCaseDoneRHS_apply]
    refine tsum_eq_zero_iff.mpr fun c ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [filter_evalCNF_Ly_false, Finset.mem_insert, Finset.mem_singleton] at hβ
    suffices hsum0 : (∑ x ∈ (unsatClauses L1 β).biUnion clauseVars,
        paperP U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1) assignFF c β x () *
          ERLCond U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1)
            (fun _ ↦ initEvent (flipVar β x)) ()) = 0 by rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hcv : clauseVars cly = {1} := by rw [clauseVars_def]; decide
    have hx1 : x = 1 := by
      rcases Finset.mem_biUnion.mp hx with ⟨K, hK, hyK⟩
      have hKL : K ∈ L1 := (mem_unsatClauses_iff.mp hK).1
      change K ∈ witnessLy at hKL; rw [witnessLy_def, Finset.mem_singleton] at hKL
      subst hKL; rw [hcv] at hyK; exact Finset.mem_singleton.mp hyK
    rw [hx1, ERLCond_apply, srwaERCond_initEvent]
    rcases hβ with rfl | rfl
    · rw [flipVar_TF_1, hER_TT, mul_zero]
    · rw [flipVar_FF_1, hER_FT, mul_zero]
  have hlhs1_ge : 2⁻¹ ≤ finiteCaseLHS U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1)
      assignFF () := by
    have hcly_mem : cly ∈ unsatClauses U1 assignFF := by
      dsimp only [U1, U0, L1]; rw [mem_unsatClauses_iff]; constructor
      · rw [Finset.mem_union]; right; rw [witnessLy_def]; decide
      · rw [evalClause_apply, assignFF_def]; decide
    have hcardU : (unsatClauses U1 assignFF).card = 2 := by
      dsimp only [U1, U0, L1]
      rw [unsatClauses_def, unitElimFormula_def, witnessLy_def, assignFF_def]
      decide
    have hE_ge : 2⁻¹ ≤ srwaPathLaw U1 hU1_sat assignFF
        (firstSelEvent L1 0 ∩ walkAtEvent 0 assignFF ∩ flipAtEvent 0 assignFF 1) := by
      have hge := firstSel_zero_cly_ge U0 hU0_sat hEnt_U0_L1 assignFF evalCNF_U1_FF hcly_mem
      rwa [hcardU, Nat.cast_ofNat] at hge
    have hposE : srwaPathLaw U1 hU1_sat assignFF
        (firstSelEvent L1 0 ∩ walkAtEvent 0 assignFF ∩ flipAtEvent 0 assignFF 1) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) hE_ge)
    have ht0 := (mul_le_mul_of_nonneg_right hE_ge zero_le).trans
      (firstSel_term_ge U0 L1 hU0_sat hEnt_U0_L1 assignFF assignFF 0 1 hposE)
    rw [flipVar_FF_1, hER_FT, Nat.cast_zero, zero_add, add_zero, mul_one] at ht0
    rw [finiteCaseLHS_apply]
    exact ht0.trans (le_tsum (f := fun c : ℕ ↦
      probLCond U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1) (fun L' ↦ firstSelEvent L' c)
          (fun _ ↦ initEvent assignFF) () *
        ERLCond U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1)
          (fun L' ↦ initEvent assignFF ∩ firstSelEvent L' c) ()) 0)
  have hlhs0 : finiteCaseLHS U0 hU0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_U0_L0)
      assignFF () = 0 := by
    rw [finiteCaseLHS_apply]; refine tsum_eq_zero_iff.mpr fun c ↦ ?_
    have hfs0 : firstSelEvent L0 c = ∅ := by
      ext p; simp only [mem_firstSelEvent_iff, selInd_apply, Set.mem_empty_iff_false, iff_false]
      intro h; have h1 := h.1
      have hex : ∃ K ∈ L0, (p (c + 1)).chosen = some K := by by_contra hh; simp [hh] at h1
      rcases hex with ⟨K, hKL, _⟩; change K ∈ witnessLempty at hKL; rw [witnessLempty_def] at hKL
      exact Finset.notMem_empty K hKL
    have hp0 : probLCond U0 hU0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_U0_L0)
        (fun L' ↦ firstSelEvent L' c) (fun _ ↦ initEvent assignFF) () = 0 := by
      rw [probLCond_apply, hfs0]
      exact cond_eq_zero_of_inter_eq_zero _ (measurableSet_initEvent _) (by simp)
    rw [hp0, zero_mul]
  have hrhs0 : recapFiniteCaseDoneRHS U0 hU0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_U0_L0)
      assignFF () = 0 := by
    rw [recapFiniteCaseDoneRHS_apply]; refine tsum_eq_zero_iff.mpr fun c ↦ ?_
    have hemp : (Finset.univ.filter fun β : Fin 2 → Bool ↦ evalCNF L0 β = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro β _
      change evalCNF witnessLempty β ≠ false; rw [witnessLempty_def, evalCNF_empty]; simp
    rw [hemp, Finset.sum_empty]
  refine ⟨fun ⟨Φ, h1, h0⟩ ↦ ?_, fun heq ↦ ?_⟩
  · change finiteCaseLHS U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1) assignFF () =
      Φ (recapFiniteCaseDoneRHS U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1)
        assignFF ()) at h1
    change finiteCaseLHS U0 hU0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_U0_L0) assignFF () =
      Φ (recapFiniteCaseDoneRHS U0 hU0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_U0_L0)
        assignFF ()) at h0
    rw [hrhs1] at h1; rw [hrhs0, hlhs0] at h0; rw [h1, ← h0] at hlhs1_ge
    exact absurd hlhs1_ge (by norm_num)
  · change finiteCaseLHS U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1) assignFF () =
      recapFiniteCaseDoneRHS U0 hU0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_U0_L1) assignFF () at heq
    rw [heq, hrhs1] at hlhs1_ge; exact absurd hlhs1_ge (by norm_num)

/-- Disproof of `recap:expectation_distribution`: dropping `C₁` and `i` makes the infinite-case
series diverge to `⊤` (`∑' i, 1 = ⊤`) when `L = ∅`, while `ER_L(A(α)) < ⊤`. -/
theorem recapExpectationDistribution_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLempty :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.2.1
    ERLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLempty) hEnt
        (fun _ ↦ initEvent assignFF) () < ⊤ ∧
      recapExpectationDistributionRHS exampleBaseFormula hF (fun _ : Unit ↦ witnessLempty) hEnt
        assignFF () = ⊤ ∧
      ERLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLempty) hEnt
          (fun _ ↦ initEvent assignFF) () ≠
        recapExpectationDistributionRHS exampleBaseFormula hF (fun _ : Unit ↦ witnessLempty) hEnt
          assignFF () ∧
      ¬ ∃ a b : ℝ≥0∞, a ≠ 0 ∧
        ERLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLempty) hEnt
            (fun _ ↦ initEvent assignFF) () =
          a * recapExpectationDistributionRHS exampleBaseFormula hF
            (fun _ : Unit ↦ witnessLempty) hEnt assignFF () + b := by
  have hFL_eq : F0 ∪ L0 = F0 := by
    change F0 ∪ witnessLempty = F0; rw [witnessLempty_def, Finset.union_empty]
  have hlt : ERLCond F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0)
      (fun _ ↦ initEvent assignFF) () < ⊤ := by
    rw [ERLCond_apply, srwaERCond_initEvent, srwaER_apply]
    exact srwaPathLaw_expectedFlips_lt_top _ _ assignFF
  have hstep : ∀ {α γ γ' : Fin 2 → Bool} {K : Clause 2} {u₀ u₁ : Literal 2},
      evalCNF F0 α = false → unsatClauses F0 α = {K} → K.card = 2 → K = {u₀, u₁} → u₀ ≠ u₁ →
      flipVar α u₀.var = γ → flipVar α u₁.var = γ' → γ ≠ γ' →
      srwaKernel F0 hF0_sat ⟨α, none⟩ {s : SRWAState 2 | s.assign = γ} = 2⁻¹ :=
    fun {α γ γ' K u₀ u₁} ha hu hKc hp hne hf0 hf1 hgg ↦ by
      let S : Set (SRWAState 2) := {s | s.assign = γ}
      rw [srwaKernel_apply, ← setLIntegral_one, ← lintegral_indicator MeasurableSet.of_discrete,
        lintegral_srwaStepPMF_of_evalCNF_false hF0_sat ha (S.indicator fun _ ↦ 1),
        hu, Finset.card_singleton, Finset.sum_singleton, hKc, hp, Finset.sum_pair hne]
      simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, hf0, hf1]
      rw [Set.indicator_of_mem (show (⟨γ, some {u₀, u₁}⟩ : SRWAState 2) ∈ S from rfl),
        Set.indicator_of_notMem (show (⟨γ', some {u₀, u₁}⟩ : SRWAState 2) ∉ S from hgg.symm)]
      simp
  have hstep_FF_TF := hstep evalCNF_F0_FF unsatClauses_F0_FF (by decide) rfl (by decide)
    flipVar_FF_0 flipVar_FF_1 ne_TF_FT
  have hstep_TF_FF := hstep evalCNF_F0_TF unsatClauses_F0_TF (by decide) rfl (by decide)
    flipVar_TF_0 flipVar_TF_1 ne_TT_FF.symm
  have hwalk_pos : ∀ t : ℕ,
      (Even t → 0 < srwaPathLaw F0 hF0_sat assignFF (walkAtEvent t assignFF)) ∧
      (Odd t → 0 < srwaPathLaw F0 hF0_sat assignFF (walkAtEvent t assignTF)) := by
    intro t; induction t with
    | zero => refine ⟨fun _ ↦ by rw [srwaPathLaw_walkAt_zero]; simp, fun h ↦ by simp at h⟩
    | succ t ih =>
      have hm_mul : ∀ β γ : Fin 2 → Bool,
          srwaPathLaw F0 hF0_sat assignFF (walkAtEvent t β) *
            srwaKernel F0 hF0_sat ⟨β, none⟩ {s : SRWAState 2 | s.assign = γ} ≤
          srwaPathLaw F0 hF0_sat assignFF (walkAtEvent (t + 1) γ) := fun β γ ↦ by
        let A : Set (Fin (t + 1) → SRWAState 2) := {w | (w (Fin.last t)).assign = β}
        have hpre : TauCeti.Probability.prefixProj (SRWAState 2) (t + 1) ⁻¹' A =
            walkAtEvent t β := by ext p; simp [A, TauCeti.Probability.prefixProj_apply]
        rw [← hpre, ← srwaPathLaw_prefix_inter_next_eq_mul F0 hF0_sat assignFF β t
          (fun _ hw ↦ hw) {s : SRWAState 2 | s.assign = γ}]
        exact measure_mono fun p ⟨_, hp⟩ ↦ mem_walkAtEvent_iff.mpr hp
      refine ⟨fun hte ↦ lt_of_lt_of_le (ENNReal.mul_pos (ih.2 ((Nat.even_or_odd t).resolve_left
          (Nat.even_add_one.mp hte))).ne' (ne_of_eq_of_ne hstep_TF_FF (by simp)))
          (hm_mul assignTF assignFF),
        fun hto ↦ lt_of_lt_of_le (ENNReal.mul_pos (ih.1 ((Nat.even_or_odd t).resolve_right
          (Nat.odd_add_one.mp hto))).ne' (ne_of_eq_of_ne hstep_FF_TF (by simp)))
          (hm_mul assignFF assignTF)⟩
  have hwalk_pos_FL : ∀ t : ℕ,
      (Even t → srwaPathLaw (F0 ∪ L0) (satisfiableCNF_union_of_entailsSet hF0_sat hEnt_F0_L0)
        assignFF (walkAtEvent t assignFF) ≠ 0) ∧
      (Odd t → srwaPathLaw (F0 ∪ L0) (satisfiableCNF_union_of_entailsSet hF0_sat hEnt_F0_L0)
        assignFF (walkAtEvent t assignTF) ≠ 0) := fun t ↦ by
    rw [srwaPathLaw_congr hFL_eq (satisfiableCNF_union_of_entailsSet hF0_sat hEnt_F0_L0) hF0_sat]
    exact ⟨fun ht ↦ ((hwalk_pos t).1 ht).ne', fun ht ↦ ((hwalk_pos t).2 ht).ne'⟩
  have hQ_ge : ∀ k : ℕ, 1 ≤ k → (1 : ℝ≥0∞) ≤
      ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false),
        paperQ F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0) assignFF k γ () := fun k hk ↦ by
    have hq_one : ∀ γ : Fin 2 → Bool, evalCNF F0 γ = false →
        srwaPathLaw (F0 ∪ L0) (satisfiableCNF_union_of_entailsSet hF0_sat hEnt_F0_L0)
          assignFF (walkAtEvent (k - 1) γ) ≠ 0 →
        paperQ F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0) assignFF k γ () = 1 :=
      fun γ hγ hpos ↦ by
        have hγ' : evalCNF (F0 ∪ L0) γ = false := by rwa [hFL_eq]
        rw [paperQ_eq_div F0 L0 hF0_sat hEnt_F0_L0 hDisj_F0_L0 assignFF γ hγ' hk hpos, hFL_eq]
        exact ENNReal.div_self (Nat.cast_ne_zero.mpr
          ((evalCNF_eq_false_iff_unsatClauses_nonempty F0 γ).mp hγ).card_ne_zero)
          (ENNReal.natCast_ne_top _)
    rcases Nat.even_or_odd (k - 1) with he | ho
    · exact (hq_one assignFF evalCNF_F0_FF ((hwalk_pos_FL (k - 1)).1 he)) ▸
        Finset.single_le_sum
          (f := fun γ ↦ paperQ F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0) assignFF k γ ())
          (fun _ _ ↦ zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, evalCNF_F0_FF⟩)
    · exact (hq_one assignTF evalCNF_F0_TF ((hwalk_pos_FL (k - 1)).2 ho)) ▸
        Finset.single_le_sum
          (f := fun γ ↦ paperQ F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0) assignFF k γ ())
          (fun _ _ ↦ zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, evalCNF_F0_TF⟩)
  have hrhs_top : recapExpectationDistributionRHS F0 hF0_sat (fun _ : Unit ↦ L0)
      (fun _ ↦ hEnt_F0_L0) assignFF () = ⊤ := by
    rw [recapExpectationDistributionRHS_apply, eq_top_iff]
    have htsum_top : (∑' i : ℕ, (1 : ℝ≥0∞)) ≤ ∑' i : ℕ, ∏ k ∈ Finset.Icc 1 i,
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false),
          paperQ F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0) assignFF k γ () :=
      tsum_le_tsum fun i ↦ Finset.one_le_prod fun k hk ↦ hQ_ge k (Finset.mem_Icc.mp hk).1
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at htsum_top
    exact htsum_top.trans le_add_self
  refine ⟨hlt, hrhs_top, fun heq ↦ ?_, fun ⟨a, b, ha, heq⟩ ↦ ?_⟩
  · change ERLCond F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0)
        (fun _ ↦ initEvent assignFF) () =
      recapExpectationDistributionRHS F0 hF0_sat (fun _ : Unit ↦ L0)
        (fun _ ↦ hEnt_F0_L0) assignFF () at heq
    rw [heq, hrhs_top] at hlt; exact (lt_irrefl ⊤) hlt
  · change ERLCond F0 hF0_sat (fun _ : Unit ↦ L0) (fun _ ↦ hEnt_F0_L0)
        (fun _ ↦ initEvent assignFF) () =
      a * recapExpectationDistributionRHS F0 hF0_sat (fun _ : Unit ↦ L0)
        (fun _ ↦ hEnt_F0_L0) assignFF () + b at heq
    rw [hrhs_top, show a * ⊤ = ⊤ by simp [ha], top_add] at heq
    rw [heq] at hlt; exact (lt_irrefl ⊤) hlt

end FiniteCaseDisproofs

end Papers.arxiv_2210_13159
