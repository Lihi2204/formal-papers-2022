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
# Refutations of Infinite-Case Claims and Sound Three-Literal Walk Example

Standard-Lean-axiom disproofs of the infinite-case claims in Section 4.3
(`lem:LemmaWithSimpleEquation`, `lem:LemmaWithCZwoUndQ`, `cor:ExpressionEAnaDone`,
`recap:InfiniteCaseDone`), together with the concrete $3$-variable $1/3$ transition law in
`ex:WalkNotation` (ii).

## Main declarations

- `srwaPathLaw_walkAt_one_of_chosen_three_clause`: $3$-variable single-step transition probability
  `1 / 3` (`ex:WalkNotation` (ii)).
- `lemmaWithSimpleEquation_disproof`: refutation of `lem:LemmaWithSimpleEquation`.
- `lemmaWithCZwoUndQ_disproof`: refutation of `lem:LemmaWithCZwoUndQ`.
- `expressionEAnaDone_disproof`: refutation of `cor:ExpressionEAnaDone`.
- `infiniteCaseDone_disproof`: refutation of `recap:InfiniteCaseDone` (and
  `prop:InfiniteCaseInformal`).

## Source correspondence

`main.tex`: `\label{ex:WalkNotation}`,
`\label{lem:LemmaWithSimpleEquation}`, `\label{lem:LemmaWithCZwoUndQ}`,
`\label{cor:ExpressionEAnaDone}`, `\label{recap:InfiniteCaseDone}`,
`\label{prop:InfiniteCaseInformal}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section InfiniteCaseDisproofs

private abbrev F0 : CNFFormula 2 := exampleBaseFormula
private abbrev L1 : CNFFormula 2 := witnessLy
private abbrev G1 : CNFFormula 2 := F0 ∪ L1
private abbrev L1rv : Unit → CNFFormula 2 := fun _ ↦ L1
private abbrev hEntF1 : ∀ _ : Unit, EntailsSet F0 L1 := fun _ ↦ hEnt_F0_Ly
private abbrev μG1 := srwaPathLaw G1 hG1_sat

private abbrev nsFlips (m i : ℕ) : Set (ℕ → SRWAState 2) :=
  noSelUpTo L1 m ∩ {p | srwaFlips G1 p = (i : ℕ∞)}

/-- Explicit `ex:WalkNotation` (ii) transition: on a $3$-variable formula where clause
`K = {x, y, ¬z}` is chosen at step `1` from `α = (false, false, true)` (for instance `F = {K}`),
each of the three single-variable flip neighbors `β₁, β₂, β₃` occurs at step `1` with
probability `1 / 3` given `A(α)` and `(p 1).chosen = some K`. -/
theorem srwaPathLaw_walkAt_one_of_chosen_three_clause
    (α : Fin 3 → Bool) (hα0 : α 0 = false) (hα1 : α 1 = false) (hα2 : α 2 = true) :
    let K : Clause 3 := {⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩}
    let F : CNFFormula 3 := {K}
    have hSat : SatisfiableCNF F := (satisfiableCNF_iff F).mpr ⟨fun _ ↦ true, by
      rw [evalCNF_eq_true_iff]; intro C hC
      rw [Finset.mem_singleton.mp hC, evalClause_eq_true_iff]
      exact ⟨⟨0, true⟩, Finset.mem_insert_self _ _, rfl⟩⟩
    ∀ x : Fin 3,
      (srwaPathLaw F hSat α)[walkAtEvent 1 (flipVar α x) | {p | (p 1).chosen = some K}] =
        3⁻¹ := by
  intro K F hSat x
  have hKfalse : evalClause K α = false := evalClause_eq_false_iff.mpr fun u hu ↦ by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [Literal.eval_def, hα0, hα1, hα2]
  have hunsat : evalCNF F α = false := by
    rw [evalCNF_eq_false_iff]
    exact ⟨K, Finset.mem_singleton_self K, hKfalse⟩
  have hU : unsatClauses F α = {K} := by
    ext C; simp only [mem_unsatClauses_iff, F, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hKfalse⟩⟩
  have hKcard : K.card = 3 := by decide
  have hxK : ∃ u ∈ K, u.var = x := by
    fin_cases x
    · exact ⟨⟨0, true⟩, by decide, rfl⟩
    · exact ⟨⟨1, true⟩, by decide, rfl⟩
    · exact ⟨⟨2, false⟩, by decide, rfl⟩
  rcases hxK with ⟨ux, hux, rfl⟩
  let μ := srwaPathLaw F hSat α
  have hmB : MeasurableSet {p : ℕ → SRWAState 3 | (p 1).chosen = some K} :=
    show MeasurableSet ((fun p : ℕ → SRWAState 3 ↦ p 1) ⁻¹' {s : SRWAState 3 | s.chosen = some K})
      from measurable_evalState 1 .of_discrete
  have hu_sat : ∀ u ∈ K, evalCNF F (flipVar α u.var) = true := by
    intro u hu; rw [evalCNF_eq_true_iff]; intro C hC
    rw [Finset.mem_singleton.mp hC, evalClause_eq_true_iff]
    refine ⟨u, hu, ?_⟩
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [Literal.eval_def, hα0, hα1, hα2]
  have hstep : ∀ S : Set (SRWAState 3),
      μ {p | p 1 ∈ S} = (3 : ℝ≥0∞)⁻¹ * ∑ u ∈ K, S.indicator 1 ⟨flipVar α u.var, some K⟩ := by
    intro S
    have hmS : MeasurableSet {p : ℕ → SRWAState 3 | p 1 ∈ S} :=
      measurable_evalState 1 .of_discrete
    dsimp only [μ]
    rw [mcLaw_init, mcLaw_unfold_evalCNF_false F hSat hunsat hmS, hU, Finset.card_singleton,
      Finset.sum_singleton, hKcard]
    simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul]; congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hpre : consPath (⟨α, none⟩ : SRWAState 3) ⁻¹' {p | p 1 ∈ S} = {p | p 0 ∈ S} := by
      ext p; simp
    have hm0 : MeasurableSet {p : ℕ → SRWAState 3 | p 0 ∈ S} :=
      measurable_evalState 0 .of_discrete
    rw [hpre, mcLaw_evalCNF_true F hSat (hu_sat u hu), Measure.dirac_apply' _ hm0]
    by_cases hmem : (⟨flipVar α u.var, some K⟩ : SRWAState 3) ∈ S <;> simp [hmem]
  have hden : μ {p | (p 1).chosen = some K} = 1 := by
    change μ {p | p 1 ∈ {s : SRWAState 3 | s.chosen = some K}} = 1
    rw [hstep, Finset.sum_congr rfl fun u _ ↦ Set.indicator_of_mem (by simp) _]
    simp [hKcard, ENNReal.inv_mul_cancel]
  have hnum : μ ({p | (p 1).chosen = some K} ∩ walkAtEvent 1 (flipVar α ux.var)) = 3⁻¹ := by
    have heqS : ({p : ℕ → SRWAState 3 | (p 1).chosen = some K} ∩
        walkAtEvent 1 (flipVar α ux.var)) =
        {p | p 1 ∈ {s : SRWAState 3 | s.chosen = some K ∧ s.assign = flipVar α ux.var}} := by
      ext p; simp [mem_walkAtEvent_iff]
    rw [heqS, hstep, Finset.sum_eq_single ux _ (fun hno ↦ (hno hux).elim)]
    · rw [Set.indicator_of_mem (by simp), Pi.one_apply, mul_one]
    · intro u hu hne; rw [Set.indicator_of_notMem]; rintro ⟨_, hfl⟩
      have heqv := eq_of_flipVar_eq hfl
      have hsub : ∀ v ∈ K, v = ux := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu hux ⊢
        rcases hu with rfl | rfl | rfl <;> rcases hux with rfl | rfl | rfl <;> simp_all
      exact hne (hsub u hu)
  rw [ProbabilityTheory.cond_apply hmB, hden, inv_one, one_mul, hnum]

private lemma paperQ_F0_L1_val (γ : Fin 2 → Bool) (hγ : evalCNF G1 γ = false) {k : ℕ}
    (hk : 1 ≤ k) (hpos : μG1 assignTF (walkAtEvent (k - 1) γ) ≠ 0) :
    paperQ F0 hF0_sat L1rv hEntF1 assignTF k γ () = if γ = assignFT then 1 else 2⁻¹ := by
  rw [paperQ_eq_div F0 L1 hF0_sat hEnt_F0_Ly hDisj_F0_Ly assignTF γ hγ hk hpos]
  rcases fin2_assign_cases γ with rfl | rfl | rfl | rfl
  · simp [evalCNF_G1_TT] at hγ
  · rw [unsatClauses_F0_TF, unsatClauses_G1_TF, Finset.card_singleton,
      Finset.card_pair (by decide : ({⟨0, false⟩, ⟨1, true⟩} : Clause 2) ≠ {⟨1, true⟩}),
      ite_eq_right_iff.mpr fun hh ↦ (ne_TF_FT hh).elim]
    norm_num
  · rw [unsatClauses_F0_FT, unsatClauses_G1_FT, Finset.card_singleton,
      ite_eq_left_iff.mpr fun nh ↦ (nh rfl).elim]; norm_num
  · rw [unsatClauses_F0_FF, unsatClauses_G1_FF, Finset.card_singleton,
      Finset.card_pair (by decide : ({⟨0, true⟩, ⟨1, true⟩} : Clause 2) ≠ {⟨1, true⟩}),
      ite_eq_right_iff.mpr fun hh ↦ (ne_FT_FF hh.symm).elim]; norm_num

private lemma paperC2_noSel {Ω : Type*} (F : CNFFormula 2) (hF : SatisfiableCNF F)
    (Lrv : Ω → CNFFormula 2) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin 2 → Bool)
    (k : ℕ) (ω : Ω) :
    paperC2 F hF Lrv hEnt α k γ ω =
      (srwaPathLaw (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) α
        (noSelUpTo (Lrv ω) (k - 1)))⁻¹ *
      srwaPathLaw (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) α
        (noSelUpTo (Lrv ω) (k - 1) ∩ walkAtEvent (k - 1) γ) := by
  rw [paperC2_apply]; simp only [← noSelUpTo_def]
  rw [probLCond_init_eq F hF Lrv hEnt α _ _ ω
    (measurableSet_noSelUpTo (Lrv ω) (k - 1)), ← mcLaw_init,
    ProbabilityTheory.cond_apply (measurableSet_noSelUpTo (Lrv ω) (k - 1))]

private lemma G1_noSel_flips_vals :
    μG1 assignTF (nsFlips 1 1) = 4⁻¹ ∧ μG1 assignTF (nsFlips 3 3) = 3 / 64 := by
  have hTT : ∀ m i, μG1 assignTT (nsFlips m i) = if i = 0 then 1 else 0 := fun m i ↦
    srwaPathLaw_TT_flips_aux hG1_sat evalCNF_G1_TT (noSelUpTo L1 m)
      (measurableSet_noSelUpTo L1 m)
      (by rw [noSelUpTo_def]; exact Set.mem_iInter₂.mpr fun _ _ ↦ by simp [selInd_apply]) i
  have step_TF : ∀ m i, μG1 assignTF (nsFlips (m + 1) (i + 1)) =
      4⁻¹ * μG1 assignFF (nsFlips m i) + 4⁻¹ * (if i = 0 then 1 else 0) := fun m i ↦ by
    rw [nsFlips, srwaPathLaw_step_G1_noSel_TF m (measurableSet_srwaFlips_eq_coe G1 (i + 1))
      (measurableSet_srwaFlips_eq_coe G1 i) (indepChosenZero_srwaFlips G1 i)
      (preimage_srwaFlips_succ G1 evalCNF_G1_TF i), hTT]
  have step_FT : ∀ m i, μG1 assignFT (nsFlips (m + 1) (i + 1)) =
      2⁻¹ * (if i = 0 then 1 else 0) + 2⁻¹ * μG1 assignFF (nsFlips m i) := fun m i ↦ by
    rw [nsFlips, srwaPathLaw_step_G1_noSel_FT m (measurableSet_srwaFlips_eq_coe G1 (i + 1))
      (measurableSet_srwaFlips_eq_coe G1 i) (indepChosenZero_srwaFlips G1 i)
      (preimage_srwaFlips_succ G1 evalCNF_G1_FT i), hTT]
  have step_FF : ∀ m i, μG1 assignFF (nsFlips (m + 1) (i + 1)) =
      4⁻¹ * μG1 assignTF (nsFlips m i) + 4⁻¹ * μG1 assignFT (nsFlips m i) := fun m i ↦ by
    rw [nsFlips, srwaPathLaw_step_G1_noSel_FF m (measurableSet_srwaFlips_eq_coe G1 (i + 1))
      (measurableSet_srwaFlips_eq_coe G1 i) (indepChosenZero_srwaFlips G1 i)
      (preimage_srwaFlips_succ G1 evalCNF_G1_FF i)]
  have hFF0 : μG1 assignFF (nsFlips 0 0) = 0 :=
    srwaPathLaw_flips_zero_of_unsat hG1_sat evalCNF_G1_FF (noSelUpTo L1 0)
  have hTF1 : μG1 assignTF (nsFlips 1 1) = 4⁻¹ := by rw [step_TF 0 0, hFF0]; simp
  have hFT1 : μG1 assignFT (nsFlips 1 1) = 2⁻¹ := by rw [step_FT 0 0, hFF0]; simp
  have hFF2 : μG1 assignFF (nsFlips 2 2) = 3 / 16 := by
    rw [step_FF 1 1, hTF1, hFT1]; exact enn_add (by simp [ENNReal.toReal_div]; norm_num)
  have hTF3 : μG1 assignTF (nsFlips 3 3) = 3 / 64 := by
    rw [step_TF 2 2, hFF2, ite_eq_right_iff.mpr (by omega), mul_zero, add_zero]
    exact enn_eq (by simp [ENNReal.toReal_div]; norm_num)
  exact ⟨hTF1, hTF3⟩

private lemma lemmaCZwo_k123 :
    lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF 1 () = 2⁻¹ ∧
    lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF 2 () = 4⁻¹ ∧
    lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF 3 () = 4⁻¹ := by
  have hTT_wa : ∀ m t γ, μG1 assignTT (noSelUpTo L1 m ∩ walkAtEvent t γ) =
      if γ = assignTT then 1 else 0 := fun m t γ ↦ by
    dsimp only [μG1]
    rw [srwaPathLaw_of_evalCNF_true G1 hG1_sat evalCNF_G1_TT, Measure.dirac_apply' _
      ((measurableSet_noSelUpTo L1 m).inter (measurableSet_walkAtEvent t γ))]
    by_cases hγ : γ = assignTT
    · subst hγ
      have hmem : (fun _ : ℕ ↦ (⟨assignTT, none⟩ : SRWAState 2)) ∈
          noSelUpTo L1 m ∩ walkAtEvent t assignTT :=
        ⟨by rw [noSelUpTo_def]; exact Set.mem_iInter₂.mpr fun _ _ ↦ by simp [selInd_apply],
          mem_walkAtEvent_iff.mpr rfl⟩
      rw [Set.indicator_of_mem hmem]; simp
    · have hnot : (fun _ : ℕ ↦ (⟨assignTT, none⟩ : SRWAState 2)) ∉
          noSelUpTo L1 m ∩ walkAtEvent t γ := fun ⟨_, h⟩ ↦ hγ (mem_walkAtEvent_iff.mp h).symm
      rw [Set.indicator_of_notMem hnot]; simp [hγ]
  have hTF_1 : ∀ γ, μG1 assignTF (noSelUpTo L1 1 ∩ walkAtEvent 1 γ) =
      4⁻¹ * (if γ = assignFF then 1 else 0) + 4⁻¹ * (if γ = assignTT then 1 else 0) := fun γ ↦ by
    rw [srwaPathLaw_step_G1_noSel_TF 0 (measurableSet_walkAtEvent 1 γ)
      (measurableSet_walkAtEvent 0 γ) (indepChosenZero_walkAt 0 γ) (preimage_walkAt_succ _ 0 γ),
      noSelUpTo_zero, Set.univ_inter, srwaPathLaw_walkAt_zero, srwaPathLaw_walkAt_zero]
  have hFF_1 : ∀ γ, μG1 assignFF (noSelUpTo L1 1 ∩ walkAtEvent 1 γ) =
      4⁻¹ * (if γ = assignTF then 1 else 0) + 4⁻¹ * (if γ = assignFT then 1 else 0) := fun γ ↦ by
    rw [srwaPathLaw_step_G1_noSel_FF 0 (measurableSet_walkAtEvent 1 γ)
      (measurableSet_walkAtEvent 0 γ) (indepChosenZero_walkAt 0 γ) (preimage_walkAt_succ _ 0 γ),
      noSelUpTo_zero, Set.univ_inter, srwaPathLaw_walkAt_zero, srwaPathLaw_walkAt_zero]
  have hTF_2 : ∀ γ, μG1 assignTF (noSelUpTo L1 2 ∩ walkAtEvent 2 γ) =
      4⁻¹ * μG1 assignFF (noSelUpTo L1 1 ∩ walkAtEvent 1 γ) +
      4⁻¹ * (if γ = assignTT then 1 else 0) := fun γ ↦ by
    rw [srwaPathLaw_step_G1_noSel_TF 1 (measurableSet_walkAtEvent 2 γ)
      (measurableSet_walkAtEvent 1 γ) (indepChosenZero_walkAt 1 γ) (preimage_walkAt_succ _ 1 γ),
      hTT_wa]
  have hpos : ∀ m t γ, μG1 assignTF (noSelUpTo L1 m ∩ walkAtEvent t γ) ≠ 0 →
      μG1 assignTF (walkAtEvent t γ) ≠ 0 := fun _ _ _ hne h0 ↦
    hne (le_antisymm ((measure_mono Set.inter_subset_right).trans h0.le) zero_le)
  have hsum : ∀ k, lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF k () =
      (μG1 assignTF (noSelUpTo L1 (k - 1)))⁻¹ *
        (μG1 assignTF (noSelUpTo L1 (k - 1) ∩ walkAtEvent (k - 1) assignTF) *
          paperQ F0 hF0_sat L1rv hEntF1 assignTF k assignTF () +
        (μG1 assignTF (noSelUpTo L1 (k - 1) ∩ walkAtEvent (k - 1) assignFT) *
          paperQ F0 hF0_sat L1rv hEntF1 assignTF k assignFT () +
        μG1 assignTF (noSelUpTo L1 (k - 1) ∩ walkAtEvent (k - 1) assignFF) *
          paperQ F0 hF0_sat L1rv hEntF1 assignTF k assignFF ())) := fun k ↦ by
    rw [lemmaCZwoRHS_apply, filter_evalCNF_F0_false,
      Finset.sum_insert (by simp [ne_TF_FT, ne_TF_FF]), Finset.sum_pair ne_FT_FF]
    simp only [paperC2_noSel, mul_assoc, ← mul_add]
  have hk1 : lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF 1 () = 2⁻¹ := by
    rw [hsum 1, show (1 - 1 : ℕ) = 0 from rfl, noSelUpTo_zero, measure_univ, inv_one, one_mul]
    simp_rw [Set.univ_inter, srwaPathLaw_walkAt_zero]
    have hQ := paperQ_F0_L1_val assignTF evalCNF_G1_TF (k := 1) le_rfl
      (by rw [srwaPathLaw_walkAt_zero]; simp)
    simp only [ne_TF_FT, ↓reduceIte] at hQ
    simp only [ne_TF_FT.symm, ne_TF_FF.symm, ↓reduceIte, one_mul, zero_mul, add_zero]; exact hQ
  have hk2 : lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF 2 () = 4⁻¹ := by
    have h0TF : μG1 assignTF (noSelUpTo L1 1 ∩ walkAtEvent 1 assignTF) = 0 := by
      rw [hTF_1]; simp [ne_TF_FF, ne_TT_TF.symm]
    have h0FT : μG1 assignTF (noSelUpTo L1 1 ∩ walkAtEvent 1 assignFT) = 0 := by
      rw [hTF_1]; simp [ne_FT_FF, ne_TT_FT.symm]
    have hnFF : μG1 assignTF (noSelUpTo L1 1 ∩ walkAtEvent 1 assignFF) = 4⁻¹ := by
      rw [hTF_1]; simp [ne_TT_FF.symm]
    have hQ := paperQ_F0_L1_val assignFF evalCNF_G1_FF (k := 2) (by omega)
      (hpos 1 1 assignFF (by rw [hnFF]; simp))
    simp only [ne_FT_FF.symm, ↓reduceIte] at hQ
    rw [hsum 2, show (2 - 1 : ℕ) = 1 from rfl, h0TF, h0FT, hnFF, G1_noSel_vals.1, hQ]
    simp only [zero_mul, zero_add]
    exact enn_eq (by simp; norm_num)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) (by finiteness))
  have hk3 : lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF 3 () = 4⁻¹ := by
    have hnTF : μG1 assignTF (noSelUpTo L1 2 ∩ walkAtEvent 2 assignTF) = 1 / 16 := by
      rw [hTF_2, hFF_1]; simp only [ne_TF_FT, ne_TT_TF.symm, ↓reduceIte, mul_one, mul_zero,
        add_zero]
      exact enn_eq (by simp; norm_num)
    have hnFT : μG1 assignTF (noSelUpTo L1 2 ∩ walkAtEvent 2 assignFT) = 1 / 16 := by
      rw [hTF_2, hFF_1]; simp only [ne_TF_FT.symm, ne_TT_FT.symm, ↓reduceIte, mul_one, mul_zero,
        zero_add, add_zero]
      exact enn_eq (by simp; norm_num)
    have h0FF : μG1 assignTF (noSelUpTo L1 2 ∩ walkAtEvent 2 assignFF) = 0 := by
      rw [hTF_2, hFF_1]; simp [ne_TF_FF.symm, ne_FT_FF.symm, ne_TT_FF.symm]
    have hQTF := paperQ_F0_L1_val assignTF evalCNF_G1_TF (k := 3) (by omega)
      (hpos 2 2 assignTF (by rw [hnTF]; exact ENNReal.div_ne_zero.mpr ⟨by simp, by finiteness⟩))
    have hQFT := paperQ_F0_L1_val assignFT evalCNF_G1_FT (k := 3) (by omega)
      (hpos 2 2 assignFT (by rw [hnFT]; exact ENNReal.div_ne_zero.mpr ⟨by simp, by finiteness⟩))
    simp only [ne_TF_FT, ↓reduceIte] at hQTF; simp only [↓reduceIte] at hQFT
    rw [hsum 3, show (3 - 1 : ℕ) = 2 from rfl, hnTF, hnFT, h0FF, G1_noSel_vals.2.2.2.1,
      hQTF, hQFT, zero_mul, add_zero, mul_one]
    have h38 : (3 : ℝ≥0∞) / 8 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by simp, by finiteness⟩
    refine enn_eq (hb := by finiteness)
      (ha := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h38) (by finiteness)) ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]; norm_num
  exact ⟨hk1, hk2, hk3⟩

private lemma lemmaCZwo_le_half (k : ℕ) (hk : 1 ≤ k) :
    lemmaCZwoRHS F0 hF0_sat L1rv hEntF1 assignTF k () ≤ 2⁻¹ := by
  rcases Nat.eq_or_lt_of_le hk with rfl | _
  · exact le_of_eq lemmaCZwo_k123.1
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    let μ := μG1 assignTF; let S := noSelUpTo L1 (k' + 1); let W := walkAtEvent (k' + 1) assignTT
    have hmS := measurableSet_noSelUpTo L1 (k' + 1)
    have hmW := measurableSet_walkAtEvent (k' + 1) assignTT
    have hmW1 := measurableSet_walkAtEvent 1 assignTT
    have hW1_eq : μ (noSelUpTo L1 1 ∩ walkAtEvent 1 assignTT) = 4⁻¹ := by
      rw [show μ = μG1 assignTF from rfl, srwaPathLaw_step_G1_noSel_TF 0 hmW1
          (measurableSet_walkAtEvent 0 assignTT) (indepChosenZero_walkAt 0 assignTT)
          (preimage_walkAt_succ _ 0 assignTT),
        noSelUpTo_zero, Set.univ_inter, srwaPathLaw_walkAt_zero, srwaPathLaw_walkAt_zero]
      simp [ne_TT_FF]
    have hW1_comp : μ (noSelUpTo L1 1 ∩ (walkAtEvent 1 assignTT)ᶜ) = 4⁻¹ := by
      have hpart := measure_inter_add_sdiff (noSelUpTo L1 1) hmW1 (μ := μ)
      rw [Set.sdiff_eq, hW1_eq, show μ (noSelUpTo L1 1) = 2⁻¹ from G1_noSel_vals.1] at hpart
      have hnt : μ (noSelUpTo L1 1 ∩ (walkAtEvent 1 assignTT)ᶜ) ≠ ⊤ := measure_ne_top _ _
      exact enn_eq (ha := hnt) (hb := by finiteness) (by
        have h := congrArg ENNReal.toReal hpart
        rw [ENNReal.toReal_add (by finiteness) hnt] at h; simp at h ⊢; linarith)
    have hkeep : ∀ ω : ℕ → SRWAState 2, (∀ t k, t < k → evalCNF G1 (ω t).assign = true →
          ω k = ⟨(ω t).assign, none⟩) → ω ∈ walkAtEvent 1 assignTT → ω ∈ W := fun ω hω hw1 ↦ by
      rcases Nat.eq_or_lt_of_le (show 1 ≤ k' + 1 by omega) with hk1 | hk1
      · dsimp only [W]; rw [← hk1]; exact hw1
      · exact mem_walkAtEvent_iff.mpr ((congrArg SRWAState.assign
          (hω 1 (k' + 1) hk1 (by rw [mem_walkAtEvent_iff.mp hw1]; exact evalCNF_G1_TT))).trans
          (mem_walkAtEvent_iff.mp hw1))
    have hae := ae_srwa_evalCNF_true_absorbing hG1_sat (srwaInitLaw assignTF)
    have ha : 4⁻¹ ≤ μ (S ∩ W) := by
      rw [← hW1_eq]; refine measure_mono_ae ?_
      change ∀ᵐ ω ∂(srwaPathLaw G1 hG1_sat assignTF), _
      rw [srwaPathLaw_def]; refine hae.mono fun ω hω ⟨h1, hw1⟩ ↦ ⟨?_, hkeep ω hω hw1⟩
      dsimp only [S]; rw [noSelUpTo_def] at h1 ⊢
      refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
      rcases Nat.eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | h1j
      · exact Set.mem_iInter₂.mp h1 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      · have hst := hω 1 j h1j (by rw [mem_walkAtEvent_iff.mp hw1]; exact evalCNF_G1_TT)
        rw [Set.mem_ofPred_eq, selInd_apply, hst]; simp
    have hb : μ (S ∩ Wᶜ) ≤ 4⁻¹ := by
      rw [← hW1_comp]; refine measure_mono_ae ?_
      change ∀ᵐ ω ∂(srwaPathLaw G1 hG1_sat assignTF), _
      rw [srwaPathLaw_def]
      refine hae.mono fun ω hω ⟨hS, hWc⟩ ↦ ⟨?_, fun hw1 ↦ hWc (hkeep ω hω hw1)⟩
      dsimp only [S] at hS; rw [noSelUpTo_def] at hS ⊢
      exact Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hS j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
    have hsum_compl : ∑ γ ∈ Finset.univ.filter (fun γ : Fin 2 → Bool ↦ evalCNF F0 γ = false),
        μ (S ∩ walkAtEvent (k' + 1) γ) ≤ μ (S ∩ Wᶜ) := by
      rw [← measure_biUnion_finset (f := fun γ ↦ S ∩ walkAtEvent (k' + 1) γ)
          (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            hab ((mem_walkAtEvent_iff.mp h1.2).symm.trans (mem_walkAtEvent_iff.mp h2.2)))
          (fun γ _ ↦ hmS.inter (measurableSet_walkAtEvent _ γ))]
      refine measure_mono fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop] at hp
      rcases hp with ⟨γ, hγ, hpS, hpW⟩
      refine ⟨hpS, fun hTT ↦ ?_⟩
      have h1 := (mem_walkAtEvent_iff.mp hpW).symm.trans (mem_walkAtEvent_iff.mp hTT)
      rw [h1, evalCNF_F0_TT] at hγ; cases hγ
    rw [lemmaCZwoRHS_apply]
    calc ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false),
          paperC2 F0 hF0_sat L1rv hEntF1 assignTF (k' + 2) γ () *
            paperQ F0 hF0_sat L1rv hEntF1 assignTF (k' + 2) γ ()
        ≤ ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false),
            paperC2 F0 hF0_sat L1rv hEntF1 assignTF (k' + 2) γ () * 1 :=
          Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (by
            rw [paperQ_apply]
            exact probLCond_le_one F0 hF0_sat L1rv hEntF1 _ _ ()
              ((measurableSet_initEvent assignTF).inter
                (measurableSet_walkAtEvent (k' + 1) γ))) zero_le
      _ = (μ S)⁻¹ * ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F0 γ = false),
            μ (S ∩ walkAtEvent (k' + 1) γ) := by
          simp_rw [mul_one, paperC2_noSel, show k' + 2 - 1 = k' + 1 from rfl, ← Finset.mul_sum]; rfl
      _ ≤ (μ S)⁻¹ * μ (S ∩ Wᶜ) := mul_le_mul_of_nonneg_left hsum_compl zero_le
      _ ≤ 2⁻¹ := by
          rw [← ENNReal.div_eq_inv_mul]; refine ENNReal.div_le_of_le_mul ?_
          have hS_split : μ (S ∩ W) + μ (S ∩ Wᶜ) = μ S := by
            rw [← Set.sdiff_eq]; exact measure_inter_add_sdiff _ hmW
          calc μ (S ∩ Wᶜ) = 2⁻¹ * (2 * μ (S ∩ Wᶜ)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
            _ ≤ 2⁻¹ * (μ (S ∩ W) + μ (S ∩ Wᶜ)) := mul_le_mul_of_nonneg_left
                (by rw [two_mul]; exact add_le_add (hb.trans ha) le_rfl) zero_le
            _ = 2⁻¹ * μ S := by rw [hS_split]

private lemma tsum_even_zero_split (f : ℕ → ℝ≥0∞) (h0 : ∀ m : ℕ, f (2 * m) = 0) :
    (∑' i : ℕ, f i) = f 1 + ∑' m' : ℕ, f (2 * m' + 3) := by
  let e : Bool × ℕ ≃ ℕ :=
    { toFun := fun (b, m) ↦ cond b (2 * m) (2 * m + 1)
      invFun := fun k ↦ (decide (k % 2 = 0), k / 2)
      left_inv := fun (b, m) ↦ by cases b <;> simp; omega
      right_inv := fun k ↦ by by_cases h : k % 2 = 0 <;> simp [h] <;> omega }
  rw [← e.tsum_eq, tsum_prod', tsum_fintype, Fintype.sum_bool,
    show (fun m ↦ f (e (true, m))) = fun m ↦ f (2 * m) from rfl,
    show (fun m ↦ f (e (false, m))) = fun m ↦ f (2 * m + 1) from rfl]
  simp only [h0, tsum_zero, zero_add]; rw [tsum_eq_zero_add' CompleteLattice.summable]; rfl

/-- Disproof of `lem:LemmaWithSimpleEquation`: conditioning `W(F ∪ L) = 3` on `Sel(1..3) = 0`
gives `3 / 22`, whereas `P[W(F) = 3 | A(α)] = 1 / 4` (with positive conditioning probability). -/
theorem lemmaWithSimpleEquation_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.1
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLy)
        (satisfiableCNF_union_of_entailsSet hF (hEnt ()))
        (initEvent assignTF ∩ ⋂ j ∈ Finset.Icc 1 3, {p | selInd witnessLy j p = 0}) ≠ 0 ∧
      probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun G ↦ {p | srwaFlips (exampleBaseFormula ∪ G) p = (3 : ℕ∞)})
          (fun G ↦ initEvent assignTF ∩ ⋂ j ∈ Finset.Icc 1 3, {p | selInd G j p = 0}) () ≠
        srwaPathLaw exampleBaseFormula hF assignTF
          {p | srwaFlips exampleBaseFormula p = (3 : ℕ∞)} := by
  have hlhs : probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      (fun G ↦ {p | srwaFlips (F0 ∪ G) p = (3 : ℕ∞)})
      (fun G ↦ initEvent assignTF ∩ noSelUpTo G 3) () = 3 / 22 := by
    rw [probLCond_init_eq F0 hF0_sat (fun _ ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF _ _ ()
        (measurableSet_noSelUpTo L1 3),
      ← mcLaw_init, ProbabilityTheory.cond_apply (measurableSet_noSelUpTo L1 3)]
    change (srwaPathLaw G1 hG1_sat assignTF (noSelUpTo L1 3))⁻¹ *
      srwaPathLaw G1 hG1_sat assignTF (nsFlips 3 3) = 3 / 22
    rw [G1_noSel_vals.2.2.2.2.2, G1_noSel_flips_vals.2]
    exact enn_eq (by simp [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
        (ENNReal.div_ne_zero.mpr ⟨by simp, by finiteness⟩)) (by finiteness))
  have hrhs : srwaPathLaw F0 hF0_sat assignTF {p | srwaFlips F0 p = (3 : ℕ∞)} = 1 / 4 := by
    have h3 := (paperC1_F0_even_odd 1).2.2.2.1
    rw [paperC1_apply] at h3; rw [show (3 : ℕ∞) = ((2 * 1 + 1 : ℕ) : ℕ∞) from rfl, h3]
    exact enn_eq (by simp; norm_num)
  refine ⟨?_, ?_⟩
  · simp only [← noSelUpTo_def]
    rw [srwaUniformPathLaw_init_inter, G1_noSel_vals.2.2.2.2.2]
    exact mul_ne_zero (by norm_num) (ENNReal.div_ne_zero.mpr ⟨by simp, by finiteness⟩)
  · simp only [← noSelUpTo_def]
    rw [hlhs, hrhs]; intro h; have h' := congrArg ENNReal.toReal h; simp at h'; norm_num at h'

/-- Disproof of `lem:LemmaWithCZwoUndQ`: at `k = 2`, the LHS conditional probability is `3 / 4`
while `lemmaCZwoRHS` omits the absorbing solved-state branch and evaluates to `1 / 4`. -/
theorem lemmaWithCZwoUndQ_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.1
    let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ())
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLy) hFL
        (initEvent assignTF ∩ ⋂ j ∈ Finset.Icc 1 (2 - 1), {p | selInd witnessLy j p = 0}) ≠ 0 ∧
      probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun L ↦ {p | selInd L 2 p = 0})
          (fun L ↦ initEvent assignTF ∩ ⋂ j ∈ Finset.Icc 1 (2 - 1), {p | selInd L j p = 0}) () ≠
        lemmaCZwoRHS exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt assignTF 2 () := by
  have hinter : noSelUpTo L1 1 ∩ {p | selInd L1 2 p = 0} = noSelUpTo L1 2 := by
    ext p; simp only [noSelUpTo_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Finset.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, h 2 ⟨by omega,
      le_rfl⟩⟩⟩
    rcases Nat.eq_or_lt_of_le hj.2 with rfl | _
    · exact h2
    · exact h1 j ⟨hj.1, by omega⟩
  have hlhs : probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      (fun L ↦ {p | selInd L 2 p = 0}) (fun L ↦ initEvent assignTF ∩ noSelUpTo L 1) () = 3 / 4 := by
    rw [probLCond_init_eq F0 hF0_sat (fun _ ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF _ _ ()
        (measurableSet_noSelUpTo L1 1),
      ← mcLaw_init, ProbabilityTheory.cond_apply (measurableSet_noSelUpTo L1 1)]
    change (srwaPathLaw G1 hG1_sat assignTF (noSelUpTo L1 1))⁻¹ *
      srwaPathLaw G1 hG1_sat assignTF (noSelUpTo L1 1 ∩ {p | selInd L1 2 p = 0}) = 3 / 4
    rw [hinter, G1_noSel_vals.1, G1_noSel_vals.2.2.2.1]
    exact enn_eq (by simp [ENNReal.toReal_mul, ENNReal.toReal_div]; norm_num)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) (by finiteness))
  refine ⟨?_, ?_⟩
  · simp only [← noSelUpTo_def]
    rw [srwaUniformPathLaw_init_inter, G1_noSel_vals.1]; norm_num
  · simp only [← noSelUpTo_def]
    rw [hlhs, lemmaCZwo_k123.2.1]; intro h; have h' := congrArg ENNReal.toReal h; simp at h'
    norm_num at h'

/-- Disproof of `cor:ExpressionEAnaDone`: at `i = 3`, the LHS joint event probability is
`3 / 64`, whereas `expressionEAnaDoneRHS` equals `1 / 128`. -/
theorem expressionEAnaDone_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.1
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLy)
        (satisfiableCNF_union_of_entailsSet hF (hEnt ()))
        (initEvent assignTF ∩ neverSelEvent witnessLy) ≠ 0 ∧
      probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
        probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun L ↦ {p | srwaFlips (exampleBaseFormula ∪ L) p = (3 : ℕ∞)})
          (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () ≠
        expressionEAnaDoneRHS exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt assignTF 3 ()
          := by
  have hnev_pos : srwaPathLaw G1 hG1_sat assignTF (neverSelEvent L1) ≠ 0 := by
    have hae := ae_srwa_neverSel_inter_flips_eq hG1_sat assignTF 1
    rw [← noSelUpTo_def] at hae
    have hge : 4⁻¹ ≤ srwaPathLaw G1 hG1_sat assignTF (neverSelEvent L1) := by
      rw [← G1_noSel_flips_vals.1, ← measure_congr hae]; exact measure_mono Set.inter_subset_left
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hge)
  have hlhs : probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
      probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ {p | srwaFlips (F0 ∪ L) p = (3 : ℕ∞)})
        (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () = 3 / 64 := by
    simp only [probLCond_apply]
    have hae := ae_srwa_neverSel_inter_flips_eq hG1_sat assignTF 3
    rw [← noSelUpTo_def] at hae
    rw [← cond_cond_eq_cond_inter (measurableSet_initEvent assignTF)
        (measurableSet_neverSelEvent L1), srwaUniformPathLaw_cond_initEvent, mul_comm,
      cond_mul_eq_inter (measurableSet_neverSelEvent L1)]
    exact (measure_congr hae).trans G1_noSel_flips_vals.2
  have hrhs : expressionEAnaDoneRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      assignTF 3 () = 1 / 128 := by
    rw [expressionEAnaDoneRHS_apply, (paperC1_F0_even_odd 1).2.2.2.1,
      Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      one_mul, lemmaCZwo_k123.1, lemmaCZwo_k123.2.1, lemmaCZwo_k123.2.2]
    exact enn_eq (by simp; norm_num)
  refine ⟨?_, ?_⟩
  · change srwaUniformPathLaw G1 hG1_sat (initEvent assignTF ∩ neverSelEvent L1) ≠ 0
    rw [srwaUniformPathLaw_init_inter]; exact mul_ne_zero (by norm_num) hnev_pos
  · change probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
      probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ {p | srwaFlips (F0 ∪ L) p = (3 : ℕ∞)})
        (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () ≠
      expressionEAnaDoneRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF 3 ()
    rw [hlhs, hrhs]; intro h; have h' := congrArg ENNReal.toReal h; simp at h'; norm_num at h'

/-- Disproof of `recap:InfiniteCaseDone` (and `prop:InfiniteCaseInformal`): the true LHS
satisfies `25 / 64 ≤ LHS`, while `recapInfiniteCaseDoneRHS ≤ 5 / 16 < 25 / 64`. -/
theorem infiniteCaseDone_disproof :
    let hF := standing_nonvacuity.2.2.1
    let hEnt : ∀ _ : Unit, EntailsSet exampleBaseFormula witnessLy :=
      fun _ ↦ standing_nonvacuity.2.2.2.2.2.2.2.2.2.1
    let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ())
    srwaUniformPathLaw (exampleBaseFormula ∪ witnessLy) hFL
        (initEvent assignTF ∩ neverSelEvent witnessLy) ≠ 0 ∧
      probLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
        ERLCond exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () ≠
        recapInfiniteCaseDoneRHS exampleBaseFormula hF (fun _ : Unit ↦ witnessLy) hEnt
          assignTF () := by
  have hlhs_ge : 25 / 64 ≤ probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
      ERLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () := by
    rw [infCase_eq_tsum_prob_mul]
    have hsum_le := sum_le_tsum ({1, 3} : Finset ℕ) (f := fun i : ℕ ↦
      probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
        probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun L ↦ {p | srwaFlips (F0 ∪ L) p = (i : ℕ∞)})
          (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () * (i : ℝ≥0∞))
    have hterm : ∀ i : ℕ, probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
        (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent assignTF) () *
        probLCond F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
          (fun L ↦ {p | srwaFlips (F0 ∪ L) p = (i : ℕ∞)})
          (fun L ↦ initEvent assignTF ∩ neverSelEvent L) () =
        srwaPathLaw G1 hG1_sat assignTF (nsFlips i i) := fun i ↦ by
      simp only [probLCond_apply]
      have hae := ae_srwa_neverSel_inter_flips_eq hG1_sat assignTF i
      rw [← noSelUpTo_def] at hae
      rw [← cond_cond_eq_cond_inter (measurableSet_initEvent assignTF)
          (measurableSet_neverSelEvent L1), srwaUniformPathLaw_cond_initEvent, mul_comm,
        cond_mul_eq_inter (measurableSet_neverSelEvent L1)]
      exact measure_congr hae
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), hterm 1, hterm 3, G1_noSel_flips_vals.1,
      G1_noSel_flips_vals.2] at hsum_le
    refine le_trans (le_of_eq (enn_eq (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul]
      simp [ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num))) hsum_le
  have hrhs_le : recapInfiniteCaseDoneRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly)
      assignTF () ≤ 5 / 16 := by
    let g : ℕ → ℝ≥0∞ := fun i ↦
      expressionEAnaDoneRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF i () *
        (i : ℝ≥0∞)
    have hzero : ∀ m : ℕ, g (2 * m) = 0 := fun m ↦ by
      dsimp only [g]; rw [expressionEAnaDoneRHS_apply, (paperC1_F0_even_odd m).1, zero_mul,
        zero_mul]
    have hg1 : g 1 = 4⁻¹ := by
      dsimp only [g]; rw [expressionEAnaDoneRHS_apply, (paperC1_F0_even_odd 0).2.2.2.1,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ 1), Finset.Icc_eq_empty (by omega),
        Finset.prod_empty, one_mul, lemmaCZwo_k123.1]
      exact enn_eq (by simp; norm_num)
    have hg_odd : ∀ m' : ℕ, g (2 * m' + 3) ≤ (3 / 64 : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ m' := fun m' ↦ by
      have hlin : 2 * m' + 3 ≤ 3 * 2 ^ m' := by
        induction m' with
        | zero => norm_num
        | succ k ih => have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
      dsimp only [g]; rw [expressionEAnaDoneRHS_apply,
        show 2 * m' + 3 = 2 * (m' + 1) + 1 by omega, (paperC1_F0_even_odd (m' + 1)).2.2.2.1]
      have hprod : (∏ k ∈ Finset.Icc 1 (2 * m' + 3),
          lemmaCZwoRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF k ()) ≤
          8⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (2 * m' + 1) := by
        have hIcc : Finset.Icc 1 (2 * m' + 3) =
            insert 1 (insert 2 (Finset.Icc 3 (2 * m' + 3))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          lemmaCZwo_k123.1, lemmaCZwo_k123.2.1]
        have htail : (∏ k ∈ Finset.Icc 3 (2 * m' + 3),
            lemmaCZwoRHS F0 hF0_sat (fun _ : Unit ↦ L1) (fun _ ↦ hEnt_F0_Ly) assignTF k ()) ≤
            (2⁻¹ : ℝ≥0∞) ^ (2 * m' + 1) := by
          calc _ ≤ ∏ _ ∈ Finset.Icc 3 (2 * m' + 3), (2⁻¹ : ℝ≥0∞) :=
                Finset.prod_le_prod fun k hk ↦
                  lemmaCZwo_le_half k (by have := (Finset.mem_Icc.mp hk).1; omega)
            _ = (2⁻¹ : ℝ≥0∞) ^ (2 * m' + 1) := by
                rw [Finset.prod_const, Nat.card_Icc, show 2 * m' + 3 + 1 - 3 = 2 * m' + 1 by omega]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail zero_le) zero_le).trans_eq ?_
        rw [← mul_assoc]; congr 1
        exact enn_eq (by simp; norm_num)
      have hpow : (2⁻¹ : ℝ≥0∞) ^ (m' + 2) * (8⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (2 * m' + 1)) =
          64⁻¹ * (8⁻¹ : ℝ≥0∞) ^ m' := by
        refine enn_eq ?_
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        rw [show (8 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
          show (64 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 6 by norm_num, ← pow_add]
        congr 1; ring
      have hlinE : ((2 * (m' + 1) + 1 : ℕ) : ℝ≥0∞) ≤ 3 * (2 : ℝ≥0∞) ^ m' := by
        exact_mod_cast (show 2 * (m' + 1) + 1 ≤ 3 * 2 ^ m' by omega)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod zero_le) zero_le).trans ?_
      rw [hpow]
      refine (mul_le_mul_of_nonneg_left hlinE zero_le).trans_eq ?_
      refine enn_eq ?_
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div,
        ENNReal.toReal_ofNat]
      have h2 : (2 : ℝ)⁻¹ ^ m' * (2 : ℝ) ^ m' = 1 := by rw [← mul_pow]; norm_num
      rw [show (8 : ℝ)⁻¹ = (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow]
      calc (64⁻¹ * (4⁻¹ ^ m' * 2⁻¹ ^ m') * (3 * 2 ^ m') : ℝ)
          = (3 / 64) * 4⁻¹ ^ m' * (2⁻¹ ^ m' * 2 ^ m') := by ring
        _ = (3 / 64) * 4⁻¹ ^ m' := by rw [h2, mul_one]
    rw [recapInfiniteCaseDoneRHS_apply]; change (∑' i : ℕ, g i) ≤ 5 / 16
    rw [tsum_even_zero_split g hzero, hg1]
    have hgeom : (∑' m' : ℕ, g (2 * m' + 3)) ≤ 1 / 16 := by
      calc (∑' m' : ℕ, g (2 * m' + 3))
          ≤ ∑' m' : ℕ, (3 / 64 : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ m' := tsum_le_tsum hg_odd
        _ = (3 / 64 : ℝ≥0∞) * ∑' m' : ℕ, (4⁻¹ : ℝ≥0∞) ^ m' := ENNReal.tsum_mul_left
        _ = (3 / 64 : ℝ≥0∞) * (1 - (4⁻¹ : ℝ≥0∞))⁻¹ := by rw [ENNReal.tsum_geometric]
        _ = 1 / 16 := by
            have hnt : (1 - (4⁻¹ : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by
              intro h; have h' := congrArg ENNReal.toReal h
              rw [ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)] at h'
              simp at h'; norm_num at h')
            refine enn_eq ?_ (ENNReal.mul_ne_top (by finiteness) hnt)
            rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
              ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
            simp [ENNReal.toReal_div]; norm_num
    refine (add_le_add le_rfl hgeom).trans_eq ?_
    exact enn_eq (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; simp [ENNReal.toReal_div]; norm_num)
  exact ⟨expressionEAnaDone_disproof.1, fun heq ↦ by
    rw [heq] at hlhs_ge
    have h' := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr
      (hlhs_ge.trans hrhs_le)
    simp [ENNReal.toReal_div] at h'; norm_num at h'⟩

end InfiniteCaseDisproofs

end Papers.arxiv_2210_13159
