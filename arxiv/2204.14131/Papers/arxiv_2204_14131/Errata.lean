module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.Probability

/-!
# Genuine-Carrier Counterexamples for Compiled Source Discrepancies

This module establishes concrete counterexamples on canonical finite Boolean algebras for the
compiled mathematical statements in `main.tex` (`arXiv:2204.14131`)
that fail verbatim as printed under the paper's standing assumptions:

1. **Lemma 3.2 (`main.tex` lines 501–507)** (`errata_lemma_3_2_compl`, `errata_lemma_3_2_inf`,
   `errata_lemma_3_2_sup`): literal syntactic commutation `(\neg t)^w = \neg t^w`,
   `(t \land s)^w = t^w \land s^w`, and `(t \lor s)^w = t^w \lor s^w` fails on `Set (Fin 2)` at
   atom `{0}`, because `reduct` applies Definition 3.1(2) constant-elimination reductions at the
   top constructor. (Repaired in `Reducts.lean` via `normCompl`, `normInf`, `normSup`.)
2. **Example 3.9 (`main.tex` line 795)** (`errata_ex3_9`): the first branch prints
   `w \models a b (c d \lor \bar{e} b)` in place of `w \models a b (c d \lor \bar{e} f)`.
   (Repaired in `Prevision.lean` in `ex3_9_randQty`.)
3. **Proposition 4.3 (`main.tex` line 905)** (`errata_prop_4_3_substi`): subterm replacement
   `X_t = X_{t'}` under a *single* fixed conditional probability `P` satisfying `\mathbf{b}(s) =
   \mathbf{b}(s')` and `\forall w \models \mathbf{b}(s), X_{s^w} = X_{s'^w}` fails on `Set (Fin 4)`
   with the strictly positive uniform conditional probability `P`. (Repaired in `Properties.lean`
   by assuming equivalence under all conditional probabilities or syntactic `w`-reduct equality.)
4. **Example 5.5 (`main.tex` lines 1113 and 1118)** (`errata_ex5_5`): the first summand omits the
   opening parenthesis around `c d \lor \bar{e} f` and the sixth summand omits `\bar{f}` in
   `a b \bar{c} d \bar{f}`. (Repaired in `Probability.lean` in `ex5_5_termProb`.)
5. **Appendix A2, Proposition 4.4(6) (`main.tex` line 1287)** (`errata_appA2_prop_4_4_6`): the
   printed distributive equation `X_{t \lor (s \land r)} = X_{(t \land s) \lor (t \lor r)}` fails on
   `Bool` (misprint for `X_{t \land (s \lor r)} = X_{(t \land s) \lor (t \land r)}`).

## Main declarations

- `Papers.«arxiv-2204.14131».errata_lemma_3_2_compl`
- `Papers.«arxiv-2204.14131».errata_lemma_3_2_inf`
- `Papers.«arxiv-2204.14131».errata_lemma_3_2_sup`
- `Papers.«arxiv-2204.14131».errata_ex3_9`
- `Papers.«arxiv-2204.14131».errata_prop_4_3_substi`
- `Papers.«arxiv-2204.14131».errata_ex5_5`
- `Papers.«arxiv-2204.14131».errata_appA2_prop_4_4_6`
-/

public section

namespace Papers.arxiv_2204_14131

/-! ### Syntactic commutation counterexamples on Set (Fin 2) -/

section Lemma32Errata

private lemma fin2_zero_isAtom : IsAtom ({0} : Set (Fin 2)) :=
  BooleanAlgebra.exists_atom_and_nonAtom_set_fin_two.1

private lemma fin2_one_ne_bot : ({1} : Set (Fin 2)) ≠ ⊥ := by
  change ({1} : Set (Fin 2)) ≠ ∅
  exact Set.singleton_ne_empty 1

private def fin2AtomZero : Atom (Set (Fin 2)) :=
  ⟨{0}, fin2_zero_isAtom⟩

private def fin2NonBotZero : NonBot (Set (Fin 2)) :=
  ⟨{0}, fin2_zero_isAtom.ne_bot⟩

private def fin2NonBotOne : NonBot (Set (Fin 2)) :=
  ⟨{1}, fin2_one_ne_bot⟩

/-- Counterexample to literal complement commutation for `reduct`: `reduct w (.compl t)` is
`.bot`, whereas `.compl (reduct w t)` is `.compl .top`, on `Set (Fin 2)` at atom `{0}`. -/
theorem errata_lemma_3_2_compl :
    ∃ (w : Atom (Set (Fin 2))) (t : CondTerm (Set (Fin 2))),
      reduct w (.compl t) ≠ .compl (reduct w t) := by
  let t : CondTerm (Set (Fin 2)) := basicTerm ({0} : Set (Fin 2)) fin2NonBotZero
  have ht : reduct fin2AtomZero t = .top :=
    reduct_var_of_models (models_iff.mpr le_rfl) (models_iff.mpr le_rfl)
  refine ⟨fin2AtomZero, t, ?_⟩
  rw [reduct_compl, ht, normCompl_top]
  simp

/-- Counterexample on `Set (Fin 2)` to literal conjunction commutation for `reduct`:
`reduct w (.inf t s) = s` while `.inf (reduct w t) (reduct w s) = .inf .top s`. -/
theorem errata_lemma_3_2_inf :
    ∃ (w : Atom (Set (Fin 2))) (t s : CondTerm (Set (Fin 2))),
      reduct w (.inf t s) ≠ .inf (reduct w t) (reduct w s) := by
  let t : CondTerm (Set (Fin 2)) := basicTerm ({0} : Set (Fin 2)) fin2NonBotZero
  let s : CondTerm (Set (Fin 2)) := basicTerm ({1} : Set (Fin 2)) fin2NonBotOne
  have ht : reduct fin2AtomZero t = .top :=
    reduct_var_of_models (models_iff.mpr le_rfl) (models_iff.mpr le_rfl)
  have hs : reduct fin2AtomZero s = s :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({0} ⊆ ({1} : Set (Fin 2))); simp)
  refine ⟨fin2AtomZero, t, s, ?_⟩
  rw [reduct_inf, ht, hs, normInf_top_left]
  intro h
  have h1 : s = .var ({1}, fin2NonBotOne) := by dsimp only [s]; rw [basicTerm_def]
  rw [h1] at h
  cases h

/-- Counterexample on `Set (Fin 2)` to literal disjunction commutation for `reduct`:
`reduct w (.sup t s) = .top` while `.sup (reduct w t) (reduct w s) = .sup .top s`. -/
theorem errata_lemma_3_2_sup :
    ∃ (w : Atom (Set (Fin 2))) (t s : CondTerm (Set (Fin 2))),
      reduct w (.sup t s) ≠ .sup (reduct w t) (reduct w s) := by
  let t : CondTerm (Set (Fin 2)) := basicTerm ({0} : Set (Fin 2)) fin2NonBotZero
  let s : CondTerm (Set (Fin 2)) := basicTerm ({1} : Set (Fin 2)) fin2NonBotOne
  have ht : reduct fin2AtomZero t = .top :=
    reduct_var_of_models (models_iff.mpr le_rfl) (models_iff.mpr le_rfl)
  have hs : reduct fin2AtomZero s = s :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({0} ⊆ ({1} : Set (Fin 2))); simp)
  refine ⟨fin2AtomZero, t, s, ?_⟩
  rw [reduct_sup, ht, hs, normSup_top_left]
  simp

end Lemma32Errata

/-! ### Proposition 4.3: fixed-P subterm substitution counterexample on Set (Fin 4) -/

section Prop43Errata

private lemma fin4_singleton_isAtom (i : Fin 4) : IsAtom ({i} : Set (Fin 4)) := by
  refine BooleanAlgebra.isAtom_iff_le_or_disjoint.mpr ⟨by simp, fun s ↦ ?_⟩
  by_cases hi : i ∈ s
  · exact Or.inl (Set.singleton_subset_iff.mpr hi)
  · exact Or.inr (Set.disjoint_singleton_left.mpr hi)

private def fin4Atom (i : Fin 4) : Atom (Set (Fin 4)) :=
  ⟨{i}, fin4_singleton_isAtom i⟩

private lemma atom_fin4_cases (w : Atom (Set (Fin 4))) :
    w = fin4Atom 0 ∨ w = fin4Atom 1 ∨ w = fin4Atom 2 ∨ w = fin4Atom 3 := by
  have hne : w.1.Nonempty := Set.nonempty_iff_ne_empty.mpr w.2.ne_bot
  obtain ⟨i, hi⟩ := hne
  have heq : w = fin4Atom i := Subtype.ext (((w.2.le_iff_eq (fin4_singleton_isAtom i).ne_bot).mp
    (Set.singleton_subset_iff.mpr hi)).symm)
  fin_cases i
  · exact Or.inl heq
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr (Or.inl heq))
  · exact Or.inr (Or.inr (Or.inr heq))

private noncomputable def fin4UniformProbMeasure : BooleanAlgebra.ProbMeasure (Set (Fin 4)) :=
  BooleanAlgebra.ProbMeasure.ofWeights (fun _ : Fin 4 ↦ (1 / 4 : ℝ))
    (fun _ ↦ by norm_num)
    (by simp)

private lemma fin4UniformProbMeasure_singleton (i : Fin 4) :
    fin4UniformProbMeasure ({i} : Set (Fin 4)) = 1 / 4 := by
  change ∑ x : Fin 4, ({i} : Set (Fin 4)).indicator (fun _ ↦ (1 / 4 : ℝ)) x = 1 / 4
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Set.indicator_of_notMem (show j ∉ ({i} : Set (Fin 4)) from hji)]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma fin4UniformProbMeasure_strictlyPositive :
    fin4UniformProbMeasure.IsStrictlyPositive := by
  rw [BooleanAlgebra.ProbMeasure.isStrictlyPositive_iff]
  intro s hs
  by_contra hne
  have hsn : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨i, hi⟩ := hsn
  have hle : fin4UniformProbMeasure ({i} : Set (Fin 4)) ≤ fin4UniformProbMeasure s :=
    fin4UniformProbMeasure.mono (Set.singleton_subset_iff.mpr hi)
  have hval := fin4UniformProbMeasure_singleton i
  linarith

private noncomputable def fin4UniformCondProb : CondProb (Set (Fin 4)) :=
  CondProb.ofStrictlyPositive fin4UniformProbMeasure fin4UniformProbMeasure_strictlyPositive

private lemma eval_fin4Uniform (a : Set (Fin 4)) (b : NonBot (Set (Fin 4)))
    (i : Fin 4) (hi : i ∈ b.1) (j : Fin 4) (hj : j ∈ b.1) (hij : i ≠ j)
    (hb : ∀ k : Fin 4, k ∈ b.1 → k = i ∨ k = j)
    (ha : a = {i}) :
    fin4UniformCondProb.eval a b = 1 / 2 := by
  classical
  have hbeq : b.1 = ({i, j} : Set (Fin 4)) := by
    ext k
    constructor
    · intro hk; rcases hb k hk with rfl | rfl <;> simp
    · rintro (rfl | rfl) <;> assumption
  have hpair : fin4UniformProbMeasure b.1 = 1 / 2 := by
    rw [hbeq]
    have hd : Disjoint ({i} : Set (Fin 4)) {j} := Set.disjoint_singleton.mpr hij
    rw [show ({i, j} : Set (Fin 4)) = {i} ⊔ {j} by ext k; simp [or_comm],
      fin4UniformProbMeasure.map_sup_disjoint hd,
      fin4UniformProbMeasure_singleton i, fin4UniformProbMeasure_singleton j]
    norm_num
  have hainf : a ⊓ b.1 = {i} := by
    rw [ha]; exact inf_eq_left.mpr (Set.singleton_subset_iff.mpr hi)
  have han : fin4UniformProbMeasure (a ⊓ b.1) = 1 / 4 := by
    rw [hainf, fin4UniformProbMeasure_singleton i]
  rw [fin4UniformCondProb, CondProb.eval_ofStrictlyPositive,
    BooleanAlgebra.ProbMeasure.condProb_def, han, hpair]
  norm_num

private lemma eval_fin4Uniform_triple (b : NonBot (Set (Fin 4))) (hb : b.1 = {1, 2, 3})
    (i : Fin 4) (hi : i ∈ b.1) :
    fin4UniformCondProb.eval (fin4Atom i).1 b = 1 / 3 := by
  have hsum : fin4UniformProbMeasure b.1 = 3 / 4 := by
    rw [hb]
    have h1 : Disjoint ({1} : Set (Fin 4)) ({2} ⊔ {3}) := by simp
    have h2 : Disjoint ({2} : Set (Fin 4)) {3} := by simp
    have hu : ({1, 2, 3} : Set (Fin 4)) = ({1} : Set (Fin 4)) ⊔ ({2} ⊔ {3}) := by
      ext k; simp; tauto
    rw [hu, fin4UniformProbMeasure.map_sup_disjoint h1, fin4UniformProbMeasure.map_sup_disjoint h2,
      fin4UniformProbMeasure_singleton 1, fin4UniformProbMeasure_singleton 2,
      fin4UniformProbMeasure_singleton 3]
    norm_num
  have hinf : (fin4Atom i).1 ⊓ b.1 = {i} := by
    change ({i} : Set (Fin 4)) ⊓ b.1 = {i}
    exact inf_eq_left.mpr (Set.singleton_subset_iff.mpr hi)
  have hnum : fin4UniformProbMeasure ((fin4Atom i).1 ⊓ b.1) = 1 / 4 := by
    rw [hinf, fin4UniformProbMeasure_singleton i]
  rw [fin4UniformCondProb, CondProb.eval_ofStrictlyPositive,
    BooleanAlgebra.ProbMeasure.condProb_def, hnum, hsum]
  norm_num

/-- Counterexample to fixed-`P` uniform subterm substitution on `Set (Fin 4)` equipped with the
strictly positive uniform conditional probability `P`: we exhibit a subterm `s` of `t = s \land p₁`
and a replacement `s'` with `t' = s' \land p₁` such that `\mathbf{b}(s) = \mathbf{b}(s')` and
`X_{s^w} = X_{s'^w}` under `P` for all `w \models \mathbf{b}(s)`, yet `X_t \ne X_{t'}` under `P`.
-/
theorem errata_prop_4_3_substi :
    ∃ (P : CondProb (Set (Fin 4)))
      (s s' u : CondTerm (Set (Fin 4))),
      let t := FreeBooleanAlgebra.Term.inf s u
      let t' := FreeBooleanAlgebra.Term.inf s' u
      P.uncondMeasure.IsStrictlyPositive ∧
      antecedentJoin s = antecedentJoin s' ∧
      (∀ w : Atom (Set (Fin 4)), Models w (antecedentJoin s) →
        randQty P (reduct w s) = randQty P (reduct w s')) ∧
      randQty P t ≠ randQty P t' := by
  classical
  have h12ne : ({1, 2} : Set (Fin 4)) ≠ ⊥ := by
    change ({1, 2} : Set (Fin 4)) ≠ ∅
    exact Set.nonempty_iff_ne_empty.mp ⟨1, by simp⟩
  have h23ne : ({2, 3} : Set (Fin 4)) ≠ ⊥ := by
    change ({2, 3} : Set (Fin 4)) ≠ ∅
    exact Set.nonempty_iff_ne_empty.mp ⟨2, by simp⟩
  have h13ne : ({1, 3} : Set (Fin 4)) ≠ ⊥ := by
    change ({1, 3} : Set (Fin 4)) ≠ ∅
    exact Set.nonempty_iff_ne_empty.mp ⟨1, by simp⟩
  have h123ne : ({1, 2, 3} : Set (Fin 4)) ≠ ⊥ := by
    change ({1, 2, 3} : Set (Fin 4)) ≠ ∅
    exact Set.nonempty_iff_ne_empty.mp ⟨1, by simp⟩
  let b12 : NonBot (Set (Fin 4)) := ⟨{1, 2}, h12ne⟩
  let b23 : NonBot (Set (Fin 4)) := ⟨{2, 3}, h23ne⟩
  let b13 : NonBot (Set (Fin 4)) := ⟨{1, 3}, h13ne⟩
  let b123 : NonBot (Set (Fin 4)) := ⟨{1, 2, 3}, h123ne⟩
  let bAll : NonBot (Set (Fin 4)) := ⟨Set.univ, top_ne_bot⟩
  let p1 : CondTerm (Set (Fin 4)) := basicTerm {1} b12
  let p2 : CondTerm (Set (Fin 4)) := basicTerm {2} b23
  let p3 : CondTerm (Set (Fin 4)) := basicTerm {3} b13
  let r1 : CondTerm (Set (Fin 4)) := .sup (.inf p1 p2) (.sup (.inf p2 p3) (.inf p3 p1))
  let r2 : CondTerm (Set (Fin 4)) := .compl r1
  let c0 : CondTerm (Set (Fin 4)) := basicTerm {0} bAll
  let s : CondTerm (Set (Fin 4)) := .inf c0 r1
  let s' : CondTerm (Set (Fin 4)) := .inf c0 r2
  let P := fin4UniformCondProb
  have hp1_eval : P.eval {1} b12 = 1 / 2 :=
    eval_fin4Uniform {1} b12 1 (by simp [b12]) 2 (by simp [b12]) (by decide)
      (fun k hk ↦ (Set.mem_insert_iff.mp hk).imp_right Set.mem_singleton_iff.mp) rfl
  have hp2_eval : P.eval {2} b23 = 1 / 2 :=
    eval_fin4Uniform {2} b23 2 (by simp [b23]) 3 (by simp [b23]) (by decide)
      (fun k hk ↦ (Set.mem_insert_iff.mp hk).imp_right Set.mem_singleton_iff.mp) rfl
  have hp3_eval : P.eval {3} b13 = 1 / 2 :=
    eval_fin4Uniform {3} b13 3 (by simp [b13]) 1 (by simp [b13]) (by decide)
      (fun k hk ↦ ((Set.mem_insert_iff.mp hk).imp_right Set.mem_singleton_iff.mp).symm) rfl
  have hw0_models_bAll : Models (fin4Atom 0) bAll.1 := models_iff.mpr le_top
  have hm_c0_0 : reduct (fin4Atom 0) c0 = .top :=
    reduct_var_of_models hw0_models_bAll (models_iff.mpr le_rfl)
  have hm_c0_1 : reduct (fin4Atom 1) c0 = .bot :=
    reduct_var_of_models_compl (models_iff.mpr le_top)
      (by rw [models_iff]; change ¬ ({1} ⊆ ({0} : Set (Fin 4))); simp)
  have hm_c0_2 : reduct (fin4Atom 2) c0 = .bot :=
    reduct_var_of_models_compl (models_iff.mpr le_top)
      (by rw [models_iff]; change ¬ ({2} ⊆ ({0} : Set (Fin 4))); simp)
  have hm_c0_3 : reduct (fin4Atom 3) c0 = .bot :=
    reduct_var_of_models_compl (models_iff.mpr le_top)
      (by rw [models_iff]; change ¬ ({3} ⊆ ({0} : Set (Fin 4))); simp)
  have hp1_0 : reduct (fin4Atom 0) p1 = p1 :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({0} ⊆ ({1, 2} : Set (Fin 4))); simp)
  have hp2_0 : reduct (fin4Atom 0) p2 = p2 :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({0} ⊆ ({2, 3} : Set (Fin 4))); simp)
  have hp3_0 : reduct (fin4Atom 0) p3 = p3 :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({0} ⊆ ({1, 3} : Set (Fin 4))); simp)
  have hp1_1 : reduct (fin4Atom 1) p1 = .top :=
    reduct_var_of_models
      (by rw [models_iff]; change ({1} ⊆ ({1, 2} : Set (Fin 4))); simp)
      (models_iff.mpr le_rfl)
  have hp2_1 : reduct (fin4Atom 1) p2 = p2 :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({1} ⊆ ({2, 3} : Set (Fin 4))); simp)
  have hp3_1 : reduct (fin4Atom 1) p3 = .bot :=
    reduct_var_of_models_compl
      (by rw [models_iff]; change ({1} ⊆ ({1, 3} : Set (Fin 4))); simp)
      (by rw [models_iff]; change ¬ ({1} ⊆ ({3} : Set (Fin 4))); simp)
  have hp1_2 : reduct (fin4Atom 2) p1 = .bot :=
    reduct_var_of_models_compl
      (by rw [models_iff]; change ({2} ⊆ ({1, 2} : Set (Fin 4))); simp)
      (by rw [models_iff]; change ¬ ({2} ⊆ ({1} : Set (Fin 4))); simp)
  have hp2_2 : reduct (fin4Atom 2) p2 = .top :=
    reduct_var_of_models
      (by rw [models_iff]; change ({2} ⊆ ({2, 3} : Set (Fin 4))); simp)
      (models_iff.mpr le_rfl)
  have hp3_2 : reduct (fin4Atom 2) p3 = p3 :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({2} ⊆ ({1, 3} : Set (Fin 4))); simp)
  have hp1_3 : reduct (fin4Atom 3) p1 = p1 :=
    reduct_var_of_not_models
      (by rw [models_iff]; change ¬ ({3} ⊆ ({1, 2} : Set (Fin 4))); simp)
  have hp2_3 : reduct (fin4Atom 3) p2 = .bot :=
    reduct_var_of_models_compl
      (by rw [models_iff]; change ({3} ⊆ ({2, 3} : Set (Fin 4))); simp)
      (by rw [models_iff]; change ¬ ({3} ⊆ ({2} : Set (Fin 4))); simp)
  have hp3_3 : reduct (fin4Atom 3) p3 = .top :=
    reduct_var_of_models
      (by rw [models_iff]; change ({3} ⊆ ({1, 3} : Set (Fin 4))); simp)
      (models_iff.mpr le_rfl)
  have hp1_nc : HasNoConst p1 := by dsimp only [p1]; rw [basicTerm_def]; exact HasNoConst.var _
  have hp2_nc : HasNoConst p2 := by dsimp only [p2]; rw [basicTerm_def]; exact HasNoConst.var _
  have hp3_nc : HasNoConst p3 := by dsimp only [p3]; rw [basicTerm_def]; exact HasNoConst.var _
  have hr1_noConst : HasNoConst r1 :=
    HasNoConst.sup (HasNoConst.inf hp1_nc hp2_nc)
      (HasNoConst.sup (HasNoConst.inf hp2_nc hp3_nc) (HasNoConst.inf hp3_nc hp1_nc))
  have hjoin_r1 : antecedentJoin r1 = {1, 2, 3} := by
    have h12 : (condSet (.inf p1 p2)).Nonempty :=
      ⟨({1}, b12), mem_condSet_inf.mpr (Or.inl (by simp [p1]))⟩
    have h23 : (condSet (.inf p2 p3)).Nonempty :=
      ⟨({2}, b23), mem_condSet_inf.mpr (Or.inl (by simp [p2]))⟩
    have h31 : (condSet (.inf p3 p1)).Nonempty :=
      ⟨({3}, b13), mem_condSet_inf.mpr (Or.inl (by simp [p3]))⟩
    have hne_rhs : (condSet (.sup (.inf p2 p3) (.inf p3 p1))).Nonempty :=
      ⟨({2}, b23), mem_condSet_sup.mpr (Or.inl (mem_condSet_inf.mpr (Or.inl (by simp [p2]))))⟩
    rw [antecedentJoin_sup_of_nonempty h12 hne_rhs,
      antecedentJoin_inf_of_nonempty ⟨({1}, b12), by simp [p1]⟩ ⟨({2}, b23), by simp [p2]⟩,
      antecedentJoin_sup_of_nonempty h23 h31,
      antecedentJoin_inf_of_nonempty ⟨({2}, b23), by simp [p2]⟩ ⟨({3}, b13), by simp [p3]⟩,
      antecedentJoin_inf_of_nonempty ⟨({3}, b13), by simp [p3]⟩ ⟨({1}, b12), by simp [p1]⟩]
    simp only [p1, p2, p3, antecedentJoin_basicTerm]
    ext k; fin_cases k <;> simp [b12, b23, b13]
  have hr1_0 : reduct (fin4Atom 0) r1 = r1 := by
    have hnot : ¬ Models (fin4Atom 0) (antecedentJoin r1) := by
      rw [hjoin_r1, models_iff]
      change ¬ ({0} ⊆ ({1, 2, 3} : Set (Fin 4)))
      simp
    exact reduct_eq_self_of_not_models (isReduced_iff.mpr (Or.inr (Or.inr hr1_noConst))) hnot
  have hr2_0 : reduct (fin4Atom 0) r2 = r2 := by
    rw [reduct_compl, hr1_0, hr1_noConst.normCompl_eq]
  have hr1_1 : reduct (fin4Atom 1) r1 = p2 := by simp [r1, hp1_1, hp2_1, hp3_1]
  have hr1_2 : reduct (fin4Atom 2) r1 = p3 := by simp [r1, hp1_2, hp2_2, hp3_2]
  have hr1_3 : reduct (fin4Atom 3) r1 = p1 := by simp [r1, hp1_3, hp2_3, hp3_3]
  have hr2_1 : reduct (fin4Atom 1) r2 = .compl p2 := by
    rw [reduct_compl, hr1_1]; dsimp only [p2]; rw [basicTerm_def, normCompl_var]
  have hr2_2 : reduct (fin4Atom 2) r2 = .compl p3 := by
    rw [reduct_compl, hr1_2]; dsimp only [p3]; rw [basicTerm_def, normCompl_var]
  have hr2_3 : reduct (fin4Atom 3) r2 = .compl p1 := by
    rw [reduct_compl, hr1_3]; dsimp only [p1]; rw [basicTerm_def, normCompl_var]
  have hs_0 : reduct (fin4Atom 0) s = r1 := by
    rw [reduct_inf, hm_c0_0, hr1_0, normInf_top_left]
  have hs'_0 : reduct (fin4Atom 0) s' = r2 := by
    rw [reduct_inf, hm_c0_0, hr2_0, normInf_top_left]
  have hs_1 : reduct (fin4Atom 1) s = .bot := by rw [reduct_inf, hm_c0_1, normInf_bot_left]
  have hs_2 : reduct (fin4Atom 2) s = .bot := by rw [reduct_inf, hm_c0_2, normInf_bot_left]
  have hs_3 : reduct (fin4Atom 3) s = .bot := by rw [reduct_inf, hm_c0_3, normInf_bot_left]
  have hs'_1 : reduct (fin4Atom 1) s' = .bot := by rw [reduct_inf, hm_c0_1, normInf_bot_left]
  have hs'_2 : reduct (fin4Atom 2) s' = .bot := by rw [reduct_inf, hm_c0_2, normInf_bot_left]
  have hs'_3 : reduct (fin4Atom 3) s' = .bot := by rw [reduct_inf, hm_c0_3, normInf_bot_left]
  have hjoin_r2 : antecedentJoin r2 = {1, 2, 3} := by
    rw [antecedentJoin_compl, hjoin_r1]
  have hnb_r1 : antecedentJoinNonBot r1 = b123 :=
    Subtype.ext (by rw [coe_antecedentJoinNonBot, hjoin_r1])
  have hnb_r2 : antecedentJoinNonBot r2 = b123 :=
    Subtype.ext (by rw [coe_antecedentJoinNonBot, hjoin_r2])
  have hne_r1 : (condSet r1).Nonempty :=
    ⟨({1}, b12), mem_condSet_sup.mpr (Or.inl (mem_condSet_inf.mpr (Or.inl (by simp [p1]))))⟩
  have hne_r2 : (condSet r2).Nonempty := by
    change (condSet (.compl r1)).Nonempty
    rw [condSet_compl]; exact hne_r1
  let _ : Fintype (Atom (Set (Fin 4))) := Fintype.ofFinite (Atom (Set (Fin 4)))
  have huniv : Finset.univ = ({fin4Atom 0, fin4Atom 1, fin4Atom 2, fin4Atom 3} :
      Finset (Atom (Set (Fin 4)))) := by
    ext w; simp [atom_fin4_cases w]
  have h01 : fin4Atom 0 ∉ ({fin4Atom 1, fin4Atom 2, fin4Atom 3} : Finset _) := by
    simp [fin4Atom, Subtype.ext_iff]
  have h12 : fin4Atom 1 ∉ ({fin4Atom 2, fin4Atom 3} : Finset _) := by
    simp [fin4Atom, Subtype.ext_iff]
  have h23 : fin4Atom 2 ∉ ({fin4Atom 3} : Finset _) := by
    simp [fin4Atom, Subtype.ext_iff]
  have hm0 : ¬ Models (fin4Atom 0) ({1, 2, 3} : Set (Fin 4)) := by
    rw [models_iff]; change ¬ ({0} ⊆ ({1, 2, 3} : Set (Fin 4))); simp
  have hm1 : Models (fin4Atom 1) ({1, 2, 3} : Set (Fin 4)) := by
    rw [models_iff]; change ({1} ⊆ ({1, 2, 3} : Set (Fin 4))); simp
  have hm2 : Models (fin4Atom 2) ({1, 2, 3} : Set (Fin 4)) := by
    rw [models_iff]; change ({2} ⊆ ({1, 2, 3} : Set (Fin 4))); simp
  have hm3 : Models (fin4Atom 3) ({1, 2, 3} : Set (Fin 4)) := by
    rw [models_iff]; change ({3} ⊆ ({1, 2, 3} : Set (Fin 4))); simp
  have e1 := eval_fin4Uniform_triple b123 rfl 1 (by simp [b123])
  have e2 := eval_fin4Uniform_triple b123 rfl 2 (by simp [b123])
  have e3 := eval_fin4Uniform_triple b123 rfl 3 (by simp [b123])
  have hcp_r1 : condPrevTerm P r1 = 1 / 2 := by
    rw [condPrevTerm_eq_sum_models P hne_r1, hjoin_r1, hnb_r1]
    have hsum : ∑ w : Atom (Set (Fin 4)),
        (if Models w ({1, 2, 3} : Set (Fin 4)) then condPrevTerm P (reduct w r1) else 0) *
          P.eval w.1 b123 =
        (condPrevTerm P p2 * P.eval (fin4Atom 1).1 b123) +
        (condPrevTerm P p3 * P.eval (fin4Atom 2).1 b123) +
        (condPrevTerm P p1 * P.eval (fin4Atom 3).1 b123) := by
      rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
        Finset.sum_singleton]
      simp [hm0, hm1, hm2, hm3, hr1_1, hr1_2, hr1_3]
      ring
    rw [hsum, condPrevTerm_basicTerm, hp2_eval, condPrevTerm_basicTerm, hp3_eval,
      condPrevTerm_basicTerm, hp1_eval, e1, e2, e3]
    norm_num
  have hcp_compl : ∀ (a : Set (Fin 4)) (b : NonBot (Set (Fin 4))),
      condPrevTerm P (.compl (basicTerm a b)) = 1 - P.eval a b := fun a b ↦ by
    have h := (randQty_compl_basicTerm P a b).1
    rw [← uncondPrev_randQty_eq_condPrevTerm P (.compl (basicTerm a b)), h,
      condPrev_one_sub, uncondPrev_randQty_eq_condPrevTerm, condPrevTerm_basicTerm]
  have hcp_r2 : condPrevTerm P r2 = 1 / 2 := by
    rw [condPrevTerm_eq_sum_models P hne_r2, hjoin_r2, hnb_r2]
    have hsum : ∑ w : Atom (Set (Fin 4)),
        (if Models w ({1, 2, 3} : Set (Fin 4)) then condPrevTerm P (reduct w r2) else 0) *
          P.eval w.1 b123 =
        (condPrevTerm P (.compl p2) * P.eval (fin4Atom 1).1 b123) +
        (condPrevTerm P (.compl p3) * P.eval (fin4Atom 2).1 b123) +
        (condPrevTerm P (.compl p1) * P.eval (fin4Atom 3).1 b123) := by
      rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
        Finset.sum_singleton]
      simp [hm0, hm1, hm2, hm3, hr2_1, hr2_2, hr2_3]
      ring
    rw [hsum, hcp_compl, hp2_eval, hcp_compl, hp3_eval, hcp_compl, hp1_eval, e1, e2, e3]
    norm_num
  have hrq_r1 : randQty P r1 = fun _ ↦ (1 / 2 : ℝ) := by
    ext w
    rcases atom_fin4_cases w with rfl | rfl | rfl | rfl
    · rw [randQty_def, hr1_0, hcp_r1]
    · rw [randQty_def, hr1_1, condPrevTerm_basicTerm, hp2_eval]
    · rw [randQty_def, hr1_2, condPrevTerm_basicTerm, hp3_eval]
    · rw [randQty_def, hr1_3, condPrevTerm_basicTerm, hp1_eval]
  have hrq_r2 : randQty P r2 = fun _ ↦ (1 / 2 : ℝ) := by
    ext w
    rcases atom_fin4_cases w with rfl | rfl | rfl | rfl
    · rw [randQty_def, hr2_0, hcp_r2]
    · rw [randQty_def, hr2_1, hcp_compl, hp2_eval]; norm_num
    · rw [randQty_def, hr2_2, hcp_compl, hp3_eval]; norm_num
    · rw [randQty_def, hr2_3, hcp_compl, hp1_eval]; norm_num
  have hjoin_s : antecedentJoin s = ⊤ := by
    have hne_c0 : (condSet c0).Nonempty := ⟨({0}, bAll), by simp [c0]⟩
    rw [antecedentJoin_inf_of_nonempty hne_c0 hne_r1, antecedentJoin_basicTerm]
    exact top_sup_eq _
  have hjoin_s' : antecedentJoin s' = ⊤ := by
    have hne_c0 : (condSet c0).Nonempty := ⟨({0}, bAll), by simp [c0]⟩
    rw [antecedentJoin_inf_of_nonempty hne_c0 hne_r2, antecedentJoin_basicTerm]
    exact top_sup_eq _
  refine ⟨P, s, s', p1, ?_, hjoin_s.trans hjoin_s'.symm, ?_, ?_⟩
  · change fin4UniformCondProb.uncondMeasure.IsStrictlyPositive
    have htop : fin4UniformCondProb.uncondMeasure = fin4UniformProbMeasure := by
      ext a
      rw [CondProb.uncondMeasure_apply, show fin4UniformCondProb =
        CondProb.ofStrictlyPositive fin4UniformProbMeasure fin4UniformProbMeasure_strictlyPositive
        from rfl, CondProb.eval_ofStrictlyPositive, BooleanAlgebra.ProbMeasure.condProb_def]
      change fin4UniformProbMeasure (a ⊓ ⊤) / fin4UniformProbMeasure ⊤ = fin4UniformProbMeasure a
      rw [inf_top_eq, fin4UniformProbMeasure.map_top, div_one]
    rw [htop]
    exact fin4UniformProbMeasure_strictlyPositive
  · intro w _
    rcases atom_fin4_cases w with rfl | rfl | rfl | rfl
    · rw [hs_0, hs'_0, hrq_r1, hrq_r2]
    · rw [hs_1, hs'_1]
    · rw [hs_2, hs'_2]
    · rw [hs_3, hs'_3]
  · intro heq
    have hval := congrArg (fun f ↦ f (fin4Atom 0)) heq
    have ht_0 : reduct (fin4Atom 0) (.inf s p1) = .inf r1 p1 := by
      rw [reduct_inf, hs_0, hp1_0]
      exact normInf_eq_inf hr1_noConst.ne_bot hr1_noConst.ne_top (by simp [p1, basicTerm_def])
        (by simp [p1, basicTerm_def])
    have ht'_0 : reduct (fin4Atom 0) (.inf s' p1) = .inf r2 p1 := by
      have hr2_noConst : HasNoConst r2 := HasNoConst.compl hr1_noConst
      rw [reduct_inf, hs'_0, hp1_0]
      exact normInf_eq_inf hr2_noConst.ne_bot hr2_noConst.ne_top (by simp [p1, basicTerm_def])
        (by simp [p1, basicTerm_def])
    have hjoin_r1p1 : antecedentJoin (.inf r1 p1) = {1, 2, 3} := by
      have hne_p1 : (condSet p1).Nonempty := ⟨({1}, b12), by simp [p1]⟩
      rw [antecedentJoin_inf_of_nonempty hne_r1 hne_p1, hjoin_r1, antecedentJoin_basicTerm]
      ext k; simp [b12]
    have hjoin_r2p1 : antecedentJoin (.inf r2 p1) = {1, 2, 3} := by
      have hne_p1 : (condSet p1).Nonempty := ⟨({1}, b12), by simp [p1]⟩
      rw [antecedentJoin_inf_of_nonempty hne_r2 hne_p1, hjoin_r2, antecedentJoin_basicTerm]
      ext k; simp [b12]
    have hnb_r1p1 : antecedentJoinNonBot (.inf r1 p1) = b123 :=
      Subtype.ext (by rw [coe_antecedentJoinNonBot, hjoin_r1p1])
    have hnb_r2p1 : antecedentJoinNonBot (.inf r2 p1) = b123 :=
      Subtype.ext (by rw [coe_antecedentJoinNonBot, hjoin_r2p1])
    have hp1p1 : condPrevTerm P (.inf p1 p1) = 1 / 2 := by
      have h1 := randQty_inf_same_antecedent P ({1} : Set (Fin 4)) {1} b12
      have hu := uncondPrev_randQty_eq_condPrevTerm P (.inf p1 p1)
      have hu' := uncondPrev_randQty_eq_condPrevTerm P p1
      rw [← hu]
      change condPrev P (randQty P (.inf (basicTerm {1} b12) (basicTerm {1} b12))) ⟨⊤, top_ne_bot⟩ =
        1 / 2
      rw [h1, inf_idem]
      change condPrev P (randQty P p1) ⟨⊤, top_ne_bot⟩ = 1 / 2
      rw [hu', condPrevTerm_basicTerm]
      exact hp1_eval
    have hcp1_p1 : condPrevTerm P (.inf (.compl p1) p1) = 0 := by
      have hne_cp : (condSet (.inf (.compl p1) p1)).Nonempty :=
        ⟨({1}, b12), mem_condSet_inf.mpr (Or.inr (by simp [p1]))⟩
      have hj_cp : antecedentJoin (.inf (.compl p1) p1) = b12.1 := by
        rw [antecedentJoin_inf_of_nonempty ⟨({1}, b12), by simp [p1]⟩ ⟨({1}, b12), by simp [p1]⟩,
          antecedentJoin_compl, antecedentJoin_basicTerm, sup_idem]
      have hnb_cp : antecedentJoinNonBot (.inf (.compl p1) p1) = b12 :=
        Subtype.ext (by rw [coe_antecedentJoinNonBot, hj_cp])
      rw [condPrevTerm_eq_sum_models P hne_cp, hj_cp, hnb_cp]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rcases atom_fin4_cases w with rfl | rfl | rfl | rfl
      · have hm : ¬ Models (fin4Atom 0) b12.1 := by
          rw [models_iff]; change ¬ ({0} ⊆ ({1, 2} : Set (Fin 4))); simp
        simp [hm]
      · simp [hp1_1]
      · simp [hp1_2]
      · have hm : ¬ Models (fin4Atom 3) b12.1 := by
          rw [models_iff]; change ¬ ({3} ⊆ ({1, 2} : Set (Fin 4))); simp
        simp [hm]
    have ht_val : randQty P (.inf s p1) (fin4Atom 0) = 1 / 3 := by
      rw [randQty_def, ht_0]
      have hne : (condSet (.inf r1 p1)).Nonempty :=
        ⟨({1}, b12), mem_condSet_inf.mpr (Or.inr (by simp [p1]))⟩
      rw [condPrevTerm_eq_sum_models P hne, hjoin_r1p1, hnb_r1p1,
        huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
        Finset.sum_singleton]
      have hr_1 : reduct (fin4Atom 1) (.inf r1 p1) = p2 := by
        rw [reduct_inf, hr1_1, hp1_1, normInf_top_right]
      have hr_2 : reduct (fin4Atom 2) (.inf r1 p1) = .bot := by
        rw [reduct_inf, hr1_2, hp1_2, normInf_bot_right]
      have hr_3 : reduct (fin4Atom 3) (.inf r1 p1) = .inf p1 p1 := by
        rw [reduct_inf, hr1_3, hp1_3]
        exact normInf_eq_inf (by simp [p1, basicTerm_def]) (by simp [p1, basicTerm_def])
          (by simp [p1, basicTerm_def]) (by simp [p1, basicTerm_def])
      simp only [hm0, hm1, hm2, hm3, ↓reduceIte, hr_1, hr_2, hr_3, condPrevTerm_bot,
        zero_mul, zero_add, hp1p1]
      dsimp only [p2]
      rw [condPrevTerm_basicTerm]
      change P.eval {2} b23 * P.eval (fin4Atom 1).1 b123 +
        (1 / 2 : ℝ) * P.eval (fin4Atom 3).1 b123 = 1 / 3
      rw [hp2_eval, e1, e3]
      norm_num
    have ht'_val : randQty P (.inf s' p1) (fin4Atom 0) = 1 / 6 := by
      rw [randQty_def, ht'_0]
      have hne : (condSet (.inf r2 p1)).Nonempty :=
        ⟨({1}, b12), mem_condSet_inf.mpr (Or.inr (by simp [p1]))⟩
      rw [condPrevTerm_eq_sum_models P hne, hjoin_r2p1, hnb_r2p1,
        huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
        Finset.sum_singleton]
      have hr'_1 : reduct (fin4Atom 1) (.inf r2 p1) = .compl p2 := by
        rw [reduct_inf, hr2_1, hp1_1, normInf_top_right]
      have hr'_2 : reduct (fin4Atom 2) (.inf r2 p1) = .bot := by
        rw [reduct_inf, hr2_2, hp1_2, normInf_bot_right]
      have hr'_3 : reduct (fin4Atom 3) (.inf r2 p1) = .inf (.compl p1) p1 := by
        rw [reduct_inf, hr2_3, hp1_3]
        exact normInf_eq_inf (by simp) (by simp) (by simp [p1, basicTerm_def])
          (by simp [p1, basicTerm_def])
      have hcp_cp2 : condPrevTerm P (.compl p2) = 1 / 2 := by
        rw [hcp_compl, hp2_eval]; norm_num
      simp only [hm0, hm1, hm2, hm3, ↓reduceIte, hr'_1, hr'_2, hr'_3, condPrevTerm_bot,
        zero_mul, add_zero, zero_add, hcp_cp2, hcp1_p1]
      change (1 / 2 : ℝ) * P.eval (fin4Atom 1).1 b123 = 1 / 6
      rw [e1]
      norm_num
    rw [ht_val, ht'_val] at hval
    norm_num at hval

end Prop43Errata

/-! ### Appendix A2, Proposition 4.4(6) typographical misprint disproof on Bool -/

section AppA2Errata

private noncomputable def boolProbMeasure : BooleanAlgebra.ProbMeasure Bool :=
  BooleanAlgebra.ProbMeasure.ofDisjoint
    (fun b : Bool ↦ if b then 1 else 0)
    (by simp)
    (fun b ↦ by cases b <;> norm_num)
    (fun {a b} h ↦ by cases a <;> cases b <;> simp_all)

private noncomputable def boolCondProb : CondProb Bool where
  condMeasure _ := boolProbMeasure
  condMeasure_self b := by
    have hb : b.1 = true := by
      cases h : b.1
      · exact absurd h b.2
      · rfl
    simp [boolProbMeasure, hb]
  mul_rule a b c hbc := by
    have hb : b.1 = true := by
      cases h : b.1
      · exact absurd h b.2
      · rfl
    simp [hb, boolProbMeasure]

/-- Counterexample on `Bool` to the printed disjunctive-conjunctive slip
`X_{t \lor (s \land r)} \ne X_{(t \land s) \lor (t \lor r)}`. -/
theorem errata_appA2_prop_4_4_6 :
    ∃ (P : CondProb Bool) (t s r : CondTerm Bool),
      randQty P (.sup t (.inf s r)) ≠ randQty P (.sup (.inf t s) (.sup t r)) := by
  let bTrue : NonBot Bool := ⟨true, top_ne_bot⟩
  let t : CondTerm Bool := basicTerm false bTrue
  let s : CondTerm Bool := basicTerm false bTrue
  let r : CondTerm Bool := basicTerm true bTrue
  have htrueAtom : IsAtom (true : Bool) := ⟨by decide, fun b hb ↦ by cases b <;> simp_all⟩
  let w : Atom Bool := ⟨true, htrueAtom⟩
  refine ⟨boolCondProb, t, s, r, fun heq ↦ ?_⟩
  have hval := congrArg (fun f ↦ f w) heq
  have ht : reduct w t = .bot :=
    reduct_var_of_models_compl (models_iff.mpr le_rfl)
      (by rw [models_iff]; intro h; change (true : Bool) ≤ false at h; exact absurd h (by decide))
  have hr : reduct w r = .top :=
    reduct_var_of_models (models_iff.mpr le_rfl) (models_iff.mpr le_rfl)
  have hlhs : randQty boolCondProb (.sup t (.inf s r)) w = 0 := by
    rw [randQty_def, reduct_sup, reduct_inf, show s = t from rfl, ht, hr,
      normInf_bot_left, normSup_bot_left, condPrevTerm_bot]
  have hrhs : randQty boolCondProb (.sup (.inf t s) (.sup t r)) w = 1 := by
    rw [randQty_def, reduct_sup, reduct_inf, reduct_sup, show s = t from rfl, ht, hr,
      normInf_bot_left, normSup_top_right, normSup_top_right, condPrevTerm_top]
  rw [hlhs, hrhs] at hval
  norm_num at hval

end AppA2Errata

/-! ### Printed example formula counterexamples on Set (Fin 2) -/

section PrintedExampleErrata

private noncomputable def fin2UniformProbMeasure : BooleanAlgebra.ProbMeasure (Set (Fin 2)) :=
  BooleanAlgebra.ProbMeasure.ofWeights (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num) (by simp)

private lemma fin2UniformProbMeasure_strictlyPositive :
    fin2UniformProbMeasure.IsStrictlyPositive := by
  rw [BooleanAlgebra.ProbMeasure.isStrictlyPositive_iff]
  intro s hs
  by_contra hne
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle : fin2UniformProbMeasure ({i} : Set (Fin 2)) ≤ fin2UniformProbMeasure s :=
    fin2UniformProbMeasure.mono (Set.singleton_subset_iff.mpr hi)
  have hval : fin2UniformProbMeasure ({i} : Set (Fin 2)) = 1 / 2 := by
    rw [fin2UniformProbMeasure, BooleanAlgebra.ProbMeasure.ofWeights_singleton]
  linarith

private noncomputable def fin2UniformCondProb : CondProb (Set (Fin 2)) :=
  CondProb.ofStrictlyPositive fin2UniformProbMeasure fin2UniformProbMeasure_strictlyPositive

private lemma fin2UniformCondProb_uncond_strictlyPositive :
    fin2UniformCondProb.uncondMeasure.IsStrictlyPositive := by
  have htop : fin2UniformCondProb.uncondMeasure = fin2UniformProbMeasure := by
    ext a
    rw [CondProb.uncondMeasure_apply, fin2UniformCondProb, CondProb.eval_ofStrictlyPositive,
      BooleanAlgebra.ProbMeasure.condProb_def]
    change fin2UniformProbMeasure (a ⊓ ⊤) / fin2UniformProbMeasure ⊤ = fin2UniformProbMeasure a
    rw [inf_top_eq, fin2UniformProbMeasure.map_top, div_one]
  rw [htop]
  exact fin2UniformProbMeasure_strictlyPositive

/-- Counterexample on `Set (Fin 2)` to the literal first-branch condition `w \models a b (c d \lor
\bar{e} b)` printed for `t = (a \mid b) \land ((c \mid d) \lor \neg (e \mid f))` in place of
`w \models a b (c d \lor \bar{e} f)`. -/
theorem errata_ex3_9 :
    ∃ (P : CondProb (Set (Fin 2))) (a c e : Set (Fin 2)) (b d f : NonBot (Set (Fin 2)))
      (w : Atom (Set (Fin 2))),
      P.uncondMeasure.IsStrictlyPositive ∧
      Models w ((a ⊓ b.1) ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ b.1))) ∧
      let t : CondTerm (Set (Fin 2)) :=
        .inf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f)))
      randQty P t w ≠ 1 := by
  have h0atom : IsAtom ({0} : Set (Fin 2)) := BooleanAlgebra.exists_atom_and_nonAtom_set_fin_two.1
  have h1ne : ({1} : Set (Fin 2)) ≠ ⊥ := by
    change ({1} : Set (Fin 2)) ≠ ∅
    exact Set.singleton_ne_empty 1
  let w : Atom (Set (Fin 2)) := ⟨{0}, h0atom⟩
  let b0 : NonBot (Set (Fin 2)) := ⟨{0}, h0atom.ne_bot⟩
  let b1 : NonBot (Set (Fin 2)) := ⟨{1}, h1ne⟩
  refine ⟨fin2UniformCondProb, {0}, ∅, {1}, b0, b1, b1, w,
    fin2UniformCondProb_uncond_strictlyPositive, ?_, ?_⟩
  · rw [models_iff]
    change ({0} : Set (Fin 2)) ⊆ ({0} ∩ {0}) ∩ ((∅ ∩ {1}) ∪ ({1}ᶜ ∩ {0}))
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp
  · dsimp only
    rw [ex3_9_randQty]
    have hm1 : ¬ Models w (({0} ⊓ b0.1) ⊓ ((∅ ⊓ b1.1) ⊔ ({1}ᶜ ⊓ b1.1))) := by
      rw [models_iff]; change ¬ ({0} : Set (Fin 2)) ⊆ ({0} ∩ {0}) ∩ ((∅ ∩ {1}) ∪ ({1}ᶜ ∩ {1})); simp
    have hm2 : ¬ Models w (({0}ᶜ ⊓ b0.1) ⊔ (∅ᶜ ⊓ b1.1 ⊓ {1} ⊓ b1.1)) := by
      rw [models_iff]
      change ¬ ({0} : Set (Fin 2)) ⊆ ({0}ᶜ ∩ {0}) ∪ ((∅ : Set (Fin 2))ᶜ ∩ {1} ∩ {1} ∩ {1})
      simp
    have hm3 : ¬ Models w (b0.1ᶜ ⊓ ((∅ ⊓ b1.1) ⊔ ({1}ᶜ ⊓ b1.1))) := by
      rw [models_iff]; change ¬ ({0} : Set (Fin 2)) ⊆ {0}ᶜ ∩ ((∅ ∩ {1}) ∪ ({1}ᶜ ∩ {1})); simp
    have hm4 : ¬ Models w (b0.1ᶜ ⊓ b1.1ᶜ ⊓ {1} ⊓ b1.1) := by
      rw [models_iff]; change ¬ ({0} : Set (Fin 2)) ⊆ {0}ᶜ ∩ {1}ᶜ ∩ {1} ∩ {1}; simp
    have hm5 : ¬ Models w (b0.1ᶜ ⊓ ∅ᶜ ⊓ b1.1 ⊓ b1.1ᶜ) := by
      rw [models_iff]; change ¬ ({0} : Set (Fin 2)) ⊆ {0}ᶜ ∩ (∅ : Set (Fin 2))ᶜ ∩ {1} ∩ {1}ᶜ; simp
    have hm6 : ¬ Models w ({0} ⊓ b0.1 ⊓ b1.1ᶜ ⊓ {1} ⊓ b1.1) := by
      rw [models_iff]; change ¬ ({0} : Set (Fin 2)) ⊆ {0} ∩ {0} ∩ {1}ᶜ ∩ {1} ∩ {1}; simp
    have hm7 : ¬ Models w ({0} ⊓ b0.1 ⊓ ∅ᶜ ⊓ b1.1) := by
      rw [models_iff]; change ¬ ({0} : Set (Fin 2)) ⊆ {0} ∩ {0} ∩ (∅ : Set (Fin 2))ᶜ ∩ {1}; simp
    have hm8 : Models w ({0} ⊓ b0.1 ⊓ b1.1ᶜ ⊓ b1.1ᶜ) := by
      rw [models_iff]; change ({0} : Set (Fin 2)) ⊆ {0} ∩ {0} ∩ {1}ᶜ ∩ {1}ᶜ; simp
    simp only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, ↓reduceIte]
    rw [← termProb_eq_condPrevTerm, termProb_sup_eq_add_sub, termProb_compl, termProb_basicTerm,
      termProb_basicTerm, show fin2UniformCondProb.eval (∅ : Set (Fin 2)) b1 = 0 from
        fin2UniformCondProb.eval_bot b1,
      show fin2UniformCondProb.eval ({1} : Set (Fin 2)) b1 = 1 from
        fin2UniformCondProb.eval_self b1]
    have hnn := termProb_nonneg fin2UniformCondProb
      (.inf (basicTerm (∅ : Set (Fin 2)) b1) (.compl (basicTerm {1} b1)))
    linarith

/-- Counterexamples on `Set (Fin 2)` refuting the printed seven-term expansion for
`P^*((a \mid b) \land ((c \mid d) \lor \neg (e \mid f)))`:
1. omitting `\bar{f}` from the sixth summand invalidates the expansion (both as literally printed
   and with the first summand parenthesized), and
2. omitting the opening parenthesis around `c d \lor \bar{e} f` in the first summand invalidates
   the expansion (even with `\bar{f}` restored in the sixth summand). -/
theorem errata_ex5_5 :
    ∃ (P : CondProb (Set (Fin 2))),
      P.uncondMeasure.IsStrictlyPositive ∧
      (∃ (a c e : Set (Fin 2)) (b d f : NonBot (Set (Fin 2))),
        let hbdF : b.1 ⊔ d.1 ⊔ f.1 ≠ ⊥ := fun h ↦
          b.2 (le_bot_iff.mp ((le_sup_left.trans le_sup_left).trans h.le))
        let bdF : NonBot (Set (Fin 2)) := ⟨b.1 ⊔ d.1 ⊔ f.1, hbdF⟩
        let t : CondTerm (Set (Fin 2)) :=
          .inf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f)))
        let printedTerm6 :=
          (1 - P.eval e f) * P.eval (a ⊓ b.1 ⊓ cᶜ ⊓ d.1) bdF
        let rest :=
          P.eval a b * P.eval (b.1ᶜ ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF +
          termProb P (.inf (basicTerm a b) (basicTerm c d)) *
            P.eval (b.1ᶜ ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF +
          termProb P (.inf (basicTerm a b) (.compl (basicTerm e f))) *
            P.eval (b.1ᶜ ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF +
          P.eval c d * P.eval (a ⊓ b.1 ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF +
          printedTerm6 +
          termProb P (.sup (basicTerm c d) (.compl (basicTerm e f))) *
            P.eval (a ⊓ b.1 ⊓ d.1ᶜ ⊓ f.1ᶜ) bdF
        P.eval ((a ⊓ b.1 ⊓ c ⊓ d.1) ⊔ (eᶜ ⊓ f.1)) bdF + rest ≠ termProb P t ∧
        P.eval ((a ⊓ b.1) ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF + rest ≠ termProb P t) ∧
      (∃ (a c e : Set (Fin 2)) (b d f : NonBot (Set (Fin 2))),
        let hbdF : b.1 ⊔ d.1 ⊔ f.1 ≠ ⊥ := fun h ↦
          b.2 (le_bot_iff.mp ((le_sup_left.trans le_sup_left).trans h.le))
        let bdF : NonBot (Set (Fin 2)) := ⟨b.1 ⊔ d.1 ⊔ f.1, hbdF⟩
        let t : CondTerm (Set (Fin 2)) :=
          .inf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f)))
        P.eval ((a ⊓ b.1 ⊓ c ⊓ d.1) ⊔ (eᶜ ⊓ f.1)) bdF +
          P.eval a b * P.eval (b.1ᶜ ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF +
          termProb P (.inf (basicTerm a b) (basicTerm c d)) *
            P.eval (b.1ᶜ ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF +
          termProb P (.inf (basicTerm a b) (.compl (basicTerm e f))) *
            P.eval (b.1ᶜ ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF +
          P.eval c d * P.eval (a ⊓ b.1 ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF +
          (1 - P.eval e f) * P.eval (a ⊓ b.1 ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF +
          termProb P (.sup (basicTerm c d) (.compl (basicTerm e f))) *
            P.eval (a ⊓ b.1 ⊓ d.1ᶜ ⊓ f.1ᶜ) bdF ≠ termProb P t) := by
  let bAll : NonBot (Set (Fin 2)) := ⟨Set.univ, top_ne_bot⟩
  have hev0 : fin2UniformCondProb.eval (∅ : Set (Fin 2)) bAll = 0 :=
    fin2UniformCondProb.eval_bot bAll
  have hev1 : fin2UniformCondProb.eval (Set.univ : Set (Fin 2)) bAll = 1 :=
    fin2UniformCondProb.eval_top bAll
  refine ⟨fin2UniformCondProb, fin2UniformCondProb_uncond_strictlyPositive, ?_, ?_⟩
  · refine ⟨Set.univ, ∅, ∅, bAll, bAll, bAll, ?_⟩
    have hbdF : bAll.1 ⊔ bAll.1 ⊔ bAll.1 = Set.univ := by simp [bAll]
    have hsub :
        (⟨bAll.1 ⊔ bAll.1 ⊔ bAll.1, fun h ↦
          bAll.2 (le_bot_iff.mp ((le_sup_left.trans le_sup_left).trans h.le))⟩ :
            NonBot (Set (Fin 2))) = bAll := Subtype.ext hbdF
    have ht_eq : termProb fin2UniformCondProb
        (.inf (basicTerm Set.univ bAll) (.sup (basicTerm ∅ bAll) (.compl (basicTerm ∅ bAll)))) =
        1 := by
      have h1 : termProb fin2UniformCondProb
          (.inf (basicTerm Set.univ bAll) (.sup (basicTerm ∅ bAll) (.compl (basicTerm ∅ bAll)))) =
          termProb fin2UniformCondProb
            (.sup (basicTerm ∅ bAll) (.compl (basicTerm ∅ bAll))) := by
        refine termProb_congr_mk fin2UniformCondProb ?_
        rw [CondRandAlgebra.mk_inf]
        change CondRandAlgebra.mk (basicTerm ⊤ bAll) ⊓ _ = _
        have htop : CondRandAlgebra.mk (basicTerm (⊤ : Set (Fin 2)) bAll) = ⊤ := by
          rw [← CondRandAlgebra.mk_top, CondRandAlgebra.mk_eq_mk_iff]
          intro P'
          ext w
          have hm : Models w (Set.univ : Set (Fin 2)) := models_top w
          simp [randQty_basicTerm, bAll, hm]
        rw [htop, top_inf_eq]
      rw [h1, termProb_sup_eq_add_sub, termProb_compl, termProb_basicTerm, hev0]
      have h0 : termProb fin2UniformCondProb
          (.inf (basicTerm (∅ : Set (Fin 2)) bAll) (.compl (basicTerm ∅ bAll))) = 0 := by
        have hbot : CondRandAlgebra.mk
            (.inf (basicTerm (∅ : Set (Fin 2)) bAll) (.compl (basicTerm ∅ bAll))) = ⊥ := by
          rw [CondRandAlgebra.mk_inf, CondRandAlgebra.mk_compl]
          exact inf_compl_eq_bot
        rw [termProb_congr_mk fin2UniformCondProb (hbot.trans CondRandAlgebra.mk_bot.symm),
          termProb_bot]
      rw [h0]
      norm_num
    dsimp only
    rw [hsub, ht_eq]
    simp only [bAll, Set.compl_univ, Set.compl_empty, Set.empty_inter, Set.inter_empty,
      Set.union_univ, Set.inter_self]
    rw [show fin2UniformCondProb.eval (∅ : Set (Fin 2)) ⟨Set.univ, top_ne_bot⟩ = 0 from hev0,
      show fin2UniformCondProb.eval (Set.univ : Set (Fin 2)) ⟨Set.univ, top_ne_bot⟩ = 1 from
        hev1]
    constructor <;> norm_num
  · refine ⟨∅, ∅, ∅, bAll, bAll, bAll, ?_⟩
    have hbdF : bAll.1 ⊔ bAll.1 ⊔ bAll.1 = Set.univ := by simp [bAll]
    have hsub :
        (⟨bAll.1 ⊔ bAll.1 ⊔ bAll.1, fun h ↦
          bAll.2 (le_bot_iff.mp ((le_sup_left.trans le_sup_left).trans h.le))⟩ :
            NonBot (Set (Fin 2))) = bAll := Subtype.ext hbdF
    have ht_eq : termProb fin2UniformCondProb
        (.inf (basicTerm ∅ bAll) (.sup (basicTerm ∅ bAll) (.compl (basicTerm ∅ bAll)))) = 0 := by
      have hbot : CondRandAlgebra.mk
          (.inf (basicTerm (∅ : Set (Fin 2)) bAll)
            (.sup (basicTerm ∅ bAll) (.compl (basicTerm ∅ bAll)))) = ⊥ := by
        rw [CondRandAlgebra.mk_inf]
        have hb : CondRandAlgebra.mk (basicTerm (∅ : Set (Fin 2)) bAll) = ⊥ := by
          rw [← CondRandAlgebra.mk_bot, CondRandAlgebra.mk_eq_mk_iff]
          intro P'
          ext w
          have hm : ¬ Models w (∅ : Set (Fin 2)) := not_models_bot w
          have hmu : Models w (Set.univ : Set (Fin 2)) := models_top w
          simp [randQty_basicTerm, bAll, hm, hmu]
        rw [hb, bot_inf_eq]
      rw [termProb_congr_mk fin2UniformCondProb (hbot.trans CondRandAlgebra.mk_bot.symm),
        termProb_bot]
    dsimp only
    rw [hsub, ht_eq]
    simp only [bAll, Set.compl_univ, Set.compl_empty, Set.empty_inter, Set.union_univ,
      Set.inter_self]
    rw [show fin2UniformCondProb.eval (∅ : Set (Fin 2)) ⟨Set.univ, top_ne_bot⟩ = 0 from hev0,
      show fin2UniformCondProb.eval (Set.univ : Set (Fin 2)) ⟨Set.univ, top_ne_bot⟩ = 1 from
        hev1]
    norm_num

end PrintedExampleErrata

end Papers.arxiv_2204_14131
