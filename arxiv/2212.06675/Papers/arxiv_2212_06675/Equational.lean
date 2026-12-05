module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simona Kašterović and Silvia Ghilezan, "Logic of Combinatory Logic", arXiv:2212.06675,
https://arxiv.org/abs/2212.06675. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_06675.Syntax
public import PaperLib.Logic.ProofTheory.Rewriting

import Mathlib.Data.Finset.Union

/-!
# Confluence of Weak Reduction and Extensional Equational Equivalence

Formalization of Church–Rosser confluence for weak reduction $\triangleright_1$ (instantiating
canonical abstract rewriting predicates `Relation.IsConfluent` and `Relation.IsChurchRosser`
from `PaperLib.Logic.ProofTheory.Rewriting`), bracket abstraction, and Proposition 2.4
($\mathcal{EQ}^\eta$-provability iff $=_{w,\eta}$) of *Logic of Combinatory Logic*
(`arXiv:2212.06675`).

## Main declarations

- `Papers.arxiv_2212_06675.Term.isConfluent_step1`: confluence `Relation.IsConfluent Step1`
  of one-step weak reduction via parallel reduction and complete development.
- `Papers.arxiv_2212_06675.Term.isChurchRosser_step1`: Church–Rosser property
  `Relation.IsChurchRosser Step1`.
- `Papers.arxiv_2212_06675.Term.weakRed_confluent`: confluence of weak reduction
  $\triangleright_w$.
- `Papers.arxiv_2212_06675.Term.weakEq_iff_exists_common_weakRed`: weak equality $=_w$ iff
  existence of a common weak reduct.
- `Papers.arxiv_2212_06675.Term.WeakEq.extJoinable`: weak equality implies extensional
  joinability.
- `Papers.arxiv_2212_06675.Term.ExtWeakEq.ext`: admissibility of the extensionality rule for
  $=_{w,\eta}$.
- `Papers.arxiv_2212_06675.Term.eqEtaProves_iff_extWeakEq`: Proposition 2.4 ($M = N$ is
  provable in $\mathcal{EQ}^\eta$ iff $M =_{w,\eta} N$).
- `Papers.arxiv_2212_06675.Term.not_eqProves_combK_combS` and
  `Papers.arxiv_2212_06675.Term.extWeakEq_combK_combI_combI_combS_combK_combK`: non-vacuity
  witnesses for $\mathcal{EQ}$ and $=_{w,\eta}$.

## Source correspondence

Corresponds to `main_arxiv.tex` Section 2.2 (lines 308–329):
- Proposition 2.4 (lines 318–324): `Term.eqEtaProves_iff_extWeakEq`.
-/

public section

namespace Papers.arxiv_2212_06675

namespace Term

/-! ### Parallel Weak Reduction and Church–Rosser Theorem for Combinatory Logic -/

private inductive ParStep : Term → Term → Prop
  | refl (M : Term) : ParStep M M
  | app {M M' N N' : Term} : ParStep M M' → ParStep N N' → ParStep (M.app N) (M'.app N')
  | redS {M M' N N' L L' : Term} :
      ParStep M M' → ParStep N N' → ParStep L L' →
      ParStep (((Term.combS.app M).app N).app L) ((M'.app L').app (N'.app L'))
  | redK {M M' N : Term} : ParStep M M' → ParStep ((Term.combK.app M).app N) M'
  | redI {M M' : Term} : ParStep M M' → ParStep (Term.combI.app M) M'

private def completeDev : Term → Term
  | .app (.app (.app .combS M) N) L =>
      ((completeDev M).app (completeDev L)).app ((completeDev N).app (completeDev L))
  | .app (.app .combK M) _ => completeDev M
  | .app .combI M => completeDev M
  | .app M N => (completeDev M).app (completeDev N)
  | M => M

private lemma parStep_of_step1 {M N : Term} (h : Step1 M N) : ParStep M N := by
  induction h with
  | root hr =>
    cases hr with
    | redS A B C => exact ParStep.redS (ParStep.refl A) (ParStep.refl B) (ParStep.refl C)
    | redK _ => exact ParStep.redK (ParStep.refl _)
    | redI => exact ParStep.redI (ParStep.refl _)
  | appL P _ ih => exact ParStep.app ih (ParStep.refl P)
  | appR P _ ih => exact ParStep.app (ParStep.refl P) ih

private lemma weakRed_of_parStep {M N : Term} (h : ParStep M N) : WeakRed M N := by
  induction h with
  | refl _ => exact WeakRed.refl _
  | app _ _ ih₁ ih₂ => exact ih₁.app ih₂
  | redS _ _ _ ihM ihN ihL =>
    exact WeakRed.head (Step1.root (RedexStep.redS _ _ _)) ((ihM.app ihL).app (ihN.app ihL))
  | redK _ ihM => exact WeakRed.head (Step1.root (RedexStep.redK _ _)) ihM
  | redI _ ihM => exact WeakRed.head (Step1.root (RedexStep.redI _)) ihM

private lemma parStep_var_inv {x : ℕ} {N : Term} (h : ParStep (.var x) N) : N = .var x := by
  cases h; rfl

private lemma parStep_combS_inv {N : Term} (h : ParStep .combS N) : N = .combS := by
  cases h; rfl

private lemma parStep_combK_inv {N : Term} (h : ParStep .combK N) : N = .combK := by
  cases h; rfl

private lemma parStep_combI_inv {N : Term} (h : ParStep .combI N) : N = .combI := by
  cases h; rfl

private lemma parStep_combS_app_inv {M N : Term} (h : ParStep (Term.combS.app M) N) :
    ∃ M', ParStep M M' ∧ N = Term.combS.app M' := by
  cases h with
  | refl => exact ⟨M, ParStep.refl M, rfl⟩
  | app h₁ h₂ =>
    cases parStep_combS_inv h₁
    exact ⟨_, h₂, rfl⟩

private lemma parStep_combS_app_app_inv {M₁ M₂ N : Term}
    (h : ParStep ((Term.combS.app M₁).app M₂) N) :
    ∃ M₁' M₂', ParStep M₁ M₁' ∧ ParStep M₂ M₂' ∧ N = (Term.combS.app M₁').app M₂' := by
  cases h with
  | refl => exact ⟨M₁, M₂, ParStep.refl M₁, ParStep.refl M₂, rfl⟩
  | app h₁ h₂ =>
    obtain ⟨M₁', hM₁', rfl⟩ := parStep_combS_app_inv h₁
    exact ⟨M₁', _, hM₁', h₂, rfl⟩

private lemma parStep_combK_app_inv {M N : Term} (h : ParStep (Term.combK.app M) N) :
    ∃ M', ParStep M M' ∧ N = Term.combK.app M' := by
  cases h with
  | refl => exact ⟨M, ParStep.refl M, rfl⟩
  | app h₁ h₂ =>
    cases parStep_combK_inv h₁
    exact ⟨_, h₂, rfl⟩

private lemma parStep_completeDev {M N : Term} (h : ParStep M N) :
    ParStep N (completeDev M) := by
  induction M generalizing N with
  | var x =>
    cases parStep_var_inv h
    exact ParStep.refl _
  | combS =>
    cases parStep_combS_inv h
    exact ParStep.refl _
  | combK =>
    cases parStep_combK_inv h
    exact ParStep.refl _
  | combI =>
    cases parStep_combI_inv h
    exact ParStep.refl _
  | app A B ihA ihB =>
    cases A with
    | combI =>
      change ParStep N (completeDev B)
      cases h with
      | refl => exact ParStep.redI (ihB (ParStep.refl B))
      | app h₁ h₂ =>
        cases parStep_combI_inv h₁
        exact ParStep.redI (ihB h₂)
      | redI hB => exact ihB hB
    | app A₁ A₂ =>
      cases A₁ with
      | combK =>
        change ParStep N (completeDev A₂)
        have ihA₂ : ∀ {X}, ParStep A₂ X → ParStep X (completeDev A₂) := by
          intro X hX
          have hstep := ihA (ParStep.app (ParStep.refl .combK) hX)
          change ParStep (Term.combK.app X) (Term.combK.app (completeDev A₂)) at hstep
          obtain ⟨Y, hY, hEq⟩ := parStep_combK_app_inv hstep
          cases hEq
          exact hY
        cases h with
        | refl => exact ParStep.redK (ihA₂ (ParStep.refl A₂))
        | app h₁ h₂ =>
          obtain ⟨M', hM', rfl⟩ := parStep_combK_app_inv h₁
          exact ParStep.redK (ihA₂ hM')
        | redK hM => exact ihA₂ hM
      | app A₁₁ A₁₂ =>
        cases A₁₁ with
        | combS =>
          change ParStep N (((completeDev A₁₂).app (completeDev B)).app
            ((completeDev A₂).app (completeDev B)))
          have ihS : ∀ {X Y}, ParStep A₁₂ X → ParStep A₂ Y →
              ParStep X (completeDev A₁₂) ∧ ParStep Y (completeDev A₂) := by
            intro X Y hX hY
            have hstep := ihA (ParStep.app (ParStep.app (ParStep.refl .combS) hX) hY)
            change ParStep ((Term.combS.app X).app Y)
              ((Term.combS.app (completeDev A₁₂)).app (completeDev A₂)) at hstep
            obtain ⟨X', Y', hX', hY', hEq⟩ := parStep_combS_app_app_inv hstep
            cases hEq
            exact ⟨hX', hY'⟩
          cases h with
          | refl =>
            obtain ⟨h1, h2⟩ := ihS (ParStep.refl A₁₂) (ParStep.refl A₂)
            exact ParStep.redS h1 h2 (ihB (ParStep.refl B))
          | app h₁ h₂ =>
            obtain ⟨X, Y, hX, hY, rfl⟩ := parStep_combS_app_app_inv h₁
            obtain ⟨h1, h2⟩ := ihS hX hY
            exact ParStep.redS h1 h2 (ihB h₂)
          | redS hX hY hB =>
            obtain ⟨h1, h2⟩ := ihS hX hY
            exact ParStep.app (ParStep.app h1 (ihB hB)) (ParStep.app h2 (ihB hB))
        | var _ | combK | combI | app _ _ =>
          change ParStep N ((completeDev (Term.app (Term.app _ A₁₂) A₂)).app (completeDev B))
          cases h with
          | refl => exact ParStep.app (ihA (ParStep.refl _)) (ihB (ParStep.refl _))
          | app h₁ h₂ => exact ParStep.app (ihA h₁) (ihB h₂)
      | var _ | combS | combI =>
        change ParStep N ((completeDev (Term.app _ A₂)).app (completeDev B))
        cases h with
        | refl => exact ParStep.app (ihA (ParStep.refl _)) (ihB (ParStep.refl _))
        | app h₁ h₂ => exact ParStep.app (ihA h₁) (ihB h₂)
    | var _ | combS | combK =>
      change ParStep N (Term.app (completeDev _) (completeDev B))
      cases h with
      | refl => exact ParStep.app (ihA (ParStep.refl _)) (ihB (ParStep.refl _))
      | app h₁ h₂ => exact ParStep.app (ihA h₁) (ihB h₂)

private lemma parStep_diamond {M N₁ N₂ : Term} (h₁ : ParStep M N₁) (h₂ : ParStep M N₂) :
    ∃ P, ParStep N₁ P ∧ ParStep N₂ P :=
  ⟨completeDev M, parStep_completeDev h₁, parStep_completeDev h₂⟩

private lemma parStep_strip {M N₁ N₂ : Term}
    (h₁ : ParStep M N₁) (h₂ : Relation.ReflTransGen ParStep M N₂) :
    ∃ P, Relation.ReflTransGen ParStep N₁ P ∧ ParStep N₂ P := by
  induction h₂ generalizing N₁ with
  | refl => exact ⟨N₁, Relation.ReflTransGen.refl, h₁⟩
  | tail _ hstep ih =>
    obtain ⟨Q, hN₁Q, hQ⟩ := ih h₁
    obtain ⟨P, hQP, hNP⟩ := parStep_diamond hQ hstep
    exact ⟨P, hN₁Q.tail hQP, hNP⟩

private lemma parStep_confluent {M N₁ N₂ : Term}
    (h₁ : Relation.ReflTransGen ParStep M N₁) (h₂ : Relation.ReflTransGen ParStep M N₂) :
    ∃ P, Relation.ReflTransGen ParStep N₁ P ∧ Relation.ReflTransGen ParStep N₂ P := by
  induction h₁ generalizing N₂ with
  | refl => exact ⟨N₂, h₂, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨Q, hQ₁, hQ₂⟩ := ih h₂
    obtain ⟨P, hP₁, hP₂⟩ := parStep_strip hstep hQ₁
    exact ⟨P, hP₁, hQ₂.tail hP₂⟩

private lemma reflTransGen_step1_iff_parStep (M N : Term) :
    Relation.ReflTransGen Step1 M N ↔ Relation.ReflTransGen ParStep M N := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (parStep_of_step1 hstep)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      have hwr : WeakRed _ _ := weakRed_of_parStep hstep
      rw [weakRed_def] at hwr
      exact ih.trans hwr

/-- One-step weak reduction $\triangleright_1$ is confluent. -/
theorem isConfluent_step1 : Relation.IsConfluent Step1 := by
  rw [Relation.isConfluent_iff]
  intro M N₁ N₂ h₁ h₂
  rw [Relation.joinable_iff]
  rw [reflTransGen_step1_iff_parStep] at h₁ h₂
  obtain ⟨P, hP₁, hP₂⟩ := parStep_confluent h₁ h₂
  exact ⟨P, (reflTransGen_step1_iff_parStep _ _).mpr hP₁,
    (reflTransGen_step1_iff_parStep _ _).mpr hP₂⟩

/-- One-step weak reduction $\triangleright_1$ satisfies the Church–Rosser property. -/
theorem isChurchRosser_step1 : Relation.IsChurchRosser Step1 :=
  isConfluent_step1.isChurchRosser

/-- Church–Rosser confluence for weak reduction $\triangleright_w$. -/
theorem weakRed_confluent {M N₁ N₂ : Term} (h₁ : WeakRed M N₁) (h₂ : WeakRed M N₂) :
    ∃ P, WeakRed N₁ P ∧ WeakRed N₂ P := by
  rw [weakRed_def] at h₁ h₂ ⊢
  exact Relation.joinable_iff.mp (Relation.isConfluent_iff.mp isConfluent_step1 M N₁ N₂ h₁ h₂)

/-- Church–Rosser theorem for weak equality: $M =_w N$ if and only if $M$ and $N$ have a common
weak reduct $P$. -/
theorem weakEq_iff_exists_common_weakRed (M N : Term) :
    WeakEq M N ↔ ∃ P, WeakRed M P ∧ WeakRed N P := by
  rw [weakEq_def, weakRed_def, ← Relation.joinable_iff]
  exact isConfluent_step1.joinable_iff_eqvGen.symm

/-! ### Extensional Weak Equality and Equivalence with $\mathcal{EQ}^\eta$ -/

/-- Weak equality implies extensional joinability (taking $n = 0$ fresh variables). -/
lemma WeakEq.extJoinable {M N : Term} (h : WeakEq M N) : ExtJoinable M N := by
  obtain ⟨P, hMP, hNP⟩ := (weakEq_iff_exists_common_weakRed M N).mp h
  rw [extJoinable_def]
  exact ⟨[], List.nodup_nil, by simp, P, by simpa using hMP, by simpa using hNP⟩

/-- Substitution congruence for one-step weak reduction. -/
private lemma Step1.subst {M N P : Term} (x : ℕ) (h : Step1 M N) :
    Step1 (M.subst P x) (N.subst P x) := by
  induction h with
  | root hr =>
    cases hr with
    | redS A B C =>
      simp only [subst_app, subst_combS]
      exact Step1.root (RedexStep.redS _ _ _)
    | redK A B =>
      simp only [subst_app, subst_combK]
      exact Step1.root (RedexStep.redK _ _)
    | redI A =>
      simp only [subst_app, subst_combI]
      exact Step1.root (RedexStep.redI _)
  | appL Q _ ih =>
    simp only [subst_app]
    exact Step1.appL (Q.subst P x) ih
  | appR Q _ ih =>
    simp only [subst_app]
    exact Step1.appR (Q.subst P x) ih

/-- Substitution congruence for weak reduction $\triangleright_w$. -/
private lemma WeakRed.subst {M N P : Term} (x : ℕ) (h : WeakRed M N) :
    WeakRed (M.subst P x) (N.subst P x) := by
  rw [weakRed_def] at h
  induction h with
  | refl => exact WeakRed.refl _
  | tail _ hstep ih => exact ih.tail (hstep.subst x)

/-- Variable-renaming lemma for `appList`: replacing variable $y$ with $z$ in $M y_1 \cdots y_n$. -/
private lemma appList_subst_var (M : Term) (ys : List ℕ) (y z : ℕ) :
    (M.appList (ys.map Term.var)).subst (.var z) y =
      (M.subst (.var z) y).appList ((ys.map (fun v ↦ if v = y then z else v)).map Term.var) := by
  induction ys generalizing M with
  | nil => simp
  | cons a ys ih =>
    simp only [List.map_cons, appList_cons]
    rw [ih (M.app (.var a))]
    simp only [subst_app]
    by_cases h : a = y
    · subst h; simp
    · simp [h]

private lemma map_ite_eq_self {l : List ℕ} {a w : ℕ} (ha : a ∉ l) :
    l.map (fun v ↦ if v = a then w else v) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hba : b ≠ a := fun h ↦ ha (h ▸ List.mem_cons_self)
    have hal : a ∉ l := fun h ↦ ha (List.mem_cons_of_mem b h)
    simp [hba, ih hal]

/-- Alpha-renaming fresh variables in `ExtJoinable` to avoid any finite set `avoid`. -/
private lemma extJoinable_avoid {M N : Term} (h : ExtJoinable M N) (avoid : Finset ℕ) :
    ∃ (ys : List ℕ), ys.Nodup ∧
      (∀ y ∈ ys, y ∉ avoid ∧ y ∉ M.freeVars ∧ y ∉ N.freeVars) ∧
      ∃ P : Term, WeakRed (M.appList (ys.map Term.var)) P ∧
        WeakRed (N.appList (ys.map Term.var)) P := by
  rw [extJoinable_def] at h
  obtain ⟨xs, hnd, hfresh, P, hM, hN⟩ := h
  induction xs generalizing M N P avoid with
  | nil => exact ⟨[], List.nodup_nil, by simp, P, hM, hN⟩
  | cons a l ihl =>
    have hnd_l := (List.nodup_cons.mp hnd).2
    have ha_not_l := (List.nodup_cons.mp hnd).1
    have hfr_a := hfresh a List.mem_cons_self
    obtain ⟨w, hw⟩ := exists_fresh_var (avoid ∪ M.freeVars ∪ N.freeVars ∪ l.toFinset)
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hw
    rcases hw with ⟨⟨⟨hw_av, hw_M⟩, hw_N⟩, hw_l⟩
    have hmap_l : l.map (fun v ↦ if v = a then w else v) = l := map_ite_eq_self ha_not_l
    have hM₁ : WeakRed ((M.app (.var w)).appList (l.map Term.var)) (P.subst (.var w) a) := by
      have hs := hM.subst a (P := .var w)
      simp only [List.map_cons, appList_cons] at hs
      rw [appList_subst_var, subst_app, subst_of_not_mem_freeVars hfr_a.1,
        subst_var_self, hmap_l] at hs
      exact hs
    have hN₁ : WeakRed ((N.app (.var w)).appList (l.map Term.var)) (P.subst (.var w) a) := by
      have hs := hN.subst a (P := .var w)
      simp only [List.map_cons, appList_cons] at hs
      rw [appList_subst_var, subst_app, subst_of_not_mem_freeVars hfr_a.2,
        subst_var_self, hmap_l] at hs
      exact hs
    have hfr_l : ∀ y ∈ l, y ∉ (M.app (.var w)).freeVars ∧ y ∉ (N.app (.var w)).freeVars := by
      intro y hy
      have hy₀ := hfresh y (List.mem_cons_of_mem a hy)
      have hyw : y ≠ w := fun hEq ↦ hw_l (hEq ▸ hy)
      simp only [freeVars_app, freeVars_var, Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨⟨hy₀.1, hyw⟩, ⟨hy₀.2, hyw⟩⟩
    obtain ⟨l', hnd', hfr', P', hM', hN'⟩ :=
      ihl (insert w avoid) hnd_l hfr_l (P.subst (.var w) a) hM₁ hN₁
    refine ⟨w :: l', List.nodup_cons.mpr ⟨?_, hnd'⟩, ?_, P',
      by simpa using hM', by simpa using hN'⟩
    · intro hw_in
      exact (hfr' w hw_in).1 (Finset.mem_insert_self w avoid)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨hw_av, hw_M, hw_N⟩
      · have h' := hfr' y hy'
        simp only [Finset.mem_insert, freeVars_app, Finset.mem_union, not_or] at h'
        exact ⟨h'.1.2, h'.2.1.1, h'.2.2.1⟩

/-- Substituting a variable for itself is the identity on terms. -/
private lemma subst_var_id (M : Term) (x : ℕ) : M.subst (.var x) x = M := by
  induction M with
  | var y =>
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  | combS | combK | combI => simp
  | app A B ihA ihB => simp [ihA, ihB]

private def bracketAbs (x : ℕ) : Term → Term
  | .var y => if y = x then .combI else Term.combK.app (.var y)
  | .combS => Term.combK.app .combS
  | .combK => Term.combK.app .combK
  | .combI => Term.combK.app .combI
  | .app M N => (Term.combS.app (bracketAbs x M)).app (bracketAbs x N)

private lemma not_mem_freeVars_bracketAbs (x : ℕ) (M : Term) :
    x ∉ (bracketAbs x M).freeVars := by
  induction M with
  | var y =>
    by_cases h : y = x
    · subst h; simp [bracketAbs]
    · simp [bracketAbs, h, Ne.symm h]
  | combS | combK | combI => simp [bracketAbs]
  | app M₁ M₂ ih₁ ih₂ =>
    simp [bracketAbs, ih₁, ih₂]

private lemma freeVars_bracketAbs_subset (x : ℕ) (M : Term) :
    (bracketAbs x M).freeVars ⊆ M.freeVars := by
  induction M with
  | var y =>
    by_cases h : y = x
    · subst h; simp [bracketAbs]
    · simp [bracketAbs, h]
  | combS | combK | combI => simp [bracketAbs]
  | app M₁ M₂ ih₁ ih₂ =>
    intro y hy
    simp only [bracketAbs, freeVars_app, freeVars_combS, Finset.empty_union,
      Finset.mem_union] at hy ⊢
    exact hy.imp (fun h ↦ ih₁ h) (fun h ↦ ih₂ h)

private lemma weakRed_bracketAbs_app (x : ℕ) (M N : Term) :
    WeakRed ((bracketAbs x M).app N) (M.subst N x) := by
  induction M with
  | var y =>
    by_cases h : y = x
    · subst h
      simp only [bracketAbs, ↓reduceIte, subst_var_self]
      exact WeakRed.single (Step1.root (RedexStep.redI N))
    · simp only [bracketAbs, h, ↓reduceIte, subst_var_of_ne N h]
      exact WeakRed.single (Step1.root (RedexStep.redK (.var y) N))
  | combS =>
    rw [subst_combS]
    exact WeakRed.single (Step1.root (RedexStep.redK .combS N))
  | combK =>
    rw [subst_combK]
    exact WeakRed.single (Step1.root (RedexStep.redK .combK N))
  | combI =>
    rw [subst_combI]
    exact WeakRed.single (Step1.root (RedexStep.redK .combI N))
  | app M₁ M₂ ih₁ ih₂ =>
    simp only [bracketAbs, subst_app]
    exact WeakRed.head (Step1.root (RedexStep.redS _ _ _)) (ih₁.app ih₂)

private lemma extJoinable_bracketAbs_app_var {M : Term} {x : ℕ} (hx : x ∉ M.freeVars) :
    ExtJoinable M (bracketAbs x (M.app (.var x))) := by
  have hred : WeakRed ((bracketAbs x (M.app (.var x))).app (.var x)) (M.app (.var x)) := by
    have h := weakRed_bracketAbs_app x (M.app (.var x)) (.var x)
    rwa [subst_app, subst_of_not_mem_freeVars hx, subst_var_self] at h
  rw [extJoinable_def]
  refine ⟨[x], List.nodup_singleton x, ?_, M.app (.var x),
    by simpa using WeakRed.refl _, by simpa using hred⟩
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact ⟨hx, not_mem_freeVars_bracketAbs x _⟩

private lemma extWeakEq_bracketAbs_of_simReplace (x : ℕ) {M N : Term} (h : SimReplace M N) :
    ExtWeakEq (bracketAbs x M) (bracketAbs x N) := by
  induction h with
  | refl A => exact ExtWeakEq.refl _
  | app _ _ ih₁ ih₂ =>
    simp only [bracketAbs]
    exact (ih₁.appR .combS).appL _ |>.trans (ih₂.appR _)
  | @replace A B hJ =>
    obtain ⟨ys, hnd, hfr, P, hA, hB⟩ := extJoinable_avoid hJ {x}
    have hx_not_ys : x ∉ ys := fun hmem ↦ (hfr x hmem).1 (Finset.mem_singleton_self x)
    have hnd' : (x :: ys).Nodup := List.nodup_cons.mpr ⟨hx_not_ys, hnd⟩
    have hA' : WeakRed ((bracketAbs x A).appList ((x :: ys).map Term.var)) P := by
      simp only [List.map_cons, appList_cons]
      have h1 := (weakRed_bracketAbs_app x A (.var x)).appList (ys.map Term.var)
      rw [subst_var_id] at h1
      exact h1.trans hA
    have hB' : WeakRed ((bracketAbs x B).appList ((x :: ys).map Term.var)) P := by
      simp only [List.map_cons, appList_cons]
      have h1 := (weakRed_bracketAbs_app x B (.var x)).appList (ys.map Term.var)
      rw [subst_var_id] at h1
      exact h1.trans hB
    have hfr' : ∀ y ∈ x :: ys,
        y ∉ (bracketAbs x A).freeVars ∧ y ∉ (bracketAbs x B).freeVars := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨not_mem_freeVars_bracketAbs y A, not_mem_freeVars_bracketAbs y B⟩
      · exact ⟨fun hm ↦ (hfr y hy').2.1 (freeVars_bracketAbs_subset x A hm),
          fun hn ↦ (hfr y hy').2.2 (freeVars_bracketAbs_subset x B hn)⟩
    have hJ' : ExtJoinable (bracketAbs x A) (bracketAbs x B) := by
      rw [extJoinable_def]
      exact ⟨x :: ys, hnd', hfr', P, hA', hB'⟩
    exact ExtWeakEq.single (SimReplace.replace hJ')

private lemma ExtWeakEq.bracketAbs (x : ℕ) {M N : Term} (h : ExtWeakEq M N) :
    ExtWeakEq (bracketAbs x M) (bracketAbs x N) := by
  rw [extWeakEq_def] at h
  induction h with
  | refl => exact ExtWeakEq.refl _
  | tail _ hstep ih => exact ih.trans (extWeakEq_bracketAbs_of_simReplace x hstep)

/-- Extensionality rule for `ExtWeakEq`: if $Mx =_{w,\eta} Nx$ with $x \notin FV(M) \cup FV(N)$,
then $M =_{w,\eta} N$. -/
theorem ExtWeakEq.ext {M N : Term} {x : ℕ} (hMx : x ∉ M.freeVars) (hNx : x ∉ N.freeVars)
    (h : ExtWeakEq (M.app (.var x)) (N.app (.var x))) : ExtWeakEq M N :=
  (ExtWeakEq.single (SimReplace.replace (extJoinable_bracketAbs_app_var hMx))).trans
    ((h.bracketAbs x).trans
      (ExtWeakEq.single (SimReplace.replace (extJoinable_bracketAbs_app_var hNx).symm)))

/-- An equation $M = N$ is provable in $\mathcal{EQ}^\eta$ if and only if $M =_{w,\eta} N$. -/
theorem eqEtaProves_iff_extWeakEq (M N : Term) : EqEtaProves M N ↔ ExtWeakEq M N := by
  constructor
  · intro h
    rw [eqEtaProves_def] at h
    induction h with
    | id A => exact ExtWeakEq.refl A
    | combS A B C =>
      have hw : WeakEq (((Term.combS.app A).app B).app C) ((A.app C).app (B.app C)) :=
        WeakEq.of_step1 (Step1.root (RedexStep.redS A B C))
      exact ExtWeakEq.single (SimReplace.replace hw.extJoinable)
    | combK A B =>
      have hw : WeakEq ((Term.combK.app A).app B) A :=
        WeakEq.of_step1 (Step1.root (RedexStep.redK A B))
      exact ExtWeakEq.single (SimReplace.replace hw.extJoinable)
    | combI A =>
      have hw : WeakEq (Term.combI.app A) A :=
        WeakEq.of_step1 (Step1.root (RedexStep.redI A))
      exact ExtWeakEq.single (SimReplace.replace hw.extJoinable)
    | sym _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | appL P _ ih => exact ih.appL P
    | appR P _ ih => exact ih.appR P
    | ext x hMx hNx _ ih => exact ExtWeakEq.ext hMx hNx ih
  · intro h
    rw [extWeakEq_def] at h
    induction h with
    | refl =>
      rw [eqEtaProves_def]
      exact EqEtaDeriv.id M
    | tail _ hstep ih =>
      have hs := hstep.eqEtaProves
      rw [eqEtaProves_def] at ih hs ⊢
      exact EqEtaDeriv.trans ih hs

/-! ### Non-Vacuity Witnesses -/

/-- Witness that `combK` and `combS` are distinct terms not provably equal in $\mathcal{EQ}$
(since both are normal forms under $\triangleright_1$). -/
theorem not_eqProves_combK_combS : ¬ EqProves .combK .combS := by
  rw [eqProves_iff_weakEq, weakEq_iff_exists_common_weakRed]
  rintro ⟨P, hK, hS⟩
  have hnfK : ∀ {Q}, WeakRed .combK Q → Q = .combK := by
    intro Q h
    rw [weakRed_def] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => cases hstep with | root hr => cases hr
  have hnfS : ∀ {Q}, WeakRed .combS Q → Q = .combS := by
    intro Q h
    rw [weakRed_def] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => cases hstep with | root hr => cases hr
  have h1 := hnfK hK
  have h2 := hnfS hS
  rw [h1] at h2
  nomatch h2

/-- Witness that `ExtWeakEq` is inhabited on nontrivial distinct terms:
$\mathsf{K} \mathsf{I} \mathsf{I} =_{w,\eta} \mathsf{S} \mathsf{K} \mathsf{K}$. -/
theorem extWeakEq_combK_combI_combI_combS_combK_combK :
    ExtWeakEq ((Term.combK.app .combI).app .combI) ((Term.combS.app .combK).app .combK) := by
  rw [← eqEtaProves_iff_extWeakEq, eqEtaProves_def]
  refine EqEtaDeriv.trans (EqEtaDeriv.combK .combI .combI) ?_
  refine EqEtaDeriv.ext 0 (by simp) (by simp) ?_
  exact EqEtaDeriv.trans (EqEtaDeriv.combI (.var 0))
    (EqEtaDeriv.trans (EqEtaDeriv.sym (EqEtaDeriv.combK (.var 0) (Term.combK.app (.var 0))))
      (EqEtaDeriv.sym (EqEtaDeriv.combS .combK .combK (.var 0))))

end Term

end Papers.arxiv_2212_06675
