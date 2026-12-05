module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04418.Defs

import Mathlib.Data.Fintype.EquivFin

/-!
# Perturbations of Acyclic Preferences

Maximal-element existence characterization of acyclicity, structural properties of one-step and
$n$-step perturbations (`OneStepPerturb`, `InBetween`), transformation of any two acyclic orders
sharing a symmetric part into one another, and pentagon-lattice perturbation chains.

## Main declarations

- `maximalsFinset_nonempty_of_isAcyclic`, `lemma_2_1_finset`, `lemma_2_1`
- `OneStepPerturb.asym_ne`, `OneStepPerturb.sym_eq_of_sym_eq`, `asymDiffCard`,
  `asymDiffCard_lt_of_oneStepPerturb`
- `InBetween.asym_ne`, `OneStepPerturb.of_inBetween_right`, `InBetween.mono_right`
- `ex21R`, `ex21T`, `ex21_singleDel_eq_diagOrder`, `ex21_not_oneStepPerturb`
- `exists_oneStepPerturb_of_sym_eq`, `theorem_2_2`
- `fig5R`, `fig5R1`, `fig5R2`, `fig5RStar`, `fig5_inBetween`,
  `exists_not_isPreorder_inBetween_partialOrders`

## Source correspondence

- Lemma 2.1 (`main.tex:638-641`): `lemma_2_1` (and finite-set form `lemma_2_1_finset`)
- Example 2.1 (`main.tex:899-917`): `ex21R`, `ex21T`, and maximal-element comparisons
- Theorem 2.2 (`main.tex:975-1051`): `theorem_2_2`
- Figure 5 & non-transitive remark (`main.tex:1053-1167`): `fig5R` through `fig5RStar`,
  `fig5R_to_fig5R1`, `fig5R1_to_fig5R2`, `fig5R2_to_fig5RStar`, `fig5_inBetween`, and
  `exists_not_isPreorder_inBetween_partialOrders`

## Formalization Notes

- `None.` in the statements formalized in this module. In the proof of Theorem 2.2
  (`main.tex:1045`), when $z_k \trianglerighteq z_{k+1(\bmod n)}$ fails in the cycle,
  membership in $B$ belongs to $z_{k+1(\bmod n)}$ rather than $z_k$; this does not affect the
  theorem or proof, since $b^{\ast} \mathrm{tran}(\succ) z_{k+1(\bmod n)}$ holds in every case.
-/

namespace Papers.arxiv_2203_04418

public section

/-! ### Maximal Elements and Acyclicity -/

private theorem exists_no_transGen_pred_of_isAcyclic {X : Type*} {r : X → X → Prop}
    (hacyc : ∀ x, ¬ Relation.TransGen r x x) {S : Finset X} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ Relation.TransGen r y m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | insert a S' _ ih =>
      rcases S'.eq_empty_or_nonempty with rfl | hS'
      · refine ⟨a, Finset.mem_insert_self a _, fun y hy => ?_⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact hacyc y
        · exact False.elim (Finset.notMem_empty _ hy)
      · rcases ih hS' with ⟨m, hmS', hm⟩
        by_cases ham : Relation.TransGen r a m
        · refine ⟨a, Finset.mem_insert_self a S', fun y hy hya => ?_⟩
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hyS'
          · exact hacyc y hya
          · exact hm y hyS' (Relation.TransGen.trans hya ham)
        · refine ⟨m, Finset.mem_insert_of_mem hmS', fun y hy hym => ?_⟩
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hyS'
          · exact ham hym
          · exact hm y hyS' hym

private theorem finset_cycle_of_transGen {X : Type*} {r : X → X → Prop} {x y : X}
    (h : Relation.TransGen r x y) :
    ∃ S : Finset X, x ∈ S ∧ y ∈ S ∧ (∃ w ∈ S, r w y) ∧
      ∀ z ∈ S, z = x ∨ ∃ w ∈ S, r w z := by
  classical
  induction h with
  | @single c hxc =>
      refine ⟨insert x {c}, Finset.mem_insert_self x _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self c),
        ⟨x, Finset.mem_insert_self x _, hxc⟩, fun z hz => ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨x, Finset.mem_insert_self x _, hxc⟩
  | @tail b c _ hbc ih =>
      rcases ih with ⟨S, hxS, hbS, _, hpred⟩
      refine ⟨insert c S, Finset.mem_insert_of_mem hxS, Finset.mem_insert_self c S,
        ⟨b, Finset.mem_insert_of_mem hbS, hbc⟩, fun z hz => ?_⟩
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzS
      · exact Or.inr ⟨b, Finset.mem_insert_of_mem hbS, hbc⟩
      · rcases hpred z hzS with rfl | ⟨w, hwS, hwz⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwS, hwz⟩

/-- Every nonempty finite set admits a maximal element under an acyclic binary relation. -/
theorem maximalsFinset_nonempty_of_isAcyclic {X : Type*} {R : X → X → Prop}
    (hacyc : IsAcyclic R) {S : Finset X} (hS : S.Nonempty) :
    (maximalsFinset S R).Nonempty := by
  rcases exists_no_transGen_pred_of_isAcyclic (isAcyclic_def.mp hacyc) hS with ⟨m, hmS, hm⟩
  exact ⟨m, mem_maximalsFinset.mpr ⟨hmS, fun y hyS hy => hm y hyS (Relation.TransGen.single hy)⟩⟩

/-- Finite-set characterization of acyclicity via nonempty maximal sets. -/
theorem lemma_2_1_finset {X : Type*} (R : X → X → Prop) (_ : IsReflRel R) :
    (∀ S : Finset X, S.Nonempty → (maximalsFinset S R).Nonempty) ↔ IsAcyclic R := by
  constructor
  · intro hmax; rw [isAcyclic_def]; intro x hxx
    rcases finset_cycle_of_transGen hxx with ⟨S, hxS, _, ⟨wx, hwxS, hwx⟩, hpred⟩
    rcases hmax S ⟨x, hxS⟩ with ⟨m, hm⟩
    rcases mem_maximalsFinset.mp hm with ⟨hmS, hmmax⟩
    rcases hpred m hmS with rfl | ⟨w, hwS, hwm⟩
    · exact hmmax wx hwxS hwx
    · exact hmmax w hwS hwm
  · exact fun hacyc _ hS => maximalsFinset_nonempty_of_isAcyclic hacyc hS

/-- A reflexive binary relation on a type `X` (in particular any nonempty set) is acyclic iff
every nonempty finite subset admits at least one maximal element. -/
theorem lemma_2_1 {X : Type*} (R : X → X → Prop) (hrefl : IsReflRel R) :
    (∀ S : Set X, S.Nonempty → S.Finite → (maximals S R).Nonempty) ↔ IsAcyclic R := by
  constructor
  · intro hmax
    refine (lemma_2_1_finset R hrefl).mp fun F hF => ?_
    rcases hmax (F : Set X) hF F.finite_toSet with ⟨m, hm⟩
    exact ⟨m, by rwa [← coe_maximalsFinset] at hm⟩
  · intro hacyc S ⟨x, hx⟩ hSfin
    rcases maximalsFinset_nonempty_of_isAcyclic hacyc
      ⟨x, hSfin.mem_toFinset.mpr hx⟩ with ⟨m, hm⟩
    rw [← Finset.mem_coe, coe_maximalsFinset, hSfin.coe_toFinset] at hm
    exact ⟨m, hm⟩

/-! ### Structural Properties of One-Step Perturbations and Betweenness -/

/-- A one-step perturbation strictly changes the asymmetric part. -/
theorem OneStepPerturb.asym_ne {X : Type*} {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) : R.asym ≠ R₀.asym := by
  intro heq
  cases h with
  | del a b hab _ _ hR₀ =>
      have h0 : R₀.asym a b := heq ▸ hab
      rw [hR₀, singleDel_asym_iff] at h0
      exact h0.2 ⟨rfl, rfl⟩
  | add a b _ hinc _ _ hR₀ =>
      have h0 : R₀.asym a b := by rw [hR₀, singleAdd_asym_iff]; exact Or.inr ⟨rfl, rfl⟩
      rw [← heq] at h0
      exact (incomp_iff.mp hinc).1 h0

/-- A one-step perturbation produces a distinct acyclic order. -/
theorem OneStepPerturb.ne {X : Type*} {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) : R ≠ R₀ :=
  fun heq => h.asym_ne (heq ▸ rfl)

private theorem incomp_rel_of_incomp_asym_of_sym_eq {X : Type*} {R T : AcyclicOrder X} {a b : X}
    (hinc : Incomp R.asym a b) (hT : T.asym a b) (hsym : R.sym = T.sym) : Incomp R.rel a b := by
  have hinc' := incomp_iff.mp hinc
  rw [incomp_iff]
  constructor
  · intro hab
    have hba : R.rel b a := by
      by_contra hba
      exact hinc'.1 ((AcyclicOrder.asym_iff).mpr ⟨hab, hba⟩)
    have hTsym : T.sym a b := hsym ▸ (AcyclicOrder.sym_iff).mpr ⟨hab, hba⟩
    exact ((AcyclicOrder.asym_iff).mp hT).2 ((AcyclicOrder.sym_iff).mp hTsym).2
  · intro hba
    have hab : R.rel a b := by
      by_contra hab
      exact hinc'.2 ((AcyclicOrder.asym_iff).mpr ⟨hba, hab⟩)
    have hTsym : T.sym a b := hsym ▸ (AcyclicOrder.sym_iff).mpr ⟨hab, hba⟩
    exact ((AcyclicOrder.asym_iff).mp hT).2 ((AcyclicOrder.sym_iff).mp hTsym).2

/-- A one-step perturbation toward `T` preserves the symmetric part when `R` and `T` share
the same symmetric part. -/
theorem OneStepPerturb.sym_eq_of_sym_eq {X : Type*} {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) (hsym : R.sym = T.sym) : R₀.sym = R.sym := by
  cases h with
  | del a b hab _ _ hR₀ => rw [hR₀, singleDel_sym_eq hab]
  | add a b hab hinc hT hacyc hR₀ =>
      rw [hR₀]
      exact singleAdd_sym_eq_of_incomp hab hinc hacyc
        (incomp_rel_of_incomp_asym_of_sym_eq hinc hT hsym)

/-- Finite set of ordered pairs on which `R.asym` and `T.asym` disagree. -/
noncomputable def asymDiffFinset {X : Type*} [Fintype X] (R T : AcyclicOrder X) :
    Finset (X × X) :=
  @Finset.filter (X × X) (fun p => Xor (R.asym p.1 p.2) (T.asym p.1 p.2))
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_asymDiffFinset {X : Type*} [Fintype X] {R T : AcyclicOrder X} {p : X × X} :
    p ∈ asymDiffFinset R T ↔ Xor (R.asym p.1 p.2) (T.asym p.1 p.2) := by
  classical
  simp [asymDiffFinset]

/-- Number of ordered pairs on which `R.asym` and `T.asym` disagree. -/
noncomputable def asymDiffCard {X : Type*} [Fintype X] (R T : AcyclicOrder X) : ℕ :=
  (asymDiffFinset R T).card

theorem asymDiffCard_def {X : Type*} [Fintype X] (R T : AcyclicOrder X) :
    asymDiffCard R T = (asymDiffFinset R T).card := by rfl

theorem asymDiffCard_eq_zero_iff {X : Type*} [Fintype X] {R T : AcyclicOrder X} :
    asymDiffCard R T = 0 ↔ R.asym = T.asym := by
  rw [asymDiffCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    funext x y
    have hxy := h (x, y)
    rw [mem_asymDiffFinset] at hxy
    exact propext ⟨fun hR => by by_contra hT; exact hxy (Or.inl ⟨hR, hT⟩),
      fun hT => by by_contra hR; exact hxy (Or.inr ⟨hT, hR⟩)⟩
  · intro heq p hp
    rw [mem_asymDiffFinset, heq] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1

/-- Every one-step perturbation toward `T` strictly decreases the number of pairs on which the
asymmetric part disagrees with `T`. -/
theorem asymDiffCard_lt_of_oneStepPerturb {X : Type*} [Fintype X] {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) : asymDiffCard R₀ T < asymDiffCard R T := by
  rw [asymDiffCard_def, asymDiffCard_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  cases h with
  | del a b hab hnot _ hR₀ =>
      refine ⟨fun p hp => ?_, fun heq => ?_⟩
      · rw [mem_asymDiffFinset] at hp ⊢
        rw [hR₀, singleDel_asym_iff] at hp
        rcases hp with ⟨⟨hR, _⟩, hT⟩ | ⟨hT, hnot'⟩
        · exact Or.inl ⟨hR, hT⟩
        · have hpne : ¬ (p.1 = a ∧ p.2 = b) := by
            rintro ⟨hp1, hp2⟩; exact hnot (hp1 ▸ hp2 ▸ hT)
          exact Or.inr ⟨hT, fun hR => hnot' ⟨hR, hpne⟩⟩
      · have hin : (a, b) ∈ asymDiffFinset R T := mem_asymDiffFinset.mpr (Or.inl ⟨hab, hnot⟩)
        rw [← heq, mem_asymDiffFinset, hR₀, singleDel_asym_iff] at hin
        rcases hin with ⟨⟨_, hne⟩, _⟩ | ⟨hT, _⟩
        · exact hne ⟨rfl, rfl⟩
        · exact hnot hT
  | add a b _ hinc hT _ hR₀ =>
      refine ⟨fun p hp => ?_, fun heq => ?_⟩
      · rw [mem_asymDiffFinset] at hp ⊢
        rw [hR₀, singleAdd_asym_iff] at hp
        rcases hp with ⟨hR | ⟨hp1, hp2⟩, hTp⟩ | ⟨hTp, hnot'⟩
        · exact Or.inl ⟨hR, hTp⟩
        · exact False.elim (hTp (hp1 ▸ hp2 ▸ hT))
        · exact Or.inr ⟨hTp, fun hR => hnot' (Or.inl hR)⟩
      · have hin : (a, b) ∈ asymDiffFinset R T :=
          mem_asymDiffFinset.mpr (Or.inr ⟨hT, (incomp_iff.mp hinc).1⟩)
        rw [← heq, mem_asymDiffFinset, hR₀, singleAdd_asym_iff] at hin
        rcases hin with ⟨_, hnot⟩ | ⟨_, hnot⟩
        · exact hnot hT
        · exact hnot (Or.inr ⟨rfl, rfl⟩)

private theorem oneStepPerturb_asym_of_asym_of_asym {X : Type*} {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) {x y : X} (hR : R.asym x y) (hT : T.asym x y) :
    R₀.asym x y := by
  cases h with
  | del a b _ hnot _ hR₀ =>
      rw [hR₀, singleDel_asym_iff]
      exact ⟨hR, fun hxy => hnot (hxy.1 ▸ hxy.2 ▸ hT)⟩
  | add _ _ _ _ _ _ hR₀ => rw [hR₀, singleAdd_asym_iff]; exact Or.inl hR

private theorem oneStepPerturb_not_asym_of_not_asym_of_not_asym {X : Type*}
    {R R₀ T : AcyclicOrder X} (h : OneStepPerturb R R₀ T) {x y : X}
    (hR : ¬ R.asym x y) (hT : ¬ T.asym x y) : ¬ R₀.asym x y := by
  cases h with
  | del _ _ _ _ _ hR₀ => rw [hR₀, singleDel_asym_iff]; exact fun ⟨hR', _⟩ => hR hR'
  | add a b _ _ hT_ab _ hR₀ =>
      rw [hR₀, singleAdd_asym_iff]
      rintro (hR' | ⟨rfl, rfl⟩)
      · exact hR hR'
      · exact hT hT_ab

/-- Any strict comparison shared by `R` and `T` is preserved by every order in-between. -/
theorem InBetween.asym_of_asym_of_asym {X : Type*} {R R' T : AcyclicOrder X}
    (h : InBetween R R' T) {x y : X} (hR : R.asym x y) (hT : T.asym x y) : R'.asym x y := by
  rw [inBetween_iff] at h
  induction h with
  | single h1 => exact oneStepPerturb_asym_of_asym_of_asym h1 hR hT
  | tail _ hstep ih => exact oneStepPerturb_asym_of_asym_of_asym hstep ih hT

/-- Any strict non-comparison shared by `R` and `T` is preserved by every order in-between. -/
theorem InBetween.not_asym_of_not_asym_of_not_asym {X : Type*} {R R' T : AcyclicOrder X}
    (h : InBetween R R' T) {x y : X} (hR : ¬ R.asym x y) (hT : ¬ T.asym x y) :
    ¬ R'.asym x y := by
  rw [inBetween_iff] at h
  induction h with
  | single h1 => exact oneStepPerturb_not_asym_of_not_asym_of_not_asym h1 hR hT
  | tail _ hstep ih => exact oneStepPerturb_not_asym_of_not_asym_of_not_asym hstep ih hT

/-- Every acyclic order in-between `R` and `T` has an asymmetric part distinct from `R`. -/
theorem InBetween.asym_ne {X : Type*} {R R' T : AcyclicOrder X}
    (h : InBetween R R' T) : R.asym ≠ R'.asym := by
  rw [inBetween_iff] at h
  rcases Relation.TransGen.head'_iff.mp h with ⟨R₀, h1, htail⟩
  rw [Relation.reflTransGen_iff_eq_or_transGen] at htail
  rcases htail with rfl | htail'
  · exact OneStepPerturb.asym_ne h1
  · have htail'' : InBetween R₀ R' T := inBetween_iff.mpr htail'
    intro heq
    cases h1 with
    | del a b hab hnot _ hR₀ =>
        have hR₀not : ¬ R₀.asym a b := by
          rw [hR₀, singleDel_asym_iff]; exact fun ⟨_, hne⟩ => hne ⟨rfl, rfl⟩
        exact (InBetween.not_asym_of_not_asym_of_not_asym htail'' hR₀not hnot) (heq ▸ hab)
    | add a b _ hinc hT _ hR₀ =>
        have hR₀ab : R₀.asym a b := by rw [hR₀, singleAdd_asym_iff]; exact Or.inr ⟨rfl, rfl⟩
        exact (incomp_iff.mp hinc).1
          (heq ▸ InBetween.asym_of_asym_of_asym htail'' hR₀ab hT)

/-- Every acyclic order in-between `R` and `T` is distinct from `R`. -/
theorem InBetween.ne {X : Type*} {R R' T : AcyclicOrder X}
    (h : InBetween R R' T) : R ≠ R' :=
  fun heq => h.asym_ne (heq ▸ rfl)

/-- No acyclic order lies strictly in-between itself and another order. -/
theorem not_inBetween_self {X : Type*} (R T : AcyclicOrder X) : ¬ InBetween R R T :=
  fun h => h.ne rfl

/-- Betweenness preserves equality of symmetric parts with the target. -/
theorem InBetween.sym_eq_of_sym_eq {X : Type*} {R R' T : AcyclicOrder X}
    (h : InBetween R R' T) (hsym : R.sym = T.sym) : R'.sym = R.sym := by
  rw [inBetween_iff] at h
  induction h with
  | single h1 => exact OneStepPerturb.sym_eq_of_sym_eq h1 hsym
  | tail _ hstep ih =>
      exact (OneStepPerturb.sym_eq_of_sym_eq hstep (ih.trans hsym)).trans ih

/-- A one-step perturbation `R → R₀ ↠ T` remains a one-step perturbation toward any order `R'`
lying in-between `R₀` and `T`. -/
theorem OneStepPerturb.of_inBetween_right {X : Type*} {R R₀ R' T : AcyclicOrder X}
    (h1 : OneStepPerturb R R₀ T) (h2 : InBetween R₀ R' T) : OneStepPerturb R R₀ R' := by
  cases h1 with
  | del a b hab hnot hproper hR₀ =>
      have hR₀not : ¬ R₀.asym a b := by
        rw [hR₀, singleDel_asym_iff]; exact fun ⟨_, hne⟩ => hne ⟨rfl, rfl⟩
      refine OneStepPerturb.del a b hab
        (InBetween.not_asym_of_not_asym_of_not_asym h2 hR₀not hnot) ?_ hR₀
      intro x hxR'
      by_cases hxR₀ : R₀.asym x b
      · rw [hR₀, singleDel_asym_iff] at hxR₀; exact hxR₀.1
      · have hxT : T.asym x b := by
          by_contra hxT
          exact (InBetween.not_asym_of_not_asym_of_not_asym h2 hxR₀ hxT) hxR'
        exact hproper x hxT
  | add a b hab hinc hT hacyc hR₀ =>
      have hR₀ab : R₀.asym a b := by rw [hR₀, singleAdd_asym_iff]; exact Or.inr ⟨rfl, rfl⟩
      exact OneStepPerturb.add a b hab hinc
        (InBetween.asym_of_asym_of_asym h2 hR₀ab hT) hacyc hR₀

/-- If `R₁` is in-between `R` and `T`, and `R₂` is in-between `R₁` and `T`, then `R₁` is
in-between `R` and `R₂`. -/
theorem InBetween.mono_right {X : Type*} {R R₁ R₂ T : AcyclicOrder X}
    (h1 : InBetween R R₁ T) (h2 : InBetween R₁ R₂ T) : InBetween R R₁ R₂ := by
  rw [inBetween_iff] at h1
  induction h1 using Relation.TransGen.head_induction_on with
  | single hstep =>
      exact inBetween_of_oneStepPerturb (OneStepPerturb.of_inBetween_right hstep h2)
  | head hstep htail ih =>
      have hBR₂ : InBetween _ R₂ T := inBetween_trans (inBetween_iff.mpr htail) h2
      exact inBetween_trans
        (inBetween_of_oneStepPerturb (OneStepPerturb.of_inBetween_right hstep hBR₂)) ih

/-! ### Example Showing Importance of the Consistency Condition -/

private abbrev ex21RRel (x y : Fin 3) : Prop := x = y ∨ (x = 0 ∧ y = 1)
private abbrev ex21TRel (x y : Fin 3) : Prop := x = y ∨ (x = 2 ∧ y = 1)

/-- First acyclic order on `Fin 3` (`0 > 1`) in the consistency-condition example. -/
def ex21R : AcyclicOrder (Fin 3) where
  rel := ex21RRel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun x y z =>
    (by decide : ∀ x y z : Fin 3, ex21RRel x y → ex21RRel y z → ex21RRel x z) x y z)

/-- Second acyclic order on `Fin 3` (`2 > 1`) in the consistency-condition example. -/
def ex21T : AcyclicOrder (Fin 3) where
  rel := ex21TRel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun x y z =>
    (by decide : ∀ x y z : Fin 3, ex21TRel x y → ex21TRel y z → ex21TRel x z) x y z)

@[simp]
theorem ex21R_rel {x y : Fin 3} : ex21R.rel x y ↔ x = y ∨ (x = 0 ∧ y = 1) := by rfl

@[simp]
theorem ex21T_rel {x y : Fin 3} : ex21T.rel x y ↔ x = y ∨ (x = 2 ∧ y = 1) := by rfl

/-- In `ex21R`, alternative `0` is strictly preferred to `1`. -/
theorem ex21R_asym_01 : ex21R.asym 0 1 := by
  rw [AcyclicOrder.asym_iff, ex21R_rel, ex21R_rel]; decide

private theorem ex21R_asym_eq {a b : Fin 3} (h : ex21R.asym a b) : a = 0 ∧ b = 1 := by
  rw [AcyclicOrder.asym_iff, ex21R_rel, ex21R_rel] at h
  exact (by decide : ∀ u v : Fin 3, ex21RRel u v ∧ ¬ ex21RRel v u → u = 0 ∧ v = 1) a b h

/-- Deleting `(0, 1)` from `ex21R` produces the diagonal order on `Fin 3`. -/
theorem ex21_singleDel_eq_diagOrder :
    singleDel ex21R 0 1 ex21R_asym_01 = diagOrder (Fin 3) := by
  ext x y
  rw [singleDel_rel, diagOrder_rel, ex21R_rel]
  exact (by decide : ∀ u v : Fin 3, (ex21RRel u v ∧ ¬ (u = 0 ∧ v = 1)) ↔ u = v) x y

/-- The diagonal order is not a one-step perturbation of `ex21R` toward `ex21T`. -/
theorem ex21_not_oneStepPerturb :
    ¬ OneStepPerturb ex21R (diagOrder (Fin 3)) ex21T := by
  intro h
  cases h with
  | del a b hab _ hproper _ =>
      rcases ex21R_asym_eq hab with ⟨rfl, rfl⟩
      have h21R : ex21R.asym 2 1 :=
        hproper 2 (by rw [AcyclicOrder.asym_iff, ex21T_rel, ex21T_rel]; decide)
      rw [AcyclicOrder.asym_iff, ex21R_rel, ex21R_rel] at h21R
      exact (by decide : ¬ (ex21RRel 2 1 ∧ ¬ ex21RRel 1 2)) h21R
  | add a b _ _ _ _ hR₀ =>
      exact diagOrder_asym (by rw [hR₀, singleAdd_asym_iff]; exact Or.inr ⟨rfl, rfl⟩)

/-- The diagonal order does not lie in-between `ex21R` and `ex21T`. -/
theorem ex21_not_inBetween : ¬ InBetween ex21R (diagOrder (Fin 3)) ex21T := by
  intro h
  rw [inBetween_iff] at h
  rcases Relation.TransGen.head'_iff.mp h with ⟨R₀, h1, htail⟩
  rw [Relation.reflTransGen_iff_eq_or_transGen] at htail
  rcases htail with heq | htail'
  · exact ex21_not_oneStepPerturb (heq ▸ h1)
  · have htail'' : InBetween R₀ (diagOrder (Fin 3)) ex21T := inBetween_iff.mpr htail'
    cases h1 with
    | del a b hab _ _ hR₀ =>
        rcases ex21R_asym_eq hab with ⟨rfl, rfl⟩
        exact (not_inBetween_self (diagOrder (Fin 3)) ex21T)
          ((hR₀.trans ex21_singleDel_eq_diagOrder) ▸ htail'')
    | add a b _ _ hT _ hR₀ =>
        have hT' := hT
        rw [AcyclicOrder.asym_iff, ex21T_rel, ex21T_rel] at hT'
        rcases (by decide : ∀ u v : Fin 3,
            ex21TRel u v ∧ ¬ ex21TRel v u → u = 2 ∧ v = 1) a b hT' with ⟨rfl, rfl⟩
        have hR₀21 : R₀.asym 2 1 := by rw [hR₀, singleAdd_asym_iff]; exact Or.inr ⟨rfl, rfl⟩
        exact diagOrder_asym (InBetween.asym_of_asym_of_asym htail'' hR₀21 hT)

/-- `ex21R` and `ex21T` have the same maximal elements in the grand set `Fin 3`. -/
theorem ex21_maximalsFinset_univ_eq :
    maximalsFinset Finset.univ ex21R.rel = maximalsFinset Finset.univ ex21T.rel := by
  ext x
  simp only [mem_maximalsFinset, Finset.mem_univ, true_implies, asymPart_iff,
    ex21R_rel, ex21T_rel]
  exact (by decide : ∀ u : Fin 3,
    (True ∧ ∀ y : Fin 3, ¬ (ex21RRel y u ∧ ¬ ex21RRel u y)) ↔
      (True ∧ ∀ y : Fin 3, ¬ (ex21TRel y u ∧ ¬ ex21TRel u y))) x

/-- The diagonal order does not have the same maximal elements in `Fin 3` as `ex21T`. -/
theorem ex21_maximalsFinset_diag_ne :
    maximalsFinset Finset.univ (diagOrder (Fin 3)).rel ≠
      maximalsFinset Finset.univ ex21T.rel := by
  intro heq
  have h1 : (1 : Fin 3) ∈ maximalsFinset Finset.univ (diagOrder (Fin 3)).rel := by
    refine mem_maximalsFinset.mpr ⟨Finset.mem_univ 1, fun _ _ => ?_⟩
    rw [← AcyclicOrder.asym_eq_asymPart]; exact diagOrder_asym
  rw [heq, mem_maximalsFinset] at h1
  have h21 : ex21T.asym 2 1 := by
    rw [AcyclicOrder.asym_iff, ex21T_rel, ex21T_rel]; decide
  rw [AcyclicOrder.asym_eq_asymPart] at h21
  exact h1.2 2 (Finset.mem_univ 2) h21

/-! ### Finite Perturbation Transformation Theorem -/

private theorem rawSingleAdd_asym_sub {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hinc : Incomp (asymPart R.rel) a b) (hrel : Incomp R.rel a b) {u v : X}
    (huv : asymPart (rawSingleAdd R.rel a b) u v) : R.asym u v ∨ (u = a ∧ v = b) := by
  rw [asymPart_iff, rawSingleAdd_iff] at huv
  rcases huv with ⟨⟨_, hcond⟩, hnot⟩
  rcases hcond with ⟨_, hRuv | hab⟩ | ⟨hnotinc, _⟩
  · refine Or.inl ((AcyclicOrder.asym_iff).mpr ⟨hRuv, fun hvu => ?_⟩)
    apply hnot
    rw [rawSingleAdd_iff]
    exact ⟨hinc, Or.inl ⟨hrel, Or.inl hvu⟩⟩
  · exact Or.inr hab
  · exact False.elim (hnotinc hrel)

private theorem transGen_or_single_edge {X : Type*} {r₀ r : X → X → Prop} {x y : X}
    (hstep : ∀ u v, r₀ u v → r u v ∨ (u = x ∧ v = y)) {u v : X}
    (h : Relation.TransGen r₀ u v) :
    Relation.TransGen r u v ∨
      ((u = x ∨ Relation.TransGen r u x) ∧ (v = y ∨ Relation.TransGen r y v)) := by
  induction h with
  | single huv =>
      rcases hstep _ _ huv with hr | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single hr)
      · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  | @tail c w _ hcw ih =>
      rcases ih with huc | ⟨hu, hc⟩
      · rcases hstep _ _ hcw with hr | ⟨rfl, rfl⟩
        · exact Or.inl (Relation.TransGen.tail huc hr)
        · exact Or.inr ⟨Or.inr huc, Or.inl rfl⟩
      · rcases hstep _ _ hcw with hr | ⟨_, rfl⟩
        · refine Or.inr ⟨hu, Or.inr ?_⟩
          rcases hc with rfl | hyc
          · exact Relation.TransGen.single hr
          · exact Relation.TransGen.tail hyc hr
        · exact Or.inr ⟨hu, Or.inl rfl⟩

private theorem transGen_sub_of_minimal_bad {X : Type*} {R T : AcyclicOrder X} {bStar : X}
    (hmin : ∀ w, Relation.TransGen R.asym bStar w → ¬ ∃ a, R.asym a w ∧ ¬ T.asym a w)
    {y : X} (hby : Relation.TransGen R.asym bStar y) :
    Relation.TransGen T.asym bStar y := by
  induction hby with
  | @single b h1 =>
      exact Relation.TransGen.single (by
        by_contra hnot; exact hmin b (Relation.TransGen.single h1) ⟨bStar, h1, hnot⟩)
  | @tail c w hbc hcw ih =>
      exact Relation.TransGen.tail ih (by
        by_contra hnot; exact hmin w (Relation.TransGen.tail hbc hcw) ⟨c, hcw, hnot⟩)

/-- Given distinct acyclic orders `R` and `T` on a finite type with the same symmetric part,
there exists a one-step perturbation of `R` toward `T`. -/
theorem exists_oneStepPerturb_of_sym_eq {X : Type*} [Finite X]
    {R T : AcyclicOrder X} (hne : R ≠ T) (hsym : R.sym = T.sym) :
    ∃ R₀ : AcyclicOrder X, OneStepPerturb R R₀ T := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hacycR : ∀ x, ¬ Relation.TransGen R.asym x x := by
    rw [AcyclicOrder.asym_eq_asymPart]; exact isAcyclic_def.mp R.acyclic
  have hacycT : ∀ x, ¬ Relation.TransGen T.asym x x := by
    rw [AcyclicOrder.asym_eq_asymPart]; exact isAcyclic_def.mp T.acyclic
  have hasym_ne : R.asym ≠ T.asym :=
    fun heq => hne (AcyclicOrder.eq_of_asym_eq_of_sym_eq heq hsym)
  by_cases hsub : ∀ x y, R.asym x y → T.asym x y
  · have hex : ∃ a b : X, T.asym a b ∧ ¬ R.asym a b := by
      by_contra hnone; apply hasym_ne; funext x y
      exact propext ⟨hsub x y, fun hT => by by_contra hR; exact hnone ⟨x, y, hT, hR⟩⟩
    rcases hex with ⟨a, b, hT, hRnot⟩
    have hab : a ≠ b := T.asym_ne hT
    have hinc : Incomp R.asym a b :=
      incomp_iff.mpr ⟨hRnot, fun hba => T.asym_asymm hT (hsub b a hba)⟩
    have hinc_part : Incomp (asymPart R.rel) a b := by
      rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc
    have hrel : Incomp R.rel a b := incomp_rel_of_incomp_asym_of_sym_eq hinc hT hsym
    have hacyc : IsAcyclic (rawSingleAdd R.rel a b) := by
      apply isAcyclic_of_subrel_asym _ T.acyclic
      intro u v huv; rw [← AcyclicOrder.asym_eq_asymPart]
      rcases rawSingleAdd_asym_sub hinc_part hrel huv with hRuv | ⟨rfl, rfl⟩
      · exact hsub u v hRuv
      · exact hT
    exact ⟨singleAdd R a b hab hinc hacyc, OneStepPerturb.add a b hab hinc hT hacyc rfl⟩
  · push Not at hsub
    rcases hsub with ⟨a₀, b₀, ha₀b₀, hnot₀⟩
    let B : Finset X := Finset.univ.filter fun b => ∃ a, R.asym a b ∧ ¬ T.asym a b
    have hBne : B.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, ha₀b₀, hnot₀⟩⟩
    have hswap_acyc : ∀ x, ¬ Relation.TransGen (fun u v => R.asym v u) x x := fun x hxx =>
      hacycR x ((Relation.transGen_swap (r := R.asym)).mp hxx)
    rcases exists_no_transGen_pred_of_isAcyclic hswap_acyc hBne with ⟨bStar, hbStarB, hbStar_min⟩
    have hmin_all : ∀ w, Relation.TransGen R.asym bStar w → ¬ ∃ a, R.asym a w ∧ ¬ T.asym a w :=
      fun w hbw hw => hbStar_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        ((Relation.transGen_swap (r := R.asym)).mpr hbw)
    rcases (Finset.mem_filter.mp hbStarB).2 with ⟨aStar, haStar, hnotStar⟩
    by_cases hproper : ∀ x, T.asym x bStar → R.asym x bStar
    · exact ⟨singleDel R aStar bStar haStar,
        OneStepPerturb.del aStar bStar haStar hnotStar hproper rfl⟩
    · push Not at hproper
      rcases hproper with ⟨x, hxT, hxRnot⟩
      have hxb : x ≠ bStar := T.asym_ne hxT
      have hinc : Incomp R.asym x bStar := incomp_iff.mpr ⟨hxRnot, fun hbx =>
        hmin_all x (Relation.TransGen.single hbx)
          ⟨bStar, hbx, fun hTbx => T.asym_asymm hxT hTbx⟩⟩
      have hinc_part : Incomp (asymPart R.rel) x bStar := by
        rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc
      have hrel : Incomp R.rel x bStar := incomp_rel_of_incomp_asym_of_sym_eq hinc hxT hsym
      have hacyc : IsAcyclic (rawSingleAdd R.rel x bStar) := by
        rw [isAcyclic_def]; intro z hzz
        rcases transGen_or_single_edge (fun _ _ => rawSingleAdd_asym_sub hinc_part hrel) hzz with
          hRzz | ⟨hzx, hzb⟩
        · exact hacycR z hRzz
        · have hbx : Relation.TransGen R.asym bStar x := by
            rcases hzx with rfl | hzx <;> rcases hzb with rfl | hbz
            · exact False.elim (hxb rfl)
            · exact hbz
            · exact hzx
            · exact Relation.TransGen.trans hbz hzx
          exact hacycT bStar
            (Relation.TransGen.tail (transGen_sub_of_minimal_bad hmin_all hbx) hxT)
      exact ⟨singleAdd R x bStar hxb hinc hacyc,
        OneStepPerturb.add x bStar hxb hinc hxT hacyc rfl⟩

private theorem theorem_2_2_aux {X : Type*} [Fintype X] (n : ℕ) :
    ∀ R T : AcyclicOrder X,
      asymDiffCard R T = n → R ≠ T → R.sym = T.sym → InBetween R T T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro R T hn hne hsym
      rcases exists_oneStepPerturb_of_sym_eq hne hsym with ⟨R₀, hstep⟩
      by_cases hR₀ : R₀ = T
      · subst hR₀; exact inBetween_of_oneStepPerturb hstep
      · exact inBetween_trans (inBetween_of_oneStepPerturb hstep)
          (ih (asymDiffCard R₀ T) (hn ▸ asymDiffCard_lt_of_oneStepPerturb hstep) R₀ T rfl hR₀
            ((OneStepPerturb.sym_eq_of_sym_eq hstep hsym).trans hsym))

/-- Distinct acyclic orders on a finite set sharing the same symmetric part can be transformed
into one another by finitely many one-step perturbations. -/
theorem theorem_2_2 {X : Type*} [Finite X] {R T : AcyclicOrder X}
    (hne : R ≠ T) (hsym : R.sym = T.sym) : InBetween R T T := by
  let _ : Fintype X := Fintype.ofFinite X
  exact theorem_2_2_aux (asymDiffCard R T) R T rfl hne hsym

/-! ### Pentagon-Lattice Perturbation Chain and Non-Transitive In-Between Order -/

private abbrev fig5RRel (u v : Fin 5) : Prop :=
  u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3)

private abbrev fig5R1Rel (u v : Fin 5) : Prop :=
  u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3)

private abbrev fig5R2Rel (u v : Fin 5) : Prop :=
  u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 4 ∧ v = 3)

private abbrev fig5RStarRel (u v : Fin 5) : Prop :=
  u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4))

private theorem fig5RRel_trans : IsTransRel fig5RRel :=
  isTransRel_def.mpr fun u v t =>
    (by decide : ∀ u v t : Fin 5, fig5RRel u v → fig5RRel v t → fig5RRel u t) u v t

private theorem fig5R1Rel_trans : IsTransRel fig5R1Rel :=
  isTransRel_def.mpr fun u v t =>
    (by decide : ∀ u v t : Fin 5, fig5R1Rel u v → fig5R1Rel v t → fig5R1Rel u t) u v t

private theorem fig5R2Rel_trans : IsTransRel fig5R2Rel :=
  isTransRel_def.mpr fun u v t =>
    (by decide : ∀ u v t : Fin 5, fig5R2Rel u v → fig5R2Rel v t → fig5R2Rel u t) u v t

private theorem fig5RStarRel_trans : IsTransRel fig5RStarRel :=
  isTransRel_def.mpr fun u v t =>
    (by decide : ∀ u v t : Fin 5, fig5RStarRel u v → fig5RStarRel v t → fig5RStarRel u t) u v t

/-- Initial pentagon-lattice partial order on `Fin 5` (`0=x, 1=y, 2=w, 3=a, 4=z`). -/
def fig5R : AcyclicOrder (Fin 5) where
  rel := fig5RRel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans fig5RRel_trans

/-- Second partial order in the pentagon chain (`fig5R ⊕ (1, 4)`). -/
def fig5R1 : AcyclicOrder (Fin 5) where
  rel := fig5R1Rel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans fig5R1Rel_trans

/-- Third partial order in the pentagon chain (`fig5R1 ⊖ (2, 3)`). -/
def fig5R2 : AcyclicOrder (Fin 5) where
  rel := fig5R2Rel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans fig5R2Rel_trans

/-- Target partial order in the pentagon chain (`fig5R2 ⊖ (4, 3)`). -/
def fig5RStar : AcyclicOrder (Fin 5) where
  rel := fig5RStarRel
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := isAcyclic_of_trans fig5RStarRel_trans

@[simp]
theorem fig5R_rel {u v : Fin 5} :
    fig5R.rel u v ↔
      u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) := by rfl

@[simp]
theorem fig5R1_rel {u v : Fin 5} :
    fig5R1.rel u v ↔
      u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) :=
  by rfl

@[simp]
theorem fig5R2_rel {u v : Fin 5} :
    fig5R2.rel u v ↔ u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 4 ∧ v = 3) :=
  by rfl

@[simp]
theorem fig5RStar_rel {u v : Fin 5} :
    fig5RStar.rel u v ↔ u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) := by rfl

/-- `fig5R` is a partial order on `Fin 5`. -/
theorem fig5R_isPartialOrder : fig5R.IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def]
  exact ⟨fig5RRel_trans, isAntisymmRel_def.mpr (by simp only [fig5R_rel]; decide)⟩

/-- `fig5R1` is a partial order on `Fin 5`. -/
theorem fig5R1_isPartialOrder : fig5R1.IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def]
  exact ⟨fig5R1Rel_trans, isAntisymmRel_def.mpr (by simp only [fig5R1_rel]; decide)⟩

/-- `fig5R2` is a partial order on `Fin 5`. -/
theorem fig5R2_isPartialOrder : fig5R2.IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def]
  exact ⟨fig5R2Rel_trans, isAntisymmRel_def.mpr (by simp only [fig5R2_rel]; decide)⟩

/-- `fig5RStar` is a partial order on `Fin 5`. -/
theorem fig5RStar_isPartialOrder : fig5RStar.IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def]
  exact ⟨fig5RStarRel_trans, isAntisymmRel_def.mpr (by simp only [fig5RStar_rel]; decide)⟩

/-- `fig5R1` is a one-step single-addition perturbation of `fig5R` toward `fig5RStar`. -/
theorem fig5R_to_fig5R1 : OneStepPerturb fig5R fig5R1 fig5RStar := by
  have h14 : (1 : Fin 5) ≠ 4 := by decide
  have hinc : Incomp fig5R.asym 1 4 := by
    rw [incomp_iff, AcyclicOrder.asym_iff, AcyclicOrder.asym_iff]; simp only [fig5R_rel]; decide
  have hrel : Incomp fig5R.rel 1 4 := by rw [incomp_iff]; simp only [fig5R_rel]; decide
  have hStar : fig5RStar.asym 1 4 := by
    rw [AcyclicOrder.asym_iff]; simp only [fig5RStar_rel]; decide
  have hinc' : Incomp (asymPart fig5R.rel) 1 4 := by
    rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc
  have hraw : ∀ u v : Fin 5, rawSingleAdd fig5R.rel 1 4 u v ↔ fig5R1.rel u v := by
    intro u v
    rw [rawSingleAdd_iff]
    simp only [hinc', hrel, true_and, not_true_eq_false, false_and, or_false]
    exact (by decide : ∀ x y : Fin 5, (fig5RRel x y ∨ (x = 1 ∧ y = 4)) ↔ fig5R1Rel x y) u v
  have hacyc : IsAcyclic (rawSingleAdd fig5R.rel 1 4) := by
    apply isAcyclic_of_subrel_asym _ fig5R1.acyclic
    intro u v huv
    rw [asymPart_iff, hraw, hraw] at huv
    exact asymPart_iff.mpr huv
  have heq : fig5R1 = singleAdd fig5R 1 4 h14 hinc hacyc := by
    ext u v
    rw [singleAdd_rel_of_incomp h14 hinc hacyc hrel]
    exact (by decide : ∀ x y : Fin 5, fig5R1Rel x y ↔ (fig5RRel x y ∨ (x = 1 ∧ y = 4))) u v
  exact OneStepPerturb.add 1 4 h14 hinc hStar hacyc heq

/-- `fig5R2` is a one-step single-deletion perturbation of `fig5R1` toward `fig5RStar`. -/
theorem fig5R1_to_fig5R2 : OneStepPerturb fig5R1 fig5R2 fig5RStar := by
  have h23 : fig5R1.asym 2 3 := by rw [AcyclicOrder.asym_iff]; simp only [fig5R1_rel]; decide
  have hnot : ¬ fig5RStar.asym 2 3 := by
    rw [AcyclicOrder.asym_iff]; simp only [fig5RStar_rel]; decide
  have hproper : ∀ u, fig5RStar.asym u 3 → fig5R1.asym u 3 := by
    intro u; rw [AcyclicOrder.asym_iff, AcyclicOrder.asym_iff]
    simp only [fig5RStar_rel, fig5R1_rel]; revert u; decide
  have heq : fig5R2 = singleDel fig5R1 2 3 h23 := by
    ext u v; rw [singleDel_rel]
    exact (by decide : ∀ x y : Fin 5, fig5R2Rel x y ↔ (fig5R1Rel x y ∧ ¬ (x = 2 ∧ y = 3))) u v
  exact OneStepPerturb.del 2 3 h23 hnot hproper heq

/-- `fig5RStar` is a one-step single-deletion perturbation of `fig5R2` toward `fig5RStar`. -/
theorem fig5R2_to_fig5RStar : OneStepPerturb fig5R2 fig5RStar fig5RStar := by
  have h43 : fig5R2.asym 4 3 := by rw [AcyclicOrder.asym_iff]; simp only [fig5R2_rel]; decide
  have hnot : ¬ fig5RStar.asym 4 3 := by
    rw [AcyclicOrder.asym_iff]; simp only [fig5RStar_rel]; decide
  have hproper : ∀ u, fig5RStar.asym u 3 → fig5R2.asym u 3 := by
    intro u; rw [AcyclicOrder.asym_iff, AcyclicOrder.asym_iff]
    simp only [fig5RStar_rel, fig5R2_rel]; revert u; decide
  have heq : fig5RStar = singleDel fig5R2 4 3 h43 := by
    ext u v; rw [singleDel_rel]
    exact (by decide : ∀ x y : Fin 5, fig5RStarRel x y ↔ (fig5R2Rel x y ∧ ¬ (x = 4 ∧ y = 3))) u v
  exact OneStepPerturb.del 4 3 h43 hnot hproper heq

/-- `fig5R` is transformed into `fig5RStar` in three one-step perturbations. -/
theorem fig5_inBetween : InBetween fig5R fig5RStar fig5RStar :=
  inBetween_trans (inBetween_of_oneStepPerturb fig5R_to_fig5R1)
    (inBetween_trans (inBetween_of_oneStepPerturb fig5R1_to_fig5R2)
      (inBetween_of_oneStepPerturb fig5R2_to_fig5RStar))

private abbrev nonTransR2Rel (x y : Fin 3) : Prop := x = y ∨ (x = 1 ∧ y = 2)

private theorem nonTransR2Rel_trans : IsTransRel nonTransR2Rel := isTransRel_def.mpr fun x y z =>
  (by decide : ∀ x y z : Fin 3, nonTransR2Rel x y → nonTransR2Rel y z → nonTransR2Rel x z) x y z

/-- An acyclic order lying in-between two partial orders need not be transitive. -/
theorem exists_not_isPreorder_inBetween_partialOrders :
    ∃ R₁ R₂ R₀ : AcyclicOrder (Fin 3),
      R₁.IsPartialOrder ∧ R₂.IsPartialOrder ∧ ¬ R₀.IsPreorder ∧ InBetween R₁ R₀ R₂ := by
  let R₁ : AcyclicOrder (Fin 3) :=
    { rel := fun x y => x ≤ y
      refl := isReflRel_def.mpr fun _ => le_rfl
      acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun _ _ _ => le_trans) }
  let R₂ : AcyclicOrder (Fin 3) :=
    { rel := nonTransR2Rel
      refl := isReflRel_def.mpr fun _ => Or.inl rfl
      acyclic := isAcyclic_of_trans nonTransR2Rel_trans }
  have h02 : R₁.asym 0 2 := by rw [AcyclicOrder.asym_iff]; decide
  let R₀ : AcyclicOrder (Fin 3) := singleDel R₁ 0 2 h02
  have hR₁ : R₁.IsPartialOrder := by
    rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def,
      isTransRel_def, isAntisymmRel_def]
    exact ⟨fun _ _ _ => le_trans, fun _ _ h1 h2 => le_antisymm h1 h2⟩
  have hR₂ : R₂.IsPartialOrder := by
    rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def,
      isAntisymmRel_def]
    exact ⟨nonTransR2Rel_trans, by decide⟩
  have hnotPre : ¬ R₀.IsPreorder := by
    intro hpre
    rw [AcyclicOrder.isPreorder_def, isTransRel_def] at hpre
    have h01 : R₀.rel 0 1 := by rw [singleDel_rel]; decide
    have h12 : R₀.rel 1 2 := by rw [singleDel_rel]; decide
    have h02' : R₀.rel 0 2 := hpre h01 h12
    rw [singleDel_rel] at h02'
    exact h02'.2 ⟨rfl, rfl⟩
  have hnot2 : ¬ R₂.asym 0 2 := by rw [AcyclicOrder.asym_iff]; decide
  have hproper : ∀ x, R₂.asym x 2 → R₁.asym x 2 := by
    intro x; rw [AcyclicOrder.asym_iff, AcyclicOrder.asym_iff]; revert x; decide
  exact ⟨R₁, R₂, R₀, hR₁, hR₂, hnotPre,
    inBetween_of_oneStepPerturb (OneStepPerturb.del 0 2 h02 hnot2 hproper rfl)⟩

end

end Papers.arxiv_2203_04418
