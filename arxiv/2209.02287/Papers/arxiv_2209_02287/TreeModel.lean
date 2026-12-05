module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v1),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.CanonicalModel
public import Papers.arxiv_2209_02287.SyntacticInstrumentality
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Augmented Closure, Tree-Unraveled Canonical Model, and Finite-Signature Completeness

Constructs the finite action-seed augmentation $\Phi^{+}$ repairing agent independence (`pA5`) and
the forward tree-unraveled canonical $\mathcal{L}_{\mathsf{TLAE}}$-model over finite
$R_{\Box}$-paths from a past-initial root $P_0 \ni \mathsf{H}\bot$ with deterministic joint
$R_{[\mathsf{A}]}$ witnesses, proving that it is a genuine $\mathcal{L}_{\mathsf{TLAE}}$-model
satisfying the truth lemma on $\neg Cl(\Phi^{+})$, and deducing weak completeness over finite
action and agent types under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_02287.EqActFor.out`, `Papers.arxiv_2209_02287.actionSeedSet`, and
  `Papers.arxiv_2209_02287.augSet`: finite seed augmentation
  $\Phi^{+} := \Phi \cup \{\Diamond t(\Delta^{\alpha}) : (\alpha, c) \in \mathsf{EqAct}\}$.
* `Papers.arxiv_2209_02287.canonicalFrame_pA5_aug`: agent independence (`pA5`) on the augmented
  filtration frame `canonicalFrame (augSet_finite hΦ)`.
* `Papers.arxiv_2209_02287.TreePath`, `Papers.arxiv_2209_02287.TreeWorld`,
  `Papers.arxiv_2209_02287.canonicalTreeFrame`, and
  `Papers.arxiv_2209_02287.canonicalTreeModel`: forward tree unraveling of the augmented
  canonical model rooted at $P_0 \in At(\Phi^{+})$.
* `Papers.arxiv_2209_02287.canonicalTreeModel_isTLAEModel`: verification of all eight
  $\mathcal{L}_{\mathsf{TLAE}}$-frame properties on `canonicalTreeModel`.
* `Papers.arxiv_2209_02287.canonicalTreeModel_truth_lemma`: truth lemma on `canonicalTreeModel`
  when $\mathsf{H}\bot \in P_0$.
* `Papers.arxiv_2209_02287.weak_completeness_of_finite`: weak completeness of
  $\mathcal{L}_{\mathsf{TLAE}}$ over finite action and agent types.

## Source correspondence

* Section 4, Lemma 4 (, lines 1172–1200): repaired via
  `canonicalFrame_pA5_aug` and `canonicalTreeModel_isTLAEModel`.
* Section 4, Lemma 5 (, lines 1203–1208):
  `canonicalTreeModel_truth_lemma`.
* Section 4, Theorem 4 (Weak Completeness, lines 1212–1216, finite-signature case):
  `weak_completeness_of_finite`.

## Formalization Notes

* Because `pA3`, `pA12`, and `pA5` fail on the raw filtration canonical frame over $At(\Sigma)$
  (see `FiltrationCounterexamples.lean`), `augSet` adjoins one representative
  $\Diamond t(\Delta^{\alpha})$ per finite action-equivalence class so that `pA5` holds on
  $At(\Sigma^{+})$, and `canonicalTreeModel` unravels forward $R_{\Box}$-paths from a
  past-initial root $P_0 \ni \mathsf{H}\bot$ while selecting a single joint $R_{[\mathsf{A}]}$
  successor whenever unreleased $[\mathsf{A}]$-obligations exist, restoring `pA3` and `pA12` and
  preserving the truth lemma on $\neg Cl(\Sigma^{+})$.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v

/-! ## Augmented Closure, Tree-Unraveled Canonical Model, and Finite Completeness -/

section TreeUnravelingAndCompleteness

variable {Act : Type u} {Agent : Type v}

/-- Canonical representative of an action equivalence class $c \in \mathsf{EqActFor}(\alpha)$. -/
noncomputable def EqActFor.out {α : Agent} (c : EqActFor Act Agent α) : ActionType Act :=
  Classical.choose (EqActFor.mk_surjective α c)

/-- Definitional equation for `EqActFor.out`. -/
theorem EqActFor.out_def {α : Agent} (c : EqActFor Act Agent α) :
    c.out = Classical.choose (EqActFor.mk_surjective α c) := EqActFor.out.eq_1 c

/-- Quotient projection of `EqActFor.out` recovers the equivalence class. -/
@[simp] theorem EqActFor.mk_out {α : Agent} (c : EqActFor Act Agent α) :
    EqActFor.mk α c.out = c := Classical.choose_spec (EqActFor.mk_surjective α c)

/-- Seed set
$\{\Diamond t(\Delta^{\alpha}) : (\alpha, [\![ \Delta^{\alpha} ]\!]) \in \mathsf{EqAct}\}$
closing `canonicalFrame` under agent independence. -/
def actionSeedSet (Act : Type u) (Agent : Type v) : Set (Formula Act Agent) :=
  {ψ | ∃ (α : Agent) (c : EqActFor Act Agent α), ψ = .dia (translateAct α c.out)}

/-- Definitional equation for `actionSeedSet`. -/
theorem actionSeedSet_def (Act : Type u) (Agent : Type v) :
    actionSeedSet Act Agent =
      {ψ | ∃ (α : Agent) (c : EqActFor Act Agent α), ψ = .dia (translateAct α c.out)} :=
  actionSeedSet.eq_1 Act Agent

/-- Membership characterization for `actionSeedSet`. -/
@[simp] theorem mem_actionSeedSet_iff (Act : Type u) (Agent : Type v)
    (ψ : Formula Act Agent) :
    ψ ∈ actionSeedSet Act Agent ↔
      ∃ (α : Agent) (c : EqActFor Act Agent α), ψ = .dia (translateAct α c.out) := by
  rw [actionSeedSet_def, Set.mem_ofPred_eq]

/-- Finiteness of `actionSeedSet` over finite action and agent types. -/
theorem actionSeedSet_finite [Finite Act] [Finite Agent] :
    (actionSeedSet Act Agent).Finite := by
  have hfin : Finite (Σ α : Agent, EqActFor Act Agent α) := eqAct_def Act Agent ▸ instFiniteEqAct
  have heq : actionSeedSet Act Agent = Set.range
      (fun p : Σ α : Agent, EqActFor Act Agent α ↦ Formula.dia (translateAct p.1 p.2.out)) := by
    ext ψ; simp [Sigma.exists, eq_comm]
  rw [heq]; exact @Set.finite_range _ _ _ hfin

/-- Augmented seed set $\Phi^{+} := \Phi \cup \mathrm{actionSeedSet}$. -/
def augSet (Φ : Set (Formula Act Agent)) : Set (Formula Act Agent) :=
  Φ ∪ actionSeedSet Act Agent

/-- Definitional equation for `augSet`. -/
theorem augSet_def (Φ : Set (Formula Act Agent)) :
    augSet Φ = Φ ∪ actionSeedSet Act Agent := augSet.eq_1 Φ

/-- Membership characterization for `augSet`. -/
@[simp] theorem mem_augSet_iff (Φ : Set (Formula Act Agent)) (ψ : Formula Act Agent) :
    ψ ∈ augSet Φ ↔ ψ ∈ Φ ∨ ψ ∈ actionSeedSet Act Agent := by rw [augSet_def, Set.mem_union]

/-- Every formula of $\Phi$ belongs to `augSet Φ`. -/
theorem subset_augSet (Φ : Set (Formula Act Agent)) : Φ ⊆ augSet Φ :=
  fun _ h ↦ (mem_augSet_iff Φ _).mpr (Or.inl h)

/-- Finiteness of $\Phi^{+}$ for finite $\Phi$ over finite action and agent types. -/
theorem augSet_finite [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : (augSet Φ).Finite := by
  rw [augSet_def]; exact hΦ.union actionSeedSet_finite

/-- Independence of agents (`pA5`) holds on the augmented filtration frame
`canonicalFrame (augSet_finite hΦ)`. -/
theorem canonicalFrame_pA5_aug [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) :
    let hΦplus := augSet_finite hΦ
    ∀ (w : AtomicSet (augSet Φ)) (l : List (Agent × ActionType Act)),
      l ≠ [] →
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∃ u, (canonicalFrame hΦplus).relBox w u ∧
        u ∈ (canonicalFrame hΦplus).actTypeSet p.1 p.2) →
      ∃ v, (canonicalFrame hΦplus).relBox w v ∧
        ∀ p ∈ l, v ∈ (canonicalFrame hΦplus).actTypeSet p.1 p.2 := by
  intro hΦplus w l hne hnodup hall
  let l' : List (Agent × ActionType Act) := l.map fun p ↦ (p.1, (EqActFor.mk p.1 p.2).out)
  have hne' : l' ≠ [] := by simp [l', hne]
  have hnodup' : (l'.map Prod.fst).Nodup := by
    have hmap : l'.map Prod.fst = l.map Prod.fst := by simp [l', List.map_map]
    rwa [hmap]
  have hseed : ∀ q ∈ l', Formula.dia (translateAct q.1 q.2) ∈ augSet Φ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
    exact (mem_augSet_iff Φ _).mpr (Or.inr
      ((mem_actionSeedSet_iff Act Agent _).mpr ⟨p.1, EqActFor.mk p.1 p.2, rfl⟩))
  let θ : Formula Act Agent := Formula.conjList (l'.map fun q ↦ translateAct q.1 q.2)
  have hdiaθ_mem : Formula.dia θ ∈ negClosure (augSet Φ) :=
    tlaeClosure_subset_negClosure
      ((mem_tlaeClosure_iff _ _).mpr (.dia_conjList_translateAct hne' hnodup' hseed))
  have hw_conj : Provable (.imp (atomicConj hΦplus w)
      (.conjList (l'.map fun q ↦ .dia (translateAct q.1 q.2)))) := by
    rw [provable_imp_conjList_iff]
    intro ξ hξ; rcases List.mem_map.mp hξ with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    obtain ⟨u, hwu, hu⟩ := hall p hp
    have heqv : ActEquiv Agent p.1 (EqActFor.mk p.1 p.2).out p.2 :=
      (EqActFor.mk_eq_mk_iff p.1 _ p.2).mp (EqActFor.mk_out _)
    have himp := provable_imp_trans (provable_atomicConj_imp_translateAct hΦplus hu)
      (provable_iff_mpr ((actEquiv_iff Agent p.1 _ p.2).mp heqv))
    have hdia_mem := subset_negClosure (hseed _ hq)
    have hsub_mem := subformula_of_diaOp_mem_negClosure Formula.mem_subformulas_box
      (Formula.dia_def _ ▸ hdia_mem)
    have hin_u := atomicSet_mem_of_derivable u _ hsub_mem
      ((derivable_iff_provable_atomicConj_imp hΦplus u _).mpr himp)
    exact provable_atomicConj_imp_mem hΦplus w
      ((canonicalModel_dia_mem_iff hΦplus w hdia_mem).mpr ⟨u, hwu, hin_u⟩)
  have hw_diaθ : Formula.dia θ ∈ w.1 :=
    atomicSet_mem_of_derivable w _ hdiaθ_mem
      ((derivable_iff_provable_atomicConj_imp hΦplus w _).mpr
        (provable_imp_trans hw_conj (.ax (.a5 l' hne' hnodup'))))
  obtain ⟨v, hwv, hθv⟩ := (canonicalModel_dia_mem_iff hΦplus w hdiaθ_mem).mp hw_diaθ
  refine ⟨v, hwv, fun p hp ↦ ?_⟩
  by_contra hnv
  have hθ_imp : Provable (.imp θ (translateAct p.1 (EqActFor.mk p.1 p.2).out)) :=
    provable_conjList_imp_mem (List.mem_map_of_mem
      (f := fun q : Agent × ActionType Act ↦ translateAct q.1 q.2) (List.mem_map_of_mem hp))
  have heqv : ActEquiv Agent p.1 (EqActFor.mk p.1 p.2).out p.2 :=
    (EqActFor.mk_eq_mk_iff p.1 _ p.2).mp (EqActFor.mk_out _)
  have hpos := provable_imp_trans (provable_atomicConj_imp_mem hΦplus v hθv)
    (provable_imp_trans hθ_imp (provable_iff_mp ((actEquiv_iff Agent p.1 _ p.2).mp heqv)))
  exact consistent_atomicConj hΦplus v (provable_imp_trans
    (provable_and_intro hpos (provable_atomicConj_imp_neg_translateAct hΦplus hnv))
    (provable_and_neg_imp_bot _))

/-- Finite forward path along $R_{\Box}$ in $At(\Phi^{+})$ starting from a root atom $P_0$. -/
inductive TreePath [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    AtomicSet (augSet Φ) → Type (max u v)
  | root : TreePath hΦ P₀ P₀
  | step {X Y : AtomicSet (augSet Φ)} (parent : TreePath hΦ P₀ X)
      (hrel : (canonicalFrame (augSet_finite hΦ)).relBox X Y) : TreePath hΦ P₀ Y

/-- Tree-unraveled canonical worlds over $At(\Phi^{+})$ rooted at $P_0$. -/
structure TreeWorld [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) : Type (max u v) where
  /-- Underlying atomic set in $At(\Phi^{+})$ carried by the tree node. -/
  atom : AtomicSet (augSet Φ)
  /-- Finite $R_{\Box}$-path from $P_0$ to `atom`. -/
  path : TreePath hΦ P₀ atom

/-- Root state of `TreeWorld`. -/
def TreeWorld.root [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) : TreeWorld hΦ P₀ := ⟨P₀, .root⟩

/-- Underlying atom of `TreeWorld.root`. -/
@[simp] theorem TreeWorld.root_atom [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    (TreeWorld.root hΦ P₀).atom = P₀ := by simp [TreeWorld.root]

/-- Child state extending a `TreeWorld` node along an $R_{\Box}$-edge in $At(\Phi^{+})$. -/
def TreeWorld.step [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    {hΦ : Φ.Finite} {P₀ : AtomicSet (augSet Φ)} (w : TreeWorld hΦ P₀)
    (Y : AtomicSet (augSet Φ))
    (hrel : (canonicalFrame (augSet_finite hΦ)).relBox w.atom Y) : TreeWorld hΦ P₀ :=
  ⟨Y, .step w.path hrel⟩

/-- Underlying atom of `TreeWorld.step`. -/
@[simp] theorem TreeWorld.step_atom [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    {hΦ : Φ.Finite} {P₀ : AtomicSet (augSet Φ)} (w : TreeWorld hΦ P₀)
    (Y : AtomicSet (augSet Φ))
    (hrel : (canonicalFrame (augSet_finite hΦ)).relBox w.atom Y) :
    (w.step Y hrel).atom = Y := by simp [TreeWorld.step]

private def actBoxObligations (Φ : Set (Formula Act Agent))
    (X : AtomicSet (augSet Φ)) : Set (Formula Act Agent) :=
  {θ | ∃ ψ, Formula.actBox ψ ∈ negClosure (augSet Φ) ∧ Formula.actBox ψ ∉ X.1 ∧ θ = simNeg ψ}

private def extractActBoxSimNeg : Formula Act Agent → Option (Formula Act Agent)
  | .actBox ψ => some (simNeg ψ)
  | _ => none

private theorem provable_imp_actDia_conjList {χ : Formula Act Agent}
    {L : List (Formula Act Agent)} (hne : L ≠ [])
    (hall : ∀ θ ∈ L, Provable (.imp χ (.actDia θ))) :
    Provable (.imp χ (.actDia (.conjList L))) := by
  induction L with
  | nil => contradiction
  | cons θ rest ih =>
    cases rest with
    | nil =>
      rw [Formula.conjList_cons, Formula.conjList_nil]
      exact provable_imp_trans (hall θ List.mem_cons_self) (provable_imp_actDia
        (provable_and_intro (provable_id θ) (.mp provable_top (provable_imp_const .top θ))))
    | cons θ₂ tail =>
      rw [Formula.conjList_cons]
      exact provable_imp_trans (provable_and_intro (hall θ List.mem_cons_self)
        (ih (by simp) fun ξ hξ ↦ hall ξ (List.mem_cons_of_mem θ hξ)))
        (provable_actDia_and_actDia_imp_actDia_and _ _)

private theorem exists_joint_actBox_successor [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (X : AtomicSet (augSet Φ))
    (hne : (actBoxObligations Φ X).Nonempty) :
    ∃ Z : AtomicSet (augSet Φ),
      (canonicalFrame (augSet_finite hΦ)).relActBox X Z ∧
        ∀ ψ, Formula.actBox ψ ∈ negClosure (augSet Φ) →
          Formula.actBox ψ ∉ X.1 → ψ ∉ Z.1 := by
  classical
  let hΦplus := augSet_finite hΦ
  let hN := negClosure_finite hΦplus
  let obList : List (Formula Act Agent) :=
    (hN.toFinset.toList.filter fun χ ↦
      @decide (χ ∉ X.1) (Classical.propDecidable _)).filterMap extractActBoxSimNeg
  have hob_iff : ∀ θ, θ ∈ obList ↔ θ ∈ actBoxObligations Φ X := by
    intro θ
    simp only [obList, List.mem_filterMap, List.mem_filter, Finset.mem_toList,
      Set.Finite.mem_toFinset, actBoxObligations, Set.mem_ofPred_eq]
    refine ⟨fun ⟨χ, ⟨hχN, hχd⟩, hex⟩ ↦ ?_, ?_⟩
    · cases χ with
      | actBox ψ =>
        simp only [extractActBoxSimNeg, Option.some.injEq] at hex
        exact ⟨ψ, hχN, @of_decide_eq_true _ (Classical.propDecidable _) hχd, hex.symm⟩
      | _ => simp [extractActBoxSimNeg] at hex
    · rintro ⟨ψ, hψN, hψX, hθ⟩
      subst hθ
      exact ⟨.actBox ψ, ⟨hψN, @decide_eq_true _ (Classical.propDecidable _) hψX⟩, rfl⟩
  have hob_ne : obList ≠ [] := by
    rcases hne with ⟨θ, hθ⟩; intro hempty
    have hm := (hob_iff θ).mpr hθ; rw [hempty] at hm; simp at hm
  have hob_negClosure : ∀ θ ∈ obList, θ ∈ negClosure (augSet Φ) := by
    intro θ hθ; rcases (hob_iff θ).mp hθ with ⟨ψ, hψN, _, rfl⟩
    exact simNeg_mem_negClosure
      (subformulas_mem_negClosure hψN (Formula.mem_subformulas_actBox ψ))
  have hob_actDia : ∀ θ ∈ obList, Provable (.imp (atomicConj hΦplus X) (.actDia θ)) := by
    intro θ hθ; rcases (hob_iff θ).mp hθ with ⟨ψ, hψN, hψX, rfl⟩
    have hsim := (atomicSet_mem_xor_simNeg X (.actBox ψ) hψN).1.resolve_left hψX
    rw [simNeg_of_not_neg (by simp)] at hsim
    exact provable_imp_trans (provable_atomicConj_imp_mem hΦplus X hsim)
      (provable_iff_mp (provable_neg_actBox_iff_actDia_simNeg ψ))
  let goodAtoms := (allAtomicSets hΦplus).filter fun Z ↦
    @decide (∀ θ ∈ obList, θ ∈ Z.1) (Classical.propDecidable _)
  have hconj_disj : Provable (.imp (.conjList obList)
      (.disjList (goodAtoms.map (atomicConj hΦplus)))) := by
    refine .mp (provable_disjList_atomicConj hΦplus (mem_allAtomicSets hΦplus)) ?_
    rw [provable_disjList_imp_iff]
    intro ξ hξ; rcases List.mem_map.mp hξ with ⟨Z, hZall, rfl⟩
    by_cases hgood : ∀ θ ∈ obList, θ ∈ Z.1
    · exact provable_imp_trans (provable_mem_imp_disjList (List.mem_map_of_mem
        (f := atomicConj hΦplus) (List.mem_filter.mpr
          ⟨hZall, @decide_eq_true _ (Classical.propDecidable _) hgood⟩))) (provable_imp_const _ _)
    · push Not at hgood; rcases hgood with ⟨θ, hθob, hθZ⟩
      have hsimZ := (atomicSet_mem_xor_simNeg Z θ (hob_negClosure θ hθob)).1.resolve_left hθZ
      exact (provable_and_imp_iff _ _ _).mp (provable_imp_trans
        (provable_and_intro
          (provable_imp_trans (provable_and_right _ _) (provable_conjList_imp_mem hθob))
          (provable_imp_trans (provable_and_left _ _)
            (provable_atomicConj_imp_mem hΦplus Z hsimZ)))
        (provable_imp_trans (provable_and_simNeg_imp_bot θ) (provable_bot_imp _)))
  have hX_disj : Provable (.imp (atomicConj hΦplus X)
      (.disjList ((goodAtoms.map (atomicConj hΦplus)).map .actDia))) :=
    provable_imp_trans (provable_imp_actDia_conjList hob_ne hob_actDia)
      (provable_imp_trans (provable_imp_actDia hconj_disj) (provable_actDia_disjList _))
  by_contra hno; push Not at hno
  have hdisj_bot : Provable (.imp (.disjList ((goodAtoms.map (atomicConj hΦplus)).map .actDia))
      (.imp (atomicConj hΦplus X) .bot)) := by
    rw [provable_disjList_imp_iff]
    intro ξ hξ; rcases List.mem_map.mp hξ with ⟨ζ, hζ, rfl⟩
    rcases List.mem_map.mp hζ with ⟨Z, hZg, rfl⟩
    have hgood : ∀ θ ∈ obList, θ ∈ Z.1 :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hZg).2
    have hnrel : ¬ (canonicalFrame hΦplus).relActBox X Z := fun hrel ↦ by
      rcases hno Z hrel with ⟨ψ, hψN, hψX, hψZ⟩
      exact (atomicSet_mem_xor_simNeg Z ψ
        (subformulas_mem_negClosure hψN (Formula.mem_subformulas_actBox ψ))).2
        ⟨hψZ, hgood (simNeg ψ) ((hob_iff _).mpr ⟨ψ, hψN, hψX, rfl⟩)⟩
    rw [canonicalFrame_relActBox, isConsistentSet_singleton_iff, not_not,
      provable_and_imp_iff] at hnrel
    exact provable_imp_swap hnrel
  exact consistent_atomicConj hΦplus X (.mp (provable_id _)
    (.mp (provable_imp_trans hX_disj hdisj_bot) (provable_imp_distrib _ _ _)))

private noncomputable def actNextAtom [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet (augSet Φ))
    (hne : (actBoxObligations Φ X).Nonempty) : AtomicSet (augSet Φ) :=
  Classical.choose (exists_joint_actBox_successor hΦ X hne)

private theorem actNextAtom_spec [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet (augSet Φ))
    (hne : (actBoxObligations Φ X).Nonempty) :
    (canonicalFrame (augSet_finite hΦ)).relActBox X (actNextAtom hΦ X hne) ∧
      ∀ ψ, Formula.actBox ψ ∈ negClosure (augSet Φ) →
        Formula.actBox ψ ∉ X.1 → ψ ∉ (actNextAtom hΦ X hne).1 :=
  Classical.choose_spec (exists_joint_actBox_successor hΦ X hne)

private theorem actNextRelBox [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet (augSet Φ))
    (hne : (actBoxObligations Φ X).Nonempty) :
    (canonicalFrame (augSet_finite hΦ)).relBox X (actNextAtom hΦ X hne) :=
  canonicalFrame_pA4 (augSet_finite hΦ) X _ (actNextAtom_spec hΦ X hne).1

private def treeStepRel [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) (w v : TreeWorld hΦ P₀) : Prop :=
  ∃ (X Y : AtomicSet (augSet Φ)) (p : TreePath hΦ P₀ X)
    (hrel : (canonicalFrame (augSet_finite hΦ)).relBox X Y),
    w = ⟨X, p⟩ ∧ v = ⟨Y, .step p hrel⟩

/-- Tree-unraveled canonical $\mathcal{L}_{\mathsf{TLAE}}$-frame over `TreeWorld`. -/
noncomputable def canonicalTreeFrame [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    QuasiFrame Act Agent (TreeWorld hΦ P₀) where
  actSet α δ := {w | .actWitness α δ ∈ w.atom.1}
  expSet α := {w | .expWitness α ∈ w.atom.1}
  relBox := treeStepRel hΦ P₀
  relActBox w v := ∃ hne : (actBoxObligations Φ w.atom).Nonempty,
    v = ⟨actNextAtom hΦ w.atom hne, .step w.path (actNextRelBox hΦ w.atom hne)⟩
  relPastBox w v := treeStepRel hΦ P₀ v w
  relHist := Relation.TransGen fun w v ↦ treeStepRel hΦ P₀ v w

/-- Tree-unraveled canonical $\mathcal{L}_{\mathsf{TLAE}}$-model over `TreeWorld`. -/
noncomputable def canonicalTreeModel [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    QuasiModel Act Agent (TreeWorld hΦ P₀) where
  toQuasiFrame := canonicalTreeFrame hΦ P₀
  val k := {w | .var k ∈ w.atom.1}

/-- Underlying quasi-frame of `canonicalTreeModel`. -/
@[simp] theorem canonicalTreeModel_toQuasiFrame [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    (canonicalTreeModel hΦ P₀).toQuasiFrame = canonicalTreeFrame hΦ P₀ := by
  simp [canonicalTreeModel]

/-- Propositional valuation of `canonicalTreeModel`. -/
@[simp] theorem canonicalTreeModel_val [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) (k : ℕ) :
    (canonicalTreeModel hΦ P₀).val k = {w | .var k ∈ w.atom.1} := by
  simp [canonicalTreeModel]

private theorem canonicalTreeFrame_mem_actTypeSet_iff [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ))
    (w : TreeWorld hΦ P₀) (α : Agent) (Δ : ActionType Act) :
    w ∈ (canonicalTreeFrame hΦ P₀).actTypeSet α Δ ↔
      w.atom ∈ (canonicalFrame (augSet_finite hΦ)).actTypeSet α Δ := by
  induction Δ with
  | atom δ => simp [canonicalTreeFrame]
  | compl Δ ih => simp [ih]
  | union Δ Γ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem treeStepRel_step_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ))
    {U X : AtomicSet (augSet Φ)} (q : TreePath hΦ P₀ U)
    (hrel : (canonicalFrame (augSet_finite hΦ)).relBox U X) (v : TreeWorld hΦ P₀) :
    treeStepRel hΦ P₀ v ⟨X, .step q hrel⟩ ↔ v = ⟨U, q⟩ := by
  refine ⟨fun ⟨A, B, p, hAB, hv, hw⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨U, X, q, hrel, rfl, rfl⟩⟩
  injection hw with hB hp
  subst hB; cases hp; exact hv

private theorem canonicalTreeFrame_not_relHist_root [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ))
    (z : TreeWorld hΦ P₀) :
    ¬ (canonicalTreeFrame hΦ P₀).relHist ⟨P₀, .root⟩ z := by
  intro hz
  have hex : ∃ v, treeStepRel hΦ P₀ v ⟨P₀, .root⟩ := by
    induction hz with
    | single h1 => exact ⟨_, h1⟩
    | tail _ _ ih => exact ih
  rcases hex with ⟨v, A, B, p, hAB, _, hroot⟩
  injection hroot with hB hp; subst hB; nomatch hp

private theorem canonicalTreeFrame_relHist_step_root [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    ∀ {X Y : AtomicSet (augSet Φ)} (p : TreePath hΦ P₀ X)
      (hrel : (canonicalFrame (augSet_finite hΦ)).relBox X Y),
      (canonicalTreeFrame hΦ P₀).relHist ⟨Y, .step p hrel⟩ ⟨P₀, .root⟩ := by
  intro X Y p hrel
  induction p generalizing Y with
  | root => exact .single ⟨P₀, Y, .root, hrel, rfl, rfl⟩
  | @step A B q hAB ih =>
    exact Relation.TransGen.head ⟨B, Y, .step q hAB, hrel, rfl, rfl⟩ (ih hAB)

/-- The tree-unraveled canonical model is an $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem canonicalTreeModel_isTLAEModel [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (P₀ : AtomicSet (augSet Φ)) :
    (canonicalTreeModel hΦ P₀).IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff, canonicalTreeModel_toQuasiFrame]
  refine
    { pA3 := fun w u v ⟨h₁, hu⟩ ⟨h₂, hv⟩ ↦ hu.trans hv.symm
      pA4 := fun w u ⟨hne, hu⟩ ↦ ⟨w.atom, _, w.path, actNextRelBox hΦ w.atom hne, rfl, hu⟩
      pA5 := ?_
      pA6 := ?_
      pA10_11 := fun _ _ ↦ Iff.rfl
      pA12 := ?_
      pA9_14 := fun _ _ ↦ Iff.rfl
      pA13 := ?_ }
  · rintro ⟨X, p⟩ l hne hnodup hall
    have hall' : ∀ q ∈ l, ∃ u, (canonicalFrame (augSet_finite hΦ)).relBox X u ∧
        u ∈ (canonicalFrame (augSet_finite hΦ)).actTypeSet q.1 q.2 := by
      intro q hq; obtain ⟨u, ⟨A, B, p', hAB, hw, hu_eq⟩, hu⟩ := hall q hq
      injection hw with hA _; subst hA; subst hu_eq
      exact ⟨B, hAB, (canonicalTreeFrame_mem_actTypeSet_iff hΦ P₀ _ q.1 q.2).mp hu⟩
    obtain ⟨Y, hrel, hY⟩ := canonicalFrame_pA5_aug hΦ X l hne hnodup hall'
    exact ⟨⟨Y, .step p hrel⟩, ⟨X, Y, p, hrel, rfl, rfl⟩,
      fun q hq ↦ (canonicalTreeFrame_mem_actTypeSet_iff hΦ P₀ _ q.1 q.2).mpr (hY q hq)⟩
  · rintro ⟨X, p⟩ α ⟨v, ⟨A, B, p', hAB, hw, hv_eq⟩, hv⟩
    injection hw with hA _; subst hA; subst hv_eq
    have hvB : B ∈ (canonicalFrame (augSet_finite hΦ)).expSet α := by
      simpa [canonicalTreeFrame] using hv
    obtain ⟨Y, hrelY, hY⟩ := canonicalFrame_pA6 (augSet_finite hΦ) X α ⟨B, hAB, hvB⟩
    refine ⟨⟨Y, .step p hrelY⟩, ⟨X, Y, p, hrelY, rfl, rfl⟩, ?_⟩
    simpa [canonicalTreeFrame] using hY
  · rintro w u v ⟨A, B, q, hrel, rfl, rfl⟩ hv
    exact ((treeStepRel_step_iff hΦ P₀ q hrel v).mp hv).symm
  · rintro ⟨X, p⟩
    cases p with
    | root => exact Or.inl (canonicalTreeFrame_not_relHist_root hΦ P₀)
    | step q hrel =>
      exact Or.inr ⟨⟨P₀, .root⟩, canonicalTreeFrame_relHist_step_root hΦ P₀ q hrel,
        canonicalTreeFrame_not_relHist_root hΦ P₀⟩

private theorem step_pastBox_mem_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) {U X : AtomicSet (augSet Φ)}
    (hrel : (canonicalFrame (augSet_finite hΦ)).relBox U X)
    {ξ : Formula Act Agent} (hξpb : Formula.pastBox ξ ∈ negClosure (augSet Φ)) :
    ξ ∈ U.1 ↔ Formula.pastBox ξ ∈ X.1 := by
  let hΦplus := augSet_finite hΦ
  have hξ : ξ ∈ negClosure (augSet Φ) :=
    subformulas_mem_negClosure hξpb (Formula.mem_subformulas_pastBox ξ)
  have hrelPast : (canonicalFrame hΦplus).relPastBox X U :=
    (canonicalFrame_pA10_11 hΦplus U X).mp hrel
  refine ⟨fun hU ↦ ?_, fun hX ↦ ?_⟩
  · have hcons_pd := (consistent_atomicConj_and_diaOp_iff hΦplus provable_imp_pastDia
      provable_pastDia_disjList (canonicalFrame_relPastBox hΦplus) X hξ).mpr ⟨U, hrelPast, hU⟩
    have hcons_pb : IsConsistentSet
        ({Formula.and (atomicConj hΦplus X) (.pastBox ξ)} : Set (Formula Act Agent)) := by
      rw [isConsistentSet_singleton_iff] at hcons_pd ⊢
      exact fun hbot ↦ hcons_pd (provable_imp_trans (provable_and_intro (provable_and_left _ _)
        (provable_imp_trans (provable_and_right _ _) (.ax (.a12 ξ)))) hbot)
    exact (atomicSet_mem_iff_consistent_and hΦplus X hξpb).mpr hcons_pb
  · have hsat := (canonicalModel_truth_lemma hΦplus X hξpb).mpr hX
    rw [QuasiModel.satisfies_pastBox, canonicalModel_toQuasiFrame] at hsat
    exact (canonicalModel_truth_lemma hΦplus U hξ).mp (hsat U hrelPast)

/-- Truth lemma for the tree-unraveled canonical $\mathcal{L}_{\mathsf{TLAE}}$-model rooted at an
atom $P_0$ containing $\mathsf{H}\bot$. -/
theorem canonicalTreeModel_truth_lemma [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) {P₀ : AtomicSet (augSet Φ)} (hP₀ : Formula.histBox .bot ∈ P₀.1)
    (w : TreeWorld hΦ P₀) {ψ : Formula Act Agent} (hψ : ψ ∈ negClosure (augSet Φ)) :
    (canonicalTreeModel hΦ P₀).Satisfies w ψ ↔ ψ ∈ w.atom.1 := by
  let hΦplus := augSet_finite hΦ
  induction ψ generalizing w with
  | var k | expWitness _ | actWitness _ _ => simp [canonicalTreeModel, canonicalTreeFrame]
  | neg θ ih =>
    simp only [QuasiModel.satisfies_neg,
      ih w (subformulas_mem_negClosure hψ (Formula.mem_subformulas_neg θ)),
      atomicSet_neg_mem_iff w.atom hψ]
  | imp θ₁ θ₂ ih₁ ih₂ =>
    simp only [QuasiModel.satisfies_imp,
      ih₁ w (subformulas_mem_negClosure hψ (Formula.mem_subformulas_imp_left θ₁ θ₂)),
      ih₂ w (subformulas_mem_negClosure hψ (Formula.mem_subformulas_imp_right θ₁ θ₂)),
      atomicSet_imp_mem_iff w.atom hψ]
  | box θ ih =>
    have hθ := subformulas_mem_negClosure hψ (Formula.mem_subformulas_box θ)
    simp only [QuasiModel.satisfies_box, ih _ hθ]
    have hraw := canonicalModel_truth_lemma hΦplus w.atom hψ
    simp only [QuasiModel.satisfies_box, canonicalModel_toQuasiFrame] at hraw
    rw [← hraw]
    refine ⟨fun hall Y hrel ↦ ?_, fun hall v ⟨A, B, p, hAB, hw, hv⟩ ↦ ?_⟩
    · exact (canonicalModel_truth_lemma hΦplus Y hθ).mpr
        (hall ⟨Y, .step w.path hrel⟩ ⟨w.atom, Y, w.path, hrel, rfl, rfl⟩)
    · rw [hw] at hall; subst hv
      exact (canonicalModel_truth_lemma hΦplus B hθ).mp (hall B hAB)
  | actBox θ ih =>
    have hθ := subformulas_mem_negClosure hψ (Formula.mem_subformulas_actBox θ)
    simp only [QuasiModel.satisfies_actBox, ih _ hθ]
    refine ⟨fun hall ↦ ?_, fun hm v ⟨hne, hv⟩ ↦ ?_⟩
    · by_contra hnm
      have hne : (actBoxObligations Φ w.atom).Nonempty := ⟨simNeg θ, θ, hψ, hnm, rfl⟩
      have hv := hall ⟨actNextAtom hΦ w.atom hne, .step w.path (actNextRelBox hΦ w.atom hne)⟩
        ⟨hne, rfl⟩
      exact (actNextAtom_spec hΦ w.atom hne).2 θ hψ hnm hv
    · subst hv
      have hsat := (canonicalModel_truth_lemma hΦplus w.atom hψ).mpr hm
      rw [QuasiModel.satisfies_actBox, canonicalModel_toQuasiFrame] at hsat
      exact (canonicalModel_truth_lemma hΦplus _ hθ).mp
        (hsat _ (actNextAtom_spec hΦ w.atom hne).1)
  | pastBox θ ih =>
    have hθ := subformulas_mem_negClosure hψ (Formula.mem_subformulas_pastBox θ)
    simp only [QuasiModel.satisfies_pastBox, canonicalTreeModel_toQuasiFrame, ih _ hθ]
    rcases w with ⟨X, p⟩
    cases p with
    | root =>
      have hin : Formula.pastBox θ ∈ P₀.1 := atomicSet_mem_of_derivable P₀ _ hψ
        (Derivable.mp (.mem hP₀) (.of_provable (provable_histBox_bot_imp_pastBox θ)))
      refine ⟨fun _ ↦ hin, fun _ v hv ↦ False.elim ?_⟩
      rcases hv with ⟨A, B, q, _, _, hroot⟩
      injection hroot with hB hq; subst hB; nomatch hq
    | @step U X q hrel =>
      change (∀ v, treeStepRel hΦ P₀ v ⟨X, .step q hrel⟩ → θ ∈ v.atom.1) ↔ Formula.pastBox θ ∈ X.1
      simp only [treeStepRel_step_iff hΦ P₀ q hrel, forall_eq]
      exact step_pastBox_mem_iff hΦ hrel hψ
  | histBox θ ih =>
    have hθ := subformulas_mem_negClosure hψ (Formula.mem_subformulas_histBox θ)
    obtain ⟨hpb1, hpb2⟩ := pastBox_mem_negClosure_of_histBox hψ
    simp only [QuasiModel.satisfies_histBox, canonicalTreeModel_toQuasiFrame, ih _ hθ]
    rcases w with ⟨X, p⟩
    induction p with
    | root =>
      have hin : Formula.histBox θ ∈ P₀.1 := atomicSet_mem_of_derivable P₀ _ hψ
        (Derivable.mp (.mem hP₀) (.of_provable (provable_histBox_bot_imp_histBox θ)))
      exact ⟨fun _ ↦ hin,
        fun _ v hv ↦ False.elim (canonicalTreeFrame_not_relHist_root hΦ P₀ v hv)⟩
    | @step U X q hrel ihp =>
      have hhist_iff : ∀ v : TreeWorld hΦ P₀,
          (canonicalTreeFrame hΦ P₀).relHist ⟨X, .step q hrel⟩ v ↔
            v = ⟨U, q⟩ ∨ (canonicalTreeFrame hΦ P₀).relHist ⟨U, q⟩ v := by
        intro v
        refine ⟨fun hv ↦ ?_, fun h ↦ h.elim
          (fun hv ↦ hv ▸ .single ⟨U, X, q, hrel, rfl, rfl⟩)
          (fun huv ↦ Relation.TransGen.head ⟨U, X, q, hrel, rfl, rfl⟩ huv)⟩
        induction hv with
        | single h1 => exact Or.inl ((treeStepRel_step_iff hΦ P₀ q hrel _).mp h1)
        | tail _ hbc ihv =>
          exact ihv.elim (fun hb ↦ Or.inr (.single (hb ▸ hbc))) (fun hub ↦ Or.inr (hub.tail hbc))
      have hforall :
          (∀ v, (canonicalTreeFrame hΦ P₀).relHist ⟨X, .step q hrel⟩ v → θ ∈ v.atom.1) ↔
            θ ∈ U.1 ∧ (∀ v, (canonicalTreeFrame hΦ P₀).relHist ⟨U, q⟩ v → θ ∈ v.atom.1) := by
        simp only [hhist_iff, or_imp, forall_and, forall_eq]
      change (∀ v, (canonicalTreeFrame hΦ P₀).relHist ⟨X, .step q hrel⟩ v → θ ∈ v.atom.1) ↔
        Formula.histBox θ ∈ X.1
      have ihp' :
          (∀ v, (canonicalTreeFrame hΦ P₀).relHist ⟨U, q⟩ v → θ ∈ v.atom.1) ↔
            Formula.histBox θ ∈ U.1 := ihp
      rw [hforall, ihp', step_pastBox_mem_iff hΦ hrel hpb1,
        step_pastBox_mem_iff hΦ hrel hpb2, ← atomicSet_histBox_mem_iff X hψ]

private theorem exists_treePath_of_relHist [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) {X P₀ : AtomicSet (augSet Φ)}
    (h : (canonicalFrame (augSet_finite hΦ)).relHist X P₀) :
    Nonempty (TreePath hΦ P₀ X) := by
  let hΦplus := augSet_finite hΦ
  rw [canonicalFrame_relHist] at h
  have haux : ∀ {A B : AtomicSet (augSet Φ)},
      Relation.TransGen (canonicalFrame hΦplus).relPastBox A B →
      TreePath hΦ P₀ B → Nonempty (TreePath hΦ P₀ A) := by
    intro A B hAB
    induction hAB with
    | single h1 => exact fun pB ↦ ⟨.step pB ((canonicalFrame_pA10_11 hΦplus _ _).mpr h1)⟩
    | tail _ hbc ih =>
      exact fun pC ↦ ih (.step pC ((canonicalFrame_pA10_11 hΦplus _ _).mpr hbc))
  exact haux h .root

/-- Weak completeness of $\mathcal{L}_{\mathsf{TLAE}}$ over finite action and agent types. -/
theorem weak_completeness_of_finite [Finite Act] [Finite Agent] {φ : Formula Act Agent}
    (hvalid : φ.Valid) : Provable φ := by
  by_contra hnprov
  have hcons : IsConsistentSet ({Formula.neg φ} : Set (Formula Act Agent)) :=
    (isConsistentSet_singleton_iff (.neg φ)).mpr fun hbot ↦ hnprov (provable_of_neg_imp_bot hbot)
  let Φ : Set (Formula Act Agent) := {.neg φ}
  have hΦ : Φ.Finite := Set.finite_singleton _
  let hΦplus := augSet_finite hΦ
  have hneg_mem : Formula.neg φ ∈ negClosure (augSet Φ) :=
    subset_negClosure (subset_augSet Φ (Set.mem_singleton _))
  obtain ⟨X₀, hX₀⟩ := exists_atomicSet_of_consistent hΦplus hneg_mem hcons
  obtain ⟨P₀, hP₀, ⟨p₀⟩⟩ : ∃ P₀ : AtomicSet (augSet Φ),
      Formula.histBox .bot ∈ P₀.1 ∧ Nonempty (TreePath hΦ P₀ X₀) := by
    rcases exists_histBox_bot_root hΦplus X₀ with hbot | ⟨P₀, hrel, hbot⟩
    · exact ⟨X₀, hbot, ⟨.root⟩⟩
    · exact ⟨P₀, hbot, exists_treePath_of_relHist hΦ hrel⟩
  let w₀ : TreeWorld hΦ P₀ := ⟨X₀, p₀⟩
  have hsat := (Formula.valid_iff φ).mp hvalid (TreeWorld hΦ P₀) (canonicalTreeModel hΦ P₀)
    (canonicalTreeModel_isTLAEModel hΦ P₀) w₀
  have hnsat := (canonicalTreeModel_truth_lemma hΦ hP₀ w₀ hneg_mem).mpr hX₀
  exact (QuasiModel.satisfies_neg _ _ _).mp hnsat hsat

end TreeUnravelingAndCompleteness

end Papers.arxiv_2209_02287
