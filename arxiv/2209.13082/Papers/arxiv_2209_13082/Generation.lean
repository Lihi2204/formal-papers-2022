module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, Momoka Fujieda, "Static
   Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics",
   arXiv:2209.13082 (v1), https://arxiv.org/abs/2209.13082v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.PreorderUltrafilter
public import Papers.arxiv_2209_13082.Defs

/-!
# Bidirectional Generation Between Epistemic and Argument Kripke Models

Formalization of the two-way model-generation constructions between $\mathbf{S5}$ epistemic
Kripke models and irreflexive argument Kripke models from Wang and Fujieda (`arXiv:2209.13082v1`):

1. **Knowledge-to-argumentation generation**: given an epistemic Kripke model
   $\mathfrak{M} = (S, E, F)$ and a current world $s \in S$, possible arguments are nonempty
   subsets `NonemptySet S`, the attack relation `mediumAttackRel M p` implements the medium
   attack relation across the three truth-value attitudes (asserting $p$, asserting $\neg p$, or
   mixed), and the availability set `epistemicAvail M s i` collects nonempty supersets of agent
   $i$'s epistemic equivalence class $[s]_i$. The resulting model `generatedArgumentModel M s`
   is always irreflexive (`isIrrefl_generatedArgumentModel`).
2. **Argumentation-to-knowledge generation**: given an argument Kripke model
   $\mathfrak{N} = (\mathbb{W}, A, G)$ and a current argument $W_0 \in \mathbb{W}$, arguments are
   ordered by attack power (`ArgumentKripkeModel.attackLe`, packaged on `ArgumentCarrier N`),
   nontriviality (`ArgumentKripkeModel.IsNontrivial`) is characterized by the existence of preorder
   ultrafilters (`ArgumentKripkeModel.IsArgUltrafilter` / `ArgumentKripkeModel.UltrafilterSet`)
   and equivalently by the failure of downward directedness, and `generatedEpistemicModel N W₀`
   defines an $\mathbf{S5}$ epistemic Kripke model (`isS5_generatedEpistemicModel`) over
   `N.UltrafilterSet`.

## Main declarations

- `NonemptySet`, `singletonArg`, `univArg`, `equivClassArg`: nonempty subsets of possible worlds
  representing possible arguments, including singletons, the universal argument, and epistemic
  equivalence classes.
- `mediumAttackRel`, `mem_mediumAttackRel_trichotomy`, `attitude_trichotomy`: the medium attack
  relation on `NonemptySet S` and its characterization via pure-true, pure-false, and mixed
  attitudes with respect to a proposition valuation.
- `epistemicAvail`, `mem_epistemicAvail_iff_equivClass_subset`,
  `equivClassArg_mem_epistemicAvail`: knowledge-bounded availability for rational and honest
  agents.
- `generatedArgumentModel`, `isIrrefl_generatedArgumentModel`,
  `isNontrivial_generatedArgumentModel_of_exists_ne_val`: the generated argument Kripke model
  $\mathfrak{N}_g(\mathfrak{M}, s)$, its irreflexivity, and its nontriviality whenever a
  proposition separates two worlds.
- `ArgumentKripkeModel.attackLe`, `ArgumentCarrier`, `ArgumentCarrier.toCarrier`,
  `ArgumentCarrier.le_iff_attackLe`: the attack-power preorder $U \le V$ on arguments and its
  bundled `Preorder` carrier.
- `ArgumentKripkeModel.IsArgFilter`, `ArgumentKripkeModel.IsProperArgFilter`,
  `ArgumentKripkeModel.isProperArgFilter_iff_ssubset_univ`,
  `ArgumentKripkeModel.IsArgUltrafilter`, `ArgumentKripkeModel.UltrafilterSet`,
  `ArgumentKripkeModel.isArgFilter_iff_isPFilter`,
  `ArgumentKripkeModel.isArgUltrafilter_iff_isPreorderUltrafilter`: argument filters, proper
  filters, and Kunen–Jech preorder ultrafilters on $\mathfrak{N}$, bridged to `Order.IsPFilter`
  and `Set.IsPreorderUltrafilter`.
- `ArgumentKripkeModel.IsTrivial`, `ArgumentKripkeModel.IsNontrivial`,
  `ArgumentKripkeModel.IsNontrivial.nonempty`,
  `ArgumentKripkeModel.nonempty_ultrafilterSet_iff`,
  `ArgumentKripkeModel.isNontrivial_iff_exists_no_lower_bound`: triviality and nontriviality of
  argument Kripke models characterized via existence of ultrafilters and absence of common lower
  bounds, together with nonemptiness of the argument carrier.
- `generatedEpistemicRel`, `generatedEpistemicVal`, `generatedEpistemicModel`,
  `isS5_generatedEpistemicModel`: the generated epistemic Kripke model
  $\mathfrak{M}_g(\mathfrak{N}, W_0)$ over argument ultrafilters and its $\mathbf{S5}$ property.

## Source correspondence

- `main.tex`:
  `ArgumentKripkeModel.IsNontrivial.nonempty` ($\mathbb{W} \neq \emptyset$ for nontrivial argument
  Kripke models).
- `main.tex`:
  `NonemptySet`, `singletonArg`, `univArg`, `equivClassArg`, `mediumAttackRel`,
  `attitude_trichotomy`, `mem_mediumAttackRel_trichotomy`, `epistemicAvail`,
  `mem_epistemicAvail_iff_equivClass_subset`, and `equivClassArg_mem_epistemicAvail`.
- `main.tex`:
  `generatedArgumentModel`, `isIrrefl_generatedArgumentModel`, and
  `isNontrivial_generatedArgumentModel_of_exists_ne_val`.
- `main.tex`:
  `ArgumentKripkeModel.attackLe`, `ArgumentCarrier`, `ArgumentCarrier.toCarrier`, and
  `ArgumentCarrier.le_iff_attackLe`.
- `main.tex`:
  `ArgumentKripkeModel.IsArgFilter`, `ArgumentKripkeModel.IsProperArgFilter`,
  `ArgumentKripkeModel.isProperArgFilter_iff_ssubset_univ`,
  `ArgumentKripkeModel.IsArgUltrafilter`, `ArgumentKripkeModel.UltrafilterSet`,
  `ArgumentKripkeModel.IsTrivial`, `ArgumentKripkeModel.IsNontrivial`,
  `ArgumentKripkeModel.nonempty_ultrafilterSet_iff`, and
  `ArgumentKripkeModel.isNontrivial_iff_exists_no_lower_bound`.
- `main.tex`:
  `generatedEpistemicRel`, `generatedEpistemicVal`, `generatedEpistemicModel`, and
  `isS5_generatedEpistemicModel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_13082

universe u v w

/-! ### Section 3: From Knowledge to Argumentation -/

section KnowledgeToArgumentation

variable {P : Type u} {I : Type v} {S : Type w}

/-- The type of nonempty subsets of possible worlds $S$, representing possible arguments
$\mathbb{W} = \mathcal{P}(S) \setminus \{\emptyset\}$. -/
abbrev NonemptySet (S : Type w) :=
  {U : Set S // U.Nonempty}

/-- The singleton possible argument $\{s\} \in \mathbb{W}$ for a world $s \in S$. -/
def singletonArg (s : S) : NonemptySet S :=
  ⟨{s}, Set.singleton_nonempty s⟩

/-- Definitional expansion of `singletonArg`. -/
lemma singletonArg_def (s : S) :
    singletonArg s = ⟨{s}, Set.singleton_nonempty s⟩ :=
  rfl

/-- Coercion of `singletonArg s` to `Set S` is `{s}`. -/
@[simp]
theorem coe_singletonArg (s : S) :
    (singletonArg s : Set S) = {s} :=
  rfl

/-- Membership characterization for `singletonArg s`. -/
theorem mem_singletonArg_iff (s t : S) :
    t ∈ (singletonArg s : Set S) ↔ t = s :=
  Iff.rfl

/-- The universal possible argument $S \in \mathbb{W}$ when $S$ is nonempty. -/
def univArg [Nonempty S] : NonemptySet S :=
  ⟨Set.univ, Set.univ_nonempty⟩

/-- Definitional expansion of `univArg`. -/
lemma univArg_def [Nonempty S] :
    (univArg : NonemptySet S) = ⟨Set.univ, Set.univ_nonempty⟩ :=
  rfl

/-- Coercion of `univArg` to `Set S` is `Set.univ`. -/
@[simp]
theorem coe_univArg [Nonempty S] :
    ((univArg : NonemptySet S) : Set S) = Set.univ :=
  rfl

/-- Membership characterization for `univArg`. -/
theorem mem_univArg_iff [Nonempty S] (s : S) :
    s ∈ (univArg : NonemptySet S).1 ↔ True :=
  iff_true_intro trivial

/-- Whenever $S$ is nonempty, `NonemptySet S` is nonempty (witnessed by `univArg`). -/
instance instNonemptyNonemptySet [Nonempty S] : Nonempty (NonemptySet S) :=
  ⟨univArg⟩

/-- The epistemic equivalence class $[s]_i = \{t \in S \mid (s, t) \in E(i)\}$ packaged as a
possible argument in `NonemptySet S` in an $\mathbf{S5}$ epistemic Kripke model. -/
def equivClassArg {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s : S) :
    NonemptySet S :=
  ⟨M.equivClass i s, M.equivClass_nonempty hM i s⟩

/-- Definitional expansion of `equivClassArg`. -/
lemma equivClassArg_def {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s : S) :
    equivClassArg hM i s = ⟨M.equivClass i s, M.equivClass_nonempty hM i s⟩ :=
  rfl

/-- Coercion of `equivClassArg hM i s` to `Set S` is `M.equivClass i s`. -/
@[simp]
theorem coe_equivClassArg {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s : S) :
    (equivClassArg hM i s : Set S) = M.equivClass i s :=
  rfl

/-- Membership characterization for `equivClassArg hM i s`. -/
theorem mem_equivClassArg_iff {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s t : S) :
    t ∈ (equivClassArg hM i s : Set S) ↔ (s, t) ∈ M.rel i :=
  Iff.rfl

/-- The medium attack relation $A(p) \subseteq \mathbb{W} \times \mathbb{W}$ generated by an
epistemic Kripke model `M` at proposition `p`: `(U, V) ∈ mediumAttackRel M p` means argument `V`
attacks argument `U` with respect to `p`. -/
def mediumAttackRel (M : EpistemicKripkeModel P I S) (p : P) :
    SetRel (NonemptySet S) (NonemptySet S) :=
  {(U, V) | ∃ t ∈ U.1, ∀ r ∈ V.1,
    (t ∈ M.val p ∧ r ∉ M.val p) ∨ (t ∉ M.val p ∧ r ∈ M.val p)}

/-- Definitional expansion of `mediumAttackRel`. -/
lemma mediumAttackRel_def (M : EpistemicKripkeModel P I S) (p : P) :
    mediumAttackRel M p =
      {(U, V) | ∃ t ∈ U.1, ∀ r ∈ V.1,
        (t ∈ M.val p ∧ r ∉ M.val p) ∨ (t ∉ M.val p ∧ r ∈ M.val p)} :=
  rfl

/-- Unfolding characterization for membership in `mediumAttackRel`. -/
@[simp, grind =]
theorem mem_mediumAttackRel_iff {M : EpistemicKripkeModel P I S} {p : P}
    {U V : NonemptySet S} :
    (U, V) ∈ mediumAttackRel M p ↔
      ∃ t ∈ U.1, ∀ r ∈ V.1,
        (t ∈ M.val p ∧ r ∉ M.val p) ∨ (t ∉ M.val p ∧ r ∈ M.val p) :=
  Iff.rfl

/-- Every possible argument `U : NonemptySet S` holds exactly one of three attitudes with respect
to `M.val p`: pure-true (`U.1 ⊆ M.val p`), pure-false (`Disjoint U.1 (M.val p)`), or mixed
(`(U.1 ∩ M.val p).Nonempty ∧ (U.1 \ M.val p).Nonempty`). -/
theorem attitude_trichotomy (M : EpistemicKripkeModel P I S) (p : P) (U : NonemptySet S) :
    (U.1 ⊆ M.val p ∧ ¬ Disjoint U.1 (M.val p) ∧
        ¬ ((U.1 ∩ M.val p).Nonempty ∧ (U.1 \ M.val p).Nonempty)) ∨
      (¬ U.1 ⊆ M.val p ∧ Disjoint U.1 (M.val p) ∧
        ¬ ((U.1 ∩ M.val p).Nonempty ∧ (U.1 \ M.val p).Nonempty)) ∨
      (¬ U.1 ⊆ M.val p ∧ ¬ Disjoint U.1 (M.val p) ∧
        ((U.1 ∩ M.val p).Nonempty ∧ (U.1 \ M.val p).Nonempty)) := by
  classical
  obtain ⟨u₀, hu₀⟩ := U.2
  by_cases hsub : U.1 ⊆ M.val p
  · refine Or.inl ⟨hsub, fun hdisj ↦ Set.disjoint_left.mp hdisj hu₀ (hsub hu₀), ?_⟩
    rintro ⟨_, ⟨x, hxU, hxnot⟩⟩
    exact hxnot (hsub hxU)
  · by_cases hdisj : Disjoint U.1 (M.val p)
    · refine Or.inr (Or.inl ⟨hsub, hdisj, ?_⟩)
      rintro ⟨⟨x, hxU, hxM⟩, _⟩
      exact Set.disjoint_left.mp hdisj hxU hxM
    · refine Or.inr (Or.inr ⟨hsub, hdisj, ?_, ?_⟩)
      · exact Set.not_disjoint_iff.mp hdisj
      · obtain ⟨x, hxU, hxnot⟩ := Set.not_subset.mp hsub
        exact ⟨x, hxU, hxnot⟩

/-- Characterization of `(U, V) ∈ mediumAttackRel M p` ("argument $V$ attacks argument $U$ with
respect to $p$") in terms of truth attitudes toward `M.val p`: either `V` is pure-true
(`V.1 ⊆ M.val p`) and `U` is not pure-true (`¬ U.1 ⊆ M.val p`), or `V` is pure-false
(`Disjoint V.1 (M.val p)`) and `U` is not pure-false (`¬ Disjoint U.1 (M.val p)`). -/
theorem mem_mediumAttackRel_trichotomy {M : EpistemicKripkeModel P I S} {p : P}
    {U V : NonemptySet S} :
    (U, V) ∈ mediumAttackRel M p ↔
      (V.1 ⊆ M.val p ∧ ¬ U.1 ⊆ M.val p) ∨
        (Disjoint V.1 (M.val p) ∧ ¬ Disjoint U.1 (M.val p)) := by
  classical
  rw [mem_mediumAttackRel_iff]
  refine ⟨fun ⟨t, htU, hr⟩ ↦ ?_, ?_⟩
  · by_cases htM : t ∈ M.val p
    · refine Or.inr ⟨Set.disjoint_left.mpr fun r hrV hrM ↦ ?_,
        fun hdisj ↦ Set.disjoint_left.mp hdisj htU htM⟩
      rcases hr r hrV with ⟨_, hrnot⟩ | ⟨htnot, _⟩
      · exact hrnot hrM
      · exact htnot htM
    · refine Or.inl ⟨fun r hrV ↦ ?_, fun hsub ↦ htM (hsub htU)⟩
      rcases hr r hrV with ⟨htM', _⟩ | ⟨_, hrM⟩
      · exact absurd htM' htM
      · exact hrM
  · rintro (⟨hV, hU⟩ | ⟨hV, hU⟩)
    · obtain ⟨t, htU, htnot⟩ := Set.not_subset.mp hU
      exact ⟨t, htU, fun r hrV ↦ Or.inr ⟨htnot, hV hrV⟩⟩
    · obtain ⟨t, htU, htM⟩ := Set.not_disjoint_iff.mp hU
      exact ⟨t, htU, fun r hrV ↦ Or.inl ⟨htM, Set.disjoint_left.mp hV hrV⟩⟩

/-- A mixed argument `V` (containing both worlds satisfying `p` and worlds falsifying `p`)
attacks no argument under `mediumAttackRel`. -/
theorem not_mem_mediumAttackRel_of_mixed_right {M : EpistemicKripkeModel P I S} {p : P}
    {U V : NonemptySet S} (hmix : (V.1 ∩ M.val p).Nonempty ∧ (V.1 \ M.val p).Nonempty) :
    (U, V) ∉ mediumAttackRel M p := by
  rw [mem_mediumAttackRel_trichotomy]
  rintro (⟨hsub, _⟩ | ⟨hdisj, _⟩)
  · obtain ⟨r, hrV, hrnot⟩ := hmix.2
    exact hrnot (hsub hrV)
  · obtain ⟨r, hrV, hrM⟩ := hmix.1
    exact Set.disjoint_left.mp hdisj hrV hrM

/-- A mixed argument `U` (containing both worlds satisfying `p` and worlds falsifying `p`) is
attacked by `V` under `mediumAttackRel` if and only if `V` is pure-true or pure-false. -/
theorem mem_mediumAttackRel_of_mixed_left {M : EpistemicKripkeModel P I S} {p : P}
    {U V : NonemptySet S} (hmix : (U.1 ∩ M.val p).Nonempty ∧ (U.1 \ M.val p).Nonempty) :
    (U, V) ∈ mediumAttackRel M p ↔ V.1 ⊆ M.val p ∨ Disjoint V.1 (M.val p) := by
  rw [mem_mediumAttackRel_trichotomy]
  have hU_nsub : ¬ U.1 ⊆ M.val p := by
    intro hsub
    obtain ⟨t, htU, htnot⟩ := hmix.2
    exact htnot (hsub htU)
  have hU_ndisj : ¬ Disjoint U.1 (M.val p) := by
    intro hdisj
    obtain ⟨t, htU, htM⟩ := hmix.1
    exact Set.disjoint_left.mp hdisj htU htM
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
    fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, hU_nsub⟩) (fun h2 ↦ Or.inr ⟨h2, hU_ndisj⟩)⟩

/-- Subset inclusion between arguments implies upward attack-power ordering under
`mediumAttackRel`: if `U.1 ⊆ V.1`, then every argument attacking `V` also attacks `U`. -/
theorem mem_mediumAttackRel_mono_left {M : EpistemicKripkeModel P I S} {p : P}
    {U V Z : NonemptySet S} (hUV : U.1 ⊆ V.1) (hZV : (Z, V) ∈ mediumAttackRel M p) :
    (Z, U) ∈ mediumAttackRel M p := by
  rw [mem_mediumAttackRel_iff] at hZV ⊢
  obtain ⟨t, htZ, hr⟩ := hZV
  exact ⟨t, htZ, fun r hrU ↦ hr r (hUV hrU)⟩

/-- Availability set $G(i) = \{U \in \mathbb{W} \mid \forall t \in S, (s, t) \in E(i) \to t \in U\}$
for agent $i$ at world $s$ in the generated argument Kripke model. -/
def epistemicAvail (M : EpistemicKripkeModel P I S) (s : S) (i : I) : Set (NonemptySet S) :=
  {U : NonemptySet S | ∀ t : S, (s, t) ∈ M.rel i → t ∈ U.1}

/-- Definitional expansion of `epistemicAvail`. -/
lemma epistemicAvail_def (M : EpistemicKripkeModel P I S) (s : S) (i : I) :
    epistemicAvail M s i = {U : NonemptySet S | ∀ t : S, (s, t) ∈ M.rel i → t ∈ U.1} :=
  rfl

/-- Unfolding characterization for membership in `epistemicAvail`. -/
@[simp, grind =]
theorem mem_epistemicAvail_iff {M : EpistemicKripkeModel P I S} {s : S} {i : I}
    {U : NonemptySet S} :
    U ∈ epistemicAvail M s i ↔ ∀ t : S, (s, t) ∈ M.rel i → t ∈ U.1 :=
  Iff.rfl

/-- An argument $U \in \mathbb{W}$ is available to agent $i$ at world $s$ if and only if $U$ is a
superset of $i$'s epistemic equivalence class $[s]_i$. -/
theorem mem_epistemicAvail_iff_equivClass_subset {M : EpistemicKripkeModel P I S} {s : S} {i : I}
    {U : NonemptySet S} :
    U ∈ epistemicAvail M s i ↔ M.equivClass i s ⊆ U.1 := by
  rw [mem_epistemicAvail_iff]
  exact ⟨fun h t ht ↦ h t (M.mem_equivClass_iff.mp ht),
    fun h t ht ↦ h (M.mem_equivClass_iff.mpr ht)⟩

/-- In an $\mathbf{S5}$ epistemic Kripke model, agent $i$'s epistemic equivalence class $[s]_i$
is available to agent $i$ at world $s$. -/
theorem equivClassArg_mem_epistemicAvail {M : EpistemicKripkeModel P I S} (hM : M.IsS5)
    (i : I) (s : S) :
    equivClassArg hM i s ∈ epistemicAvail M s i := by
  rw [mem_epistemicAvail_iff_equivClass_subset, coe_equivClassArg]

/-- The universal argument $S$ is always available to every agent $i$ at every world $s$. -/
theorem univArg_mem_epistemicAvail (M : EpistemicKripkeModel P I S) [Nonempty S] (s : S) (i : I) :
    univArg ∈ epistemicAvail M s i := by
  rw [mem_epistemicAvail_iff]
  intro t _
  exact Set.mem_univ t

/-- The generated argument Kripke model $\mathfrak{N}_g(\mathfrak{M}, s) = (\mathbb{W}, A, G)$
associated with an epistemic Kripke model $\mathfrak{M} = (S, E, F)$ and a current world
$s \in S$. -/
def generatedArgumentModel (M : EpistemicKripkeModel P I S) (s : S) :
    ArgumentKripkeModel P I (NonemptySet S) where
  attack := mediumAttackRel M
  avail := epistemicAvail M s

/-- Definitional expansion of `generatedArgumentModel`. -/
lemma generatedArgumentModel_def (M : EpistemicKripkeModel P I S) (s : S) :
    generatedArgumentModel M s =
      { attack := mediumAttackRel M, avail := epistemicAvail M s } :=
  rfl

/-- Attack relation of `generatedArgumentModel M s`. -/
@[simp, grind =]
theorem generatedArgumentModel_attack (M : EpistemicKripkeModel P I S) (s : S) :
    (generatedArgumentModel M s).attack = mediumAttackRel M :=
  rfl

/-- Availability function of `generatedArgumentModel M s`. -/
@[simp, grind =]
theorem generatedArgumentModel_avail (M : EpistemicKripkeModel P I S) (s : S) :
    (generatedArgumentModel M s).avail = epistemicAvail M s :=
  rfl

/-- Every generated argument Kripke model `generatedArgumentModel M s` is irreflexive. -/
theorem isIrrefl_generatedArgumentModel (M : EpistemicKripkeModel P I S) (s : S) :
    (generatedArgumentModel M s).IsIrrefl := by
  rw [ArgumentKripkeModel.isIrrefl_iff]
  intro p
  refine ⟨fun U hUU ↦ ?_⟩
  rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at hUU
  obtain ⟨t, htU, hr⟩ := hUU
  rcases hr t htU with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · exact ht2 ht1
  · exact ht1 ht2

end KnowledgeToArgumentation

/-! ### Section 4: From Argumentation to Knowledge -/

section ArgumentationToKnowledge

variable {P : Type u} {I : Type v} {W : Type w}

/-- Attack-power preorder $U \le V$ on an argument Kripke model $\mathfrak{N} = (\mathbb{W}, A, G)$:
$U \le V$ holds iff for every proposition $p \in P$ and argument $Z \in \mathbb{W}$, if $V$ attacks
$Z$ with respect to $p$ then $U$ also attacks $Z$ with respect to $p$. -/
def ArgumentKripkeModel.attackLe (N : ArgumentKripkeModel P I W) (U V : W) : Prop :=
  ∀ p : P, ∀ Z : W, (Z, V) ∈ N.attack p → (Z, U) ∈ N.attack p

/-- Definitional expansion of `ArgumentKripkeModel.attackLe`. -/
lemma ArgumentKripkeModel.attackLe_def (N : ArgumentKripkeModel P I W) (U V : W) :
    N.attackLe U V = ∀ p : P, ∀ Z : W, (Z, V) ∈ N.attack p → (Z, U) ∈ N.attack p :=
  rfl

/-- Unfolding characterization of `ArgumentKripkeModel.attackLe`. -/
@[simp, grind =]
theorem ArgumentKripkeModel.attackLe_iff {N : ArgumentKripkeModel P I W} {U V : W} :
    N.attackLe U V ↔ ∀ p : P, ∀ Z : W, (Z, V) ∈ N.attack p → (Z, U) ∈ N.attack p :=
  Iff.rfl

/-- Reflexivity of `ArgumentKripkeModel.attackLe`. -/
theorem ArgumentKripkeModel.attackLe_refl (N : ArgumentKripkeModel P I W) (U : W) :
    N.attackLe U U :=
  fun _ _ h ↦ h

/-- Transitivity of `ArgumentKripkeModel.attackLe`. -/
theorem ArgumentKripkeModel.attackLe_trans {N : ArgumentKripkeModel P I W} {U V Z : W}
    (hUV : N.attackLe U V) (hVZ : N.attackLe V Z) :
    N.attackLe U Z :=
  fun p X hXZ ↦ hUV p X (hVZ p X hXZ)

/-- Carrier type equipping the possible-argument type `W` with the attack-power `Preorder`
induced by an argument Kripke model `N : ArgumentKripkeModel P I W`. -/
@[ext]
structure ArgumentCarrier (N : ArgumentKripkeModel P I W) : Type w where
  /-- Underlying possible argument in `W`. -/
  toArg : W

/-- Canonical equivalence identifying the argument carrier `W` with `ArgumentCarrier N`. -/
def ArgumentCarrier.toCarrier (N : ArgumentKripkeModel P I W) : W ≃ ArgumentCarrier N where
  toFun U := ⟨U⟩
  invFun U := U.toArg
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `ArgumentCarrier.toCarrier`. -/
lemma ArgumentCarrier.toCarrier_def (N : ArgumentKripkeModel P I W) :
    ArgumentCarrier.toCarrier N =
      { toFun := fun U ↦ ⟨U⟩, invFun := fun U ↦ U.toArg,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :=
  rfl

/-- Forward application of `ArgumentCarrier.toCarrier`. -/
@[simp]
theorem ArgumentCarrier.toCarrier_apply (N : ArgumentKripkeModel P I W) (U : W) :
    ArgumentCarrier.toCarrier N U = ⟨U⟩ :=
  rfl

/-- Inverse application of `ArgumentCarrier.toCarrier`. -/
@[simp]
theorem ArgumentCarrier.toCarrier_symm_apply (N : ArgumentKripkeModel P I W)
    (U : ArgumentCarrier N) :
    (ArgumentCarrier.toCarrier N).symm U = U.toArg :=
  rfl

/-- The attack-power `Preorder` instance on `ArgumentCarrier N`. -/
instance instPreorderArgumentCarrier (N : ArgumentKripkeModel P I W) :
    Preorder (ArgumentCarrier N) where
  le U V := N.attackLe U.toArg V.toArg
  le_refl U := N.attackLe_refl U.toArg
  le_trans _ _ _ hUV hVZ := N.attackLe_trans hUV hVZ

/-- Ordering in `ArgumentCarrier N` coincides with `ArgumentKripkeModel.attackLe`. -/
@[simp, grind =]
theorem ArgumentCarrier.le_iff_attackLe {N : ArgumentKripkeModel P I W}
    {U V : ArgumentCarrier N} :
    U ≤ V ↔ N.attackLe U.toArg V.toArg :=
  Iff.rfl

/-- Subset inclusion implies `attackLe` in any generated argument Kripke model. -/
theorem generatedArgumentModel_attackLe_of_subset {S : Type w}
    {M : EpistemicKripkeModel P I S} {s : S} {U V : NonemptySet S} (hUV : U.1 ⊆ V.1) :
    (generatedArgumentModel M s).attackLe U V := by
  rw [ArgumentKripkeModel.attackLe_iff]
  intro p Z hZV
  rw [generatedArgumentModel_attack] at hZV ⊢
  exact mem_mediumAttackRel_mono_left hUV hZV

/-- An argument filter on $\mathfrak{N} = (\mathbb{W}, A, G)$ is a nonempty subset
$\mathbb{U} \subseteq \mathbb{W}$ that is upward closed and downward directed under
`N.attackLe`. -/
def ArgumentKripkeModel.IsArgFilter (N : ArgumentKripkeModel P I W) (U : Set W) : Prop :=
  U.Nonempty ∧
    (∀ ⦃u v : W⦄, u ∈ U → N.attackLe u v → v ∈ U) ∧
    (∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, N.attackLe w u ∧ N.attackLe w v)

/-- Definitional expansion of `ArgumentKripkeModel.IsArgFilter`. -/
lemma ArgumentKripkeModel.isArgFilter_def (N : ArgumentKripkeModel P I W) (U : Set W) :
    N.IsArgFilter U =
      (U.Nonempty ∧
        (∀ ⦃u v : W⦄, u ∈ U → N.attackLe u v → v ∈ U) ∧
        (∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, N.attackLe w u ∧ N.attackLe w v)) :=
  rfl

/-- Unfolding characterization of `ArgumentKripkeModel.IsArgFilter`. -/
@[simp, grind =]
theorem ArgumentKripkeModel.isArgFilter_iff {N : ArgumentKripkeModel P I W} {U : Set W} :
    N.IsArgFilter U ↔
      U.Nonempty ∧
        (∀ ⦃u v : W⦄, u ∈ U → N.attackLe u v → v ∈ U) ∧
        (∀ u ∈ U, ∀ v ∈ U, ∃ w ∈ U, N.attackLe w u ∧ N.attackLe w v) :=
  Iff.rfl

/-- Every argument filter is nonempty. -/
theorem ArgumentKripkeModel.IsArgFilter.nonempty {N : ArgumentKripkeModel P I W} {U : Set W}
    (hU : N.IsArgFilter U) : U.Nonempty :=
  hU.1

/-- Every argument filter is upward closed under `N.attackLe`. -/
theorem ArgumentKripkeModel.IsArgFilter.mem_of_attackLe {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsArgFilter U) {u v : W} (hu : u ∈ U) (hle : N.attackLe u v) :
    v ∈ U :=
  hU.2.1 hu hle

/-- Every argument filter is downward directed under `N.attackLe`. -/
theorem ArgumentKripkeModel.IsArgFilter.directed {N : ArgumentKripkeModel P I W} {U : Set W}
    (hU : N.IsArgFilter U) {u v : W} (hu : u ∈ U) (hv : v ∈ U) :
    ∃ w ∈ U, N.attackLe w u ∧ N.attackLe w v :=
  hU.2.2 u hu v hv

/-- `N.IsArgFilter U` coincides with Mathlib's order-filter predicate `Order.IsPFilter` on
`ArgumentCarrier N` via `(ArgumentCarrier.toCarrier N).symm ⁻¹' U`. -/
theorem ArgumentKripkeModel.isArgFilter_iff_isPFilter {N : ArgumentKripkeModel P I W}
    {U : Set W} :
    N.IsArgFilter U ↔ Order.IsPFilter ((ArgumentCarrier.toCarrier N).symm ⁻¹' U) := by
  rw [isArgFilter_iff]
  refine ⟨fun ⟨hne, hup, hdir⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine Order.IsPFilter.of_def (hne.preimage (ArgumentCarrier.toCarrier N).symm.surjective)
      (fun u hu v hv ↦ ?_) (fun hle hu ↦ ?_)
    · obtain ⟨w, hw, hwu, hwv⟩ := hdir u.toArg hu v.toArg hv
      exact ⟨ArgumentCarrier.toCarrier N w, hw, hwu, hwv⟩
    · exact hup hu hle
  · refine ⟨?_, fun u v hu hle ↦ ?_, fun u hu v hv ↦ ?_⟩
    · obtain ⟨x, hx⟩ := h.toPFilter.nonempty
      exact ⟨x.toArg, hx⟩
    · exact h.toPFilter.mem_of_le (y := ArgumentCarrier.toCarrier N v) hle hu
    · obtain ⟨w, hw, hwu, hwv⟩ := h.toPFilter.directed (ArgumentCarrier.toCarrier N u) hu
        (ArgumentCarrier.toCarrier N v) hv
      exact ⟨w.toArg, hw, hwu, hwv⟩

/-- A proper argument filter on $\mathfrak{N}$ is an argument filter strictly smaller than
$\mathbb{W}$. -/
def ArgumentKripkeModel.IsProperArgFilter (N : ArgumentKripkeModel P I W) (U : Set W) : Prop :=
  N.IsArgFilter U ∧ U ≠ Set.univ

/-- Definitional expansion of `ArgumentKripkeModel.IsProperArgFilter`. -/
lemma ArgumentKripkeModel.isProperArgFilter_def (N : ArgumentKripkeModel P I W) (U : Set W) :
    N.IsProperArgFilter U = (N.IsArgFilter U ∧ U ≠ Set.univ) :=
  rfl

/-- Unfolding characterization of `ArgumentKripkeModel.IsProperArgFilter`. -/
@[simp, grind =]
theorem ArgumentKripkeModel.isProperArgFilter_iff {N : ArgumentKripkeModel P I W} {U : Set W} :
    N.IsProperArgFilter U ↔ N.IsArgFilter U ∧ U ≠ Set.univ :=
  Iff.rfl

/-- Properness of an argument filter expressed via strict subset inclusion `U ⊂ Set.univ`. -/
theorem ArgumentKripkeModel.isProperArgFilter_iff_ssubset_univ
    {N : ArgumentKripkeModel P I W} {U : Set W} :
    N.IsProperArgFilter U ↔ N.IsArgFilter U ∧ U ⊂ Set.univ := by
  rw [isProperArgFilter_iff, Set.ssubset_univ_iff]

/-- Underlying argument filter of a proper argument filter. -/
theorem ArgumentKripkeModel.IsProperArgFilter.isArgFilter {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsProperArgFilter U) : N.IsArgFilter U :=
  hU.1

/-- A proper argument filter does not equal `Set.univ`. -/
theorem ArgumentKripkeModel.IsProperArgFilter.ne_univ {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsProperArgFilter U) : U ≠ Set.univ :=
  hU.2

/-- An argument filter omitting at least one element `x : W` is proper. -/
theorem ArgumentKripkeModel.isProperArgFilter_of_notMem {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsArgFilter U) {x : W} (hx : x ∉ U) :
    N.IsProperArgFilter U :=
  ⟨hU, fun huniv ↦ hx (huniv ▸ Set.mem_univ x)⟩

/-- An argument ultrafilter on $\mathfrak{N}$ is a proper argument filter admitting no strictly
larger argument filter subset `V ⊃ U`. -/
def ArgumentKripkeModel.IsArgUltrafilter (N : ArgumentKripkeModel P I W) (U : Set W) : Prop :=
  N.IsProperArgFilter U ∧ ¬ ∃ V : Set W, U ⊂ V ∧ N.IsArgFilter V

/-- Definitional expansion of `ArgumentKripkeModel.IsArgUltrafilter`. -/
lemma ArgumentKripkeModel.isArgUltrafilter_def (N : ArgumentKripkeModel P I W) (U : Set W) :
    N.IsArgUltrafilter U =
      (N.IsProperArgFilter U ∧ ¬ ∃ V : Set W, U ⊂ V ∧ N.IsArgFilter V) :=
  rfl

/-- Unfolding characterization of `ArgumentKripkeModel.IsArgUltrafilter`. -/
@[simp, grind =]
theorem ArgumentKripkeModel.isArgUltrafilter_iff {N : ArgumentKripkeModel P I W} {U : Set W} :
    N.IsArgUltrafilter U ↔ N.IsProperArgFilter U ∧ ¬ ∃ V : Set W, U ⊂ V ∧ N.IsArgFilter V :=
  Iff.rfl

/-- Every argument ultrafilter is a proper argument filter. -/
theorem ArgumentKripkeModel.IsArgUltrafilter.isProperArgFilter {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsArgUltrafilter U) : N.IsProperArgFilter U :=
  hU.1

/-- Every argument ultrafilter is an argument filter. -/
theorem ArgumentKripkeModel.IsArgUltrafilter.isArgFilter {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsArgUltrafilter U) : N.IsArgFilter U :=
  hU.1.1

/-- No argument ultrafilter equals `Set.univ`. -/
theorem ArgumentKripkeModel.IsArgUltrafilter.ne_univ {N : ArgumentKripkeModel P I W}
    {U : Set W} (hU : N.IsArgUltrafilter U) : U ≠ Set.univ :=
  hU.1.2

/-- No strict superset of an argument ultrafilter is an argument filter. -/
theorem ArgumentKripkeModel.IsArgUltrafilter.not_isArgFilter_of_ssubset
    {N : ArgumentKripkeModel P I W} {U V : Set W} (hU : N.IsArgUltrafilter U) (hUV : U ⊂ V) :
    ¬ N.IsArgFilter V :=
  fun hV ↦ hU.2 ⟨V, hUV, hV⟩

/-- `N.IsArgUltrafilter U` coincides with the Kunen–Jech preorder ultrafilter predicate
`Set.IsPreorderUltrafilter` on `ArgumentCarrier N`. -/
theorem ArgumentKripkeModel.isArgUltrafilter_iff_isPreorderUltrafilter
    {N : ArgumentKripkeModel P I W} {U : Set W} :
    N.IsArgUltrafilter U ↔
      Set.IsPreorderUltrafilter ((ArgumentCarrier.toCarrier N).symm ⁻¹' U) := by
  rw [isArgUltrafilter_iff, isProperArgFilter_iff, Set.isPreorderUltrafilter_iff,
    isArgFilter_iff_isPFilter]
  refine ⟨fun ⟨⟨hfilt, hne⟩, hmax⟩ ↦ ⟨hfilt, fun huniv ↦ hne ?_, fun V hUV hV ↦ ?_⟩,
    fun ⟨hfilt, hne, hmax⟩ ↦ ⟨⟨hfilt, fun huniv ↦ hne ?_⟩, ?_⟩⟩
  · ext x
    have hx : ArgumentCarrier.toCarrier N x ∈ (ArgumentCarrier.toCarrier N).symm ⁻¹' U := by
      rw [huniv]
      exact Set.mem_univ _
    exact iff_true_intro hx
  · refine hmax ⟨(ArgumentCarrier.toCarrier N) ⁻¹' V, ⟨fun x hxU ↦ hUV.1 hxU, fun hsub ↦ ?_⟩, ?_⟩
    · exact hUV.2 fun y hyV ↦ hsub hyV
    · rw [N.isArgFilter_iff_isPFilter]
      exact hV
  · ext y
    change (ArgumentCarrier.toCarrier N).symm y ∈ U ↔ True
    rw [huniv]
    trivial
  · rintro ⟨V, hUV, hV⟩
    exact hmax ((ArgumentCarrier.toCarrier N).symm ⁻¹' V)
      ⟨fun y hy ↦ hUV.1 hy, fun hsub ↦ hUV.2 fun x hxV ↦ hsub hxV⟩
      (N.isArgFilter_iff_isPFilter.mp hV)

/-- The subtype of argument ultrafilters of an argument Kripke model `N`, serving as the set of
possible worlds in the generated epistemic Kripke model. -/
abbrev ArgumentKripkeModel.UltrafilterSet (N : ArgumentKripkeModel P I W) :=
  {U : Set W // N.IsArgUltrafilter U}

/-- Two argument ultrafilters are equal if their underlying sets are equal. -/
@[ext]
theorem ArgumentKripkeModel.UltrafilterSet.ext {N : ArgumentKripkeModel P I W}
    {U V : N.UltrafilterSet} (h : U.1 = V.1) : U = V :=
  Subtype.ext h

/-- Coercion of `Subtype.mk` for `ArgumentKripkeModel.UltrafilterSet`. -/
@[simp]
lemma ArgumentKripkeModel.UltrafilterSet.coe_mk {N : ArgumentKripkeModel P I W} (U : Set W)
    (hU : N.IsArgUltrafilter U) :
    ((⟨U, hU⟩ : N.UltrafilterSet) : Set W) = U :=
  rfl

/-- An argument Kripke model $\mathfrak{N}$ is *trivial* if there exists no argument ultrafilter
over its attack-power preorder. -/
def ArgumentKripkeModel.IsTrivial (N : ArgumentKripkeModel P I W) : Prop :=
  ¬ ∃ U : Set W, N.IsArgUltrafilter U

/-- Definitional expansion of `ArgumentKripkeModel.IsTrivial`. -/
lemma ArgumentKripkeModel.isTrivial_def (N : ArgumentKripkeModel P I W) :
    N.IsTrivial = ¬ ∃ U : Set W, N.IsArgUltrafilter U :=
  rfl

/-- Unfolding characterization of `ArgumentKripkeModel.IsTrivial`. -/
@[simp, grind =]
theorem ArgumentKripkeModel.isTrivial_iff {N : ArgumentKripkeModel P I W} :
    N.IsTrivial ↔ ¬ ∃ U : Set W, N.IsArgUltrafilter U :=
  Iff.rfl

/-- An argument Kripke model $\mathfrak{N}$ is *nontrivial* if it is not trivial (i.e., admits at
least one argument ultrafilter). -/
def ArgumentKripkeModel.IsNontrivial (N : ArgumentKripkeModel P I W) : Prop :=
  ¬ N.IsTrivial

/-- Definitional expansion of `ArgumentKripkeModel.IsNontrivial`. -/
lemma ArgumentKripkeModel.isNontrivial_def (N : ArgumentKripkeModel P I W) :
    N.IsNontrivial = ¬ N.IsTrivial :=
  rfl

/-- Unfolding characterization of `ArgumentKripkeModel.IsNontrivial`. -/
@[simp, grind =]
theorem ArgumentKripkeModel.isNontrivial_iff {N : ArgumentKripkeModel P I W} :
    N.IsNontrivial ↔ ¬ N.IsTrivial :=
  Iff.rfl

/-- Existential characterization of `ArgumentKripkeModel.IsNontrivial`. -/
theorem ArgumentKripkeModel.isNontrivial_iff_exists {N : ArgumentKripkeModel P I W} :
    N.IsNontrivial ↔ ∃ U : Set W, N.IsArgUltrafilter U := by
  classical
  rw [isNontrivial_iff, isTrivial_iff, not_not]

/-- Any nontrivial argument Kripke model has a nonempty argument carrier `W`. -/
theorem ArgumentKripkeModel.IsNontrivial.nonempty {N : ArgumentKripkeModel P I W}
    (hN : N.IsNontrivial) : Nonempty W := by
  obtain ⟨U, hU⟩ := isNontrivial_iff_exists.mp hN
  obtain ⟨w, _⟩ := hU.isArgFilter.nonempty
  exact ⟨w⟩

/-- `N.UltrafilterSet` is nonempty if and only if `N` is nontrivial. -/
theorem ArgumentKripkeModel.nonempty_ultrafilterSet_iff {N : ArgumentKripkeModel P I W} :
    Nonempty N.UltrafilterSet ↔ N.IsNontrivial := by
  rw [isNontrivial_iff_exists]
  exact ⟨fun ⟨⟨U, hU⟩⟩ ↦ ⟨U, hU⟩, fun ⟨U, hU⟩ ↦ ⟨⟨U, hU⟩⟩⟩

/-- **Nontriviality dichotomy**: an argument Kripke model `N` is nontrivial if and only if its
attack-power preorder is not downward directed, i.e., there exist two arguments
$U, V \in \mathbb{W}$ admitting no common lower bound $Z \in \mathbb{W}$ under `N.attackLe`. -/
theorem ArgumentKripkeModel.isNontrivial_iff_exists_no_lower_bound
    {N : ArgumentKripkeModel P I W} :
    N.IsNontrivial ↔ ∃ U V : W, ∀ Z : W, ¬ (N.attackLe Z U ∧ N.attackLe Z V) := by
  classical
  rw [← nonempty_ultrafilterSet_iff]
  have hne : Nonempty N.UltrafilterSet ↔
      Nonempty (Order.PFilter.PreorderUltrafilter (ArgumentCarrier N)) := by
    refine ⟨fun ⟨⟨U, hU⟩⟩ ↦ ⟨(N.isArgUltrafilter_iff_isPreorderUltrafilter.mp hU).toPFilter⟩,
      fun ⟨F⟩ ↦ ?_⟩
    have hF : Set.IsPreorderUltrafilter (F.1 : Set (ArgumentCarrier N)) :=
      (Order.PFilter.isPreorderUltrafilter_iff_isPreorderUltrafilter_coe F.1).mp F.2
    let U : Set W := ArgumentCarrier.toCarrier N ⁻¹' (F.1 : Set (ArgumentCarrier N))
    exact ⟨⟨U, N.isArgUltrafilter_iff_isPreorderUltrafilter.mpr hF⟩⟩
  rw [hne, Order.PFilter.nonempty_preorderUltrafilter_iff_not_isCodirectedOrder]
  refine ⟨fun hnot ↦ ?_, fun ⟨U, V, hno⟩ hcod ↦ ?_⟩
  · by_contra! hbound
    refine hnot ⟨fun U V ↦ ?_⟩
    obtain ⟨Z, hZU, hZV⟩ := hbound U.toArg V.toArg
    exact ⟨⟨Z⟩, hZU, hZV⟩
  · obtain ⟨Z, hZU, hZV⟩ := exists_le_le (ArgumentCarrier.toCarrier N U)
      (ArgumentCarrier.toCarrier N V)
    rw [ArgumentCarrier.le_iff_attackLe, ArgumentCarrier.toCarrier_apply] at hZU hZV
    exact hno Z.toArg ⟨hZU, hZV⟩

/-- Whenever an epistemic Kripke model `M` has two worlds disagreeing on a proposition `p`, the
generated argument Kripke model `generatedArgumentModel M s` is nontrivial. -/
theorem isNontrivial_generatedArgumentModel_of_exists_ne_val {S : Type w}
    {M : EpistemicKripkeModel P I S} (s : S) {p : P} {t₁ t₂ : S}
    (ht₁ : t₁ ∈ M.val p) (ht₂ : t₂ ∉ M.val p) :
    (generatedArgumentModel M s).IsNontrivial := by
  rw [ArgumentKripkeModel.isNontrivial_iff_exists_no_lower_bound]
  refine ⟨singletonArg t₁, singletonArg t₂, fun Z ⟨hZ₁, hZ₂⟩ ↦ ?_⟩
  have h12 : (singletonArg t₁, singletonArg t₂) ∈ (generatedArgumentModel M s).attack p := by
    rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
    exact ⟨t₁, rfl, fun r hr ↦ Or.inl ⟨ht₁, (mem_singletonArg_iff t₂ r).mp hr ▸ ht₂⟩⟩
  have h21 : (singletonArg t₂, singletonArg t₁) ∈ (generatedArgumentModel M s).attack p := by
    rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
    exact ⟨t₂, rfl, fun r hr ↦ Or.inr ⟨ht₂, (mem_singletonArg_iff t₁ r).mp hr ▸ ht₁⟩⟩
  have h1Z := (ArgumentKripkeModel.attackLe_iff.mp hZ₂) p (singletonArg t₁) h12
  have h2Z := (ArgumentKripkeModel.attackLe_iff.mp hZ₁) p (singletonArg t₂) h21
  rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at h1Z h2Z
  obtain ⟨u₁, hu₁, hr₁⟩ := h1Z
  obtain ⟨u₂, hu₂, hr₂⟩ := h2Z
  have hu₁_eq : u₁ = t₁ := (mem_singletonArg_iff t₁ u₁).mp hu₁
  have hu₂_eq : u₂ = t₂ := (mem_singletonArg_iff t₂ u₂).mp hu₂
  obtain ⟨z, hzZ⟩ := Z.2
  rcases hr₁ z hzZ with ⟨_, hznot⟩ | ⟨hu₁not, _⟩
  · rcases hr₂ z hzZ with ⟨hu₂M, _⟩ | ⟨_, hzM⟩
    · exact ht₂ (hu₂_eq ▸ hu₂M)
    · exact hznot hzM
  · exact hu₁not (hu₁_eq ▸ ht₁)

/-- Epistemic accessibility relation $E(i) \subseteq S \times S$ of the generated epistemic Kripke
model: $(\mathbb{U}, \mathbb{V}) \in E(i)$ iff $\mathbb{U} \cap G(i) = \mathbb{V} \cap G(i)$. -/
def generatedEpistemicRel (N : ArgumentKripkeModel P I W) (i : I) :
    SetRel N.UltrafilterSet N.UltrafilterSet :=
  {(U, V) | U.1 ∩ N.avail i = V.1 ∩ N.avail i}

/-- Definitional expansion of `generatedEpistemicRel`. -/
lemma generatedEpistemicRel_def (N : ArgumentKripkeModel P I W) (i : I) :
    generatedEpistemicRel N i = {(U, V) | U.1 ∩ N.avail i = V.1 ∩ N.avail i} :=
  rfl

/-- Unfolding characterization for membership in `generatedEpistemicRel`. -/
@[simp, grind =]
theorem mem_generatedEpistemicRel_iff {N : ArgumentKripkeModel P I W} {i : I}
    {U V : N.UltrafilterSet} :
    (U, V) ∈ generatedEpistemicRel N i ↔ U.1 ∩ N.avail i = V.1 ∩ N.avail i :=
  Iff.rfl

/-- Atomic valuation $F(p) \subseteq S$ of the generated epistemic Kripke model relative to current
argument $W_0 \in \mathbb{W}$:
$F(p) = \{\mathbb{U} \in S \mid \exists U \in \mathbb{U}, \forall V \in \mathbb{U},
V \le U \to (V, W_0) \notin A(p)\}$. -/
def generatedEpistemicVal (N : ArgumentKripkeModel P I W) (W₀ : W) (p : P) :
    Set N.UltrafilterSet :=
  {U : N.UltrafilterSet | ∃ u ∈ U.1, ∀ v ∈ U.1, N.attackLe v u → (v, W₀) ∉ N.attack p}

/-- Definitional expansion of `generatedEpistemicVal`. -/
lemma generatedEpistemicVal_def (N : ArgumentKripkeModel P I W) (W₀ : W) (p : P) :
    generatedEpistemicVal N W₀ p =
      {U : N.UltrafilterSet | ∃ u ∈ U.1, ∀ v ∈ U.1, N.attackLe v u → (v, W₀) ∉ N.attack p} :=
  rfl

/-- Unfolding characterization for membership in `generatedEpistemicVal`. -/
@[simp, grind =]
theorem mem_generatedEpistemicVal_iff {N : ArgumentKripkeModel P I W} {W₀ : W} {p : P}
    {U : N.UltrafilterSet} :
    U ∈ generatedEpistemicVal N W₀ p ↔
      ∃ u ∈ U.1, ∀ v ∈ U.1, N.attackLe v u → (v, W₀) ∉ N.attack p :=
  Iff.rfl

/-- The generated epistemic Kripke model $\mathfrak{M}_g(\mathfrak{N}, W_0) = (S, E, F)$
associated with an argument Kripke model $\mathfrak{N} = (\mathbb{W}, A, G)$ and a current
argument $W_0 \in \mathbb{W}$. -/
def generatedEpistemicModel (N : ArgumentKripkeModel P I W) (W₀ : W) :
    EpistemicKripkeModel P I N.UltrafilterSet where
  rel := generatedEpistemicRel N
  val := generatedEpistemicVal N W₀

/-- Definitional expansion of `generatedEpistemicModel`. -/
lemma generatedEpistemicModel_def (N : ArgumentKripkeModel P I W) (W₀ : W) :
    generatedEpistemicModel N W₀ =
      { rel := generatedEpistemicRel N, val := generatedEpistemicVal N W₀ } :=
  rfl

/-- Epistemic accessibility relation of `generatedEpistemicModel N W₀`. -/
@[simp, grind =]
theorem generatedEpistemicModel_rel (N : ArgumentKripkeModel P I W) (W₀ : W) :
    (generatedEpistemicModel N W₀).rel = generatedEpistemicRel N :=
  rfl

/-- Atomic valuation of `generatedEpistemicModel N W₀`. -/
@[simp, grind =]
theorem generatedEpistemicModel_val (N : ArgumentKripkeModel P I W) (W₀ : W) :
    (generatedEpistemicModel N W₀).val = generatedEpistemicVal N W₀ :=
  rfl

/-- Every generated epistemic Kripke model `generatedEpistemicModel N W₀` is an $\mathbf{S5}$
epistemic Kripke model. -/
theorem isS5_generatedEpistemicModel (N : ArgumentKripkeModel P I W) (W₀ : W) :
    (generatedEpistemicModel N W₀).IsS5 := by
  rw [EpistemicKripkeModel.isS5_iff]
  intro i
  refine ⟨fun U ↦ ?_, fun hUV ↦ ?_, fun hUV hVW ↦ ?_⟩
  · rw [generatedEpistemicModel_rel, mem_generatedEpistemicRel_iff]
  · rw [generatedEpistemicModel_rel, mem_generatedEpistemicRel_iff] at hUV ⊢
    exact hUV.symm
  · rw [generatedEpistemicModel_rel, mem_generatedEpistemicRel_iff] at hUV hVW ⊢
    exact hUV.trans hVW

end ArgumentationToKnowledge

/-! ### Non-Vacuity Benchmarks -/

/-- Non-vacuity witness for bidirectional generation on an infinite epistemic Kripke model over
$\mathbb{N}$: the generated argument model is irreflexive and nontrivial, its ultrafilter world
space is nonempty, and the resulting generated epistemic model is $\mathbf{S5}$. -/
theorem exists_nontrivial_bidirectional_generation :
    ∃ (M : EpistemicKripkeModel Bool Bool ℕ) (s : ℕ),
      M.IsS5 ∧
        (generatedArgumentModel M s).IsIrrefl ∧
        (generatedArgumentModel M s).IsNontrivial ∧
        Nonempty (generatedArgumentModel M s).UltrafilterSet ∧
        (generatedEpistemicModel (generatedArgumentModel M s) (singletonArg s)).IsS5 := by
  let M : EpistemicKripkeModel Bool Bool ℕ :=
    { rel := fun _ ↦ {(m, n) : ℕ × ℕ | m % 2 = n % 2}
      val := fun _ ↦ {n : ℕ | n % 2 = 0} }
  refine ⟨M, 0, ?_, isIrrefl_generatedArgumentModel M 0, ?_, ?_,
    isS5_generatedEpistemicModel (generatedArgumentModel M 0) (singletonArg 0)⟩
  · intro _
    exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  · exact isNontrivial_generatedArgumentModel_of_exists_ne_val 0 (p := true) (t₁ := 0) (t₂ := 1)
      (by decide) (by decide)
  · rw [ArgumentKripkeModel.nonempty_ultrafilterSet_iff]
    exact isNontrivial_generatedArgumentModel_of_exists_ne_val 0 (p := true) (t₁ := 0) (t₂ := 1)
      (by decide) (by decide)

end Papers.arxiv_2209_13082
