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

public import Papers.arxiv_2209_13082.Defs
public import Papers.arxiv_2209_13082.Generation

/-!
# Duality Theorem Between Epistemic and Argument Kripke Models

Formalization of the semantic and syntactic duality between $\mathbf{S5}$ epistemic Kripke models
and irreflexive argument Kripke models from Section 6 of Wang and Fujieda (`arXiv:2209.13082v1`):

1. **Doubly generated epistemic Kripke model**: starting from an epistemic Kripke model
   $\mathfrak{M} = (S, E, F)$ and a current world $s \in S$, one forms the generated argument
   Kripke model $\mathfrak{N}_g(\mathfrak{M}, s)$ and then the doubly generated epistemic Kripke
   model $\mathfrak{M}_{gg}(\mathfrak{M}, s) := \mathfrak{M}_g(\mathfrak{N}_g(\mathfrak{M}, s),
   \{s\})$ (`iteratedEpistemicModel`).
2. **Principal ultrafilters of singleton arguments**: no possible argument is strictly stronger
   than a singleton argument $\{t\}$ under the attack-power preorder
   (`no_strictly_stronger_than_singleton`), subset inclusion implies attack-power ordering
   (`attackLe_of_subset`, `singletonArg_attackLe_of_mem`), and whenever
   $\mathfrak{N}_g(\mathfrak{M}, s)$ is nontrivial, the principal filter
   $\tau(t) = \{U \in \mathbb{W} \mid \{t\} \le U\}$ (`principalFilterSet`) is an argument
   ultrafilter (`isArgUltrafilter_principalFilterSet`, `principalUltrafilter`).
3. **Atomic valuation, Zig, and Zag lemmas**: under the normalization protocol $\forall p \in P,\;
   s \in F(p)$, principal ultrafilters preserve atomic satisfaction
   (`satisfies_iterated_atom_iff`), $E(i)$-transitions from $s$ induce $E'(i)$-transitions from
   $\tau(s)$ (`rel_principalUltrafilter_of_rel`), and $E'(i)$-transitions from $\tau(s)$ lift
   both atomic satisfaction and atomic refutation back to $E(i)$-accessible worlds
   (`exists_rel_satisfies_atom_of_iterated`, `exists_rel_not_satisfies_atom_of_iterated`,
   `lemma_zag`).
4. **Duality Theorem and sharpness**: for every epistemic formula $\varphi$ in the atom-literal
   modal fragment (`EpistemicFormula.IsAtomLiteralModal`), $\mathfrak{M}, s \models \varphi \iff
   \mathfrak{M}_{gg}(\mathfrak{M}, s), \tau(s) \models \varphi$ (`duality_atomLiteralModal`). A
   4-world witness (`exists_duality_witness`) demonstrates joint satisfiability on nontrivial
   modal formulas, and 4-world sharpness counterexamples (`exists_not_duality_nested_know`,
   `exists_not_duality_imp_know`) show that duality fails for nested modalities
   $\mathcal{K}_a \mathcal{K}_b p$ and non-atomic propositional modal bodies
   $\mathcal{K}_a (p \to q)$.

## Main declarations

- `iteratedEpistemicModel`, `iteratedEpistemicModel_def`, `iteratedEpistemicModel_rel`,
  `iteratedEpistemicModel_val`, `isS5_iteratedEpistemicModel`: the doubly generated epistemic
  Kripke model $\mathfrak{M}_{gg}(\mathfrak{M}, s)$ and its $\mathbf{S5}$ property.
- `no_strictly_stronger_than_singleton`, `singletonArg_attackLe_of_attackLe`,
  `not_exists_strictly_stronger_than_singleton`: preorder-minimality of singleton arguments
  $\{t\}$ in $\mathfrak{N}_g(\mathfrak{M}, s)$.
- `attackLe_of_subset`, `singletonArg_attackLe_of_mem`: subset monotonicity of attack power.
- `principalFilterSet`, `principalFilterSet_def`, `mem_principalFilterSet_iff`,
  `singletonArg_mem_principalFilterSet`, `mem_principalFilterSet_of_mem`,
  `isArgUltrafilter_principalFilterSet`, `principalUltrafilter`, `principalUltrafilter_def`,
  `coe_principalUltrafilter`, `mem_principalUltrafilter_iff`: principal argument ultrafilters
  $\tau(t)$.
- `satisfies_iterated_atom_iff`, `rel_principalUltrafilter_of_rel`,
  `exists_rel_satisfies_atom_of_iterated`, `exists_rel_not_satisfies_atom_of_iterated`,
  `lemma_zag`: atomic preservation, Zig, and two-part Zag lemmas.
- `duality_atomLiteralModal`, `duality_know_atom`, `duality_know_neg_atom`: the Duality Theorem
  on `EpistemicFormula.IsAtomLiteralModal` and its specializations to $\mathcal{K}_i p$ and
  $\mathcal{K}_i \neg p$.
- `exists_duality_witness`, `exists_not_duality_nested_know`, `exists_not_duality_imp_know`:
  4-world non-vacuity and sharpness benchmarks for nested modalities and non-atomic propositional
  modal bodies.

## Source correspondence

- `main.tex`:
  `iteratedEpistemicModel` ($\mathfrak{M}_{gg}$).
- `main.tex`:
  `no_strictly_stronger_than_singleton`, `singletonArg_attackLe_of_attackLe`, and
  `not_exists_strictly_stronger_than_singleton`.
- `main.tex`:
  `principalFilterSet`, `isArgUltrafilter_principalFilterSet`, and `principalUltrafilter`.
- `main.tex` (`\label{sec.dua}`, subset proposition):
  `attackLe_of_subset` and `singletonArg_attackLe_of_mem`.
- `main.tex`:
  `satisfies_iterated_atom_iff`.
- `main.tex`:
  `rel_principalUltrafilter_of_rel`.
- `main.tex`:
  `exists_rel_satisfies_atom_of_iterated`, `exists_rel_not_satisfies_atom_of_iterated`, and
  `lemma_zag`.
- `main.tex`:
  `duality_atomLiteralModal`, `duality_know_atom`, `duality_know_neg_atom`,
  `exists_duality_witness`, `exists_not_duality_nested_know`, and
  `exists_not_duality_imp_know`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_13082

universe u v w

section Duality

variable {P : Type u} {I : Type v} {S : Type w}

/-! ### Doubly Generated Epistemic Kripke Model -/

/-- The doubly generated epistemic Kripke model
$\mathfrak{M}_{gg}(\mathfrak{M}, s) := \mathfrak{M}_g(\mathfrak{N}_g(\mathfrak{M}, s), \{s\})$
associated with an epistemic Kripke model $\mathfrak{M} = (S, E, F)$ and a current world
$s \in S$. -/
def iteratedEpistemicModel (M : EpistemicKripkeModel P I S) (s : S) :
    EpistemicKripkeModel P I (generatedArgumentModel M s).UltrafilterSet :=
  generatedEpistemicModel (generatedArgumentModel M s) (singletonArg s)

/-- Definitional expansion of `iteratedEpistemicModel`. -/
lemma iteratedEpistemicModel_def (M : EpistemicKripkeModel P I S) (s : S) :
    iteratedEpistemicModel M s =
      generatedEpistemicModel (generatedArgumentModel M s) (singletonArg s) :=
  rfl

/-- Epistemic accessibility relation of `iteratedEpistemicModel M s`. -/
@[simp, grind =]
theorem iteratedEpistemicModel_rel (M : EpistemicKripkeModel P I S) (s : S) :
    (iteratedEpistemicModel M s).rel =
      generatedEpistemicRel (generatedArgumentModel M s) :=
  rfl

/-- Atomic valuation of `iteratedEpistemicModel M s`. -/
@[simp, grind =]
theorem iteratedEpistemicModel_val (M : EpistemicKripkeModel P I S) (s : S) :
    (iteratedEpistemicModel M s).val =
      generatedEpistemicVal (generatedArgumentModel M s) (singletonArg s) :=
  rfl

/-- Every doubly generated epistemic Kripke model `iteratedEpistemicModel M s` is an $\mathbf{S5}$
epistemic Kripke model. -/
theorem isS5_iteratedEpistemicModel (M : EpistemicKripkeModel P I S) (s : S) :
    (iteratedEpistemicModel M s).IsS5 :=
  isS5_generatedEpistemicModel (generatedArgumentModel M s) (singletonArg s)

/-! ### Principal Ultrafilters of Singleton Arguments -/

/-- No possible argument $U \in \mathbb{W}$ is strictly stronger than a singleton argument
$\{t\}$ under the attack-power preorder of $\mathfrak{N}_g(\mathfrak{M}, s)$. -/
theorem no_strictly_stronger_than_singleton (M : EpistemicKripkeModel P I S) (s t : S)
    (U : NonemptySet S) :
    ¬ ((generatedArgumentModel M s).attackLe U (singletonArg t) ∧
      ¬ (generatedArgumentModel M s).attackLe (singletonArg t) U) := by
  classical
  rintro ⟨hUt, htU⟩
  rw [ArgumentKripkeModel.attackLe_iff] at htU
  push Not at htU
  obtain ⟨p, V, hVU, hVt⟩ := htU
  have hVt_iff : ∀ v ∈ V.1, v ∈ M.val p ↔ t ∈ M.val p := by
    intro v hvV
    refine ⟨fun hvM ↦ by_contra fun htnot ↦ hVt ?_, fun htM ↦ by_contra fun hvnot ↦ hVt ?_⟩
    · rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
      exact ⟨v, hvV, fun r hr ↦ Or.inl ⟨hvM, (mem_singletonArg_iff t r).mp hr ▸ htnot⟩⟩
    · rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
      exact ⟨v, hvV, fun r hr ↦ Or.inr ⟨hvnot, (mem_singletonArg_iff t r).mp hr ▸ htM⟩⟩
  rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at hVU
  obtain ⟨v, hvV, hu⟩ := hVU
  have hUt_att : (U, singletonArg t) ∈ (generatedArgumentModel M s).attack p := by
    obtain ⟨u₀, hu₀⟩ := U.2
    rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
    refine ⟨u₀, hu₀, fun r hr ↦ ?_⟩
    have hr_eq : r = t := (mem_singletonArg_iff t r).mp hr
    rcases hu u₀ hu₀ with ⟨hvM, hu₀not⟩ | ⟨hvnot, hu₀M⟩
    · exact Or.inr ⟨hu₀not, hr_eq ▸ (hVt_iff v hvV).mp hvM⟩
    · exact Or.inl ⟨hu₀M, hr_eq ▸ fun htM ↦ hvnot ((hVt_iff v hvV).mpr htM)⟩
  have hUU_att : (U, U) ∈ (generatedArgumentModel M s).attack p :=
    (ArgumentKripkeModel.attackLe_iff.mp hUt) p U hUt_att
  exact (isIrrefl_generatedArgumentModel M s).not_mem_self p U hUU_att

/-- Any possible argument $U \le \{t\}$ in $\mathfrak{N}_g(\mathfrak{M}, s)$ is preorder-equivalent
to $\{t\}$, i.e., $\{t\} \le U$. -/
theorem singletonArg_attackLe_of_attackLe (M : EpistemicKripkeModel P I S) (s t : S)
    {U : NonemptySet S} (hUt : (generatedArgumentModel M s).attackLe U (singletonArg t)) :
    (generatedArgumentModel M s).attackLe (singletonArg t) U := by
  classical
  by_contra htU
  exact no_strictly_stronger_than_singleton M s t U ⟨hUt, htU⟩

/-- Existential form of preorder-minimality for singleton arguments $\{t\}$ in
$\mathfrak{N}_g(\mathfrak{M}, s)$. -/
theorem not_exists_strictly_stronger_than_singleton (M : EpistemicKripkeModel P I S) (s t : S) :
    ¬ ∃ U : NonemptySet S,
      (generatedArgumentModel M s).attackLe U (singletonArg t) ∧
        ¬ (generatedArgumentModel M s).attackLe (singletonArg t) U :=
  fun ⟨U, hU⟩ ↦ no_strictly_stronger_than_singleton M s t U hU

/-- Subset inclusion implies attack-power ordering in $\mathfrak{N}_g(\mathfrak{M}, s)$: if
$U \subseteq V$, then $U \le V$. -/
theorem attackLe_of_subset (M : EpistemicKripkeModel P I S) (s : S) {U V : NonemptySet S}
    (hUV : U.1 ⊆ V.1) :
    (generatedArgumentModel M s).attackLe U V :=
  generatedArgumentModel_attackLe_of_subset hUV

/-- If $t \in U$, then $\{t\} \le U$ under the attack-power preorder of
$\mathfrak{N}_g(\mathfrak{M}, s)$. -/
theorem singletonArg_attackLe_of_mem (M : EpistemicKripkeModel P I S) (s : S) {t : S}
    {U : NonemptySet S} (htU : t ∈ U.1) :
    (generatedArgumentModel M s).attackLe (singletonArg t) U :=
  attackLe_of_subset M s fun r hr ↦ (mem_singletonArg_iff t r).mp hr ▸ htU

/-- The principal filter $\tau(t) = \{U \in \mathbb{W} \mid \{t\} \le U\}$ generated by the
singleton argument $\{t\}$ in $\mathfrak{N}_g(\mathfrak{M}, s)$. -/
def principalFilterSet (M : EpistemicKripkeModel P I S) (s t : S) : Set (NonemptySet S) :=
  {U : NonemptySet S | (generatedArgumentModel M s).attackLe (singletonArg t) U}

/-- Definitional expansion of `principalFilterSet`. -/
lemma principalFilterSet_def (M : EpistemicKripkeModel P I S) (s t : S) :
    principalFilterSet M s t =
      {U : NonemptySet S | (generatedArgumentModel M s).attackLe (singletonArg t) U} :=
  rfl

/-- Membership characterization for `principalFilterSet`. -/
@[simp, grind =]
theorem mem_principalFilterSet_iff {M : EpistemicKripkeModel P I S} {s t : S}
    {U : NonemptySet S} :
    U ∈ principalFilterSet M s t ↔ (generatedArgumentModel M s).attackLe (singletonArg t) U :=
  Iff.rfl

/-- The singleton argument $\{t\}$ belongs to `principalFilterSet M s t`. -/
theorem singletonArg_mem_principalFilterSet (M : EpistemicKripkeModel P I S) (s t : S) :
    singletonArg t ∈ principalFilterSet M s t :=
  (generatedArgumentModel M s).attackLe_refl (singletonArg t)

/-- Any possible argument $U \in \mathbb{W}$ containing $t$ belongs to
`principalFilterSet M s t`. -/
theorem mem_principalFilterSet_of_mem (M : EpistemicKripkeModel P I S) (s : S) {t : S}
    {U : NonemptySet S} (htU : t ∈ U.1) :
    U ∈ principalFilterSet M s t :=
  singletonArg_attackLe_of_mem M s htU

/-- Whenever $\mathfrak{N}_g(\mathfrak{M}, s)$ is nontrivial, the principal filter
$\tau(t) = \{U \in \mathbb{W} \mid \{t\} \le U\}$ is an argument ultrafilter for every
$t \in S$. -/
theorem isArgUltrafilter_principalFilterSet (M : EpistemicKripkeModel P I S) (s : S)
    (hN : (generatedArgumentModel M s).IsNontrivial) (t : S) :
    (generatedArgumentModel M s).IsArgUltrafilter (principalFilterSet M s t) := by
  have hfilt : (generatedArgumentModel M s).IsArgFilter (principalFilterSet M s t) := by
    rw [ArgumentKripkeModel.isArgFilter_iff]
    exact ⟨⟨singletonArg t, singletonArg_mem_principalFilterSet M s t⟩,
      fun _ _ hu huv ↦ (generatedArgumentModel M s).attackLe_trans hu huv,
      fun _ hu _ hv ↦ ⟨singletonArg t, singletonArg_mem_principalFilterSet M s t, hu, hv⟩⟩
  have hprop : (generatedArgumentModel M s).IsProperArgFilter (principalFilterSet M s t) := by
    refine ArgumentKripkeModel.isProperArgFilter_iff.mpr ⟨hfilt, fun huniv ↦ ?_⟩
    obtain ⟨U, hU⟩ := ArgumentKripkeModel.isNontrivial_iff_exists.mp hN
    have hssub : U ⊂ Set.univ :=
      ⟨Set.subset_univ U, fun h ↦ hU.ne_univ (Set.Subset.antisymm (Set.subset_univ U) h)⟩
    exact hU.not_isArgFilter_of_ssubset (huniv ▸ hssub) (huniv ▸ hfilt)
  rw [ArgumentKripkeModel.isArgUltrafilter_iff]
  refine ⟨hprop, ?_⟩
  rintro ⟨V, hlt, hV⟩
  obtain ⟨U, hUV, hU_not⟩ := Set.exists_of_ssubset hlt
  have htV : singletonArg t ∈ V := hlt.1 (singletonArg_mem_principalFilterSet M s t)
  obtain ⟨W, _, hWU, hWt⟩ := hV.directed hUV htV
  have htW : (generatedArgumentModel M s).attackLe (singletonArg t) W :=
    singletonArg_attackLe_of_attackLe M s t hWt
  exact hU_not ((generatedArgumentModel M s).attackLe_trans htW hWU)

/-- The principal ultrafilter $\tau(t)$ of a world $t \in S$ in the doubly generated epistemic
Kripke model $\mathfrak{M}_{gg}(\mathfrak{M}, s)$. -/
def principalUltrafilter (M : EpistemicKripkeModel P I S) (s : S)
    (hN : (generatedArgumentModel M s).IsNontrivial) (t : S) :
    (generatedArgumentModel M s).UltrafilterSet :=
  ⟨principalFilterSet M s t, isArgUltrafilter_principalFilterSet M s hN t⟩

/-- Definitional expansion of `principalUltrafilter`. -/
lemma principalUltrafilter_def (M : EpistemicKripkeModel P I S) (s : S)
    (hN : (generatedArgumentModel M s).IsNontrivial) (t : S) :
    principalUltrafilter M s hN t =
      ⟨principalFilterSet M s t, isArgUltrafilter_principalFilterSet M s hN t⟩ :=
  rfl

/-- Coercion of `principalUltrafilter M s hN t` to `Set (NonemptySet S)` is
`principalFilterSet M s t`. -/
@[simp]
theorem coe_principalUltrafilter (M : EpistemicKripkeModel P I S) (s : S)
    (hN : (generatedArgumentModel M s).IsNontrivial) (t : S) :
    (principalUltrafilter M s hN t : Set (NonemptySet S)) = principalFilterSet M s t :=
  rfl

/-- Membership characterization for `principalUltrafilter M s hN t`. -/
@[grind =]
theorem mem_principalUltrafilter_iff {M : EpistemicKripkeModel P I S} {s : S}
    {hN : (generatedArgumentModel M s).IsNontrivial} {t : S} {U : NonemptySet S} :
    U ∈ (principalUltrafilter M s hN t).1 ↔
      (generatedArgumentModel M s).attackLe (singletonArg t) U :=
  Iff.rfl

/-! ### Atomic Valuation, Zig, and Zag Lemmas -/

/-- Under the normalization $\forall p \in P,\; s \in F(p)$, an argument $V$ does not attack
$\{s\}$ with respect to $p$ if and only if every world $r \in V$ satisfies $p$. -/
theorem not_mem_attack_singletonArg_iff (M : EpistemicKripkeModel P I S) {s : S}
    (hs : ∀ p : P, s ∈ M.val p) (p : P) (v : NonemptySet S) :
    (v, singletonArg s) ∉ (generatedArgumentModel M s).attack p ↔ ∀ r ∈ v.1, r ∈ M.val p := by
  classical
  refine ⟨fun hnot r hr ↦ by_contra fun hrnot ↦ hnot ?_, fun hall hatt ↦ ?_⟩
  · rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
    exact ⟨r, hr, fun x hx ↦ Or.inr ⟨hrnot, (mem_singletonArg_iff s x).mp hx ▸ hs p⟩⟩
  · rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at hatt
    obtain ⟨r, hr, hx⟩ := hatt
    rcases hx s ((mem_singletonArg_iff s s).mpr rfl) with ⟨_, hsnot⟩ | ⟨hrnot, _⟩
    · exact hsnot (hs p)
    · exact hrnot (hall r hr)

/-- Under the normalization $\forall p \in P,\; s \in F(p)$, atomic satisfaction
$\mathfrak{M}_{gg}(\mathfrak{M}, s), \mathbb{U} \models p$ holds if and only if there exists
$u \in \mathbb{U}$ such that every $v \in \mathbb{U}$ with $v \le u$ satisfies $v \subseteq F(p)$.
-/
theorem satisfies_iterated_atom_iff_exists_forall (M : EpistemicKripkeModel P I S) (s : S)
    (hs : ∀ p : P, s ∈ M.val p) (U : (generatedArgumentModel M s).UltrafilterSet) (p : P) :
    (iteratedEpistemicModel M s).Satisfies U (.atom p) ↔
      ∃ u ∈ U.1, ∀ v ∈ U.1, (generatedArgumentModel M s).attackLe v u →
        ∀ r ∈ v.1, r ∈ M.val p := by
  rw [EpistemicKripkeModel.satisfies_atom, iteratedEpistemicModel_val,
    mem_generatedEpistemicVal_iff]
  refine ⟨fun ⟨u, huU, hu⟩ ↦ ⟨u, huU, fun v hvU hvu ↦ ?_⟩,
    fun ⟨u, huU, hu⟩ ↦ ⟨u, huU, fun v hvU hvu ↦ ?_⟩⟩
  · exact (not_mem_attack_singletonArg_iff M hs p v).mp (hu v hvU hvu)
  · exact (not_mem_attack_singletonArg_iff M hs p v).mpr (hu v hvU hvu)

/-- If $t \in F(p)$ and $V \le \{t\}$ in $\mathfrak{N}_g(\mathfrak{M}, s)$, then every world in $V$
satisfies $p$. -/
theorem subset_val_of_attackLe_singletonArg (M : EpistemicKripkeModel P I S) (s : S) {t : S}
    {p : P} (ht : t ∈ M.val p) {V : NonemptySet S}
    (hVt : (generatedArgumentModel M s).attackLe V (singletonArg t)) :
    V.1 ⊆ M.val p := by
  classical
  intro r hr
  by_contra hrnot
  have hrt : (singletonArg r, singletonArg t) ∈ (generatedArgumentModel M s).attack p := by
    rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
    refine ⟨r, (mem_singletonArg_iff r r).mpr rfl, fun x hx ↦ ?_⟩
    exact Or.inr ⟨hrnot, (mem_singletonArg_iff t x).mp hx ▸ ht⟩
  have hrV : (singletonArg r, V) ∈ (generatedArgumentModel M s).attack p :=
    (ArgumentKripkeModel.attackLe_iff.mp hVt) p (singletonArg r) hrt
  rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at hrV
  obtain ⟨z, hz, hy⟩ := hrV
  have hz_eq : z = r := (mem_singletonArg_iff r z).mp hz
  rcases hy r hr with ⟨hzM, hrnot'⟩ | ⟨hznot, hrM⟩
  · exact hrnot' (hz_eq ▸ hzM)
  · exact hznot (hz_eq ▸ hrM)

/-- Under the normalization $\forall p \in P,\; s \in F(p)$, the principal ultrafilter $\tau(t)$
satisfies an atomic proposition $p$ in $\mathfrak{M}_{gg}(\mathfrak{M}, s)$ if and only if $t$
satisfies $p$ in $\mathfrak{M}$. -/
theorem satisfies_iterated_atom_iff (M : EpistemicKripkeModel P I S) (s : S)
    (hN : (generatedArgumentModel M s).IsNontrivial) (hs : ∀ p : P, s ∈ M.val p)
    (t : S) (p : P) :
    (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN t) (.atom p) ↔
      M.Satisfies t (.atom p) := by
  rw [satisfies_iterated_atom_iff_exists_forall M s hs, EpistemicKripkeModel.satisfies_atom]
  refine ⟨fun ⟨u, hu, hforall⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have htu : (generatedArgumentModel M s).attackLe (singletonArg t) u :=
      (mem_principalUltrafilter_iff).mp hu
    exact hforall (singletonArg t) (singletonArg_mem_principalFilterSet M s t) htu t
      ((mem_singletonArg_iff t t).mpr rfl)
  · refine ⟨singletonArg t, singletonArg_mem_principalFilterSet M s t, fun v _ hvt r hr ↦ ?_⟩
    exact subset_val_of_attackLe_singletonArg M s ht hvt hr

/-- Zig lemma: if $(s, t) \in E(i)$ in an $\mathbf{S5}$ model $\mathfrak{M}$, then
$(\tau(s), \tau(t)) \in E'(i)$ in $\mathfrak{M}_{gg}(\mathfrak{M}, s)$. -/
theorem rel_principalUltrafilter_of_rel (M : EpistemicKripkeModel P I S) (s : S) (hM : M.IsS5)
    (hN : (generatedArgumentModel M s).IsNontrivial) {t : S} {i : I}
    (hst : (s, t) ∈ M.rel i) :
    (principalUltrafilter M s hN s, principalUltrafilter M s hN t) ∈
      (iteratedEpistemicModel M s).rel i := by
  rw [iteratedEpistemicModel_rel, mem_generatedEpistemicRel_iff]
  ext U
  simp only [Set.mem_inter_iff, mem_principalUltrafilter_iff, generatedArgumentModel_avail,
    mem_epistemicAvail_iff]
  refine ⟨fun ⟨_, havail⟩ ↦ ⟨singletonArg_attackLe_of_mem M s (havail t hst), havail⟩,
    fun ⟨_, havail⟩ ↦ ⟨singletonArg_attackLe_of_mem M s (havail s (hM.refl i s)), havail⟩⟩

private theorem equivClassArg_mem_of_rel_principalUltrafilter (M : EpistemicKripkeModel P I S)
    (s : S) (hM : M.IsS5) (hN : (generatedArgumentModel M s).IsNontrivial) {i : I}
    {U : (generatedArgumentModel M s).UltrafilterSet}
    (hrel : (principalUltrafilter M s hN s, U) ∈ (iteratedEpistemicModel M s).rel i) :
    equivClassArg hM i s ∈ U.1 := by
  rw [iteratedEpistemicModel_rel, mem_generatedEpistemicRel_iff] at hrel
  have hs_mem : equivClassArg hM i s ∈ (principalUltrafilter M s hN s).1 :=
    mem_principalFilterSet_of_mem M s (M.mem_equivClass_self hM i s)
  have hav_mem : equivClassArg hM i s ∈ (generatedArgumentModel M s).avail i := by
    rw [generatedArgumentModel_avail]
    exact equivClassArg_mem_epistemicAvail hM i s
  have hinter : equivClassArg hM i s ∈ U.1 ∩ (generatedArgumentModel M s).avail i :=
    hrel ▸ ⟨hs_mem, hav_mem⟩
  exact hinter.1

/-- Zag lemma (positive part): if $(\tau(s), \mathbb{U}) \in E'(i)$ and
$\mathfrak{M}_{gg}(\mathfrak{M}, s), \mathbb{U} \models p$, then there exists $t \in S$ with
$(s, t) \in E(i)$ and $\mathfrak{M}, t \models p$. -/
theorem exists_rel_satisfies_atom_of_iterated (M : EpistemicKripkeModel P I S) (s : S)
    (hM : M.IsS5) (hN : (generatedArgumentModel M s).IsNontrivial)
    (hs : ∀ p : P, s ∈ M.val p) {i : I} (p : P)
    {U : (generatedArgumentModel M s).UltrafilterSet}
    (hrel : (principalUltrafilter M s hN s, U) ∈ (iteratedEpistemicModel M s).rel i)
    (hU : (iteratedEpistemicModel M s).Satisfies U (.atom p)) :
    ∃ t : S, (s, t) ∈ M.rel i ∧ M.Satisfies t (.atom p) := by
  classical
  have heqU : equivClassArg hM i s ∈ U.1 :=
    equivClassArg_mem_of_rel_principalUltrafilter M s hM hN hrel
  rw [satisfies_iterated_atom_iff_exists_forall M s hs U p] at hU
  obtain ⟨u, huU, hu⟩ := hU
  obtain ⟨w, hwU, hw_eq, hw_u⟩ := U.2.isArgFilter.directed heqU huU
  obtain ⟨r₀, hr₀⟩ := w.2
  have hr₀M : r₀ ∈ M.val p := hu w hwU hw_u r₀ hr₀
  have hww : (w, w) ∉ (generatedArgumentModel M s).attack p :=
    (isIrrefl_generatedArgumentModel M s).not_mem_self p w
  have hw_not_att : (w, equivClassArg hM i s) ∉ (generatedArgumentModel M s).attack p :=
    fun hatt ↦ hww ((ArgumentKripkeModel.attackLe_iff.mp hw_eq) p w hatt)
  by_contra! hall
  apply hw_not_att
  rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
  refine ⟨r₀, hr₀, fun t ht ↦ Or.inl ⟨hr₀M, ?_⟩⟩
  have hst : (s, t) ∈ M.rel i := (mem_equivClassArg_iff hM i s t).mp ht
  exact hall t hst

/-- Zag lemma (negative part): if $(\tau(s), \mathbb{U}) \in E'(i)$ and
$\mathfrak{M}_{gg}(\mathfrak{M}, s), \mathbb{U} \not\models p$, then there exists $t \in S$ with
$(s, t) \in E(i)$ and $\mathfrak{M}, t \not\models p$. -/
theorem exists_rel_not_satisfies_atom_of_iterated (M : EpistemicKripkeModel P I S) (s : S)
    (hM : M.IsS5) (hN : (generatedArgumentModel M s).IsNontrivial)
    (hs : ∀ p : P, s ∈ M.val p) {i : I} (p : P)
    {U : (generatedArgumentModel M s).UltrafilterSet}
    (hrel : (principalUltrafilter M s hN s, U) ∈ (iteratedEpistemicModel M s).rel i)
    (hU : ¬ (iteratedEpistemicModel M s).Satisfies U (.atom p)) :
    ∃ t : S, (s, t) ∈ M.rel i ∧ ¬ M.Satisfies t (.atom p) := by
  classical
  have heqU : equivClassArg hM i s ∈ U.1 :=
    equivClassArg_mem_of_rel_principalUltrafilter M s hM hN hrel
  rw [satisfies_iterated_atom_iff_exists_forall M s hs U p] at hU
  push Not at hU
  obtain ⟨v, _, hv_eq, r₀, hr₀, hr₀not⟩ := hU (equivClassArg hM i s) heqU
  have hvv : (v, v) ∉ (generatedArgumentModel M s).attack p :=
    (isIrrefl_generatedArgumentModel M s).not_mem_self p v
  have hv_not_att : (v, equivClassArg hM i s) ∉ (generatedArgumentModel M s).attack p :=
    fun hatt ↦ hvv ((ArgumentKripkeModel.attackLe_iff.mp hv_eq) p v hatt)
  by_contra! hall
  apply hv_not_att
  rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff]
  refine ⟨r₀, hr₀, fun t ht ↦ Or.inr ⟨hr₀not, ?_⟩⟩
  have hst : (s, t) ∈ M.rel i := (mem_equivClassArg_iff hM i s t).mp ht
  exact hall t hst

/-- Combined Zag lemma for $\mathfrak{M}_{gg}(\mathfrak{M}, s)$: for any ultrafilter
$\mathbb{U}$ accessible from $\tau(s)$ along $E'(i)$ and any proposition $p \in P$, both
satisfaction and refutation of $p$ at $\mathbb{U}$ lift to an $E(i)$-accessible world $t \in S$.
-/
theorem lemma_zag (M : EpistemicKripkeModel P I S) (s : S) (hM : M.IsS5)
    (hN : (generatedArgumentModel M s).IsNontrivial) (hs : ∀ p : P, s ∈ M.val p)
    {i : I} (p : P) {U : (generatedArgumentModel M s).UltrafilterSet}
    (hrel : (principalUltrafilter M s hN s, U) ∈ (iteratedEpistemicModel M s).rel i) :
    ((iteratedEpistemicModel M s).Satisfies U (.atom p) →
        ∃ t : S, (s, t) ∈ M.rel i ∧ M.Satisfies t (.atom p)) ∧
      (¬ (iteratedEpistemicModel M s).Satisfies U (.atom p) →
        ∃ t : S, (s, t) ∈ M.rel i ∧ ¬ M.Satisfies t (.atom p)) :=
  ⟨exists_rel_satisfies_atom_of_iterated M s hM hN hs p hrel,
    exists_rel_not_satisfies_atom_of_iterated M s hM hN hs p hrel⟩

/-! ### Duality Theorem -/

/-- **Duality Theorem**: for an $\mathbf{S5}$ epistemic Kripke model $\mathfrak{M} = (S, E, F)$
and world $s \in S$ such that $\mathfrak{N}_g(\mathfrak{M}, s)$ is nontrivial and
$\forall p \in P,\; s \in F(p)$, every epistemic formula $\varphi$ in the atom-literal modal
fragment (`EpistemicFormula.IsAtomLiteralModal`) satisfies
$\mathfrak{M}, s \models \varphi \iff \mathfrak{M}_{gg}(\mathfrak{M}, s), \tau(s) \models \varphi$.
-/
theorem duality_atomLiteralModal (M : EpistemicKripkeModel P I S) (s : S) (hM : M.IsS5)
    (hN : (generatedArgumentModel M s).IsNontrivial) (hs : ∀ p : P, s ∈ M.val p)
    (φ : EpistemicFormula P I) (hφ : φ.IsAtomLiteralModal) :
    M.Satisfies s φ ↔
      (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s) φ := by
  classical
  induction φ with
  | atom p =>
    exact (satisfies_iterated_atom_iff M s hN hs s p).symm
  | neg ψ ih =>
    rw [EpistemicFormula.isAtomLiteralModal_neg] at hφ
    rw [EpistemicKripkeModel.satisfies_neg, EpistemicKripkeModel.satisfies_neg, ih hφ]
  | and ψ χ ihψ ihχ =>
    rw [EpistemicFormula.isAtomLiteralModal_and] at hφ
    rw [EpistemicKripkeModel.satisfies_and, EpistemicKripkeModel.satisfies_and,
      ihψ hφ.1, ihχ hφ.2]
  | know i ψ ih =>
    rcases (EpistemicFormula.isAtomLiteralModal_know i ψ).mp hφ with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [EpistemicKripkeModel.satisfies_know, EpistemicKripkeModel.satisfies_know]
      refine ⟨fun h U hrel ↦ by_contra fun hnot ↦ ?_, fun h t hst ↦ ?_⟩
      · obtain ⟨t, hst, htnot⟩ := exists_rel_not_satisfies_atom_of_iterated M s hM hN hs p hrel hnot
        exact htnot (h t hst)
      · have hrel := rel_principalUltrafilter_of_rel M s hM hN hst
        exact (satisfies_iterated_atom_iff M s hN hs t p).mp (h _ hrel)
    · rw [EpistemicKripkeModel.satisfies_know, EpistemicKripkeModel.satisfies_know]
      refine ⟨fun h U hrel hU ↦ ?_, fun h t hst ht ↦ ?_⟩
      · obtain ⟨t, hst, ht⟩ := exists_rel_satisfies_atom_of_iterated M s hM hN hs p hrel hU
        exact h t hst ht
      · have hrel := rel_principalUltrafilter_of_rel M s hM hN hst
        exact h _ hrel ((satisfies_iterated_atom_iff M s hN hs t p).mpr ht)

/-- Specialization of `duality_atomLiteralModal` to atomic knowledge $\mathcal{K}_i p$. -/
theorem duality_know_atom (M : EpistemicKripkeModel P I S) (s : S) (hM : M.IsS5)
    (hN : (generatedArgumentModel M s).IsNontrivial) (hs : ∀ p : P, s ∈ M.val p)
    (i : I) (p : P) :
    M.Satisfies s (.know i (.atom p)) ↔
      (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
        (.know i (.atom p)) :=
  duality_atomLiteralModal M s hM hN hs (.know i (.atom p))
    (EpistemicFormula.isAtomLiteralModal_know_atom i p)

/-- Specialization of `duality_atomLiteralModal` to negated-atom knowledge
$\mathcal{K}_i \neg p$. -/
theorem duality_know_neg_atom (M : EpistemicKripkeModel P I S) (s : S) (hM : M.IsS5)
    (hN : (generatedArgumentModel M s).IsNontrivial) (hs : ∀ p : P, s ∈ M.val p)
    (i : I) (p : P) :
    M.Satisfies s (.know i (.neg (.atom p))) ↔
      (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
        (.know i (.neg (.atom p))) :=
  duality_atomLiteralModal M s hM hN hs (.know i (.neg (.atom p)))
    (EpistemicFormula.isAtomLiteralModal_know_neg_atom i p)

end Duality

/-! ### Non-Vacuity and Sharpness Benchmarks -/

private def fin4DualityModel (relTrue : SetRel (Fin 4) (Fin 4))
    (valFalse valTrue : Set (Fin 4)) : EpistemicKripkeModel Bool Bool (Fin 4) where
  rel
    | false => {(x, y) : Fin 4 × Fin 4 | (x.1 < 2) ↔ (y.1 < 2)}
    | true => relTrue
  val
    | false => valFalse
    | true => valTrue

private theorem fin4DualityModel_rel_false (relTrue : SetRel (Fin 4) (Fin 4))
    (valFalse valTrue : Set (Fin 4)) {x y : Fin 4} :
    (x, y) ∈ (fin4DualityModel relTrue valFalse valTrue).rel false ↔
      ((x.1 < 2) ↔ (y.1 < 2)) :=
  Iff.rfl

private theorem fin4DualityModel_rel_true (relTrue : SetRel (Fin 4) (Fin 4))
    (valFalse valTrue : Set (Fin 4)) :
    (fin4DualityModel relTrue valFalse valTrue).rel true = relTrue :=
  rfl

private theorem fin4DualityModel_val_false (relTrue : SetRel (Fin 4) (Fin 4))
    (valFalse valTrue : Set (Fin 4)) :
    (fin4DualityModel relTrue valFalse valTrue).val false = valFalse :=
  rfl

private theorem fin4DualityModel_val_true (relTrue : SetRel (Fin 4) (Fin 4))
    (valFalse valTrue : Set (Fin 4)) :
    (fin4DualityModel relTrue valFalse valTrue).val true = valTrue :=
  rfl

private theorem fin4DualityModel_isS5 (relTrue : SetRel (Fin 4) (Fin 4))
    (hrefl : ∀ x : Fin 4, (x, x) ∈ relTrue)
    (hsymm : ∀ {x y : Fin 4}, (x, y) ∈ relTrue → (y, x) ∈ relTrue)
    (htrans : ∀ {x y z : Fin 4}, (x, y) ∈ relTrue → (y, z) ∈ relTrue → (x, z) ∈ relTrue)
    (valFalse valTrue : Set (Fin 4)) :
    (fin4DualityModel relTrue valFalse valTrue).IsS5 := by
  intro i
  cases i with
  | false => exact ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  | true => exact ⟨hrefl, fun h ↦ hsymm h, fun h₁ h₂ ↦ htrans h₁ h₂⟩

private theorem fin4DualityModel_zero_mem_val (relTrue : SetRel (Fin 4) (Fin 4))
    {valFalse valTrue : Set (Fin 4)} (h0f : (0 : Fin 4) ∈ valFalse)
    (h0t : (0 : Fin 4) ∈ valTrue) (p : Bool) :
    (0 : Fin 4) ∈ (fin4DualityModel relTrue valFalse valTrue).val p := by
  cases p
  · exact h0f
  · exact h0t

private theorem fin4DualityModel_isNontrivial (relTrue : SetRel (Fin 4) (Fin 4))
    {valFalse valTrue : Set (Fin 4)} (t₁ t₂ : Fin 4)
    (ht₁ : t₁ ∈ valFalse) (ht₂ : t₂ ∉ valFalse) :
    (generatedArgumentModel (fin4DualityModel relTrue valFalse valTrue) 0).IsNontrivial :=
  isNontrivial_generatedArgumentModel_of_exists_ne_val 0 (p := false) (t₁ := t₁) (t₂ := t₂)
    ht₁ ht₂

/-- Concrete 4-world, 2-agent, 2-proposition intended-domain witness where `M.IsS5`,
`(generatedArgumentModel M s).IsNontrivial`, and `∀ p, s ∈ M.val p` hold jointly and
non-trivially, verifying `duality_atomLiteralModal` on nontrivial modal formulas. -/
theorem exists_duality_witness :
    ∃ (M : EpistemicKripkeModel Bool Bool (Fin 4)) (s : Fin 4)
      (hN : (generatedArgumentModel M s).IsNontrivial),
      M.IsS5 ∧
        (∀ p : Bool, s ∈ M.val p) ∧
        (M.Satisfies s ((EpistemicFormula.know false (.atom false)).and
            (.know true (.atom true))) ∧
          (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
            ((EpistemicFormula.know false (.atom false)).and (.know true (.atom true)))) ∧
        (¬ M.Satisfies s (EpistemicFormula.know false (.atom true)) ∧
          ¬ (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
            (EpistemicFormula.know false (.atom true))) ∧
        (¬ M.Satisfies s (EpistemicFormula.know false (.neg (.atom false))) ∧
          ¬ (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
            (EpistemicFormula.know false (.neg (.atom false)))) := by
  let relT : SetRel (Fin 4) (Fin 4) := {(x, y) : Fin 4 × Fin 4 | x.1 % 2 = y.1 % 2}
  let valF : Set (Fin 4) := {x : Fin 4 | x.1 < 2}
  let valT : Set (Fin 4) := {x : Fin 4 | x.1 % 2 = 0}
  let M := fin4DualityModel relT valF valT
  have hM : M.IsS5 :=
    fin4DualityModel_isS5 relT (fun _ ↦ rfl) (fun h ↦ h.symm) (fun h₁ h₂ ↦ h₁.trans h₂) valF valT
  have hN : (generatedArgumentModel M 0).IsNontrivial :=
    fin4DualityModel_isNontrivial relT 0 2 (by decide) (by decide)
  have hs : ∀ p : Bool, (0 : Fin 4) ∈ M.val p :=
    fin4DualityModel_zero_mem_val relT (by decide) (by decide)
  have h1 : M.Satisfies 0 ((EpistemicFormula.know false (.atom false)).and
      (.know true (.atom true))) := by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [fin4DualityModel_rel_false] at ht
      rw [EpistemicKripkeModel.satisfies_atom, fin4DualityModel_val_false]
      exact ht.mp (by decide)
    · rw [fin4DualityModel_rel_true] at ht
      rw [EpistemicKripkeModel.satisfies_atom, fin4DualityModel_val_true]
      exact ht.symm
  have h2 : ¬ M.Satisfies 0 (EpistemicFormula.know false (.atom true)) := by
    intro h
    have h1_val : M.Satisfies 1 (.atom true) :=
      h 1 ((fin4DualityModel_rel_false _ _ _).mpr (by decide))
    rw [EpistemicKripkeModel.satisfies_atom, fin4DualityModel_val_true] at h1_val
    change 1 % 2 = 0 at h1_val
    omega
  have h3 : ¬ M.Satisfies 0 (EpistemicFormula.know false (.neg (.atom false))) := by
    intro h
    have h0_val : M.Satisfies 0 (.atom false) := by
      rw [EpistemicKripkeModel.satisfies_atom, fin4DualityModel_val_false]
      decide
    exact h 0 ((fin4DualityModel_rel_false _ _ _).mpr (by decide)) h0_val
  have hφ1 : ((EpistemicFormula.know false (.atom false)).and
      (.know true (.atom true))).IsAtomLiteralModal :=
    ⟨EpistemicFormula.isAtomLiteralModal_know_atom false false,
      EpistemicFormula.isAtomLiteralModal_know_atom true true⟩
  refine ⟨M, 0, hN, hM, hs,
    ⟨h1, (duality_atomLiteralModal M 0 hM hN hs _ hφ1).mp h1⟩,
    ⟨h2, fun h ↦ h2 ((duality_know_atom M 0 hM hN hs false true).mpr h)⟩,
    ⟨h3, fun h ↦ h3 ((duality_know_neg_atom M 0 hM hN hs false false).mpr h)⟩⟩

/-- Concrete 4-world sharpness counterexample showing that the atom-literal modal restriction
`EpistemicFormula.IsAtomLiteralModal` cannot be dropped: for the nested epistemic formula
$\mathcal{K}_a \mathcal{K}_b p$, the original model $\mathfrak{M}$ and the doubly generated
model $\mathfrak{M}_{gg}(\mathfrak{M}, s)$ disagree at $s$ and $\tau(s)$. -/
theorem exists_not_duality_nested_know :
    ∃ (M : EpistemicKripkeModel Bool Bool (Fin 4)) (s : Fin 4)
      (hN : (generatedArgumentModel M s).IsNontrivial),
      M.IsS5 ∧
        (∀ p : Bool, s ∈ M.val p) ∧
        ¬ (EpistemicFormula.know false (.know true (.atom false))).IsAtomLiteralModal ∧
        ¬ M.Satisfies s (.know false (.know true (.atom false))) ∧
        (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
          (.know false (.know true (.atom false))) := by
  let relT : SetRel (Fin 4) (Fin 4) :=
    {(x, y) : Fin 4 × Fin 4 | x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)}
  let valF : Set (Fin 4) := {x : Fin 4 | x.1 < 2}
  let valT : Set (Fin 4) := {x : Fin 4 | x.1 < 3}
  let M := fin4DualityModel relT valF valT
  have hM : M.IsS5 := by
    refine fin4DualityModel_isS5 relT (fun _ ↦ Or.inl rfl) (fun h ↦ ?_) (fun h₁ h₂ ↦ ?_) valF valT
    · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases h₁ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with rfl | ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h21, h22⟩)
      · exact Or.inr (Or.inr ⟨h21, h22⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd h21 (by decide)
      · exact Or.inl h22.symm
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl h22.symm
      · exact absurd h21 (by decide)
  have hN : (generatedArgumentModel M 0).IsNontrivial :=
    fin4DualityModel_isNontrivial relT 0 2 (by decide) (by decide)
  have hs : ∀ p : Bool, (0 : Fin 4) ∈ M.val p :=
    fin4DualityModel_zero_mem_val relT (by decide) (by decide)
  have hnot_frag :
      ¬ (EpistemicFormula.know false (.know true (.atom false))).IsAtomLiteralModal := by
    rw [EpistemicFormula.isAtomLiteralModal_know]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  have hM_not : ¬ M.Satisfies 0 (.know false (.know true (.atom false))) := by
    intro h
    have h1 : M.Satisfies 1 (.know true (.atom false)) :=
      h 1 ((fin4DualityModel_rel_false _ _ _).mpr (by decide))
    have h2 : M.Satisfies 2 (.atom false) :=
      h1 2 ((fin4DualityModel_rel_true _ _ _).symm ▸ Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [EpistemicKripkeModel.satisfies_atom, fin4DualityModel_val_false] at h2
    have h2_val : (2 : Fin 4).1 < 2 := h2
    omega
  have hMgg : (iteratedEpistemicModel M 0).Satisfies (principalUltrafilter M 0 hN 0)
      (.know false (.know true (.atom false))) := by
    rw [EpistemicKripkeModel.satisfies_know]
    intro U hrelU
    rw [EpistemicKripkeModel.satisfies_know]
    intro V hrelV
    let Ea : NonemptySet (Fin 4) := equivClassArg hM false 0
    let A : NonemptySet (Fin 4) := singletonArg 0
    have hEa_tau : Ea ∈ (principalUltrafilter M 0 hN 0).1 :=
      mem_principalFilterSet_of_mem M 0 (M.mem_equivClass_self hM false 0)
    have hEa_av : Ea ∈ (generatedArgumentModel M 0).avail false := by
      rw [generatedArgumentModel_avail]
      exact equivClassArg_mem_epistemicAvail hM false 0
    have hEa_U : Ea ∈ U.1 := by
      rw [iteratedEpistemicModel_rel, mem_generatedEpistemicRel_iff] at hrelU
      exact (hrelU ▸ ⟨hEa_tau, hEa_av⟩ : Ea ∈ U.1 ∩ (generatedArgumentModel M 0).avail false).1
    have hEa_le_A : (generatedArgumentModel M 0).attackLe Ea A := by
      rw [ArgumentKripkeModel.attackLe_iff]
      intro q Z hZA
      rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at hZA ⊢
      obtain ⟨z, hzZ, hr⟩ := hZA
      have hznot : z ∉ M.val q := by
        rcases hr 0 ((mem_singletonArg_iff 0 0).mpr rfl) with ⟨_, h0⟩ | ⟨hz, _⟩
        · exact absurd (hs q) h0
        · exact hz
      refine ⟨z, hzZ, fun x hx ↦ Or.inr ⟨hznot, ?_⟩⟩
      have hx0 : (0, x) ∈ M.rel false := (mem_equivClassArg_iff hM false 0 x).mp hx
      rw [fin4DualityModel_rel_false] at hx0
      cases q
      · rw [fin4DualityModel_val_false]
        change x.1 < 2
        have h0lt : (0 : Fin 4).1 < 2 := by decide
        have hxlt : x.1 < 2 := hx0.mp h0lt
        exact hxlt
      · rw [fin4DualityModel_val_true]
        change x.1 < 3
        have h0lt : (0 : Fin 4).1 < 2 := by decide
        have hxlt : x.1 < 2 := hx0.mp h0lt
        omega
    have hA_U : A ∈ U.1 := U.2.isArgFilter.mem_of_attackLe hEa_U hEa_le_A
    have hA_av : A ∈ (generatedArgumentModel M 0).avail true := by
      rw [generatedArgumentModel_avail, mem_epistemicAvail_iff]
      intro t ht
      rw [fin4DualityModel_rel_true] at ht
      rcases ht with rfl | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact (mem_singletonArg_iff 0 0).mpr rfl
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    have hA_V : A ∈ V.1 := by
      rw [iteratedEpistemicModel_rel, mem_generatedEpistemicRel_iff] at hrelV
      exact (hrelV ▸ ⟨hA_U, hA_av⟩ : A ∈ V.1 ∩ (generatedArgumentModel M 0).avail true).1
    rw [satisfies_iterated_atom_iff_exists_forall M 0 hs V false]
    refine ⟨A, hA_V, fun v _ hvA r hr ↦ ?_⟩
    exact subset_val_of_attackLe_singletonArg M 0 (hs false) hvA hr
  exact ⟨M, 0, hN, hM, hs, hnot_frag, hM_not, hMgg⟩

/-- Concrete 4-world sharpness counterexample showing that the atom-literal modal restriction
`EpistemicFormula.IsAtomLiteralModal` cannot be dropped for non-atomic propositional bodies: for
the modal implication formula $\mathcal{K}_a (p \to q)$, the original model $\mathfrak{M}$ and
the doubly generated model $\mathfrak{M}_{gg}(\mathfrak{M}, s)$ disagree at $s$ and $\tau(s)$.
-/
theorem exists_not_duality_imp_know :
    ∃ (M : EpistemicKripkeModel Bool Bool (Fin 4)) (s : Fin 4)
      (hN : (generatedArgumentModel M s).IsNontrivial),
      M.IsS5 ∧
        (∀ p : Bool, s ∈ M.val p) ∧
        ¬ (EpistemicFormula.know false (.imp (.atom false) (.atom true))).IsAtomLiteralModal ∧
        M.Satisfies s (.know false (.imp (.atom false) (.atom true))) ∧
        ¬ (iteratedEpistemicModel M s).Satisfies (principalUltrafilter M s hN s)
          (.know false (.imp (.atom false) (.atom true))) := by
  let relT : SetRel (Fin 4) (Fin 4) := {(x, y) : Fin 4 × Fin 4 | x = y}
  let valF : Set (Fin 4) := {x : Fin 4 | x.1 = 0 ∨ x.1 = 2}
  let valT : Set (Fin 4) := {x : Fin 4 | x.1 = 0 ∨ x.1 = 3}
  let M := fin4DualityModel relT valF valT
  have hM : M.IsS5 :=
    fin4DualityModel_isS5 relT (fun _ ↦ rfl) (fun h ↦ h.symm) (fun h₁ h₂ ↦ h₁.trans h₂) valF valT
  have hN : (generatedArgumentModel M 0).IsNontrivial :=
    fin4DualityModel_isNontrivial relT 0 1 (Or.inl rfl) (by decide)
  have hs : ∀ p : Bool, (0 : Fin 4) ∈ M.val p :=
    fin4DualityModel_zero_mem_val relT (Or.inl rfl) (Or.inl rfl)
  have hnot_frag :
      ¬ (EpistemicFormula.know false (.imp (.atom false) (.atom true))).IsAtomLiteralModal := by
    rw [EpistemicFormula.isAtomLiteralModal_know]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  have hM_sat : M.Satisfies 0 (.know false (.imp (.atom false) (.atom true))) := by
    rw [EpistemicKripkeModel.satisfies_know]
    intro t ht
    rw [fin4DualityModel_rel_false] at ht
    rw [EpistemicKripkeModel.satisfies_imp, EpistemicKripkeModel.satisfies_atom,
      EpistemicKripkeModel.satisfies_atom, fin4DualityModel_val_false, fin4DualityModel_val_true]
    intro htf
    have ht2 : t.1 < 2 := ht.mp (by decide)
    change t.1 = 0 ∨ t.1 = 2 at htf
    have ht0 : t.1 = 0 := by omega
    exact Or.inl ht0
  have hrel02 :
      (principalUltrafilter M 0 hN 0, principalUltrafilter M 0 hN 2) ∈
        (iteratedEpistemicModel M 0).rel false := by
    rw [iteratedEpistemicModel_rel, mem_generatedEpistemicRel_iff]
    ext V
    simp only [Set.mem_inter_iff, mem_principalUltrafilter_iff, generatedArgumentModel_avail,
      mem_epistemicAvail_iff]
    have h0_rel : (0, (0 : Fin 4)) ∈ M.rel false :=
      (fin4DualityModel_rel_false _ _ _).mpr (by decide)
    have h1_rel : (0, (1 : Fin 4)) ∈ M.rel false :=
      (fin4DualityModel_rel_false _ _ _).mpr (by decide)
    refine ⟨fun ⟨_, havail⟩ ↦ ⟨?_, havail⟩,
      fun ⟨_, havail⟩ ↦ ⟨singletonArg_attackLe_of_mem M 0 (havail 0 h0_rel), havail⟩⟩
    have h0V : (0 : Fin 4) ∈ V.1 := havail 0 h0_rel
    have h1V : (1 : Fin 4) ∈ V.1 := havail 1 h1_rel
    rw [ArgumentKripkeModel.attackLe_iff]
    intro p Z hZV
    exfalso
    rw [generatedArgumentModel_attack, mem_mediumAttackRel_iff] at hZV
    obtain ⟨z, _, hr⟩ := hZV
    have hr0 := hr 0 h0V
    have hr1 := hr 1 h1V
    cases p with
    | false =>
      rw [fin4DualityModel_val_false] at hr0 hr1
      have h0_in : (0 : Fin 4) ∈ valF := Or.inl rfl
      have h1_not : (1 : Fin 4) ∉ valF := by decide
      rcases hr0 with ⟨_, h0⟩ | ⟨hznot, _⟩
      · exact h0 h0_in
      · rcases hr1 with ⟨hz, _⟩ | ⟨_, h1⟩
        · exact hznot hz
        · exact h1_not h1
    | true =>
      rw [fin4DualityModel_val_true] at hr0 hr1
      have h0_in : (0 : Fin 4) ∈ valT := Or.inl rfl
      have h1_not : (1 : Fin 4) ∉ valT := by decide
      rcases hr0 with ⟨_, h0⟩ | ⟨hznot, _⟩
      · exact h0 h0_in
      · rcases hr1 with ⟨hz, _⟩ | ⟨_, h1⟩
        · exact hznot hz
        · exact h1_not h1
  have hMgg_not :
      ¬ (iteratedEpistemicModel M 0).Satisfies (principalUltrafilter M 0 hN 0)
        (.know false (.imp (.atom false) (.atom true))) := by
    intro h
    have h2_imp :
        (iteratedEpistemicModel M 0).Satisfies (principalUltrafilter M 0 hN 2)
          (.imp (.atom false) (.atom true)) :=
      h (principalUltrafilter M 0 hN 2) hrel02
    rw [EpistemicKripkeModel.satisfies_imp,
      satisfies_iterated_atom_iff M 0 hN hs 2 false,
      satisfies_iterated_atom_iff M 0 hN hs 2 true,
      EpistemicKripkeModel.satisfies_atom, EpistemicKripkeModel.satisfies_atom,
      fin4DualityModel_val_false, fin4DualityModel_val_true] at h2_imp
    have h2t : (2 : Fin 4) ∈ valT := h2_imp (Or.inr rfl)
    change (2 : Fin 4).1 = 0 ∨ (2 : Fin 4).1 = 3 at h2t
    omega
  exact ⟨M, 0, hN, hM, hs, hnot_frag, hM_sat, hMgg_not⟩

end Papers.arxiv_2209_13082
