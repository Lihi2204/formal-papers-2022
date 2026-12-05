module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Completeness
public import Papers.arxiv_2210_09630.Soundness

import Papers.arxiv_2210_09630.FairTableau

/-!
# Two-Dimensional Hybrid Product Logic: Source-Divergence Counterexamples

This module formalizes concrete counterexamples to the model-theoretic, similarity, canonical
model, saturation, and decreasingness divergences in Nishimura's paper on two-dimensional hybrid
product logic (`main.tex`), while the $\mathbf{TAB}+Dec$
incompleteness separation and the `fairTableau` non-vacuity checks live in
`Papers/arxiv-2210.09630/TabDecIncompleteness.lean` and
`Papers/arxiv-2210.09630/NonVacuity.lean`:
- Failure of universal single-step child faithfulness
  (`HplFormula.exists_step_negAnd_unfaithful_child`, refuting the literal statement of
  `Lemma 4.2`, `\label{lemsound}`).
- Non-equivalence of unrestricted branch similarity `branchSim1` and `branchSim2` on open
  saturated HPL branches (`HplFormula.exists_open_saturated_hpl_branchSim1_not_equivalence`,
  `HplFormula.exists_open_saturated_hpl_branchSim2_not_equivalence`, refuting `Lemma 5.7`,
  `\label{lemsim}`).
- Gaps in the printed canonical model $\mathfrak{M}^\Theta$: out-of-domain valuations
  $V^\Theta(j)$ for non-branch nominals and non-preservation of direct urfather accessibility
  formulas in `canonR1` and `canonR2Hpl`
  (`HplFormula.exists_open_saturated_hpl_urfather_out_of_canonW`,
  `HplFormula.exists_open_saturated_hpl_canonR1_witness_gap`,
  `HplFormula.exists_open_saturated_hpl_canonR2Hpl_witness_gap`, refuting `Definition 5.12` and
  `Lemma 5.13`, `\label{lemmodelexist}`).
- Necessity of saturation in HdPL model existence
  (`HplFormula.exists_open_nonsaturated_hdpl_model_existence_counterexample`, refuting the
  literal statement of `Lemma 6.9`, `\label{lemmodelexistd}`, under `Definition 6.8`).
- Sharpness of the decreasing-frame characterization for `axDec a b` when `a = b`
  (`HplFormula.not_forall_isDecreasing_iff_dFrameValid_axDec`, `\label{propdec}`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2210.09630»`:
- `HplFormula.exists_step_negAnd_unfaithful_child`: `Step.negAnd` false-branch counterexample.
- `HplFormula.exists_open_saturated_hpl_branchSim1_not_equivalence`,
  `HplFormula.exists_open_saturated_hpl_branchSim2_not_equivalence`: non-equivalence of
  `branchSim1` and `branchSim2`.
- `HplFormula.exists_open_saturated_hpl_urfather_out_of_canonW`,
  `HplFormula.exists_open_saturated_hpl_canonR1_witness_gap`,
  `HplFormula.exists_open_saturated_hpl_canonR2Hpl_witness_gap`: printed `M^Θ` gaps.
- `HplFormula.exists_open_nonsaturated_hdpl_model_existence_counterexample`: missing saturation
  counterexample for HdPL model existence.
- `HplFormula.not_forall_isDecreasing_iff_dFrameValid_axDec`: unguarded `AxDec` refutation.

## Source correspondence

- `main.tex` (`Lemma 4.2`, `\label{lemsound}`, lines 429--432):
  `HplFormula.exists_step_negAnd_unfaithful_child`.
- `main.tex` (`Lemma 5.7`, `\label{lemsim}`, lines 608--611):
  `HplFormula.exists_open_saturated_hpl_branchSim1_not_equivalence`,
  `HplFormula.exists_open_saturated_hpl_branchSim2_not_equivalence`.
- `main.tex` (`Definition 5.12`, `Lemma 5.13`,
  `\label{lemmodelexist}`, lines 680--725):
  `HplFormula.exists_open_saturated_hpl_urfather_out_of_canonW`,
  `HplFormula.exists_open_saturated_hpl_canonR1_witness_gap`,
  `HplFormula.exists_open_saturated_hpl_canonR2Hpl_witness_gap`.
- `main.tex` (`Definition 6.8`, `Lemma 6.9`,
  `\label{lemmodelexistd}`, lines 909--936):
  `HplFormula.exists_open_nonsaturated_hdpl_model_existence_counterexample`.
- `main.tex` (`Proposition 6.13`, `\label{propdec}`, lines 975--981):
  `HplFormula.not_forall_isDecreasing_iff_dFrameValid_axDec`.

## Formalization notes

All model-theoretic, similarity, canonical-model, saturation, and decreasingness divergences
(`Lemma 4.2`, `Lemma 5.7`, `Definition 5.12` / `Lemma 5.13`, `Definition 6.8` / `Lemma 6.9`, and
`Proposition 6.13`) in `main.tex` are refuted in this file.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section Helpers

private lemma chainTableau_none_append {P : Type u} {N₁ : Type v} {N₂ : Type w} :
    ∀ (nodes : List (TableauNode P N₁ N₂)) (p : List Bool) (b : Bool),
      chainTableau nodes p = none → chainTableau nodes (p ++ [b]) = none
  | [], _, _, _ => rfl
  | _ :: tl, p, b, hp => by
    cases p with
    | nil => simp at hp
    | cons hd q => cases hd <;> [simpa using chainTableau_none_append tl q b hp; rfl]

private lemma chainTableau_steps {P : Type u} {N₁ : Type v} {N₂ : Type w} {c : HybridCalculus} :
    ∀ (nodes : List (TableauNode P N₁ N₂)),
      List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes →
      ∀ p nd, chainTableau nodes p = some nd →
        (chainTableau nodes (p ++ [false]) = none ∧ chainTableau nodes (p ++ [true]) = none) ∨
        (¬ IsClosedEntries nd.entries ∧
          ((∃ nd₁, Step c nd [nd₁] ∧ chainTableau nodes (p ++ [false]) = some nd₁ ∧
              chainTableau nodes (p ++ [true]) = none) ∨
           (∃ ndL ndR, Step c nd [ndL, ndR] ∧ chainTableau nodes (p ++ [false]) = some ndL ∧
             chainTableau nodes (p ++ [true]) = some ndR)))
  | [], _, _, _, hp => by simp at hp
  | [_], _, p, _, hp => by
    cases p with
    | nil =>
      simp only [chainTableau_cons_nil, Option.some.injEq] at hp; subst hp; exact Or.inl ⟨rfl, rfl⟩
    | cons b _ => cases b <;> simp at hp
  | _ :: nd₁ :: tl, hchain, p, nd, hp => by
    cases p with
    | nil =>
      simp only [chainTableau_cons_nil, Option.some.injEq] at hp; subst hp
      rw [List.isChain_cons_cons] at hchain
      exact Or.inr ⟨hchain.1.1, Or.inl ⟨nd₁, hchain.1.2, rfl, rfl⟩⟩
    | cons b q =>
      cases b
      · rw [List.isChain_cons_cons] at hchain
        exact chainTableau_steps (nd₁ :: tl) hchain.2 q nd hp
      · simp at hp

private lemma chainTableau_isDerivationTableau {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {c : HybridCalculus} {r : HplFormula P N₁ N₂} (nodes : List (TableauNode P N₁ N₂))
    (hhead : nodes.head? = some ⟨[⟨r, false⟩], [], []⟩)
    (hchain : List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes) :
    IsDerivationTableau c r (chainTableau nodes) := by
  cases nodes with
  | nil => simp at hhead
  | cons nd₀ tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact (isDerivationTableau_def c r (chainTableau (nd₀ :: tl))).mpr
      ⟨by simp [hhead], chainTableau_none_append (nd₀ :: tl),
        chainTableau_steps (nd₀ :: tl) hchain⟩

private lemma chainTableau_last_eq {P : Type u} {N₁ : Type v} {N₂ : Type w} :
    ∀ (nodes : List (TableauNode P N₁ N₂)) (hne : nodes ≠ []),
      chainTableau nodes (List.replicate (nodes.length - 1) false) = some (nodes.getLast hne) ∧
      chainTableau nodes (List.replicate (nodes.length - 1) false ++ [false]) = none ∧
      chainTableau nodes (List.replicate (nodes.length - 1) false ++ [true]) = none
  | [], hne => False.elim (hne rfl)
  | [nd₀], _ => ⟨rfl, rfl, rfl⟩
  | _ :: nd₁ :: tl, _ => by
    simpa [List.replicate_succ] using chainTableau_last_eq (nd₁ :: tl) (List.cons_ne_nil _ _)

private lemma chainTableau_leaf_eq_last {P : Type u} {N₁ : Type v} {N₂ : Type w} :
    ∀ (nodes : List (TableauNode P N₁ N₂)) (hne : nodes ≠ []) (q : List Bool)
      (nd : TableauNode P N₁ N₂),
      chainTableau nodes q = some nd → chainTableau nodes (q ++ [false]) = none →
      nd = nodes.getLast hne
  | [], hne, _, _, _, _ => False.elim (hne rfl)
  | [nd₀], _, q, nd, hq, _ => by
    cases q with
    | nil => simp only [chainTableau_cons_nil, Option.some.injEq] at hq; exact hq.symm
    | cons b _ => cases b <;> simp at hq
  | _ :: nd₁ :: tl, _, q, nd, hq, hF => by
    cases q with
    | nil => simp at hF
    | cons b q' =>
      cases b
      · exact chainTableau_leaf_eq_last (nd₁ :: tl) (List.cons_ne_nil _ _) q' nd hq hF
      · simp at hq

private lemma chainTableau_open_saturated {c : HybridCalculus} {r : HplFormula ℕ ℕ ℕ}
    (nodes : List (TableauNode ℕ ℕ ℕ)) (hhead : nodes.head? = some ⟨[⟨r, false⟩], [], []⟩)
    (hchain : List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes)
    (hne : nodes ≠ []) (hopen : ¬ IsClosedEntries (nodes.getLast hne).entries)
    (hmax : ¬ ∃ ch, Step c (nodes.getLast hne) ch) :
    IsDerivationTableau c r (chainTableau nodes) ∧
    IsMaximalTableau c r (chainTableau nodes) ∧
    IsMaximalBranch (chainTableau nodes) (.finite (List.replicate (nodes.length - 1) false)) ∧
    ¬ IsClosedBranch (chainTableau nodes) (.finite (List.replicate (nodes.length - 1) false)) ∧
    IsSaturated c
      (BranchSet (chainTableau nodes) (.finite (List.replicate (nodes.length - 1) false))) ∧
    BranchSet (chainTableau nodes) (.finite (List.replicate (nodes.length - 1) false)) =
      { e | e ∈ (nodes.getLast hne).entries } := by
  have hT := chainTableau_isDerivationTableau nodes hhead hchain
  have hmaxT : IsMaximalTableau c r (chainTableau nodes) := by
    refine (isMaximalTableau_def c r (chainTableau nodes)).mpr ⟨hT, fun q nd hq hF _ _ ↦ ?_⟩
    rw [chainTableau_leaf_eq_last nodes hne q nd hq hF]; exact hmax
  obtain ⟨hp, hF, hT'⟩ := chainTableau_last_eq nodes hne
  have hb : IsMaximalBranch (chainTableau nodes)
      (.finite (List.replicate (nodes.length - 1) false)) :=
    (isMaximalBranch_finite (chainTableau nodes) _).mpr ⟨by simp [hp], hF, hT'⟩
  have hopenB : ¬ IsClosedBranch (chainTableau nodes)
      (.finite (List.replicate (nodes.length - 1) false)) := by
    rwa [isClosedBranch_finite_iff hT hp]
  exact ⟨hT, hmaxT, hb, hopenB,
    isSaturated_branchSet_of_isMaximalTableau_finite hmaxT hb hopenB, branchSet_finite_eq hT hp⟩

private lemma step_hpl_close_open_backward {x y : TableauNode ℕ ℕ ℕ}
    (hs : Step .hpl x [y]) (hy : ¬ IsClosedEntries y.entries) : ¬ IsClosedEntries x.entries :=
  fun h ↦ hy (h.mono (hs.entries_subset List.mem_cons_self))

private lemma isChain_hpl_backward :
    ∀ {nodes : List (TableauNode ℕ ℕ ℕ)} (hne : nodes ≠ []),
      ¬ IsClosedEntries (nodes.getLast hne).entries →
      List.IsChain (fun x y ↦ Step .hpl x [y]) nodes →
      List.IsChain (fun x y ↦ ¬ IsClosedEntries x.entries ∧ Step .hpl x [y]) nodes
  | [], hne, _, _ => False.elim (hne rfl)
  | [_], _, _, _ => .singleton _
  | x :: y :: tl, _, hopen, hchain => by
    rw [List.isChain_cons_cons] at hchain ⊢
    have hrec := isChain_hpl_backward (List.cons_ne_nil y tl)
      (by simpa [List.getLast_cons (List.cons_ne_nil y tl)] using hopen) hchain.2
    have hy : ¬ IsClosedEntries y.entries := by
      cases tl with
      | nil => simpa using hopen
      | cons z tl' =>
        rw [List.isChain_cons_cons] at hrec
        exact hrec.1.1
    exact ⟨⟨step_hpl_close_open_backward hchain.1 hy, hchain.1⟩, hrec⟩

private lemma chainTableau_hpl_six_open_saturated {r : HplFormula ℕ ℕ ℕ}
    {nd₀ nd₁ nd₂ nd₃ nd₄ nd₅ : TableauNode ℕ ℕ ℕ}
    (hhead : nd₀ = ⟨[⟨r, false⟩], [], []⟩)
    (hs₀ : Step .hpl nd₀ [nd₁]) (hs₁ : Step .hpl nd₁ [nd₂]) (hs₂ : Step .hpl nd₂ [nd₃])
    (hs₃ : Step .hpl nd₃ [nd₄]) (hs₄ : Step .hpl nd₄ [nd₅])
    (hopen : ¬ IsClosedEntries nd₅.entries) (hmax : ¬ ∃ ch, Step .hpl nd₅ ch) :
    IsDerivationTableau .hpl r (chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅]) ∧
    IsMaximalTableau .hpl r (chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅]) ∧
    IsMaximalBranch (chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅])
      (.finite [false, false, false, false, false]) ∧
    ¬ IsClosedBranch (chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅])
      (.finite [false, false, false, false, false]) ∧
    IsSaturated .hpl (BranchSet (chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅])
      (.finite [false, false, false, false, false])) ∧
    BranchSet (chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅])
      (.finite [false, false, false, false, false]) = { e | e ∈ nd₅.entries } := by
  have hchain := isChain_hpl_backward (List.cons_ne_nil _ _) (by simpa using hopen)
    (.cons_cons hs₀ (.cons_cons hs₁ (.cons_cons hs₂ (.cons_cons hs₃ (.cons_cons hs₄
      (.singleton _))))))
  obtain ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩ :=
    chainTableau_open_saturated (r := r) [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅] (by simp [hhead]) hchain
      (List.cons_ne_nil _ _) hopen hmax
  dsimp only [List.length_cons, List.length_nil, Nat.reduceSub, List.replicate_succ,
    List.replicate_zero, List.getLast_cons, List.getLast_singleton] at hb hopenB hsat hS
  exact ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩

private def SimpleHplFormula : HplFormula ℕ ℕ ℕ → Prop
  | .at1 _ (.at2 _ (.prop _)) | .at1 _ (.at2 _ (.neg (.prop _)))
  | .at1 _ (.at2 _ (.nom1 _)) | .at1 _ (.at2 _ (.nom2 _))
  | .at1 _ (.at2 _ (.dia1 (.nom1 _))) | .at1 _ (.at2 _ (.dia2 (.nom2 _)))
  | .at1 _ (.nom1 _) | .at1 _ (.dia1 (.nom1 _))
  | .at2 _ (.nom2 _) | .at2 _ (.dia2 (.nom2 _)) => True
  | _ => False

private lemma not_isClosedEntries_of_no_contra {l : List (TabEntry ℕ ℕ ℕ)}
    (h₁ : ∀ i a φ acc₂, ⟨.at1 i (.at2 a (.neg φ)), acc₂⟩ ∈ l →
      ∀ acc₁, ⟨.at1 i (.at2 a φ), acc₁⟩ ∉ l)
    (h₂ : ∀ i φ acc, ⟨.at1 i (.neg φ), acc⟩ ∉ l)
    (h₃ : ∀ a φ acc, ⟨.at2 a (.neg φ), acc⟩ ∉ l) : ¬ IsClosedEntries l := by
  rw [isClosedEntries_def]
  rintro (⟨i, a, φ, hf₁, hf₂⟩ | ⟨i, φ, _, hf₂⟩ | ⟨a, φ, _, hf₂⟩)
  · rcases TabEntry.hasFormula_iff.mp hf₂ with ⟨acc₂, hm₂⟩
    rcases TabEntry.hasFormula_iff.mp hf₁ with ⟨acc₁, hm₁⟩
    exact h₁ i a φ acc₂ hm₂ acc₁ hm₁
  · rcases TabEntry.hasFormula_iff.mp hf₂ with ⟨acc, hm⟩
    exact h₂ i φ acc hm
  · rcases TabEntry.hasFormula_iff.mp hf₂ with ⟨acc, hm⟩
    exact h₃ a φ acc hm

private lemma not_isClosedEntries_of_simple {l : List (TabEntry ℕ ℕ ℕ)}
    (hs : ∀ e ∈ l, SimpleHplFormula e.formula)
    (hnoprop : ∀ i a p acc, ⟨.at1 i (.at2 a (.prop p)), acc⟩ ∉ l) : ¬ IsClosedEntries l := by
  rw [isClosedEntries_def]
  rintro (⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, _, h₂⟩ | ⟨a, φ, _, h₂⟩)
  · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc₂, hm₂⟩
    have hsim := hs _ hm₂
    cases φ with
    | prop p =>
      rcases TabEntry.hasFormula_iff.mp h₁ with ⟨acc₁, hm₁⟩
      exact hnoprop i a p acc₁ hm₁
    | _ => simp [SimpleHplFormula] at hsim
  · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, hm⟩
    have hsim := hs _ hm
    simp [SimpleHplFormula] at hsim
  · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, hm⟩
    have hsim := hs _ hm
    simp [SimpleHplFormula] at hsim

private lemma not_step_hpl_of_simple {nd : TableauNode ℕ ℕ ℕ}
    (hs : ∀ e ∈ nd.entries, SimpleHplFormula e.formula)
    (hd1 : ∀ i j a, ⟨.at1 i (.at2 a (.dia1 (.nom1 j))), false⟩ ∈ nd.entries →
      .at1 i (.at2 a (.dia1 (.nom1 j))) ∈ nd.expandedDia1)
    (hd2 : ∀ i a b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), false⟩ ∈ nd.entries →
      .at1 i (.at2 a (.dia2 (.nom2 b))) ∈ nd.expandedDia2)
    (hr1 : ∀ i j a acc, ⟨.at1 i (.at2 a (.nom1 j)), acc⟩ ∈ nd.entries →
      ⟨.at1 i (.nom1 j), false⟩ ∈ nd.entries)
    (hr2 : ∀ i a b acc, ⟨.at1 i (.at2 a (.nom2 b)), acc⟩ ∈ nd.entries →
      ⟨.at2 a (.nom2 b), false⟩ ∈ nd.entries)
    (hi1 : ∀ i j a φ acc₁ acc₂, ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ nd.entries →
      ⟨.at1 i (.nom1 j), acc₂⟩ ∈ nd.entries → ⟨.at1 j (.at2 a φ), false⟩ ∈ nd.entries)
    (hi2 : ∀ i a b φ acc₁ acc₂, ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ nd.entries →
      ⟨.at2 a (.nom2 b), acc₂⟩ ∈ nd.entries → ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries)
    (hi1' : ∀ i j k acc₁ acc₂, ⟨.at1 i (.nom1 k), acc₁⟩ ∈ nd.entries →
      ⟨.at1 i (.nom1 j), acc₂⟩ ∈ nd.entries → ⟨.at1 j (.nom1 k), false⟩ ∈ nd.entries)
    (hi2' : ∀ a b c acc₁ acc₂, ⟨.at2 a (.nom2 c), acc₁⟩ ∈ nd.entries →
      ⟨.at2 a (.nom2 b), acc₂⟩ ∈ nd.entries → ⟨.at2 b (.nom2 c), false⟩ ∈ nd.entries) :
    ¬ ∃ ch, Step .hpl nd ch := by
  rintro ⟨ch, hstep⟩
  cases hstep with
  | dia2d _ _ _ _ hc => exact hc rfl
  | negDia2d _ _ _ _ _ _ hc => exact hc rfl
  | dec _ _ _ _ hc => rcases hc with h | h <;> cases h
  | bridge1 _ _ _ _ hc => cases hc
  | dia1 i _ a φ hm hun _ =>
    cases φ with
    | nom1 j => exact hun (hd1 i j a hm)
    | _ => exact hs _ hm
  | dia2 i a _ φ _ hm hun _ =>
    cases φ with
    | nom2 b => exact hun (hd2 i a b hm)
    | _ => exact hs _ hm
  | red1 i a s acc hnom hm hn =>
    rcases isNom1Lit_iff.mp hnom with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hn (hr1 i j a acc hm)
    · exact hs _ hm
  | red2 i a t acc hnom hm hn =>
    rcases isNom2Lit_iff.mp hnom with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact hn (hr2 i a b acc hm)
    · exact hs _ hm
  | id1 i j a φ acc₁ acc₂ hm₁ hm₂ _ hn => exact hn (hi1 i j a φ acc₁ acc₂ hm₁ hm₂)
  | id2 i a b φ acc₁ acc₂ hm₁ hm₂ _ hn => exact hn (hi2 i a b φ acc₁ acc₂ hm₁ hm₂)
  | id1' i j s acc₁ acc₂ hnom hm₁ hm₂ hn =>
    rcases isNom1Lit_iff.mp hnom with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hn (hi1' i j k acc₁ acc₂ hm₁ hm₂)
    · exact hs _ hm₁
  | id2' a b t acc₁ acc₂ hnom hm₁ hm₂ hn =>
    rcases isNom2Lit_iff.mp hnom with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact hn (hi2' a b c acc₁ acc₂ hm₁ hm₂)
    · exact hs _ hm₁
  | negNeg _ _ _ _ hm => exact hs _ hm
  | and _ _ _ _ _ hm => exact hs _ hm
  | negAnd _ _ _ _ _ hm => exact hs _ hm
  | negDia1 _ _ _ _ _ _ hm => exact hs _ hm
  | negDia2 _ _ _ _ _ _ _ hm => exact hs _ hm
  | at1 _ _ _ _ _ hm => exact hs _ hm
  | at2 _ _ _ _ _ hm => exact hs _ hm
  | negAt1 _ _ _ _ _ hm => exact hs _ hm
  | negAt2 _ _ _ _ _ hm => exact hs _ hm
  | neg1 _ _ _ hm => exact hs _ hm
  | neg2 _ _ _ hm => exact hs _ hm

end Helpers

section StepFaithfulnessFailure

/-- Failure of universal single-step child faithfulness: for every calculus `c`, there exists a
one-world constant-valuation product model on `Unit × Unit`, a faithful node `nd`, and a
`Step.negAnd` transition `Step c nd [chLeft, chRight]` such that `chLeft` admits no faithful
nominal valuations `(valN₁', valN₂')` on that frame. -/
theorem exists_step_negAnd_unfaithful_child (c : HybridCalculus) :
    ∃ (R₁ : SetRel Unit Unit) (R₂₀ : SetRel Unit Unit)
      (valP : ℕ → Set (Unit × Unit)) (valN₁ : ℕ → Unit) (valN₂ : ℕ → Unit)
      (nd chLeft chRight : TableauNode ℕ ℕ ℕ),
      IsDecreasing R₁ (fun _ ↦ R₂₀) ∧
      IsFaithfulEntries R₁ R₂₀ valP valN₁ valN₂ nd.entries ∧
      IsDFaithfulEntries R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂ nd.entries ∧
      Step c nd [chLeft, chRight] ∧
      (∀ valN₁' valN₂', ¬ IsFaithfulEntries R₁ R₂₀ valP valN₁' valN₂' chLeft.entries) ∧
      (∀ valN₁' valN₂',
        ¬ IsDFaithfulEntries R₁ (fun _ ↦ R₂₀) valP valN₁' valN₂' chLeft.entries) := by
  let R₁ : SetRel Unit Unit := ∅
  let R₂₀ : SetRel Unit Unit := ∅
  let valP : ℕ → Set (Unit × Unit) := fun _ ↦ Set.univ
  let valN₁ : ℕ → Unit := fun _ ↦ ()
  let valN₂ : ℕ → Unit := fun _ ↦ ()
  let φ : HplFormula ℕ ℕ ℕ := .nom1 0
  let ψ : HplFormula ℕ ℕ ℕ := .neg (.nom1 0)
  let nd : TableauNode ℕ ℕ ℕ := ⟨[⟨.at1 0 (.at2 0 (.neg (.and φ ψ))), false⟩], [], []⟩
  let chLeft := appendNew nd [⟨.at1 0 (.at2 0 (.neg φ)), false⟩]
  let chRight := appendNew nd [⟨.at1 0 (.at2 0 (.neg ψ)), false⟩]
  refine ⟨R₁, R₂₀, valP, valN₁, valN₂, nd, chLeft, chRight, isDecreasing_const R₁ R₂₀,
    by simp [nd, φ, ψ], by simp [nd, φ, ψ],
    Step.negAnd c nd 0 0 φ ψ false List.mem_cons_self (by simp [nd, φ, ψ]) (by simp [nd, φ, ψ]),
    ?_, ?_⟩
  · intro valN₁' valN₂' hfaith
    rw [show chLeft.entries = nd.entries ++ [⟨.at1 0 (.at2 0 (.neg φ)), false⟩] from rfl,
      isFaithfulEntries_append, isFaithfulEntries_singleton_iff] at hfaith
    have hsat := hfaith.2; simp [satisfies_neg, satisfies_nom1, φ] at hsat
  · intro valN₁' valN₂' hfaith
    rw [show chLeft.entries = nd.entries ++ [⟨.at1 0 (.at2 0 (.neg φ)), false⟩] from rfl,
      isDFaithfulEntries_append, isDFaithfulEntries_singleton_iff] at hfaith
    have hsat := hfaith.2; simp [dSatisfies_neg, dSatisfies_nom1, φ] at hsat

end StepFaithfulnessFailure

section BranchSimilarityCounterexamples

/-- Open saturated maximal `.hpl` derivation tableau rooted at `@_0 @_0 ¬(¬(nom1 1))` (with fresh
root nominals `0 ∉ (¬(nom1 1)).noms1` and `0 ∉ (¬(nom1 1)).noms2`) witnessing failure of
reflexivity and symmetry (hence non-equivalence) of unrestricted `branchSim1`. -/
theorem exists_open_saturated_hpl_branchSim1_not_equivalence :
    ∃ (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath),
      (0 : ℕ) ∉ (HplFormula.neg (.nom1 (1 : ℕ)) : HplFormula ℕ ℕ ℕ).noms1 ∧
      (0 : ℕ) ∉ (HplFormula.neg (.nom1 (1 : ℕ)) : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsDerivationTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.nom1 1))))) T ∧
      IsMaximalTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.nom1 1))))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated .hpl (BranchSet T b) ∧
      ¬ branchSim1 (BranchSet T b) 0 0 ∧ ¬ (∀ x, branchSim1 (BranchSet T b) x x) ∧
      ¬ Equivalence (branchSim1 (BranchSet T b)) ∧
      branchSim1 (BranchSet T b) 0 1 ∧ ¬ branchSim1 (BranchSet T b) 1 0 := by
  let e₀ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.neg (.neg (.nom1 1)))), false⟩
  let e₁ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.nom1 1)), false⟩
  let e₂ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.nom1 1), false⟩
  let e₃ : TabEntry ℕ ℕ ℕ := ⟨.at1 1 (.at2 0 (.nom1 1)), false⟩
  let e₄ : TabEntry ℕ ℕ ℕ := ⟨.at1 1 (.nom1 1), false⟩
  let e₅ : TabEntry ℕ ℕ ℕ := ⟨.at1 1 (.at2 0 (.neg (.neg (.nom1 1)))), false⟩
  let nd₀ : TableauNode ℕ ℕ ℕ := ⟨[e₀], [], []⟩
  let nd₁ := appendNew nd₀ [e₁]
  let nd₂ := appendNew nd₁ [e₂]
  let nd₃ := appendNew nd₂ [e₃]
  let nd₄ := appendNew nd₃ [e₄]
  let nd₅ := appendNew nd₄ [e₅]
  have hs₀ : Step .hpl nd₀ [nd₁] :=
    .negNeg .hpl nd₀ 0 0 (.nom1 1) false (by simp [nd₀, e₀]) (by simp [nd₀, e₀])
  have hs₁ : Step .hpl nd₁ [nd₂] :=
    .red1 .hpl nd₁ 0 0 (.nom1 1) false (by simp) (by simp [nd₁, e₁]) (by simp [nd₁, nd₀, e₀, e₁])
  have hs₂ : Step .hpl nd₂ [nd₃] :=
    .id1 .hpl nd₂ 0 1 0 (.nom1 1) false false (by simp [nd₂, nd₁, e₁]) (by simp [nd₂, e₂])
      (Or.inl rfl) (by simp [nd₂, nd₁, nd₀, e₀, e₁, e₂])
  have hs₃ : Step .hpl nd₃ [nd₄] :=
    .id1' .hpl nd₃ 0 1 (.nom1 1) false false (by simp) (by simp [nd₃, nd₂, e₂])
      (by simp [nd₃, nd₂, e₂]) (by simp [nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃])
  have hs₄ : Step .hpl nd₄ [nd₅] :=
    .id1 .hpl nd₄ 0 1 0 (.neg (.neg (.nom1 1))) false false (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀])
      (by simp [nd₄, nd₃, nd₂, e₂]) (Or.inl rfl)
      (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄])
  have hnd5 : nd₅.entries = [e₀, e₁, e₂, e₃, e₄, e₅] := by simp [nd₅, nd₄, nd₃, nd₂, nd₁, nd₀]
  have hopen : ¬ IsClosedEntries nd₅.entries := hnd5 ▸ not_isClosedEntries_of_no_contra
    (fun i a φ acc₂ hm₂ acc₁ hm₁ ↦ by
      have hm₂' : (i = 0 ∧ a = 0 ∧ φ = .neg (.nom1 1)) ∧ acc₂ = false ∨
          (i = 1 ∧ a = 0 ∧ φ = .neg (.nom1 1)) ∧ acc₂ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₂
      rcases hm₂' with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
        simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm₁)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm)
  have hmax : ¬ ∃ ch, Step .hpl nd₅ ch := by
    rintro ⟨ch, hstep⟩
    cases hstep with
    | negNeg i a φ acc hm hn =>
      rw [hnd5] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅,
        TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
        reduceCtorEq, and_false, false_and, or_false, false_or] at hm
      rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
        exact hn (by rw [hnd5]; simp [e₁, e₃])
    | red1 i a s acc hs hm hn =>
      rcases isNom1Lit_iff.mp hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [hnd5] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅,
          TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.nom1.injEq,
          reduceCtorEq, and_false, false_and, or_false, false_or] at hm
        rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
          exact hn (by rw [hnd5]; simp [e₂, e₄])
      · rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
    | id1 i j a φ acc₁ acc₂ hm₁ hm₂ _ hn =>
      have hj : j = 1 := by
        rw [hnd5] at hm₂
        have hm₂' : (i = 0 ∧ j = 1) ∧ acc₂ = false ∨ (i = 1 ∧ j = 1) ∧ acc₂ = false := by
          simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₂
        rcases hm₂' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
      have haφ : a = 0 ∧ (φ = .neg (.neg (.nom1 1)) ∨ φ = .nom1 1) := by
        rw [hnd5] at hm₁
        have hm₁' : (i = 0 ∧ a = 0 ∧ φ = .neg (.neg (.nom1 1))) ∧ acc₁ = false ∨
            (i = 0 ∧ a = 0 ∧ φ = .nom1 1) ∧ acc₁ = false ∨
            (i = 1 ∧ a = 0 ∧ φ = .nom1 1) ∧ acc₁ = false ∨
            (i = 1 ∧ a = 0 ∧ φ = .neg (.neg (.nom1 1))) ∧ acc₁ = false := by
          simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₁
        rcases hm₁' with ⟨⟨_, rfl, rfl⟩, _⟩ | ⟨⟨_, rfl, rfl⟩, _⟩ |
          ⟨⟨_, rfl, rfl⟩, _⟩ | ⟨⟨_, rfl, rfl⟩, _⟩ <;> simp
      subst hj
      rcases haφ with ⟨rfl, rfl | rfl⟩ <;> exact hn (by rw [hnd5]; simp [e₃, e₅])
    | id1' i j s acc₁ acc₂ hs hm₁ hm₂ hn =>
      rcases isNom1Lit_iff.mp hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hj : j = 1 := by
          rw [hnd5] at hm₂
          have hm₂' : (i = 0 ∧ j = 1) ∧ acc₂ = false ∨ (i = 1 ∧ j = 1) ∧ acc₂ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₂
          rcases hm₂' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        have hk : k = 1 := by
          rw [hnd5] at hm₁
          have hm₁' : (i = 0 ∧ k = 1) ∧ acc₁ = false ∨ (i = 1 ∧ k = 1) ∧ acc₁ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₁
          rcases hm₁' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        subst hj hk; exact hn (by rw [hnd5]; simp [e₄])
      · rw [hnd5] at hm₁; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm₁
    | and _ _ _ _ _ hm | negAnd _ _ _ _ _ hm | dia1 _ _ _ _ hm _ _ | dia2 _ _ _ _ _ hm _ _
    | negDia1 _ _ _ _ _ _ hm _ _ | negDia2 _ _ _ _ _ _ _ hm _ _ | at1 _ _ _ _ _ hm _
    | at2 _ _ _ _ _ hm _ | negAt1 _ _ _ _ _ hm _ | negAt2 _ _ _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
    | red2 _ _ _ _ ht hm _ =>
      rcases isNom2Lit_iff.mp ht with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
        (rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm)
    | neg1 _ _ _ hm _ | neg2 _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
    | id2 _ _ _ _ _ _ _ hm₂ _ _ | id2' _ _ _ _ _ _ _ hm₂ _ =>
      rw [hnd5] at hm₂; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm₂
    | dia2d _ _ _ _ hc => exact hc rfl
    | negDia2d _ _ _ _ _ _ hc => exact hc rfl
    | dec _ _ _ _ hc => rcases hc with h | h <;> cases h
    | bridge1 _ _ _ _ hc => cases hc
  obtain ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩ :=
    chainTableau_hpl_six_open_saturated rfl hs₀ hs₁ hs₂ hs₃ hs₄ hopen hmax
  let T := chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅]
  let b : BranchPath := .finite [false, false, false, false, false]
  have hS' : BranchSet T b = { e | e ∈ [e₀, e₁, e₂, e₃, e₄, e₅] } := by simpa [hnd5] using hS
  have hn00 : ¬ branchSim1 (BranchSet T b) 0 0 := by
    rw [branchSim1_iff, hS', entrySetHasFormula_iff]
    rintro ⟨acc, hm⟩; rw [Set.mem_ofPred_eq] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
  have h01 : branchSim1 (BranchSet T b) 0 1 := by
    rw [branchSim1_iff, hS', entrySetHasFormula_iff]
    exact ⟨false, by rw [Set.mem_ofPred_eq]; simp [e₂]⟩
  have hn10 : ¬ branchSim1 (BranchSet T b) 1 0 := by
    rw [branchSim1_iff, hS', entrySetHasFormula_iff]
    rintro ⟨acc, hm⟩; rw [Set.mem_ofPred_eq] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
  exact ⟨T, b, by simp, by simp, hT, hmaxT, hb, hopenB, hsat, hn00, fun hrefl ↦ hn00 (hrefl 0),
    fun heq ↦ hn00 (heq.refl 0), h01, hn10⟩

/-- Open saturated maximal `.hpl` derivation tableau rooted at `@_0 @_0 ¬(¬(nom2 1))` (with fresh
root nominals `0 ∉ (¬(nom2 1)).noms1` and `0 ∉ (¬(nom2 1)).noms2`) witnessing failure of
reflexivity and symmetry (hence non-equivalence) of unrestricted `branchSim2`. -/
theorem exists_open_saturated_hpl_branchSim2_not_equivalence :
    ∃ (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath),
      (0 : ℕ) ∉ (HplFormula.neg (.nom2 (1 : ℕ)) : HplFormula ℕ ℕ ℕ).noms1 ∧
      (0 : ℕ) ∉ (HplFormula.neg (.nom2 (1 : ℕ)) : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsDerivationTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.nom2 1))))) T ∧
      IsMaximalTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.nom2 1))))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated .hpl (BranchSet T b) ∧
      ¬ branchSim2 (BranchSet T b) 0 0 ∧ ¬ (∀ x, branchSim2 (BranchSet T b) x x) ∧
      ¬ Equivalence (branchSim2 (BranchSet T b)) ∧
      branchSim2 (BranchSet T b) 0 1 ∧ ¬ branchSim2 (BranchSet T b) 1 0 := by
  let e₀ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.neg (.neg (.nom2 1)))), false⟩
  let e₁ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.nom2 1)), false⟩
  let e₂ : TabEntry ℕ ℕ ℕ := ⟨.at2 0 (.nom2 1), false⟩
  let e₃ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 1 (.nom2 1)), false⟩
  let e₄ : TabEntry ℕ ℕ ℕ := ⟨.at2 1 (.nom2 1), false⟩
  let e₅ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 1 (.neg (.neg (.nom2 1)))), false⟩
  let nd₀ : TableauNode ℕ ℕ ℕ := ⟨[e₀], [], []⟩
  let nd₁ := appendNew nd₀ [e₁]
  let nd₂ := appendNew nd₁ [e₂]
  let nd₃ := appendNew nd₂ [e₃]
  let nd₄ := appendNew nd₃ [e₄]
  let nd₅ := appendNew nd₄ [e₅]
  have hs₀ : Step .hpl nd₀ [nd₁] :=
    .negNeg .hpl nd₀ 0 0 (.nom2 1) false (by simp [nd₀, e₀]) (by simp [nd₀, e₀])
  have hs₁ : Step .hpl nd₁ [nd₂] :=
    .red2 .hpl nd₁ 0 0 (.nom2 1) false (by simp) (by simp [nd₁, e₁]) (by simp [nd₁, nd₀, e₀, e₁])
  have hs₂ : Step .hpl nd₂ [nd₃] :=
    .id2 .hpl nd₂ 0 0 1 (.nom2 1) false false (by simp [nd₂, nd₁, e₁]) (by simp [nd₂, e₂])
      (Or.inl rfl) (by simp [nd₂, nd₁, nd₀, e₀, e₁, e₂])
  have hs₃ : Step .hpl nd₃ [nd₄] :=
    .id2' .hpl nd₃ 0 1 (.nom2 1) false false (by simp) (by simp [nd₃, nd₂, e₂])
      (by simp [nd₃, nd₂, e₂]) (by simp [nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃])
  have hs₄ : Step .hpl nd₄ [nd₅] :=
    .id2 .hpl nd₄ 0 0 1 (.neg (.neg (.nom2 1))) false false (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀])
      (by simp [nd₄, nd₃, nd₂, e₂]) (Or.inl rfl)
      (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄])
  have hnd5 : nd₅.entries = [e₀, e₁, e₂, e₃, e₄, e₅] := by simp [nd₅, nd₄, nd₃, nd₂, nd₁, nd₀]
  have hopen : ¬ IsClosedEntries nd₅.entries := hnd5 ▸ not_isClosedEntries_of_no_contra
    (fun i a φ acc₂ hm₂ acc₁ hm₁ ↦ by
      have hm₂' : (i = 0 ∧ a = 0 ∧ φ = .neg (.nom2 1)) ∧ acc₂ = false ∨
          (i = 0 ∧ a = 1 ∧ φ = .neg (.nom2 1)) ∧ acc₂ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₂
      rcases hm₂' with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
        simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm₁)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm)
  have hmax : ¬ ∃ ch, Step .hpl nd₅ ch := by
    rintro ⟨ch, hstep⟩
    cases hstep with
    | negNeg i a φ acc hm hn =>
      rw [hnd5] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅,
        TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
        reduceCtorEq, and_false, false_and, or_false, false_or] at hm
      rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
        exact hn (by rw [hnd5]; simp [e₁, e₃])
    | red2 i a t acc ht hm hn =>
      rcases isNom2Lit_iff.mp ht with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [hnd5] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅,
          TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.nom2.injEq,
          reduceCtorEq, and_false, false_and, or_false, false_or] at hm
        rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
          exact hn (by rw [hnd5]; simp [e₂, e₄])
      · rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
    | id2 i a b φ acc₁ acc₂ hm₁ hm₂ _ hn =>
      have hb : b = 1 := by
        rw [hnd5] at hm₂
        have hm₂' : (a = 0 ∧ b = 1) ∧ acc₂ = false ∨ (a = 1 ∧ b = 1) ∧ acc₂ = false := by
          simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₂
        rcases hm₂' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
      have hiφ : i = 0 ∧ (φ = .neg (.neg (.nom2 1)) ∨ φ = .nom2 1) := by
        rw [hnd5] at hm₁
        have hm₁' : (i = 0 ∧ a = 0 ∧ φ = .neg (.neg (.nom2 1))) ∧ acc₁ = false ∨
            (i = 0 ∧ a = 0 ∧ φ = .nom2 1) ∧ acc₁ = false ∨
            (i = 0 ∧ a = 1 ∧ φ = .nom2 1) ∧ acc₁ = false ∨
            (i = 0 ∧ a = 1 ∧ φ = .neg (.neg (.nom2 1))) ∧ acc₁ = false := by
          simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₁
        rcases hm₁' with ⟨⟨rfl, _, rfl⟩, _⟩ | ⟨⟨rfl, _, rfl⟩, _⟩ |
          ⟨⟨rfl, _, rfl⟩, _⟩ | ⟨⟨rfl, _, rfl⟩, _⟩ <;> simp
      subst hb
      rcases hiφ with ⟨rfl, rfl | rfl⟩ <;> exact hn (by rw [hnd5]; simp [e₃, e₅])
    | id2' a b t acc₁ acc₂ ht hm₁ hm₂ hn =>
      rcases isNom2Lit_iff.mp ht with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · have hb : b = 1 := by
          rw [hnd5] at hm₂
          have hm₂' : (a = 0 ∧ b = 1) ∧ acc₂ = false ∨ (a = 1 ∧ b = 1) ∧ acc₂ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₂
          rcases hm₂' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        have hc : c = 1 := by
          rw [hnd5] at hm₁
          have hm₁' : (a = 0 ∧ c = 1) ∧ acc₁ = false ∨ (a = 1 ∧ c = 1) ∧ acc₁ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅] using hm₁
          rcases hm₁' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        subst hb hc; exact hn (by rw [hnd5]; simp [e₄])
      · rw [hnd5] at hm₁; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm₁
    | and _ _ _ _ _ hm | negAnd _ _ _ _ _ hm | dia1 _ _ _ _ hm _ _ | dia2 _ _ _ _ _ hm _ _
    | negDia1 _ _ _ _ _ _ hm _ _ | negDia2 _ _ _ _ _ _ _ hm _ _ | at1 _ _ _ _ _ hm _
    | at2 _ _ _ _ _ hm _ | negAt1 _ _ _ _ _ hm _ | negAt2 _ _ _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
    | red1 _ _ _ _ hs hm _ =>
      rcases isNom1Lit_iff.mp hs with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        (rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm)
    | neg1 _ _ _ hm _ | neg2 _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
    | id1 _ _ _ _ _ _ _ hm₂ _ _ | id1' _ _ _ _ _ _ _ hm₂ _ =>
      rw [hnd5] at hm₂; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm₂
    | dia2d _ _ _ _ hc => exact hc rfl
    | negDia2d _ _ _ _ _ _ hc => exact hc rfl
    | dec _ _ _ _ hc => rcases hc with h | h <;> cases h
    | bridge1 _ _ _ _ hc => cases hc
  obtain ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩ :=
    chainTableau_hpl_six_open_saturated rfl hs₀ hs₁ hs₂ hs₃ hs₄ hopen hmax
  let T := chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅]
  let b : BranchPath := .finite [false, false, false, false, false]
  have hS' : BranchSet T b = { e | e ∈ [e₀, e₁, e₂, e₃, e₄, e₅] } := by simpa [hnd5] using hS
  have hn00 : ¬ branchSim2 (BranchSet T b) 0 0 := by
    rw [branchSim2_iff, hS', entrySetHasFormula_iff]
    rintro ⟨acc, hm⟩; rw [Set.mem_ofPred_eq] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
  have h01 : branchSim2 (BranchSet T b) 0 1 := by
    rw [branchSim2_iff, hS', entrySetHasFormula_iff]
    exact ⟨false, by rw [Set.mem_ofPred_eq]; simp [e₂]⟩
  have hn10 : ¬ branchSim2 (BranchSet T b) 1 0 := by
    rw [branchSim2_iff, hS', entrySetHasFormula_iff]
    rintro ⟨acc, hm⟩; rw [Set.mem_ofPred_eq] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅] at hm
  exact ⟨T, b, by simp, by simp, hT, hmaxT, hb, hopenB, hsat, hn00, fun hrefl ↦ hn00 (hrefl 0),
    fun heq ↦ hn00 (heq.refl 0), h01, hn10⟩

end BranchSimilarityCounterexamples

section CanonicalModelDefects

/-- Out-of-domain nominal valuation defect of the printed canonical model: on an open saturated
`.hpl` branch rooted at `@_0 @_0 ¬(prop 0)` (with fresh root nominals `0 ∉ (prop 0).noms1` and
`0 ∉ (prop 0).noms2`), any non-branch nominal `j ∉ branchSetNoms1 S` (resp.
`b' ∉ branchSetNoms2 S`) has `urfather1 S j = j` lying strictly outside `canonW1 S` (resp.
`urfather2 S b' = b'` outside `canonW2 S`), whereas `canonValN1` and `canonValN2` map every
nominal inside `canonW1 S` and `canonW2 S`. -/
theorem exists_open_saturated_hpl_urfather_out_of_canonW :
    ∃ (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath)
      (hT : IsDerivationTableau .hpl (.at1 0 (.at2 0 (.neg (.prop 0)))) T),
      (0 : ℕ) ∉ (HplFormula.prop (0 : ℕ) : HplFormula ℕ ℕ ℕ).noms1 ∧
      (0 : ℕ) ∉ (HplFormula.prop (0 : ℕ) : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsMaximalTableau .hpl (.at1 0 (.at2 0 (.neg (.prop 0)))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated .hpl (BranchSet T b) ∧
      ∀ {j b' : ℕ}, j ∉ branchSetNoms1 (BranchSet T b) → b' ∉ branchSetNoms2 (BranchSet T b) →
        urfather1 (BranchSet T b) j = j ∧ urfather2 (BranchSet T b) b' = b' ∧
        (¬ ∃ x : canonW1 (BranchSet T b), x.1 = urfather1 (BranchSet T b) j) ∧
        (¬ ∃ y : canonW2 (BranchSet T b), y.1 = urfather2 (BranchSet T b) b') ∧
        { w : canonW1 (BranchSet T b) × canonW2 (BranchSet T b) |
          w.1.1 = urfather1 (BranchSet T b) j } = ∅ ∧
        { w : canonW1 (BranchSet T b) × canonW2 (BranchSet T b) |
          w.2.1 = urfather2 (BranchSet T b) b' } = ∅ ∧
        (∃ x : canonW1 (BranchSet T b), x = canonValN1 T b hT j) ∧
        (∃ y : canonW2 (BranchSet T b), y = canonValN2 T b hT b') := by
  let e₀ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.neg (.prop 0))), false⟩
  let nd₀ : TableauNode ℕ ℕ ℕ := ⟨[e₀], [], []⟩
  have hsim : ∀ e ∈ nd₀.entries, SimpleHplFormula e.formula := fun e he ↦ by
    simp only [nd₀, List.mem_cons, List.not_mem_nil, or_false] at he; subst he; trivial
  have hopen : ¬ IsClosedEntries nd₀.entries :=
    not_isClosedEntries_of_simple hsim (fun _ _ _ _ hm ↦ by simp [nd₀, e₀] at hm)
  have hmax : ¬ ∃ ch, Step .hpl nd₀ ch := by
    refine not_step_hpl_of_simple hsim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro; intros; simp_all [nd₀, e₀]
  obtain ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩ :=
    chainTableau_open_saturated [nd₀] rfl (.singleton _) (List.cons_ne_nil _ _) hopen hmax
  dsimp only [List.length_cons, List.length_nil, Nat.reduceSub, Nat.sub_self,
    List.replicate_zero, List.getLast_singleton] at hb hopenB hsat hS
  refine ⟨chainTableau [nd₀], .finite [], hT, by simp, by simp, hmaxT, hb, hopenB, hsat, ?_⟩
  intro j b' hj hb'
  have hS₀ : BranchSet (chainTableau [nd₀]) (.finite []) = { e | e ∈ nd₀.entries } := hS
  let S := BranchSet (chainTableau [nd₀]) (.finite [])
  have hS' : S = { e | e ∈ nd₀.entries } := hS₀
  have hno_ur1 : ∀ u, ¬ (urSet1 S u).Nonempty := fun u ⟨k, hk⟩ ↦ by
    rw [mem_urSet1] at hk; rcases hk with ⟨j', ⟨acc, hm⟩, _⟩
    rw [hS', Set.mem_ofPred_eq] at hm; simp [nd₀, e₀] at hm
  have hno_ur2 : ∀ u, ¬ (urSet2 S u).Nonempty := fun u ⟨k, hk⟩ ↦ by
    rw [mem_urSet2] at hk; rcases hk with ⟨c', ⟨acc, hm⟩, _⟩
    rw [hS', Set.mem_ofPred_eq] at hm; simp [nd₀, e₀] at hm
  have hj_eq : urfather1 S j = j := urfather1_eq_self (hno_ur1 j)
  have hb'_eq : urfather2 S b' = b' := urfather2_eq_self (hno_ur2 b')
  have hno1 : ¬ ∃ x : canonW1 S, x.1 = j := by
    rintro ⟨⟨x, i, hi, rfl⟩, hx⟩
    change i ∈ branchSetNoms1 S at hi
    rw [mem_branchSetNoms1, hS'] at hi
    rcases hi with ⟨e, he, hin⟩
    simp only [nd₀, e₀, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    have hi0 : i = 0 := by simpa using hin
    subst hi0
    change urfather1 S 0 = j at hx
    rw [urfather1_eq_self (hno_ur1 0)] at hx
    exact hj (mem_branchSetNoms1.mpr ⟨e₀, by rw [hS₀]; simp [nd₀], by simp [← hx, e₀]⟩)
  have hno2 : ¬ ∃ y : canonW2 S, y.1 = b' := by
    rintro ⟨⟨y, a, ha, rfl⟩, hy⟩
    change a ∈ branchSetNoms2 S at ha
    rw [mem_branchSetNoms2, hS'] at ha
    rcases ha with ⟨e, he, han⟩
    simp only [nd₀, e₀, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    have ha0 : a = 0 := by simpa using han
    subst ha0
    change urfather2 S 0 = b' at hy
    rw [urfather2_eq_self (hno_ur2 0)] at hy
    exact hb' (mem_branchSetNoms2.mpr ⟨e₀, by rw [hS₀]; simp [nd₀], by simp [← hy, e₀]⟩)
  refine ⟨hj_eq, hb'_eq, ?_, ?_, ?_, ?_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rwa [hj_eq]
  · rwa [hb'_eq]
  · ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; rw [hj_eq] at h; exact hno1 ⟨x, h⟩
  · ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; rw [hb'_eq] at h; exact hno2 ⟨y, h⟩

/-- Direct-urfather accessibility gap for `canonR1`: on an open saturated maximal `.hpl` branch
rooted at `@_0 @_0 ¬(¬(◇₁ 1))` (with fresh root nominals `0 ∉ (¬(◇₁ 1)).noms1` and
`0 ∉ (¬(◇₁ 1)).noms2`) containing `@_0 ◇₁ 2` and `@_2 1`, `(canonW1Mk h0, canonW1Mk h2) ∈ canonR1 S`
holds with `urfather1 S 0 = 0` and `urfather1 S 2 = 1`, yet `@_0 ◇₁ 1 ∉ S`. -/
theorem exists_open_saturated_hpl_canonR1_witness_gap :
    ∃ (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath),
      (0 : ℕ) ∉ (HplFormula.neg (.dia1 (.nom1 (1 : ℕ))) : HplFormula ℕ ℕ ℕ).noms1 ∧
      (0 : ℕ) ∉ (HplFormula.neg (.dia1 (.nom1 (1 : ℕ))) : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsDerivationTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.dia1 (.nom1 1)))))) T ∧
      IsMaximalTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.dia1 (.nom1 1)))))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated .hpl (BranchSet T b) ∧
      EntrySetHasFormula (BranchSet T b) (.at1 0 (.dia1 (.nom1 2))) ∧
      EntrySetHasFormula (BranchSet T b) (.at1 2 (.nom1 1)) ∧
      urfather1 (BranchSet T b) 0 = 0 ∧ urfather1 (BranchSet T b) 2 = 1 ∧
      urfather1 (BranchSet T b) 1 = 1 ∧
      (∃ (h0 : 0 ∈ branchSetNoms1 (BranchSet T b)) (h2 : 2 ∈ branchSetNoms1 (BranchSet T b)),
        (canonW1Mk h0, canonW1Mk h2) ∈ canonR1 (BranchSet T b)) ∧
      ¬ EntrySetHasFormula (BranchSet T b)
        (.at1 (urfather1 (BranchSet T b) 0) (.dia1 (.nom1 (urfather1 (BranchSet T b) 2)))) := by
  let e₀ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.neg (.neg (.dia1 (.nom1 1))))), false⟩
  let e₁ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.dia1 (.nom1 1))), false⟩
  let e₂ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.dia1 (.nom1 2)), true⟩
  let e₃ : TabEntry ℕ ℕ ℕ := ⟨.at1 2 (.at2 0 (.nom1 1)), false⟩
  let e₄ : TabEntry ℕ ℕ ℕ := ⟨.at1 2 (.nom1 1), false⟩
  let e₅ : TabEntry ℕ ℕ ℕ := ⟨.at1 1 (.at2 0 (.nom1 1)), false⟩
  let e₆ : TabEntry ℕ ℕ ℕ := ⟨.at1 1 (.nom1 1), false⟩
  let nd₀ : TableauNode ℕ ℕ ℕ := ⟨[e₀], [], []⟩
  let nd₁ := appendNew nd₀ [e₁]
  let nd₂ : TableauNode ℕ ℕ ℕ := ⟨nd₁.entries ++ [e₂, e₃], [e₁.formula], []⟩
  let nd₃ := appendNew nd₂ [e₄]
  let nd₄ := appendNew nd₃ [e₅]
  let nd₅ := appendNew nd₄ [e₆]
  have hs₀ : Step .hpl nd₀ [nd₁] :=
    .negNeg .hpl nd₀ 0 0 (.dia1 (.nom1 1)) false (by simp [nd₀, e₀]) (by simp [nd₀, e₀])
  have hs₁ : Step .hpl nd₁ [nd₂] :=
    .dia1 .hpl nd₁ 0 2 0 (.nom1 1) (by simp [nd₁, e₁]) (by simp [nd₁, nd₀]) (by
      simp only [mem_branchNoms1, nd₁, nd₀, appendNew_entries, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨e, rfl | rfl, he⟩ <;> simp [e₀, e₁] at he)
  have hs₂ : Step .hpl nd₂ [nd₃] :=
    .red1 .hpl nd₂ 2 0 (.nom1 1) false (by simp) (by simp [nd₂, e₃])
      (by simp [nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃])
  have hs₃ : Step .hpl nd₃ [nd₄] :=
    .id1 .hpl nd₃ 2 1 0 (.nom1 1) false false (by simp [nd₃, nd₂, e₃]) (by simp [nd₃, e₄])
      (Or.inl rfl) (by simp [nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄])
  have hs₄ : Step .hpl nd₄ [nd₅] :=
    .id1' .hpl nd₄ 2 1 (.nom1 1) false false (by simp) (by simp [nd₄, nd₃, e₄])
      (by simp [nd₄, nd₃, e₄]) (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅])
  have hnd5 : nd₅.entries = [e₀, e₁, e₂, e₃, e₄, e₅, e₆] := by simp [nd₅, nd₄, nd₃, nd₂, nd₁, nd₀]
  have hopen : ¬ IsClosedEntries nd₅.entries := hnd5 ▸ not_isClosedEntries_of_no_contra
    (fun i a φ acc₂ hm₂ acc₁ hm₁ ↦ by
      have hm₂' : (i = 0 ∧ a = 0 ∧ φ = .neg (.dia1 (.nom1 1))) ∧ acc₂ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₂
      rcases hm₂' with ⟨⟨rfl, rfl, rfl⟩, _⟩; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm₁)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm)
  have hmax : ¬ ∃ ch, Step .hpl nd₅ ch := by
    rintro ⟨ch, hstep⟩
    cases hstep with
    | negNeg i a φ acc hm hn =>
      rw [hnd5] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
        TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
        reduceCtorEq, and_false, false_and, or_false] at hm
      rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩
      exact hn (by rw [hnd5]; simp [e₁])
    | dia1 i j a φ hm hun _ =>
      rw [hnd5] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
        TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.dia1.injEq,
        reduceCtorEq, and_false, false_and, or_false, false_or] at hm
      rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩
      exact hun (by simp [nd₅, nd₄, nd₃, nd₂, e₁])
    | red1 i a s acc hs hm hn =>
      rcases isNom1Lit_iff.mp hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [hnd5] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
          TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.nom1.injEq,
          reduceCtorEq, and_false, false_and, or_false, false_or] at hm
        rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
          exact hn (by rw [hnd5]; simp [e₄, e₆])
      · rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
    | id1 i j a φ acc₁ acc₂ hm₁ hm₂ _ hn =>
      rw [hnd5] at hm₁ hm₂
      have hm₂' : (i = 2 ∧ j = 1) ∧ acc₂ = false ∨ (i = 1 ∧ j = 1) ∧ acc₂ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₂
      have hm₁' : (i = 0 ∧ a = 0 ∧ φ = .neg (.neg (.dia1 (.nom1 1)))) ∧ acc₁ = false ∨
          (i = 0 ∧ a = 0 ∧ φ = .dia1 (.nom1 1)) ∧ acc₁ = false ∨
          (i = 2 ∧ a = 0 ∧ φ = .nom1 1) ∧ acc₁ = false ∨
          (i = 1 ∧ a = 0 ∧ φ = .nom1 1) ∧ acc₁ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₁
      rcases hm₂' with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ <;>
        · rcases hm₁' with ⟨⟨h0, _⟩, _⟩ | ⟨⟨h0, _⟩, _⟩ |
            ⟨⟨_, rfl, rfl⟩, _⟩ | ⟨⟨_, rfl, rfl⟩, _⟩
          · cases h0
          · cases h0
          · exact hn (by rw [hnd5]; simp [e₅])
          · exact hn (by rw [hnd5]; simp [e₅])
    | id1' i j s acc₁ acc₂ hs hm₁ hm₂ hn =>
      rcases isNom1Lit_iff.mp hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hj : j = 1 := by
          rw [hnd5] at hm₂
          have hm₂' : (i = 2 ∧ j = 1) ∧ acc₂ = false ∨ (i = 1 ∧ j = 1) ∧ acc₂ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₂
          rcases hm₂' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        have hk : k = 1 := by
          rw [hnd5] at hm₁
          have hm₁' : (i = 2 ∧ k = 1) ∧ acc₁ = false ∨ (i = 1 ∧ k = 1) ∧ acc₁ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₁
          rcases hm₁' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        subst hj hk; exact hn (by rw [hnd5]; simp [e₆])
      · rw [hnd5] at hm₁; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm₁
    | and _ _ _ _ _ hm | negAnd _ _ _ _ _ hm | dia2 _ _ _ _ _ hm _ _
    | negDia1 _ _ _ _ _ _ hm _ _ | negDia2 _ _ _ _ _ _ _ hm _ _ | at1 _ _ _ _ _ hm _
    | at2 _ _ _ _ _ hm _ | negAt1 _ _ _ _ _ hm _ | negAt2 _ _ _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
    | red2 _ _ _ _ ht hm _ =>
      rcases isNom2Lit_iff.mp ht with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
        (rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm)
    | neg1 _ _ _ hm _ | neg2 _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
    | id2 _ _ _ _ _ _ _ hm₂ _ _ | id2' _ _ _ _ _ _ _ hm₂ _ =>
      rw [hnd5] at hm₂; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm₂
    | dia2d _ _ _ _ hc => exact hc rfl
    | negDia2d _ _ _ _ _ _ hc => exact hc rfl
    | dec _ _ _ _ hc => rcases hc with h | h <;> cases h
    | bridge1 _ _ _ _ hc => cases hc
  obtain ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩ :=
    chainTableau_hpl_six_open_saturated rfl hs₀ hs₁ hs₂ hs₃ hs₄ hopen hmax
  let T := chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅]
  let b : BranchPath := .finite [false, false, false, false, false]
  let S := BranchSet T b
  have hS' : S = { e | e ∈ [e₀, e₁, e₂, e₃, e₄, e₅, e₆] } := by simpa [hnd5] using hS
  have he2S : EntrySetHasFormula S (.at1 0 (.dia1 (.nom1 2))) :=
    ⟨true, by rw [hS', Set.mem_ofPred_eq]; simp [e₂]⟩
  have he4S : EntrySetHasFormula S (.at1 2 (.nom1 1)) :=
    ⟨false, by rw [hS', Set.mem_ofPred_eq]; simp [e₄]⟩
  have he6S : EntrySetHasFormula S (.at1 1 (.nom1 1)) :=
    ⟨false, by rw [hS', Set.mem_ofPred_eq]; simp [e₆]⟩
  have hur0 : urfather1 S 0 = 0 := by
    apply urfather1_eq_self
    rintro ⟨k, hk⟩; rw [mem_urSet1] at hk; rcases hk with ⟨j, ⟨acc, hm⟩, _⟩
    rw [hS', Set.mem_ofPred_eq] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
  have hur2 : urfather1 S 2 = 1 := by
    have hmem := urfather1_mem_urSet1 ⟨1, 1, he4S, he6S⟩
    rw [mem_urSet1] at hmem; rcases hmem with ⟨j, _, ⟨acc, hm⟩⟩
    have hm' : ⟨.at1 j (.nom1 (urfather1 S 2)), acc⟩ ∈ [e₀, e₁, e₂, e₃, e₄, e₅, e₆] := by
      simpa [hS'] using hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm'
    rcases hm' with h | h | h | h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact HplFormula.nom1.inj (HplFormula.at1.inj (TabEntry.mk.inj h).1).2
    · cases h
    · exact HplFormula.nom1.inj (HplFormula.at1.inj (TabEntry.mk.inj h).1).2
  have hur1 : urfather1 S 1 = 1 := (urfather1_eq_of_mem hsat he4S).symm.trans hur2
  have h0S : 0 ∈ branchSetNoms1 S := mem_branchSetNoms1.mpr
    ⟨e₀, by rw [hS', Set.mem_ofPred_eq]; simp, by simp [e₀]⟩
  have h2S : 2 ∈ branchSetNoms1 S := mem_branchSetNoms1.mpr
    ⟨e₂, by rw [hS', Set.mem_ofPred_eq]; simp, by simp [e₂]⟩
  have hrel : (canonW1Mk h0S, canonW1Mk h2S) ∈ canonR1 S :=
    mem_canonR1.mpr ⟨2, rfl, by simpa [canonW1Mk_val, hur0] using he2S⟩
  have hgap : ¬ EntrySetHasFormula S (.at1 (urfather1 S 0) (.dia1 (.nom1 (urfather1 S 2)))) := by
    rw [hur0, hur2, entrySetHasFormula_iff]
    rintro ⟨acc, hm⟩
    rw [hS', Set.mem_ofPred_eq] at hm
    simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
  exact ⟨T, b, by simp, by simp, hT, hmaxT, hb, hopenB, hsat, he2S, he4S, hur0, hur2, hur1,
    ⟨h0S, h2S, hrel⟩, hgap⟩

/-- Direct-urfather accessibility gap for `canonR2Hpl`: on an open saturated maximal `.hpl`
branch rooted at `@_0 @_0 ¬(¬(◇₂ 1))` (with fresh root nominals `0 ∉ (¬(◇₂ 1)).noms1` and
`0 ∉ (¬(◇₂ 1)).noms2`) containing `@_0 ◇₂ 2` and `@_2 1`,
`(canonW2Mk h0, canonW2Mk h2) ∈ canonR2Hpl S` holds with `urfather2 S 0 = 0` and
`urfather2 S 2 = 1`, yet `@_0 ◇₂ 1 ∉ S`. -/
theorem exists_open_saturated_hpl_canonR2Hpl_witness_gap :
    ∃ (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath),
      (0 : ℕ) ∉ (HplFormula.neg (.dia2 (.nom2 (1 : ℕ))) : HplFormula ℕ ℕ ℕ).noms1 ∧
      (0 : ℕ) ∉ (HplFormula.neg (.dia2 (.nom2 (1 : ℕ))) : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsDerivationTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.dia2 (.nom2 1)))))) T ∧
      IsMaximalTableau .hpl (.at1 0 (.at2 0 (.neg (.neg (.dia2 (.nom2 1)))))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated .hpl (BranchSet T b) ∧
      EntrySetHasFormula (BranchSet T b) (.at2 0 (.dia2 (.nom2 2))) ∧
      EntrySetHasFormula (BranchSet T b) (.at2 2 (.nom2 1)) ∧
      urfather2 (BranchSet T b) 0 = 0 ∧ urfather2 (BranchSet T b) 2 = 1 ∧
      urfather2 (BranchSet T b) 1 = 1 ∧
      (∃ (h0 : 0 ∈ branchSetNoms2 (BranchSet T b)) (h2 : 2 ∈ branchSetNoms2 (BranchSet T b)),
        (canonW2Mk h0, canonW2Mk h2) ∈ canonR2Hpl (BranchSet T b)) ∧
      ¬ EntrySetHasFormula (BranchSet T b)
        (.at2 (urfather2 (BranchSet T b) 0) (.dia2 (.nom2 (urfather2 (BranchSet T b) 2)))) := by
  let e₀ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.neg (.neg (.dia2 (.nom2 1))))), false⟩
  let e₁ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 (.dia2 (.nom2 1))), false⟩
  let e₂ : TabEntry ℕ ℕ ℕ := ⟨.at2 0 (.dia2 (.nom2 2)), false⟩
  let e₃ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 2 (.nom2 1)), false⟩
  let e₄ : TabEntry ℕ ℕ ℕ := ⟨.at2 2 (.nom2 1), false⟩
  let e₅ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 1 (.nom2 1)), false⟩
  let e₆ : TabEntry ℕ ℕ ℕ := ⟨.at2 1 (.nom2 1), false⟩
  let nd₀ : TableauNode ℕ ℕ ℕ := ⟨[e₀], [], []⟩
  let nd₁ := appendNew nd₀ [e₁]
  let nd₂ : TableauNode ℕ ℕ ℕ := ⟨nd₁.entries ++ [e₂, e₃], [], [e₁.formula]⟩
  let nd₃ := appendNew nd₂ [e₄]
  let nd₄ := appendNew nd₃ [e₅]
  let nd₅ := appendNew nd₄ [e₆]
  have hs₀ : Step .hpl nd₀ [nd₁] :=
    .negNeg .hpl nd₀ 0 0 (.dia2 (.nom2 1)) false (by simp [nd₀, e₀]) (by simp [nd₀, e₀])
  have hs₁ : Step .hpl nd₁ [nd₂] :=
    .dia2 .hpl nd₁ 0 0 2 (.nom2 1) rfl (by simp [nd₁, e₁]) (by simp [nd₁, nd₀]) (by
      simp only [mem_branchNoms2, nd₁, nd₀, appendNew_entries, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨e, rfl | rfl, he⟩ <;> simp [e₀, e₁] at he)
  have hs₂ : Step .hpl nd₂ [nd₃] :=
    .red2 .hpl nd₂ 0 2 (.nom2 1) false (by simp) (by simp [nd₂, e₃])
      (by simp [nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃])
  have hs₃ : Step .hpl nd₃ [nd₄] :=
    .id2 .hpl nd₃ 0 2 1 (.nom2 1) false false (by simp [nd₃, nd₂, e₃]) (by simp [nd₃, e₄])
      (Or.inl rfl) (by simp [nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄])
  have hs₄ : Step .hpl nd₄ [nd₅] :=
    .id2' .hpl nd₄ 2 1 (.nom2 1) false false (by simp) (by simp [nd₄, nd₃, e₄])
      (by simp [nd₄, nd₃, e₄]) (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅])
  have hnd5 : nd₅.entries = [e₀, e₁, e₂, e₃, e₄, e₅, e₆] := by simp [nd₅, nd₄, nd₃, nd₂, nd₁, nd₀]
  have hopen : ¬ IsClosedEntries nd₅.entries := hnd5 ▸ not_isClosedEntries_of_no_contra
    (fun i a φ acc₂ hm₂ acc₁ hm₁ ↦ by
      have hm₂' : (i = 0 ∧ a = 0 ∧ φ = .neg (.dia2 (.nom2 1))) ∧ acc₂ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₂
      rcases hm₂' with ⟨⟨rfl, rfl, rfl⟩, _⟩; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm₁)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm)
    (fun _ _ _ hm ↦ by simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm)
  have hmax : ¬ ∃ ch, Step .hpl nd₅ ch := by
    rintro ⟨ch, hstep⟩
    cases hstep with
    | negNeg i a φ acc hm hn =>
      rw [hnd5] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
        TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
        reduceCtorEq, and_false, false_and, or_false] at hm
      rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩
      exact hn (by rw [hnd5]; simp [e₁])
    | dia2 i a b φ _ hm hun _ =>
      rw [hnd5] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
        TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.dia2.injEq,
        reduceCtorEq, and_false, false_and, or_false, false_or] at hm
      rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩
      exact hun (by simp [nd₅, nd₄, nd₃, nd₂, e₁])
    | red2 i a t acc ht hm hn =>
      rcases isNom2Lit_iff.mp ht with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [hnd5] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
          TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.nom2.injEq,
          reduceCtorEq, and_false, false_and, or_false, false_or] at hm
        rcases hm with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
          exact hn (by rw [hnd5]; simp [e₄, e₆])
      · rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
    | id2 i a b φ acc₁ acc₂ hm₁ hm₂ _ hn =>
      rw [hnd5] at hm₁ hm₂
      have hm₂' : (a = 2 ∧ b = 1) ∧ acc₂ = false ∨ (a = 1 ∧ b = 1) ∧ acc₂ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₂
      have hm₁' : (i = 0 ∧ a = 0 ∧ φ = .neg (.neg (.dia2 (.nom2 1)))) ∧ acc₁ = false ∨
          (i = 0 ∧ a = 0 ∧ φ = .dia2 (.nom2 1)) ∧ acc₁ = false ∨
          (i = 0 ∧ a = 2 ∧ φ = .nom2 1) ∧ acc₁ = false ∨
          (i = 0 ∧ a = 1 ∧ φ = .nom2 1) ∧ acc₁ = false := by
        simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₁
      rcases hm₂' with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ <;>
        · rcases hm₁' with ⟨⟨_, h0, _⟩, _⟩ | ⟨⟨_, h0, _⟩, _⟩ |
            ⟨⟨rfl, _, rfl⟩, _⟩ | ⟨⟨rfl, _, rfl⟩, _⟩
          · cases h0
          · cases h0
          · exact hn (by rw [hnd5]; simp [e₅])
          · exact hn (by rw [hnd5]; simp [e₅])
    | id2' a b t acc₁ acc₂ ht hm₁ hm₂ hn =>
      rcases isNom2Lit_iff.mp ht with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · have hb : b = 1 := by
          rw [hnd5] at hm₂
          have hm₂' : (a = 2 ∧ b = 1) ∧ acc₂ = false ∨ (a = 1 ∧ b = 1) ∧ acc₂ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₂
          rcases hm₂' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        have hc : c = 1 := by
          rw [hnd5] at hm₁
          have hm₁' : (a = 2 ∧ c = 1) ∧ acc₁ = false ∨ (a = 1 ∧ c = 1) ∧ acc₁ = false := by
            simpa [e₀, e₁, e₂, e₃, e₄, e₅, e₆] using hm₁
          rcases hm₁' with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
        subst hb hc; exact hn (by rw [hnd5]; simp [e₆])
      · rw [hnd5] at hm₁; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm₁
    | and _ _ _ _ _ hm | negAnd _ _ _ _ _ hm | dia1 _ _ _ _ hm _ _
    | negDia1 _ _ _ _ _ _ hm _ _ | negDia2 _ _ _ _ _ _ _ hm _ _ | at1 _ _ _ _ _ hm _
    | at2 _ _ _ _ _ hm _ | negAt1 _ _ _ _ _ hm _ | negAt2 _ _ _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
    | red1 _ _ _ _ hs hm _ =>
      rcases isNom1Lit_iff.mp hs with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        (rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm)
    | neg1 _ _ _ hm _ | neg2 _ _ _ hm _ =>
      rw [hnd5] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
    | id1 _ _ _ _ _ _ _ hm₂ _ _ | id1' _ _ _ _ _ _ _ hm₂ _ =>
      rw [hnd5] at hm₂; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm₂
    | dia2d _ _ _ _ hc => exact hc rfl
    | negDia2d _ _ _ _ _ _ hc => exact hc rfl
    | dec _ _ _ _ hc => rcases hc with h | h <;> cases h
    | bridge1 _ _ _ _ hc => cases hc
  obtain ⟨hT, hmaxT, hb, hopenB, hsat, hS⟩ :=
    chainTableau_hpl_six_open_saturated rfl hs₀ hs₁ hs₂ hs₃ hs₄ hopen hmax
  let T := chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅]
  let b : BranchPath := .finite [false, false, false, false, false]
  let S := BranchSet T b
  have hS' : S = { e | e ∈ [e₀, e₁, e₂, e₃, e₄, e₅, e₆] } := by simpa [hnd5] using hS
  have he2S : EntrySetHasFormula S (.at2 0 (.dia2 (.nom2 2))) :=
    ⟨false, by rw [hS', Set.mem_ofPred_eq]; simp [e₂]⟩
  have he4S : EntrySetHasFormula S (.at2 2 (.nom2 1)) :=
    ⟨false, by rw [hS', Set.mem_ofPred_eq]; simp [e₄]⟩
  have he6S : EntrySetHasFormula S (.at2 1 (.nom2 1)) :=
    ⟨false, by rw [hS', Set.mem_ofPred_eq]; simp [e₆]⟩
  have hur0 : urfather2 S 0 = 0 := by
    apply urfather2_eq_self
    rintro ⟨k, hk⟩; rw [mem_urSet2] at hk; rcases hk with ⟨c', ⟨acc, hm⟩, _⟩
    rw [hS', Set.mem_ofPred_eq] at hm; simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
  have hur2 : urfather2 S 2 = 1 := by
    have hmem := urfather2_mem_urSet2 ⟨1, 1, he4S, he6S⟩
    rw [mem_urSet2] at hmem; rcases hmem with ⟨c', _, ⟨acc, hm⟩⟩
    have hm' : ⟨.at2 c' (.nom2 (urfather2 S 2)), acc⟩ ∈ [e₀, e₁, e₂, e₃, e₄, e₅, e₆] := by
      simpa [hS'] using hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm'
    rcases hm' with h | h | h | h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact HplFormula.nom2.inj (HplFormula.at2.inj (TabEntry.mk.inj h).1).2
    · cases h
    · exact HplFormula.nom2.inj (HplFormula.at2.inj (TabEntry.mk.inj h).1).2
  have hur1 : urfather2 S 1 = 1 := (urfather2_eq_of_mem hsat he4S).symm.trans hur2
  have h0S : 0 ∈ branchSetNoms2 S := mem_branchSetNoms2.mpr
    ⟨e₀, by rw [hS', Set.mem_ofPred_eq]; simp, by simp [e₀]⟩
  have h2S : 2 ∈ branchSetNoms2 S := mem_branchSetNoms2.mpr
    ⟨e₂, by rw [hS', Set.mem_ofPred_eq]; simp, by simp [e₂]⟩
  have hrel : (canonW2Mk h0S, canonW2Mk h2S) ∈ canonR2Hpl S :=
    mem_canonR2Hpl.mpr ⟨2, rfl, by simpa [canonW2Mk_val, hur0] using he2S⟩
  have hgap : ¬ EntrySetHasFormula S (.at2 (urfather2 S 0) (.dia2 (.nom2 (urfather2 S 2)))) := by
    rw [hur0, hur2, entrySetHasFormula_iff]
    rintro ⟨acc, hm⟩
    rw [hS', Set.mem_ofPred_eq] at hm
    simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆] at hm
  exact ⟨T, b, by simp, by simp, hT, hmaxT, hb, hopenB, hsat, he2S, he4S, hur0, hur2, hur1,
    ⟨h0S, h2S, hrel⟩, hgap⟩

end CanonicalModelDefects

section HdplSaturationNecessity

/-- Counterexample showing saturation is indispensable for HdPL model existence: there exists an
open, non-saturated `.hdpl` derivation tableau branch rooted at `@_0 @_0 ¬(¬(p 0 ∧ p 1))` (with
fresh root nominals `0 ∉ (¬(p 0 ∧ p 1)).noms1` and `0 ∉ (¬(p 0 ∧ p 1)).noms2`) containing
`@_0 @_0 ¬(¬(p 0 ∧ p 1))` where `¬(¬(p 0 ∧ p 1))` is a quasi-subformula of the root body yet
fails in the canonical dependent product model. -/
theorem exists_open_nonsaturated_hdpl_model_existence_counterexample :
    ∃ (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath)
      (hT : IsDerivationTableau .hdpl (.at1 0 (.at2 0 (.neg (.neg (.and (.prop 0) (.prop 1)))))) T),
      (0 : ℕ) ∉ (HplFormula.neg (.and (.prop (0 : ℕ)) (.prop 1)) : HplFormula ℕ ℕ ℕ).noms1 ∧
      (0 : ℕ) ∉ (HplFormula.neg (.and (.prop (0 : ℕ)) (.prop 1)) : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ ¬ IsSaturated .hdpl (BranchSet T b) ∧
      IsQuasiSubformula (.neg (.neg (.and (.prop (0 : ℕ)) (.prop 1))) : HplFormula ℕ ℕ ℕ)
        (.neg (.neg (.and (.prop 0) (.prop 1)))) ∧
      ∃ he : EntrySetHasFormula (BranchSet T b)
          (.at1 0 (.at2 0 (.neg (.neg (.and (.prop 0) (.prop 1)))))),
        ¬ dSatisfies (canonR1 (BranchSet T b)) (canonDepR2 (BranchSet T b))
          (canonValP (BranchSet T b)) (canonValN1 T b hT) (canonValN2 T b hT)
          (canonW1Mk (mem_branchSetNoms1_of_entrySetHasFormula_at1_at2 he),
           canonW2Mk (mem_branchSetNoms2_of_entrySetHasFormula_at1_at2 he))
          (.neg (.neg (.and (.prop 0) (.prop 1)))) := by
  let r : HplFormula ℕ ℕ ℕ := .neg (.neg (.and (.prop 0) (.prop 1)))
  let e₀ : TabEntry ℕ ℕ ℕ := ⟨.at1 0 (.at2 0 r), false⟩
  let nd₀ : TableauNode ℕ ℕ ℕ := ⟨[e₀], [], []⟩
  let T := chainTableau [nd₀]
  have hT : IsDerivationTableau .hdpl (.at1 0 (.at2 0 r)) T :=
    chainTableau_isDerivationTableau [nd₀] rfl (.singleton _)
  have hlast := chainTableau_last_eq [nd₀] (List.cons_ne_nil _ _)
  have hb : IsMaximalBranch T (.finite []) :=
    (isMaximalBranch_finite T []).mpr ⟨by simp [T, chainTableau_cons_nil], hlast.2.1, hlast.2.2⟩
  have hS : BranchSet T (.finite []) = { e | e ∈ nd₀.entries } := branchSet_finite_eq hT rfl
  have hopen : ¬ IsClosedBranch T (.finite []) := by
    rw [isClosedBranch_finite_iff hT rfl, isClosedEntries_def]
    rintro (⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, _, h₂⟩ | ⟨a, φ, _, h₂⟩)
    · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc₂, hm₂⟩
      rcases TabEntry.hasFormula_iff.mp h₁ with ⟨acc₁, hm₁⟩
      simp only [nd₀, e₀, r, List.mem_cons, List.not_mem_nil, or_false, TabEntry.mk.injEq,
        HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq] at hm₂
      rcases hm₂ with ⟨⟨rfl, rfl, rfl⟩, _⟩
      simp [nd₀, e₀, r] at hm₁
    · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, hm⟩; simp [nd₀, e₀, r] at hm
    · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, hm⟩; simp [nd₀, e₀, r] at hm
  have hnosat : ¬ IsSaturated .hdpl (BranchSet T (.finite [])) := by
    intro hsat
    have hmem := hsat.negNeg ⟨false, root_mem_branchSet hT (.finite [])⟩
    rw [hS] at hmem; simp [nd₀, e₀, r] at hmem
  have he : EntrySetHasFormula (BranchSet T (.finite [])) (.at1 0 (.at2 0 r)) :=
    entrySetHasFormula_root hT (.finite [])
  refine ⟨T, .finite [], hT, by simp, by simp, hb, hopen, hnosat,
    isQuasiSubformula_refl r, he, fun hsat ↦ ?_⟩
  rw [dSatisfies_neg, dSatisfies_neg, not_not, dSatisfies_and, dSatisfies_prop, mem_canonValP,
    entrySetHasFormula_iff] at hsat
  rcases hsat.1 with ⟨acc, hm⟩
  have hm' : ⟨.at1 (canonW1Mk (mem_branchSetNoms1_of_entrySetHasFormula_at1_at2 he)).1
      (.at2 (canonW2Mk (mem_branchSetNoms2_of_entrySetHasFormula_at1_at2 he)).1 (.prop 0)),
      acc⟩ ∈ { e | e ∈ nd₀.entries } := hS ▸ hm
  simp [nd₀, e₀, r] at hm'

end HdplSaturationNecessity

section DecreasingAxDecSharpness

/-- Refutation of the unguarded decreasing-frame equivalence for `axDec a b` when `a = b` is
permitted. -/
theorem not_forall_isDecreasing_iff_dFrameValid_axDec {P : Type u} {N₁ : Type v} {N₂ : Type w}
    [Nonempty N₂] :
    ¬ ∀ (W₁ W₂ : Type) [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂) (a b : N₂),
        IsDecreasing R₁ R₂ ↔ DFrameValid R₁ R₂ (axDec a b : HplFormula P N₁ N₂) := by
  intro hall
  obtain ⟨a⟩ := ‹Nonempty N₂›
  obtain ⟨W₁, W₂, _, _, _, _, R₁, R₂, hval, hndec⟩ :=
    exists_not_isDecreasing_dFrameValid_axDec_self (P := P) (N₁ := N₁) a
  exact hndec ((hall W₁ W₂ R₁ R₂ a a).mpr hval)

end DecreasingAxDecSharpness

end HplFormula

end Papers.arxiv_2210_09630
