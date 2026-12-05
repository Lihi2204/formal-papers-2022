module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.PathBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Strategy Semantics, Strategic Trees, König's Lemma, and Bounded-Depth Theorems

Formalization of Section 4.3 and Lemma `Lem:stratlength` of Section 5 in Brihaye, Pinchinat,
and Terefenko (`arXiv:2209.10322`):

* Prefix-closed languages and strategic trees (`STree`), leaves, children, finiteness, and depth.
* Lemma `lem:pref` (`stratSTree`): the histories consistent with a strategy `μ` from position `v`
  form an s-tree `T^μ_v = Prefixes(Outcomes(μ)) ∩ Hist(G, v)`.
* Prefixes of s-trees (Definition `def:prefix`, `STree.IsPrefix`) and strategy witnesses
  (Definition `def:witness`, `IsWitness`).
* Lemma `lem:koning` (`isWinningStrategy_reachability_iff_exists_witness`): equivalence between
  winning reachability strategies and existence of finite witnesses, proved via König's lemma.
* Well-formed s-trees, `τ`-s-trees, and strategy semantics `Strat_G(τ)` (`strategySemantics`).
* Lemma `Lem:stratlength` (`exists_mem_strategySemantics_depth_le`): if `Strat_G(τ) ≠ ∅`, then
  there exists `T ∈ Strat_G(τ)` of depth `d ≤ |Pos| × n` where `n` is the number of leaves of `τ`.
-/

public section

namespace Papers.arxiv_2209_10322

universe u v v₁ v₂ w

/-! ### Prefix-closed languages and strategic trees -/

private theorem eq_singleton_of_prefix_singleton {α : Type u} {w : List α} {a : α}
    (hp : w <+: [a]) (hne : w ≠ []) : w = [a] := by
  obtain ⟨r, hr⟩ := hp
  cases w with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
      rw [hr.1]
    | cons _ _ => simp at hr

private theorem prefix_of_prefix_append_singleton_ne {α : Type u} {w h : List α} {a : α}
    (hp : w <+: h ++ [a]) (hne : w ≠ h ++ [a]) : w <+: h := by
  have hle : w.length ≤ h.length := by
    have h1 := hp.length_le
    have h2 : w.length ≠ (h ++ [a]).length := fun heq => hne (List.IsPrefix.eq_of_length hp heq)
    simp only [List.length_append, List.length_singleton] at h1 h2
    omega
  obtain ⟨r, hr⟩ := hp
  have htake := congrArg (List.take h.length) hr
  rw [List.take_left, List.take_append, List.take_of_length_le hle] at htake
  exact ⟨r.take (h.length - w.length), htake⟩

/-- A language `L ⊆ Σ*` is prefix-closed iff every prefix of a word in `L` belongs to `L`
(Section 3). -/
@[expose]
def IsPrefixClosed {Alph : Type u} (L : Set (List Alph)) : Prop :=
  ∀ ⦃w : List Alph⦄, w ∈ L → ∀ ⦃w' : List Alph⦄, w' <+: w → w' ∈ L

/-- A strategic tree (s-tree) over an alphabet `Σ` (Section 4.3): a language `T = ℓ L` where
`ℓ ∈ Σ` is the root and `L` is a non-empty prefix-closed language over `Σ`. -/
@[ext]
structure STree (Alph : Type u) where
  /-- The root symbol `ℓ ∈ Σ`. -/
  root : Alph
  /-- The non-empty prefix-closed suffix language `L ⊆ Σ*`. -/
  suffixes : Set (List Alph)
  /-- The empty suffix belongs to `L` (so `[root] ∈ T`). -/
  nil_mem : [] ∈ suffixes
  /-- `L` is prefix-closed. -/
  prefix_closed : IsPrefixClosed suffixes

namespace STree

variable {Alph : Type u}

/-- The underlying language `T = root · suffixes ⊆ Σ*` of an s-tree `T`. -/
@[expose]
def words (T : STree Alph) : Set (List Alph) :=
  {w | ∃ u ∈ T.suffixes, w = T.root :: u}

/-- The singleton root word `[T.root]` belongs to `T.words`. -/
theorem root_mem_words (T : STree Alph) : [T.root] ∈ T.words :=
  ⟨[], T.nil_mem, rfl⟩

/-- Every word in `T.words` is non-empty. -/
theorem ne_nil_of_mem_words {T : STree Alph} {w : List Alph} (hw : w ∈ T.words) : w ≠ [] := by
  obtain ⟨_, -, rfl⟩ := hw
  exact List.cons_ne_nil _ _

/-- Every word in `T.words` starts with `T.root`. -/
theorem head_eq_root_of_mem_words {T : STree Alph} {w : List Alph} (hw : w ∈ T.words) :
    w.head (ne_nil_of_mem_words hw) = T.root := by
  obtain ⟨_, -, rfl⟩ := hw
  rfl

/-- Every non-empty prefix of a word in `T.words` belongs to `T.words`. -/
theorem mem_words_of_prefix {T : STree Alph} {w₁ w₂ : List Alph} (hw₂ : w₂ ∈ T.words)
    (hpref : w₁ <+: w₂) (hne : w₁ ≠ []) : w₁ ∈ T.words := by
  obtain ⟨u₂, hu₂, rfl⟩ := hw₂
  cases w₁ with
  | nil => exact (hne rfl).elim
  | cons a u₁ =>
    obtain ⟨r, hr⟩ := hpref
    simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, hu⟩ := hr
    exact ⟨u₁, T.prefix_closed hu₂ ⟨r, hu⟩, rfl⟩

/-- Children `Children_T(w)` of a word `w` in an s-tree `T`: one-letter extensions of `w` in `T`. -/
@[expose]
def children (T : STree Alph) (w : List Alph) : Set (List Alph) :=
  {w' | w ∈ T.words ∧ w' ∈ T.words ∧ ∃ a : Alph, w' = w ++ [a]}

/-- Characterization of `T.children w` matching the order-theoretic definition of Section 4.3:
`w'` is a minimal strict prefix extension of `w` in `T`. -/
theorem mem_children_iff_minimal_ext {T : STree Alph} {w w' : List Alph} :
    w' ∈ T.children w ↔
      w ∈ T.words ∧ w' ∈ T.words ∧ w <+: w' ∧ w ≠ w' ∧
        ∀ w'' ∈ T.words, w <+: w'' → w'' <+: w' → w'' = w ∨ w'' = w' := by
  constructor
  · rintro ⟨hw, hw', a, rfl⟩
    refine ⟨hw, hw', List.prefix_append _ _,
      by intro h; have := congrArg List.length h; simp at this,
      fun w'' _ h1 h2 => ?_⟩
    have hl1 := h1.length_le
    have hl2 := h2.length_le
    simp only [List.length_append, List.length_singleton] at hl2
    have hcases : w''.length = w.length ∨ w''.length = w.length + 1 := by omega
    rcases hcases with hlen | hlen
    · exact .inl (List.IsPrefix.eq_of_length h1 hlen.symm).symm
    · exact .inr (List.IsPrefix.eq_of_length h2 (by simp [hlen]))
  · rintro ⟨hw, hw', hpref, hne, hmin⟩
    obtain ⟨r, rfl⟩ := hpref
    cases r with
    | nil => exact (hne (by simp)).elim
    | cons a rs =>
      have hmid_pref : w ++ [a] <+: w ++ a :: rs := by
        have : w ++ a :: rs = (w ++ [a]) ++ rs := by simp
        rw [this]
        exact List.prefix_append _ _
      have hmid_mem : w ++ [a] ∈ T.words :=
        mem_words_of_prefix hw' hmid_pref (by simp)
      rcases hmin (w ++ [a]) hmid_mem (List.prefix_append _ _) hmid_pref with heq | heq
      · have := congrArg List.length heq
        simp at this
      · exact ⟨hw, hw', a, heq.symm⟩

/-- Leaves `Leaves(T)` of an s-tree `T`: words in `T` with no strict prefix extension in `T`
(Section 4.3). -/
@[expose]
def leaves (T : STree Alph) : Set (List Alph) :=
  {w | w ∈ T.words ∧ ∀ w' ∈ T.words, w <+: w' → w' = w}

/-- A word in `T` is a leaf iff it has no children in `T`. -/
theorem mem_leaves_iff_children_empty {T : STree Alph} {w : List Alph} :
    w ∈ T.leaves ↔ w ∈ T.words ∧ T.children w = ∅ := by
  constructor
  · rintro ⟨hw, hmax⟩
    refine ⟨hw, Set.eq_empty_iff_forall_notMem.mpr fun w' hw' => ?_⟩
    obtain ⟨_, hw'mem, a, rfl⟩ := hw'
    have heq := hmax (w ++ [a]) hw'mem (List.prefix_append _ _)
    have := congrArg List.length heq
    simp at this
  · rintro ⟨hw, hempty⟩
    refine ⟨hw, fun w' hw' hpref => ?_⟩
    obtain ⟨r, rfl⟩ := hpref
    cases r with
    | nil => simp
    | cons a rs =>
      exfalso
      have hmid_pref : w ++ [a] <+: w ++ a :: rs := by
        have : w ++ a :: rs = (w ++ [a]) ++ rs := by simp
        rw [this]
        exact List.prefix_append _ _
      have hmid_mem : w ++ [a] ∈ T.words := mem_words_of_prefix hw' hmid_pref (by simp)
      have hchild : w ++ [a] ∈ T.children w := ⟨hw, hmid_mem, a, rfl⟩
      rw [hempty] at hchild
      exact hchild

/-- An s-tree `T` is finite iff its word language `T.words` is finite. -/
@[expose]
def IsFinite (T : STree Alph) : Prop :=
  T.words.Finite

/-- The depth of a finite s-tree `T` is the length of the longest word in `T` (Section 4.3). -/
noncomputable def depth (T : STree Alph) : ℕ :=
  sSup (List.length '' T.words)

/-- Every word in a finite s-tree `T` has length at most `T.depth`. -/
theorem length_le_depth {T : STree Alph} (hfin : T.IsFinite) {w : List Alph} (hw : w ∈ T.words) :
    w.length ≤ T.depth := by
  have hbdd : BddAbove (List.length '' T.words) := (hfin.image List.length).bddAbove
  exact le_csSup hbdd ⟨w, hw, rfl⟩

/-- A finite s-tree `T` has depth `≤ d` iff every word in `T` has length `≤ d`. -/
theorem depth_le_iff {T : STree Alph} (hfin : T.IsFinite) {d : ℕ} :
    T.depth ≤ d ↔ ∀ w ∈ T.words, w.length ≤ d := by
  refine ⟨fun h w hw => (length_le_depth hfin hw).trans h, fun hall => ?_⟩
  have hne : (List.length '' T.words).Nonempty := ⟨[T.root].length, [T.root], T.root_mem_words, rfl⟩
  exact csSup_le hne fun _ ⟨w, hw, hEq⟩ => hEq ▸ hall w hw

/-- Every word in a finite s-tree `T` can be extended to a leaf of `T`. -/
theorem exists_leaf_of_mem_words {T : STree Alph} (hfin : T.IsFinite) {w : List Alph}
    (hw : w ∈ T.words) : ∃ l ∈ T.leaves, w <+: l := by
  have haux : ∀ (k : ℕ) (u : List Alph), u ∈ T.words → T.depth - u.length ≤ k →
      ∃ l ∈ T.leaves, u <+: l := by
    intro k
    induction k with
    | zero =>
      intro u hu hle
      refine ⟨u, ⟨hu, fun u' hu' hpref => ?_⟩, List.prefix_rfl⟩
      have h1 := length_le_depth hfin hu'
      have h2 := hpref.length_le
      exact (List.IsPrefix.eq_of_length hpref (by omega)).symm
    | succ k ih =>
      intro u hu hle
      by_cases hleaf : u ∈ T.leaves
      · exact ⟨u, hleaf, List.prefix_rfl⟩
      · have hne : T.children u ≠ ∅ := by
          intro hempty
          exact hleaf (mem_leaves_iff_children_empty.mpr ⟨hu, hempty⟩)
        obtain ⟨u', -, hu'mem, a, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hle' : T.depth - (u ++ [a]).length ≤ k := by
          have := length_le_depth hfin hu'mem
          simp only [List.length_append, List.length_singleton] at this ⊢
          omega
        obtain ⟨l, hl, hpref⟩ := ih (u ++ [a]) hu'mem hle'
        exact ⟨l, hl, (List.prefix_append _ _).trans hpref⟩
  exact haux (T.depth - w.length) w hw le_rfl

/-- An s-tree `T'` is a prefix of an s-tree `T` iff `root(T') = root(T)`, `T' ⊆ T`, and every
non-leaf node `w ∈ T' \ Leaves(T')` has `Children_{T'}(w) = Children_T(w)`
(Definition `def:prefix`, Section 4.3). -/
@[expose]
def IsPrefix (T' T : STree Alph) : Prop :=
  T'.root = T.root ∧ T'.words ⊆ T.words ∧
    ∀ w ∈ T'.words, w ∉ T'.leaves → T'.children w = T.children w

/-- **König's Lemma for s-trees**: any infinite s-tree over a finite alphabet contains an
infinite branch `ρ : ℕ → Alph` all of whose finite prefixes belong to `T.words`. -/
theorem konig_exists_branch [Finite Alph] {T : STree Alph} (hinf : ¬T.IsFinite) :
    ∃ ρ : ℕ → Alph, ∀ k : ℕ, GameArena.playPrefix ρ k ∈ T.words := by
  classical
  -- A word `w ∈ T.words` is fertile if it has infinitely many extensions in `T.words`.
  let Fertile (w : List Alph) : Prop := {u ∈ T.words | w <+: u}.Infinite
  have hroot_fertile : Fertile [T.root] := by
    have heq : {u ∈ T.words | [T.root] <+: u} = T.words := by
      ext u
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hu
      obtain ⟨r, -, rfl⟩ := hu
      exact ⟨r, rfl⟩
    rw [show Fertile [T.root] ↔ {u ∈ T.words | [T.root] <+: u}.Infinite from Iff.rfl, heq]
    exact hinf
  -- Every fertile word `w ∈ T.words` has a fertile child `w ++ [a] ∈ T.words`.
  have hstep : ∀ w, w ∈ T.words → Fertile w →
      ∃ a : Alph, (w ++ [a]) ∈ T.words ∧ Fertile (w ++ [a]) := by
    intro w hw hfw
    by_contra hno
    push Not at hno
    have hsub : {u ∈ T.words | w <+: u} ⊆ {w} ∪ ⋃ a : Alph, {u ∈ T.words | (w ++ [a]) <+: u} := by
      intro u ⟨hu, hpref⟩
      obtain ⟨r, rfl⟩ := hpref
      cases r with
      | nil => exact .inl (by simp)
      | cons a rs =>
        refine .inr (Set.mem_iUnion.mpr ⟨a, hu, ?_⟩)
        have : w ++ a :: rs = (w ++ [a]) ++ rs := by simp
        rw [this]
        exact List.prefix_append _ _
    have hfin_each : ∀ a : Alph, {u ∈ T.words | (w ++ [a]) <+: u}.Finite := by
      intro a
      by_cases hmem : (w ++ [a]) ∈ T.words
      · exact Set.not_infinite.mp (hno a hmem)
      · have hempty : {u ∈ T.words | (w ++ [a]) <+: u} = ∅ := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hu hpref
          exact hmem (mem_words_of_prefix hu hpref (by simp))
        rw [hempty]
        exact Set.finite_empty
    have hfin_union : ({w} ∪ ⋃ a : Alph, {u ∈ T.words | (w ++ [a]) <+: u}).Finite :=
      (Set.finite_singleton w).union (Set.finite_iUnion hfin_each)
    exact hfw (hfin_union.subset hsub)
  -- Build an infinite chain of fertile words inductively.
  let chain : ℕ → {w : List Alph // w ∈ T.words ∧ Fertile w} := fun n =>
    Nat.rec ⟨[T.root], T.root_mem_words, hroot_fertile⟩
      (fun _ cur =>
        let h := hstep cur.1 cur.2.1 cur.2.2
        ⟨cur.1 ++ [h.choose], h.choose_spec.1, h.choose_spec.2⟩) n
  have hlen : ∀ n, (chain n).1.length = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [chain, ih]
  have hpref : ∀ {m n}, m ≤ n → (chain m).1 <+: (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (List.prefix_append _ _)
  let ρ : ℕ → Alph := fun k => (chain k).1[k]'(by rw [hlen]; omega)
  have hchain_eq : ∀ k, (chain k).1 = GameArena.playPrefix ρ k := by
    intro k
    apply List.ext_getElem
    · rw [hlen, GameArena.length_playPrefix]
    · intro i hi₁ hi₂
      rw [GameArena.getElem_playPrefix]
      have hik : i ≤ k := by rw [hlen] at hi₁; omega
      obtain ⟨r, hr⟩ := hpref hik
      have hopt := congrArg (fun l => l[i]?) hr
      have hii : i < (chain i).1.length := by rw [hlen]; omega
      rw [List.getElem?_append_left hii, List.getElem?_eq_getElem hii,
        List.getElem?_eq_getElem hi₁] at hopt
      exact (Option.some.inj hopt).symm
  exact ⟨ρ, fun k => hchain_eq k ▸ (chain k).2.1⟩

end STree

/-! ### Strategy s-trees (`lem:pref`), witnesses (`def:witness`), and Lemma `lem:koning` -/

section StrategyTrees

variable {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}

/-- The language `Prefixes(Outcomes(μ)) ∩ Hist(G, v)` associated with a strategy `μ` of player `j`
from position `v` (Lemma `lem:pref`, Section 4.3). -/
@[expose]
def stratSTreeLanguage (G : GameArena Pos Act₁ Act₂ PropVar) {j : Player}
    (μ : G.Strategy j) (v : Pos) : Set (List Pos) :=
  {h | (∃ ρ ∈ G.outcomes μ, ∃ k : ℕ, h = GameArena.playPrefix ρ k) ∧ h ∈ G.historiesFrom v}

/-- Characterization of `stratSTreeLanguage` for an Attacker strategy `μ`: it consists precisely
of all histories starting at `v` that are consistent with `μ`. -/
theorem mem_stratSTreeLanguage_attacker_iff [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁) (v : Pos) {h : List Pos} :
    h ∈ stratSTreeLanguage G (j := .attacker) (fun x => ULift.up (μ x)) v ↔
      G.IsConsistentHistory₁ μ h ∧ ∃ rest, h = v :: rest := by
  constructor
  · rintro ⟨⟨ρ, ⟨hρ, hcons⟩, k, rfl⟩, -, rest, hrest⟩
    exact ⟨hcons k, rest, hrest⟩
  · rintro ⟨hcons, rest, hrest⟩
    obtain ⟨ρ, hρ, hpre⟩ := hcons.exists_mem_outcomes₁
    exact ⟨⟨ρ, hρ, h.length - 1, hpre⟩, hcons.1, rest, hrest⟩

/-- Characterization of `stratSTreeLanguage` for a Defender strategy `μ`: it consists precisely
of all histories starting at `v` that are consistent with `μ`. -/
theorem mem_stratSTreeLanguage_defender_iff [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₂) (v : Pos) {h : List Pos} :
    h ∈ stratSTreeLanguage G (j := .defender) (fun x => ULift.up (μ x)) v ↔
      G.IsConsistentHistory₂ μ h ∧ ∃ rest, h = v :: rest := by
  constructor
  · rintro ⟨⟨ρ, ⟨hρ, hcons⟩, k, rfl⟩, -, rest, hrest⟩
    exact ⟨hcons k, rest, hrest⟩
  · rintro ⟨hcons, rest, hrest⟩
    obtain ⟨ρ, hρ, hpre⟩ := hcons.exists_mem_outcomes₂
    exact ⟨⟨ρ, hρ, h.length - 1, hpre⟩, hcons.1, rest, hrest⟩

/-- **Lemma `lem:pref`** (Section 4.3): for any player `j`, strategy `μ` for player `j`, and
position `v ∈ Pos`, the language `T^μ_v = Prefixes(Outcomes(μ)) ∩ Hist(G, v)` forms a strategic
tree over `Pos` with root `v`. -/
def stratSTree [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (j : Player) (μ : G.Strategy j) (v : Pos) : STree Pos where
  root := v
  suffixes := {u | (v :: u) ∈ stratSTreeLanguage G μ v}
  nil_mem := by
    have hhist : G.IsHistory [v] := (G.isHistory_iff_isStepChain).mpr (IsStepChain.singleton v)
    cases j with
    | attacker =>
      have hc : G.IsConsistentHistory₁ (fun x => (μ x).down) [v] :=
        ⟨hhist, fun i hi => by simp at hi⟩
      obtain ⟨ρ, hρ, hpre⟩ := hc.exists_mem_outcomes₁
      exact ⟨⟨ρ, hρ, 0, by simpa using hpre⟩, hhist, [], rfl⟩
    | defender =>
      have hc : G.IsConsistentHistory₂ (fun x => (μ x).down) [v] :=
        ⟨hhist, fun i hi => by simp at hi⟩
      obtain ⟨ρ, hρ, hpre⟩ := hc.exists_mem_outcomes₂
      exact ⟨⟨ρ, hρ, 0, by simpa using hpre⟩, hhist, [], rfl⟩
  prefix_closed := by
    intro u hu u' hpref
    obtain ⟨⟨ρ, hρ, k, heq⟩, hh, -, -⟩ := hu
    have hv_pref : (v :: u') <+: (v :: u) := List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
    have hlen : (v :: u').length ≤ k + 1 := by
      have := hv_pref.length_le
      rw [heq, GameArena.length_playPrefix] at this
      exact this
    have heq' : v :: u' = GameArena.playPrefix ρ u'.length := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        obtain ⟨r, hr⟩ := hv_pref
        have hopt := congrArg (fun l => l[i]?) (hr.trans heq)
        have hlt : i < (GameArena.playPrefix ρ k).length := by
          rw [GameArena.length_playPrefix]
          simp only [List.length_cons] at hi₁ hlen
          omega
        rw [List.getElem?_append_left hi₁, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hlt] at hopt
        simpa [GameArena.getElem_playPrefix] using Option.some.inj hopt
    exact ⟨⟨ρ, hρ, u'.length, heq'⟩, hh.of_prefix hv_pref (List.cons_ne_nil _ _), u', rfl⟩

/-- **Lemma `lem:pref` (equality statement)**: the words of `stratSTree G j μ v` coincide with
`Prefixes(Outcomes(μ)) ∩ Hist(G, v)`. -/
theorem stratSTree_words_eq [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (j : Player) (μ : G.Strategy j) (v : Pos) :
    (stratSTree G j μ v).words = stratSTreeLanguage G μ v := by
  ext h
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hh
    obtain ⟨h1, h2, u, rfl⟩ := hh
    exact ⟨u, ⟨h1, h2, u, rfl⟩, rfl⟩

/-- The root of `stratSTree G j μ v` is `v`. -/
@[simp]
theorem stratSTree_root [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (j : Player) (μ : G.Strategy j) (v : Pos) :
    (stratSTree G j μ v).root = v := by rfl

/-- Strategic tree `T^μ_v` associated with an Attacker strategy `μ : G.Strategy₁` from `v`. -/
@[expose]
def stratSTree₁ [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (μ : G.Strategy₁) (v : Pos) : STree Pos :=
  stratSTree G .attacker (fun x => ULift.up (μ x)) v

/-- The root of `stratSTree₁ G μ v` is `v`. -/
@[simp]
theorem stratSTree₁_root [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (μ : G.Strategy₁) (v : Pos) :
    (stratSTree₁ G μ v).root = v := by rfl

/-- Membership characterization for `stratSTree₁ G μ v`. -/
theorem mem_stratSTree₁_iff [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (μ : G.Strategy₁) (v : Pos) {h : List Pos} :
    h ∈ (stratSTree₁ G μ v).words ↔ G.IsConsistentHistory₁ μ h ∧ ∃ rest, h = v :: rest := by
  have h1 := stratSTree_words_eq G .attacker (fun x => ULift.up (μ x)) v
  have h2 : h ∈ (stratSTree₁ G μ v).words ↔ h ∈ stratSTreeLanguage G (j := .attacker)
      (fun x => ULift.up (μ x)) v := by
    rw [stratSTree₁, h1]
  exact h2.trans (mem_stratSTreeLanguage_attacker_iff G μ v)

/-- Children of a history `h` in `stratSTree₁ G μ v` are precisely the one-step transitions
`h ++ [δ(last(h), (μ(h), a₂))]` over all Defender actions `a₂ ∈ Act₂`. -/
theorem mem_children_stratSTree₁_iff [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁) (v : Pos)
    {h u : List Pos} (hh : h ∈ (stratSTree₁ G μ v).words) :
    u ∈ (stratSTree₁ G μ v).children h ↔
      ∃ a₂ : Act₂,
        u = h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh))
          (μ ⟨h, ((mem_stratSTree₁_iff G μ v).mp hh).1.1⟩) a₂] := by
  obtain ⟨hcons, rest, hrest⟩ := (mem_stratSTree₁_iff G μ v).mp hh
  constructor
  · rintro ⟨-, hu, a, rfl⟩
    obtain ⟨hu_cons, -, -⟩ := (mem_stratSTree₁_iff G μ v).mp hu
    obtain ⟨_, hstep⟩ := hu_cons
    have hpos : 0 < h.length := List.length_pos_iff.mpr hcons.1.ne_nil
    have hi : (h.length - 1) + 1 < (h ++ [a]).length := by simp; omega
    obtain ⟨a₂, ha₂⟩ := hstep (h.length - 1) hi
    have htake : (h ++ [a]).take (h.length - 1 + 1) = h := by
      have : h.length - 1 + 1 = h.length := by omega
      rw [this, List.take_left]
    have hlast : (h ++ [a])[h.length - 1]'(by simp) = h.getLast hcons.1.ne_nil := by
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    have hnext : (h ++ [a])[h.length - 1 + 1]'hi = a := by
      have : h.length - 1 + 1 = h.length := by omega
      simp [this]
    refine ⟨a₂, ?_⟩
    rw [hlast, hnext] at ha₂
    have ha₂' : G.trans (h.getLast hcons.1.ne_nil) (μ ⟨h, hcons.1⟩) a₂ = a := by
      simpa only [htake] using ha₂
    rw [ha₂']
  · rintro ⟨a₂, rfl⟩
    have hnext_cons := hcons.append_trans a₂
    have hnext_mem : h ++ [G.trans (h.getLast hcons.1.ne_nil) (μ ⟨h, hcons.1⟩) a₂] ∈
        (stratSTree₁ G μ v).words := by
      rw [mem_stratSTree₁_iff]
      refine ⟨hnext_cons, rest ++ [G.trans (h.getLast hcons.1.ne_nil) (μ ⟨h, hcons.1⟩) a₂], ?_⟩
      simp [hrest]
    exact ⟨hh, hnext_mem, _, rfl⟩

/-- A finite s-tree `T` is a **witness** of an Attacker strategy `μ` from position `v` for
reachability condition `W₁ ⊆ Pos` iff `T` is a finite prefix of `T^μ_v` and every leaf of `T`
ends in `W₁` (Definition `def:witness` and its generalisation, Section 4.3). -/
@[expose]
def IsWitness [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (μ : G.Strategy₁) (v : Pos) (W₁ : Set Pos) (T : STree Pos) : Prop :=
  T.IsFinite ∧ T.IsPrefix (stratSTree₁ G μ v) ∧
    ∀ h ∈ T.leaves, ∃ hne : h ≠ [], h.getLast hne ∈ W₁

/-- Specialization of `IsWitness` to a leaf attack tree `φ` (`W₁ = {u | u ⊨ φ}`). -/
@[expose]
def IsFormulaWitness [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (μ : G.Strategy₁) (v : Pos) (φ : BoolFormula PropVar) (T : STree Pos) : Prop :=
  IsWitness G μ v (G.formulaTarget φ) T

/-- Every play `ρ ∈ Outcomes(μ) ∩ Plays(G, v)` passes through a leaf of any finite prefix `T`
of `stratSTree₁ G μ v`. -/
theorem exists_playPrefix_mem_leaves_of_isPrefix [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁) (v : Pos) {T : STree Pos}
    (hfin : T.IsFinite) (hpref : T.IsPrefix (stratSTree₁ G μ v))
    {ρ : ℕ → Pos} (hρ : ρ ∈ G.outcomes₁ μ ∩ G.playsFrom v) :
    ∃ k : ℕ, GameArena.playPrefix ρ k ∈ T.leaves := by
  have hroot_eq : T.root = v := hpref.1
  have hroot : GameArena.playPrefix ρ 0 ∈ T.words := by
    rw [GameArena.playPrefix_zero, hρ.2.2, ← hroot_eq]
    exact T.root_mem_words
  have hstep_mem : ∀ k, GameArena.playPrefix ρ k ∈ (stratSTree₁ G μ v).words := by
    intro k
    rw [mem_stratSTree₁_iff]
    refine ⟨hρ.1.2 k, (List.range k).map (fun i => ρ (i + 1)), ?_⟩
    rw [GameArena.playPrefix_eq_cons, hρ.2.2]
  -- Take the maximal `k ≤ T.depth` such that `playPrefix ρ k ∈ T.words`.
  classical
  let S_k : Finset ℕ := (Finset.range (T.depth + 1)).filter fun k =>
    GameArena.playPrefix ρ k ∈ T.words
  have h0_mem : 0 ∈ S_k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hroot⟩
  let k := S_k.max' ⟨0, h0_mem⟩
  have hk_mem : GameArena.playPrefix ρ k ∈ T.words :=
    (Finset.mem_filter.mp (Finset.max'_mem S_k ⟨0, h0_mem⟩)).2
  refine ⟨k, ?_⟩
  by_contra hnotleaf
  have hchild_eq := hpref.2.2 (GameArena.playPrefix ρ k) hk_mem hnotleaf
  have hnext_in_strat : GameArena.playPrefix ρ (k + 1) ∈ (stratSTree₁ G μ v).children
      (GameArena.playPrefix ρ k) :=
    ⟨hstep_mem k, hstep_mem (k + 1), ρ (k + 1), GameArena.playPrefix_succ ρ k⟩
  rw [← hchild_eq] at hnext_in_strat
  have hnext_in_T : GameArena.playPrefix ρ (k + 1) ∈ T.words := hnext_in_strat.2.1
  have hlen := STree.length_le_depth hfin hnext_in_T
  rw [GameArena.length_playPrefix] at hlen
  have hk1_mem : k + 1 ∈ S_k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnext_in_T⟩
  have hle := Finset.le_max' S_k (k + 1) hk1_mem
  omega

/-- **Lemma `lem:koning`** (Section 4.3): an Attacker strategy `μ` is winning for the reachability
game `(G, W₁)` from position `v ∈ Pos` if and only if there exists a finite witness s-tree `T`
of `μ` from `v`. -/
theorem isWinningStrategy_reachability_iff_exists_witness [Finite Pos] [Nonempty Act₁]
    [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁)
    (W₁ : Set Pos) (v : Pos) :
    G.IsWinningStrategy (G.reachabilityWin W₁) v μ ↔ ∃ T : STree Pos, IsWitness G μ v W₁ T := by
  constructor
  · intro hwin
    -- Cut `stratSTree₁ G μ v` at the first visit to `W₁`.
    let T : STree Pos :=
      { root := v
        suffixes := {u | (v :: u) ∈ (stratSTree₁ G μ v).words ∧
          ∀ w', w' <+: v :: u → w' ≠ v :: u → ∀ hne : w' ≠ [], w'.getLast hne ∉ W₁}
        nil_mem := by
          refine ⟨(stratSTree₁ G μ v).root_mem_words, fun w' hpref hne_eq hne => ?_⟩
          exact (hne_eq (eq_singleton_of_prefix_singleton hpref hne)).elim
        prefix_closed := by
          intro u ⟨hu, hcut⟩ u' hpref
          have hvpref : (v :: u') <+: (v :: u) := List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
          refine ⟨STree.mem_words_of_prefix hu hvpref (List.cons_ne_nil _ _),
            fun w' hw' hne_eq hne => ?_⟩
          have hne_u : w' ≠ v :: u := by
            intro heq
            have h1 := hw'.length_le
            have h2 := hvpref.length_le
            have hlen_eq : w'.length = (v :: u').length := by
              rw [heq] at h1 ⊢
              omega
            exact hne_eq (List.IsPrefix.eq_of_length hw' hlen_eq)
          exact hcut w' (hw'.trans hvpref) hne_u hne }
    have hT_words : ∀ h, h ∈ T.words ↔
        h ∈ (stratSTree₁ G μ v).words ∧
          ∀ w', w' <+: h → w' ≠ h → ∀ hne : w' ≠ [], w'.getLast hne ∉ W₁ := by
      intro h
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · rintro ⟨hh, hcut⟩
        obtain ⟨_, u, rfl⟩ := (mem_stratSTree₁_iff G μ v).mp hh
        exact ⟨u, ⟨hh, hcut⟩, rfl⟩
    have hT_pref : T.IsPrefix (stratSTree₁ G μ v) := by
      refine ⟨rfl, fun h hh => ((hT_words h).mp hh).1, fun h hh hnotleaf => ?_⟩
      -- Since `h ∉ T.leaves`, `h` has a child in `T`, hence `last(h) ∉ W₁`.
      have hnotW : h.getLast (STree.ne_nil_of_mem_words hh) ∉ W₁ := by
        have hch_ne : T.children h ≠ ∅ := fun hemp =>
          hnotleaf (STree.mem_leaves_iff_children_empty.mpr ⟨hh, hemp⟩)
        obtain ⟨u, -, hu, a, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hch_ne
        have hcut := ((hT_words (h ++ [a])).mp hu).2
        exact hcut h (List.prefix_append _ _)
          (by intro heq; have := congrArg List.length heq; simp at this)
          (STree.ne_nil_of_mem_words hh)
      ext u
      constructor
      · rintro ⟨_, hu, a, rfl⟩
        exact ⟨((hT_words h).mp hh).1, ((hT_words _).mp hu).1, a, rfl⟩
      · rintro ⟨_, hu, a, rfl⟩
        refine ⟨hh, (hT_words _).mpr ⟨hu, fun w' hw' hne_eq hne => ?_⟩, a, rfl⟩
        have hw'_pref_h : w' <+: h := prefix_of_prefix_append_singleton_ne hw' hne_eq
        by_cases heq : w' = h
        · subst heq; exact hnotW
        · exact ((hT_words h).mp hh).2 w' hw'_pref_h heq hne
    have hT_leaves : ∀ h ∈ T.leaves, ∃ hne : h ≠ [], h.getLast hne ∈ W₁ := by
      intro h hl
      have hh : h ∈ T.words := hl.1
      have hne := STree.ne_nil_of_mem_words hh
      refine ⟨hne, ?_⟩
      by_contra hnotW
      obtain ⟨a₂₀⟩ := ‹Nonempty Act₂›
      have hstrat := ((hT_words h).mp hh).1
      set u := G.trans (h.getLast hne) (μ ⟨h, ((mem_stratSTree₁_iff G μ v).mp hstrat).1.1⟩) a₂₀
      have hu_strat : (h ++ [u]) ∈ (stratSTree₁ G μ v).words :=
        ((mem_children_stratSTree₁_iff G μ v hstrat).mpr ⟨a₂₀, rfl⟩).2.1
      have hu_T : (h ++ [u]) ∈ T.words := by
        rw [hT_words]
        refine ⟨hu_strat, fun w' hw' hne_eq hne' => ?_⟩
        have hw'_pref_h : w' <+: h := prefix_of_prefix_append_singleton_ne hw' hne_eq
        by_cases heq : w' = h
        · subst heq; exact hnotW
        · exact ((hT_words h).mp hh).2 w' hw'_pref_h heq hne'
      have heq := hl.2 (h ++ [u]) hu_T (List.prefix_append _ _)
      have := congrArg List.length heq
      simp at this
    -- Prove `T.IsFinite` by König's Lemma!
    have hT_fin : T.IsFinite := by
      by_contra hinf
      obtain ⟨ρ, hρ⟩ := STree.konig_exists_branch hinf
      have hρ_strat : ∀ k, GameArena.playPrefix ρ k ∈ (stratSTree₁ G μ v).words :=
        fun k => ((hT_words _).mp (hρ k)).1
      have hρ_play : G.IsPlay ρ := by
        intro i
        have hch := ((mem_stratSTree₁_iff G μ v).mp (hρ_strat (i + 1))).1.1.isStepChain
        have hstep := (IsStepChain.iff_forall_getElem.mp hch).2 i (by simp)
        simpa only [GameArena.toTransitionSystem_trans, GameArena.getElem_playPrefix] using hstep
      have hρ_out : ρ ∈ G.outcomes₁ μ :=
        ⟨hρ_play, fun k => ((mem_stratSTree₁_iff G μ v).mp (hρ_strat k)).1⟩
      have hρ_from : ρ ∈ G.playsFrom v := by
        refine ⟨hρ_play, ?_⟩
        have h0 := (mem_stratSTree₁_iff G μ v).mp (hρ_strat 0)
        obtain ⟨_, rest, hrest⟩ := h0
        simp only [GameArena.playPrefix_zero, List.cons.injEq] at hrest
        exact hrest.1
      obtain ⟨-, i, hiW⟩ := hwin ⟨hρ_out, hρ_from⟩
      have hcut := ((hT_words _).mp (hρ (i + 1))).2
      have hpref_i : GameArena.playPrefix ρ i <+: GameArena.playPrefix ρ (i + 1) :=
        GameArena.playPrefix_isPrefix_of_le ρ (Nat.le_succ i)
      have hne_i : GameArena.playPrefix ρ i ≠ GameArena.playPrefix ρ (i + 1) := by
        intro heq
        have := congrArg List.length heq
        simp at this
      have hnot := hcut (GameArena.playPrefix ρ i) hpref_i hne_i (GameArena.playPrefix_ne_nil ρ i)
      rw [GameArena.getLast_playPrefix] at hnot
      exact hnot hiW
    exact ⟨T, hT_fin, hT_pref, hT_leaves⟩
  · rintro ⟨T, hfin, hpref, hleaves⟩ ρ hρ
    obtain ⟨k, hk⟩ := exists_playPrefix_mem_leaves_of_isPrefix G μ v hfin hpref hρ
    obtain ⟨hne, hlast⟩ := hleaves _ hk
    refine ⟨hρ.2.1, k, ?_⟩
    rwa [GameArena.getLast_playPrefix] at hlast

end StrategyTrees

/-! ### Strategy semantics (`Strat_G(τ)`) and Lemma `Lem:stratlength` -/

section StrategySemantics

variable {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}

/-- An s-tree `T` is **well-formed** in arena `G` iff there exists an Attacker strategy `μ` and
a position `v` such that `T` is a prefix of `T^μ_v` (Section 4.3). -/
@[expose]
def WellFormedSTree [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (T : STree Pos) : Prop :=
  ∃ (μ : G.Strategy₁) (v : Pos), T.IsPrefix (stratSTree₁ G μ v)

/-- A `τ`-s-tree is a finite s-tree `T` over `Pos` whose leaves belong to `Paths_G(τ)`
(Section 4.3, Definition 4.16). -/
@[expose]
def IsAttackSTree (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    (T : STree Pos) : Prop :=
  T.IsFinite ∧ T.leaves ⊆ arenaPathSemantics G τ

/-- The **strategy semantics** `Strat_G(τ)` of an attack tree `τ` over game arena `G` is the
set of all well-formed `τ`-s-trees (Section 4.3, Definition 4.17). -/
@[expose]
def strategySemantics [Nonempty Act₁] [Nonempty Act₂] (G : GameArena Pos Act₁ Act₂ PropVar)
    (τ : AttackTree PropVar) : Set (STree Pos) :=
  {T | WellFormedSTree G T ∧ IsAttackSTree G τ T}

/-- Specialization to a leaf attack tree `φ` (Section 4.3, remark after Definition 4.17):
`T ∈ Strat_G(φ)` iff `T` is a witness in the reachability game `(G, φ)` for some strategy `μ`
and starting position `v`. -/
theorem mem_strategySemantics_leaf_iff [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (φ : BoolFormula PropVar) {T : STree Pos} :
    T ∈ strategySemantics G (.leaf φ) ↔
      ∃ (μ : G.Strategy₁) (v : Pos), IsFormulaWitness G μ v φ T := by
  constructor
  · rintro ⟨⟨μ, v, hpref⟩, hfin, hleaves⟩
    refine ⟨μ, v, hfin, hpref, fun h hl => ?_⟩
    obtain ⟨hpath, hsat⟩ := hleaves hl
    exact ⟨hpath.ne_nil, hsat⟩
  · rintro ⟨μ, v, hfin, hpref, hleaves⟩
    refine ⟨⟨μ, v, hpref⟩, hfin, fun h hl => ?_⟩
    obtain ⟨hne, hsat⟩ := hleaves h hl
    have hstrat := hpref.2.1 hl.1
    have hpath : G.toTransitionSystem.IsPath h :=
      ((mem_stratSTree₁_iff G μ v).mp hstrat).1.1.isStepChain
    exact ⟨hpath, hsat⟩

/-! ### Concurrent reachability attractor and Lemma `Lem:stratlength` -/

/-- Bounded-step pure Attacker attractor `Attr_k(W)` for a concurrent transition function
`step : State → Act₁ → Act₂ → State`. -/
@[expose]
def concurrentAttractor {State : Type u} (step : State → Act₁ → Act₂ → State)
    (W : Set State) : ℕ → Set State
  | 0 => W
  | k + 1 =>
      concurrentAttractor step W k ∪
        {s | ∃ a₁ : Act₁, ∀ a₂ : Act₂, step s a₁ a₂ ∈ concurrentAttractor step W k}

/-- Monotonicity of `concurrentAttractor` in the step bound. -/
theorem concurrentAttractor_mono {State : Type u} (step : State → Act₁ → Act₂ → State)
    (W : Set State) {k m : ℕ} (hkm : k ≤ m) :
    concurrentAttractor step W k ⊆ concurrentAttractor step W m := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- Product state transition on `Pos × List Bool` combining `G.trans` with `stepMem`. -/
noncomputable def prodStep (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    (st : Pos × List Bool) (a₁ : Act₁) (a₂ : Act₂) : Pos × List Bool :=
  let v' := G.trans st.1 a₁ a₂
  (v', (stepMem G.toTransitionSystem τ true st.2 v').2.2)

/-- Product target set: states `(v, m)` where `everMem τ m = true`. -/
@[expose]
def prodTarget (τ : AttackTree PropVar) : Set (Pos × List Bool) :=
  {st | everMem τ st.2 = true}

/-- Any finite witness `T ∈ Strat_G(τ)` witnesses membership of `(T.root, m₀)` in the bounded
product attractor `concurrentAttractor (prodStep G τ) (prodTarget τ) (T.depth - 1)`. -/
theorem root_mem_concurrentAttractor_of_mem_strategySemantics [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    {T : STree Pos} (hT : T ∈ strategySemantics G τ) :
    (T.root, (runMem G.toTransitionSystem τ [T.root]).2.2) ∈
      concurrentAttractor (prodStep G τ) (prodTarget τ) (T.depth - 1) := by
  obtain ⟨⟨μ, v, hpref⟩, hfin, hleaves⟩ := hT
  have hroot_eq : T.root = v := hpref.1
  -- Show by induction on `k` that for every `h ∈ T.words` with `T.depth - h.length ≤ k`,
  -- `(last(h), (runMem τ h).2.2) ∈ concurrentAttractor k`.
  have haux : ∀ (k : ℕ) (h : List Pos) (hh : h ∈ T.words), T.depth - h.length ≤ k →
      (h.getLast (STree.ne_nil_of_mem_words hh), (runMem G.toTransitionSystem τ h).2.2) ∈
        concurrentAttractor (prodStep G τ) (prodTarget τ) k := by
    intro k
    induction k with
    | zero =>
      intro h hh hle
      have hleaf : h ∈ T.leaves := by
        refine ⟨hh, fun w hw hpr => ?_⟩
        have h1 := STree.length_le_depth hfin hw
        have h2 := hpr.length_le
        exact (List.IsPrefix.eq_of_length hpr (by omega)).symm
      have hsem : h ∈ arenaPathSemantics G τ := hleaves hleaf
      have hpath := pathSemantics_subset_paths G.toTransitionSystem τ hsem
      have hev := (runMem_iff_pathSemantics G.toTransitionSystem τ h hpath).2.mpr
        ⟨h, List.prefix_rfl, hsem⟩
      have hread := (runMem_length_and_ever G.toTransitionSystem τ h).2
      exact hread.symm.trans hev
    | succ k ih =>
      intro h hh hle
      by_cases hleaf : h ∈ T.leaves
      · have hsem : h ∈ arenaPathSemantics G τ := hleaves hleaf
        have hpath := pathSemantics_subset_paths G.toTransitionSystem τ hsem
        have hev := (runMem_iff_pathSemantics G.toTransitionSystem τ h hpath).2.mpr
          ⟨h, List.prefix_rfl, hsem⟩
        have hread := (runMem_length_and_ever G.toTransitionSystem τ h).2
        exact concurrentAttractor_mono _ _ (Nat.zero_le _) (hread.symm.trans hev)
      · right
        have hstrat := hpref.2.1 hh
        have hhist := ((mem_stratSTree₁_iff G μ v).mp hstrat).1.1
        refine ⟨μ ⟨h, hhist⟩, fun a₂ => ?_⟩
        have hchild_strat := (mem_children_stratSTree₁_iff G μ v hstrat).mpr ⟨a₂, rfl⟩
        rw [← hpref.2.2 h hh hleaf] at hchild_strat
        have hu_mem : h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh))
            (μ ⟨h, hhist⟩) a₂] ∈ T.words := hchild_strat.2.1
        have hle' : T.depth - (h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh))
            (μ ⟨h, hhist⟩) a₂]).length ≤ k := by
          have := STree.length_le_depth hfin hu_mem
          simp only [List.length_append, List.length_singleton] at this ⊢
          omega
        have hrec := ih _ hu_mem hle'
        have hlast_eq : (h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh))
            (μ ⟨h, hhist⟩) a₂]).getLast (STree.ne_nil_of_mem_words hu_mem) =
            G.trans (h.getLast (STree.ne_nil_of_mem_words hh)) (μ ⟨h, hhist⟩) a₂ := by
          simp
        have hrun_eq : (runMem G.toTransitionSystem τ
            (h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh)) (μ ⟨h, hhist⟩) a₂])).2.2 =
            (stepMem G.toTransitionSystem τ true (runMem G.toTransitionSystem τ h).2.2
              (G.trans (h.getLast (STree.ne_nil_of_mem_words hh)) (μ ⟨h, hhist⟩) a₂)).2.2 := by
          rw [runMem_append_singleton]
        simpa [prodStep, hlast_eq, hrun_eq] using hrec
  have hroot_mem := T.root_mem_words
  simpa using haux (T.depth - 1) [T.root] hroot_mem (by simp)

/-- **Lemma `Lem:stratlength`** (Section 5, p. 11): let `G` be a finite game arena and `τ` an
attack tree with `n` leaves. If `Strat_G(τ) ≠ ∅`, then there exists `T ∈ Strat_G(τ)` of depth
`d ≤ |Pos| × n`. -/
theorem exists_mem_strategySemantics_depth_le [Fintype Pos] [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    (hne : (strategySemantics G τ).Nonempty) :
    ∃ T ∈ strategySemantics G τ, T.depth ≤ Fintype.card Pos * τ.numLeaves := by
  classical
  obtain ⟨T₀, hT₀⟩ := hne
  let v₀ : Pos := T₀.root
  let step := prodStep G τ
  let W := @prodTarget Pos PropVar τ
  have hattr₀ : (v₀, (runMem G.toTransitionSystem τ [v₀]).2.2) ∈
      concurrentAttractor step W (T₀.depth - 1) :=
    root_mem_concurrentAttractor_of_mem_strategySemantics G τ hT₀
  let InAttr (st : Pos × List Bool) : Prop := ∃ k, st ∈ concurrentAttractor step W k
  let rank (st : Pos × List Bool) : ℕ :=
    if h : InAttr st then Nat.find h else 0
  have hrank_spec : ∀ {st}, InAttr st → st ∈ concurrentAttractor step W (rank st) := by
    intro st hst
    simp only [rank, hst, ↓reduceDIte]
    exact Nat.find_spec hst
  have hrank_zero_iff : ∀ {st}, InAttr st → (rank st = 0 ↔ st ∈ W) := by
    intro st hst
    constructor
    · intro hr0
      have := hrank_spec hst
      rwa [hr0] at this
    · intro hw
      simp only [rank, hst, ↓reduceDIte]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' hst hw)
  have hrank_step : ∀ {st}, InAttr st → st ∉ W →
      ∃ a₁ : Act₁, ∀ a₂ : Act₂,
        InAttr (step st a₁ a₂) ∧ rank (step st a₁ a₂) < rank st := by
    intro st hst hnotW
    have hr_pos : 0 < rank st := by
      have : rank st ≠ 0 := fun h0 => hnotW ((hrank_zero_iff hst).mp h0)
      omega
    have hmem := hrank_spec hst
    have hpred : rank st = (rank st - 1) + 1 := by omega
    rw [hpred] at hmem
    rcases hmem with hprev | ⟨a₁, ha₁⟩
    · exfalso
      have hr : rank st = Nat.find hst := by simp only [rank, hst, ↓reduceDIte]
      have hmin := Nat.find_min hst (m := rank st - 1) (by omega)
      exact hmin hprev
    · refine ⟨a₁, fun a₂ => ?_⟩
      have hnext_in : InAttr (step st a₁ a₂) := ⟨rank st - 1, ha₁ a₂⟩
      refine ⟨hnext_in, ?_⟩
      have hle : rank (step st a₁ a₂) ≤ rank st - 1 := by
        simp only [rank, hnext_in, ↓reduceDIte]
        exact Nat.find_min' hnext_in (ha₁ a₂)
      omega
  obtain ⟨a₁₀⟩ := ‹Nonempty Act₁›
  let posAct (st : Pos × List Bool) : Act₁ :=
    if h : InAttr st ∧ st ∉ W then (hrank_step h.1 h.2).choose else a₁₀
  let μ : G.Strategy₁ := fun h =>
    posAct (h.1.getLast h.2.ne_nil, (runMem G.toTransitionSystem τ h.1).2.2)
  -- Helper: the product state associated with a non-empty history `h`.
  let pState (h : List Pos) (hne : h ≠ []) : Pos × List Bool :=
    (h.getLast hne, (runMem G.toTransitionSystem τ h).2.2)
  -- Cut `stratSTree₁ G μ v₀` at the first non-empty prefix reaching `everMem τ = true`.
  let T : STree Pos :=
    { root := v₀
      suffixes := {u | (v₀ :: u) ∈ (stratSTree₁ G μ v₀).words ∧
        ∀ w', w' <+: v₀ :: u → w' ≠ [] → w' ≠ v₀ :: u →
          everMem τ (runMem G.toTransitionSystem τ w').2.2 = false}
      nil_mem := by
        refine ⟨(stratSTree₁ G μ v₀).root_mem_words, fun w' hpr hne0 hne1 => ?_⟩
        exact (hne1 (eq_singleton_of_prefix_singleton hpr hne0)).elim
      prefix_closed := by
        intro u ⟨hu, hcut⟩ u' hpref
        have hvpref : (v₀ :: u') <+: (v₀ :: u) := List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
        refine ⟨STree.mem_words_of_prefix hu hvpref (List.cons_ne_nil _ _),
          fun w' hw' hne0 hne_u' => ?_⟩
        have hne_u : w' ≠ v₀ :: u := by
          intro heq
          have h1 := hw'.length_le
          have h2 := hvpref.length_le
          exact hne_u' (List.IsPrefix.eq_of_length hw' (by rw [heq] at h1 ⊢; omega))
        exact hcut w' (hw'.trans hvpref) hne0 hne_u }
  have hT_words : ∀ h, h ∈ T.words ↔
      h ∈ (stratSTree₁ G μ v₀).words ∧
        ∀ w', w' <+: h → w' ≠ [] → w' ≠ h →
          everMem τ (runMem G.toTransitionSystem τ w').2.2 = false := by
    intro h
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · rintro ⟨hh, hcut⟩
      obtain ⟨_, u, rfl⟩ := (mem_stratSTree₁_iff G μ v₀).mp hh
      exact ⟨u, ⟨hh, hcut⟩, rfl⟩
  -- Every word `h ∈ T.words` stays in `InAttr`, and `rank` strictly decreases along every step!
  have hrank_dec : ∀ (h : List Pos) (hh : h ∈ T.words),
      InAttr (pState h (STree.ne_nil_of_mem_words hh)) ∧
      ∀ (i : ℕ) (hi : i + 1 < h.length),
        let hi0 : h.take (i + 1) ≠ [] := by simp [STree.ne_nil_of_mem_words hh]
        let hi1 : h.take (i + 2) ≠ [] := by simp [STree.ne_nil_of_mem_words hh]
        rank (pState (h.take (i + 2)) hi1) < rank (pState (h.take (i + 1)) hi0) := by
    intro h
    induction h using List.reverseRecOn with
    | nil => intro hh; exact (STree.ne_nil_of_mem_words hh rfl).elim
    | append_singleton u s ih =>
      intro hh
      cases u with
      | nil =>
        have hs : s = v₀ := by
          have := STree.head_eq_root_of_mem_words hh
          simpa using this
        subst hs
        exact ⟨⟨T₀.depth - 1, hattr₀⟩, fun i hi => by simp at hi⟩
      | cons a as =>
        have hpref_u : (a :: as) <+: (a :: as) ++ [s] := List.prefix_append _ _
        have hu_T : (a :: as) ∈ T.words :=
          STree.mem_words_of_prefix hh hpref_u (List.cons_ne_nil _ _)
        obtain ⟨hu_in, hu_dec⟩ := ih hu_T
        have hu_notW : pState (a :: as) (List.cons_ne_nil _ _) ∉ W := by
          have hcut := ((hT_words _).mp hh).2 (a :: as) hpref_u (List.cons_ne_nil _ _)
            (by intro h; have := congrArg List.length h; simp at this)
          change everMem τ (runMem G.toTransitionSystem τ (a :: as)).2.2 ≠ true
          rw [hcut]
          exact Bool.false_ne_true
        -- `s` is obtained by playing `μ(a :: as) = posAct (pState (a :: as))` against some `a₂`.
        have hchild_strat : ((a :: as) ++ [s]) ∈ (stratSTree₁ G μ v₀).children (a :: as) :=
          ⟨((hT_words _).mp hu_T).1, ((hT_words _).mp hh).1, s, rfl⟩
        obtain ⟨a₂, ha₂⟩ := (mem_children_stratSTree₁_iff G μ v₀ ((hT_words _).mp hu_T).1).mp
          hchild_strat
        have hs_eq : s = G.trans ((a :: as).getLast (List.cons_ne_nil _ _))
            (posAct (pState (a :: as) (List.cons_ne_nil _ _))) a₂ := by
          have := List.append_inj_right' ha₂ rfl
          injection this
        have hstep_eq : pState ((a :: as) ++ [s]) (STree.ne_nil_of_mem_words hh) =
            step (pState (a :: as) (List.cons_ne_nil _ _))
              (posAct (pState (a :: as) (List.cons_ne_nil _ _))) a₂ := by
          refine Prod.ext ?_ ?_
          · simp [pState, step, prodStep, hs_eq]
          · simp only [pState, step, prodStep]
            rw [runMem_append_singleton, hs_eq]
        have hpos_spec :
            InAttr (step (pState (a :: as) (List.cons_ne_nil _ _))
              (posAct (pState (a :: as) (List.cons_ne_nil _ _))) a₂) ∧
            rank (step (pState (a :: as) (List.cons_ne_nil _ _))
              (posAct (pState (a :: as) (List.cons_ne_nil _ _))) a₂) <
              rank (pState (a :: as) (List.cons_ne_nil _ _)) := by
          have hcond : InAttr (pState (a :: as) (List.cons_ne_nil _ _)) ∧
              pState (a :: as) (List.cons_ne_nil _ _) ∉ W := ⟨hu_in, hu_notW⟩
          simp only [posAct, hcond]
          exact (hrank_step hu_in hu_notW).choose_spec a₂
        refine ⟨hstep_eq ▸ hpos_spec.1, fun i hi => ?_⟩
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < (a :: as).length
        · have ht1 : ((a :: as) ++ [s]).take (i + 1) = (a :: as).take (i + 1) :=
            List.take_append_of_le_length (by omega)
          have ht2 : ((a :: as) ++ [s]).take (i + 2) = (a :: as).take (i + 2) :=
            List.take_append_of_le_length (by omega)
          simpa only [ht1, ht2] using hu_dec i hilt
        · have hieq : i + 1 = (a :: as).length := by omega
          have ht1 : ((a :: as) ++ [s]).take (i + 1) = a :: as := by
            rw [hieq, List.take_left]
          have ht2 : ((a :: as) ++ [s]).take (i + 2) = (a :: as) ++ [s] := by
            apply List.take_of_length_le
            simp only [List.length_append, List.length_singleton]
            omega
          simpa only [ht1, ht2, hstep_eq] using hpos_spec.2
  -- Monotone strict rank decrease implies `h.length ≤ rank₀ + 1` for all `h ∈ T.words`.
  have hlen_le_rank : ∀ h ∈ T.words, h.length ≤ rank (pState [v₀] (List.cons_ne_nil _ _)) + 1 := by
    intro h hh
    have hdec := (hrank_dec h hh).2
    have hdrop : ∀ k (hk : k < h.length),
        rank (pState (h.take (k + 1)) (by simp [STree.ne_nil_of_mem_words hh])) + k ≤
          rank (pState (h.take 1) (by simp [STree.ne_nil_of_mem_words hh])) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : rank (pState (h.take (k + 1 + 1)) (by simp [STree.ne_nil_of_mem_words hh])) <
            rank (pState (h.take (k + 1)) (by simp [STree.ne_nil_of_mem_words hh])) := hdec k hk
        omega
    have hpos : 0 < h.length := List.length_pos_iff.mpr (STree.ne_nil_of_mem_words hh)
    have hlast := hdrop (h.length - 1) (by omega)
    have htake1 : h.take 1 = [v₀] := by
      obtain ⟨u, -, rfl⟩ := hh
      rfl
    simp only [htake1] at hlast
    omega
  -- Hence `T` is finite (every branch has length `≤ rank₀ + 1`, so König's lemma rules out ∞).
  have hT_fin : T.IsFinite := by
    by_contra hinf
    obtain ⟨ρ, hρ⟩ := STree.konig_exists_branch hinf
    have h := hlen_le_rank (GameArena.playPrefix ρ (rank (pState [v₀] (List.cons_ne_nil _ _)) + 1))
      (hρ _)
    rw [GameArena.length_playPrefix] at h
    omega
  -- `T` is a prefix of `stratSTree₁ G μ v₀`.
  have hT_pref : T.IsPrefix (stratSTree₁ G μ v₀) := by
    refine ⟨rfl, fun h hh => ((hT_words h).mp hh).1, fun h hh hnotleaf => ?_⟩
    have hev_false : everMem τ (runMem G.toTransitionSystem τ h).2.2 = false := by
      have hch_ne : T.children h ≠ ∅ := fun hemp =>
        hnotleaf (STree.mem_leaves_iff_children_empty.mpr ⟨hh, hemp⟩)
      obtain ⟨u, -, hu, a, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hch_ne
      exact ((hT_words (h ++ [a])).mp hu).2 h (List.prefix_append _ _)
        (STree.ne_nil_of_mem_words hh)
        (by intro heq; have := congrArg List.length heq; simp at this)
    ext u
    constructor
    · rintro ⟨_, hu, a, rfl⟩
      exact ⟨((hT_words h).mp hh).1, ((hT_words _).mp hu).1, a, rfl⟩
    · rintro ⟨_, hu, a, rfl⟩
      refine ⟨hh, (hT_words _).mpr ⟨hu, fun w' hw' hne0 hne_eq => ?_⟩, a, rfl⟩
      have hw'_pref_h : w' <+: h := prefix_of_prefix_append_singleton_ne hw' hne_eq
      by_cases heq : w' = h
      · subst heq; exact hev_false
      · exact ((hT_words h).mp hh).2 w' hw'_pref_h hne0 heq
  -- Every leaf `h ∈ T.leaves` has `everMem = true` and `h ∈ arenaPathSemantics G τ`.
  have hT_leaves : ∀ h ∈ T.leaves, h ∈ arenaPathSemantics G τ ∧
      everMem τ (runMem G.toTransitionSystem τ h).2.2 = true := by
    intro h hl
    have hh : h ∈ T.words := hl.1
    have hne := STree.ne_nil_of_mem_words hh
    have hstrat := ((hT_words h).mp hh).1
    have hpath : G.toTransitionSystem.IsPath h :=
      ((mem_stratSTree₁_iff G μ v₀).mp hstrat).1.1.isStepChain
    have hev_true : everMem τ (runMem G.toTransitionSystem τ h).2.2 = true := by
      cases hval : everMem τ (runMem G.toTransitionSystem τ h).2.2
      · exfalso
        obtain ⟨a₂₀⟩ := ‹Nonempty Act₂›
        set u := G.trans (h.getLast hne) (μ ⟨h, ((mem_stratSTree₁_iff G μ v₀).mp hstrat).1.1⟩) a₂₀
        have hu_strat : (h ++ [u]) ∈ (stratSTree₁ G μ v₀).words :=
          ((mem_children_stratSTree₁_iff G μ v₀ hstrat).mpr ⟨a₂₀, rfl⟩).2.1
        have hu_T : (h ++ [u]) ∈ T.words := by
          rw [hT_words]
          refine ⟨hu_strat, fun w' hw' hne0 hne_eq => ?_⟩
          have hw'_pref_h : w' <+: h := prefix_of_prefix_append_singleton_ne hw' hne_eq
          by_cases heq : w' = h
          · subst heq; exact hval
          · exact ((hT_words h).mp hh).2 w' hw'_pref_h hne0 heq
        have heq := hl.2 (h ++ [u]) hu_T (List.prefix_append _ _)
        have := congrArg List.length heq
        simp at this
      · rfl
    have hmem_sem : h ∈ arenaPathSemantics G τ := by
      have hev_run : (runMem G.toTransitionSystem τ h).2.1 = true :=
        (runMem_length_and_ever G.toTransitionSystem τ h).2.trans hev_true
      obtain ⟨h', hpref', hmem'⟩ := (runMem_iff_pathSemantics G.toTransitionSystem τ h hpath).2.mp
        hev_run
      by_cases heq : h' = h
      · rwa [← heq]
      · exfalso
        have h'path := pathSemantics_subset_paths G.toTransitionSystem τ hmem'
        have h'ev : everMem τ (runMem G.toTransitionSystem τ h').2.2 = true :=
          (runMem_length_and_ever G.toTransitionSystem τ h').2.symm.trans
            ((runMem_iff_pathSemantics G.toTransitionSystem τ h' h'path).2.mpr
              ⟨h', List.prefix_rfl, hmem'⟩)
        have hfalse := ((hT_words h).mp hh).2 h' hpref' h'path.ne_nil heq
        rw [h'ev] at hfalse
        exact Bool.noConfusion hfalse
    exact ⟨hmem_sem, hev_true⟩
  -- Apply `length_le_card_mul_numLeaves_of_no_repeat` to every leaf of `T`!
  have hleaf_len : ∀ h ∈ T.leaves, h.length ≤ Fintype.card Pos * τ.numLeaves := by
    intro h hl
    have hh := hl.1
    have hne := STree.ne_nil_of_mem_words hh
    have hpath : G.toTransitionSystem.IsPath h :=
      ((mem_stratSTree₁_iff G μ v₀).mp ((hT_words h).mp hh).1).1.1.isStepChain
    have hdec := (hrank_dec h hh).2
    have hrank_lt_of_lt : ∀ (i j : Fin h.length), i.val < j.val →
        rank (pState (h.take (j.val + 1)) (by simp [hne])) <
          rank (pState (h.take (i.val + 1)) (by simp [hne])) := by
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
      induction d generalizing j with
      | zero =>
        have hj : j.val = i.val + 1 := by omega
        simpa [hj] using hdec i.val (by omega)
      | succ d ih =>
        have hmid : i.val + 1 + d < h.length := by omega
        have h1 := ih ⟨i.val + 1 + d, hmid⟩ (by simp only; omega) rfl
        have h2 := hdec (i.val + 1 + d) (by omega)
        have hj : j.val = i.val + 1 + d + 1 := by omega
        have h2' : rank (pState (h.take (j.val + 1)) (by simp [hne])) <
            rank (pState (h.take (i.val + 1 + d + 1)) (by simp [hne])) := by
          simpa [hj] using h2
        exact h2'.trans h1
    refine length_le_card_mul_numLeaves_of_no_repeat G.toTransitionSystem τ hpath
      (hT_leaves h hl).2
      (fun t ht => ((hT_words h).mp hh).2 (h.take (t + 1)) (List.take_prefix _ _)
        (by simp [hne]) (by intro heq; have := congrArg List.length heq; simp at this; omega))
      (fun i j _ _ hpos_eq hm_eq => ?_)
    by_contra hne_ij
    have hstate_eq : pState (h.take (i.val + 1)) (by simp [hne]) =
        pState (h.take (j.val + 1)) (by simp [hne]) := by
      have hlast_i : (h.take (i.val + 1)).getLast (by simp [hne]) = h[i.val] := by
        rw [List.getLast_eq_getElem]
        simp [List.getElem_take]
      have hlast_j : (h.take (j.val + 1)).getLast (by simp [hne]) = h[j.val] := by
        rw [List.getLast_eq_getElem]
        simp [List.getElem_take]
      exact Prod.ext (by simp [pState, hlast_i, hlast_j, hpos_eq]) hm_eq
    rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
    · exact Nat.lt_irrefl _ (hstate_eq ▸ hrank_lt_of_lt i j hlt)
    · exact Nat.lt_irrefl _ (hstate_eq ▸ hrank_lt_of_lt j i hgt)
  have hdepth : T.depth ≤ Fintype.card Pos * τ.numLeaves := by
    rw [STree.depth_le_iff hT_fin]
    intro w hw
    obtain ⟨l, hl, hpr⟩ := STree.exists_leaf_of_mem_words hT_fin hw
    exact hpr.length_le.trans (hleaf_len l hl)
  exact ⟨T, ⟨⟨μ, v₀, hT_pref⟩, hT_fin, fun h hl => (hT_leaves h hl).1⟩, hdepth⟩

end StrategySemantics

end Papers.arxiv_2209_10322

