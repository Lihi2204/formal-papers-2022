module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Klobučníková, Zbyněk Křivka,
   Alexander Meduna, "Conclusive Tree-Controlled Grammars", arXiv:2208.14728,
   https://arxiv.org/abs/2208.14728, DOI: https://doi.org/10.4204/EPTCS.367.8. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14728.Defs
public import Papers.arxiv_2208_14728.PumpingContext
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

/-!
# Pumping Lemma for Conclusive Tree-Controlled Grammars

This module proves a general pumping lemma for derivation trees of any context-free grammar `G`
that preserves every conclusive level `level(T, i)` (`m_T < i ≤ depth(T)`) up to a uniform shift
`δ ∈ {0, Δ}` while strictly increasing the frontier length by a bounded amount `≤ B(G)`.

Consequently, for *every* context-free grammar `G` and *every* control language `R` (not even
assumed regular), both `_c L(G, R)` and `_{sc} L(G, R)` satisfy a bounded-gap pumping lemma,
which rules out the power-of-two language `{a^(2^n) | n ≥ 0}` from `CTC` and `sCTC` in
`Papers.arxiv_2208_14728.Refutations`.

## Main definitions

* `pumpingBound`: explicit pumping threshold `B(G) ≥ 1` depending only on `G`.

## Main results

* `derivationTree_pumping`: tree-level pumping theorem preserving shifted conclusive levels,
  `generativeDepth + δ`, and `depth + δ`.
* `conclusiveLanguageOf_pumping`, `shortConclusiveLanguageOf_pumping`: bounded-gap pumping
  lemmas for `_c L(G, R)` and `_{sc} L(G, R)` with arbitrary control language `R`.
* `TreeControlledGrammar.conclusiveLanguage_pumping`,
  `TreeControlledGrammar.shortConclusiveLanguage_pumping`: specializations to CTCGs.
-/

namespace Papers.arxiv_2208_14728

public section

universe u

/-! ### Pumping Bound and Terminal-Child Counting -/

/-- Step frontier bound `Δ * (2M * K^(2M + 1))` for a single belt insertion. -/
private noncomputable def stepBound {T : Type u} (G : ContextFreeGrammar T) : ℕ :=
  cfgDelta G * (2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1))

/-- Explicit pumping bound `B(G) = max (K^(Δ + 7M + 1)) (K^M * Δ * 2M * K^(2M + 1))`. -/
noncomputable def pumpingBound {T : Type u} (G : ContextFreeGrammar T) : ℕ :=
  max ((cfgK G) ^ (cfgDelta G + 7 * cfgM G + 1)) ((cfgK G) ^ (cfgM G) * stepBound G)

/-- `1 ≤ pumpingBound G`. -/
theorem one_le_pumpingBound {T : Type u} (G : ContextFreeGrammar T) : 1 ≤ pumpingBound G := by
  have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
  exact le_trans (Nat.one_le_pow _ _ hK) (le_max_left _ _)

private theorem single_belt_le_pumpingBound {T : Type u} (G : ContextFreeGrammar T) :
    2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) ≤ pumpingBound G := by
  have hD := one_le_cfgDelta G
  have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
  have h1 : 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) ≤ stepBound G := by
    unfold stepBound
    exact Nat.le_mul_of_pos_left _ hD
  have h2 : stepBound G ≤ (cfgK G) ^ (cfgM G) * stepBound G :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hK)
  exact le_trans (le_trans h1 h2) (le_max_right _ _)

/-- Number of children in a derivation forest that contain at least one terminal leaf. -/
private def DerivationForest.termChildCount {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} : DerivationForest G ss → ℕ
  | .nil => 0
  | .cons hd tl => (if hd.hasTerminal then 1 else 0) + tl.termChildCount

private theorem DerivationForest.termChildCount_eq_zero_iff {T : Type u}
    {G : ContextFreeGrammar T} {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → (f.termChildCount = 0 ↔ f.hasTerminal = false)
  | .nil => by simp [DerivationForest.termChildCount]
  | .cons hd tl => by
    simp only [DerivationForest.termChildCount, DerivationForest.hasTerminal_cons,
      Bool.or_eq_false_iff]
    have ih := tl.termChildCount_eq_zero_iff
    cases hd.hasTerminal <;> simp [ih]

private theorem DerivationForest.termChildCount_append {T : Type u} {G : ContextFreeGrammar T}
    {u v : List (Symbol T G.NT)} :
    (f : DerivationForest G u) → (g : DerivationForest G v) →
      (f.append g).termChildCount = f.termChildCount + g.termChildCount
  | .nil, _ => by simp [DerivationForest.termChildCount]
  | .cons _ tl, g => by
    simp only [DerivationForest.append_cons, DerivationForest.termChildCount,
      tl.termChildCount_append g]
    omega

/-! ### Case 1: Safely-Shallow Subtree Pumping (`δ = 0`) -/

/-- Split a forest at a child whose frontier length exceeds `X` whenever
`ss.length * X < f.frontier.length`. -/
private theorem forest_split_gt {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {ss : List (Symbol T G.NT)} (f : DerivationForest G ss) (X : ℕ),
      ss.length * X < f.frontier.length →
      ∃ (pre : List (Symbol T G.NT)) (sv : Symbol T G.NT) (suf : List (Symbol T G.NT))
        (_ : ss = pre ++ [sv] ++ suf)
        (fPre : DerivationForest G pre) (v : DerivationTree G sv) (fSuf : DerivationForest G suf),
        v.size ≤ f.size ∧
        X < v.frontier.length ∧
        f.frontier.length = fPre.frontier.length + v.frontier.length + fSuf.frontier.length ∧
        f.depth = max (max fPre.depth fSuf.depth) v.depth ∧
        f.termChildCount =
          fPre.termChildCount + (if v.hasTerminal then 1 else 0) + fSuf.termChildCount ∧
        (∀ v' : DerivationTree G sv, ∃ f' : DerivationForest G ss,
          f'.frontier.length =
            fPre.frontier.length + v'.frontier.length + fSuf.frontier.length ∧
          f'.depth = max (max fPre.depth fSuf.depth) v'.depth)
  | _, .nil, _, h => by simp at h
  | _, .cons (s := s) (ss := ss) hd tl, X, h => by
    simp only [List.length_cons, DerivationForest.frontier_cons, List.length_append,
      Nat.add_mul, Nat.one_mul] at h
    by_cases hhd : X < hd.frontier.length
    · refine ⟨[], s, ss, rfl, .nil, hd, tl, by simp, hhd, by simp, by simp [max_comm],
        by simp [DerivationForest.termChildCount], fun v' ↦ ⟨.cons v' tl, by simp,
        by simp [max_comm]⟩⟩
    · have htl : ss.length * X < tl.frontier.length := by omega
      obtain ⟨pre, sv, suf, hss, fPre, v, fSuf, hvsz, hvgt, hf, hd_eq, htcc, hrep⟩ :=
        forest_split_gt tl X htl
      refine ⟨s :: pre, sv, suf, by simp [hss], .cons hd fPre, v, fSuf,
        by simp only [DerivationForest.size_cons]; omega, hvgt, ?_, ?_, ?_, fun v' ↦ ?_⟩
      · simp only [DerivationForest.frontier_cons, List.length_append]
        omega
      · simp only [DerivationForest.depth_cons]
        omega
      · simp only [DerivationForest.termChildCount]
        omega
      · obtain ⟨tl', htl'f, htl'd⟩ := hrep v'
        exact ⟨.cons hd tl', by
          simp only [DerivationForest.frontier_cons, List.length_append]
          omega, by
          simp only [DerivationForest.depth_cons]
          omega⟩

/-- Split a forest at its unique terminal-bearing child when `termChildCount = 1`. -/
private theorem forest_split_unique_term {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {ss : List (Symbol T G.NT)} (f : DerivationForest G ss),
      f.termChildCount = 1 →
      ∃ (pre : List (Symbol T G.NT)) (sv : Symbol T G.NT) (suf : List (Symbol T G.NT))
        (_ : ss = pre ++ [sv] ++ suf)
        (fPre : DerivationForest G pre) (v : DerivationTree G sv) (fSuf : DerivationForest G suf),
        v.size ≤ f.size ∧
        v.hasTerminal = true ∧
        f.frontier.length = v.frontier.length ∧
        f.depth = max (max fPre.depth fSuf.depth) v.depth ∧
        (∀ v' : DerivationTree G sv, ∃ f' : DerivationForest G ss,
          f'.frontier.length = fPre.frontier.length + v'.frontier.length + fSuf.frontier.length ∧
          fPre.frontier.length = 0 ∧ fSuf.frontier.length = 0 ∧
          f'.depth = max (max fPre.depth fSuf.depth) v'.depth)
  | _, .nil, h => by simp [DerivationForest.termChildCount] at h
  | _, .cons (s := s) (ss := ss) hd tl, h => by
    simp only [DerivationForest.termChildCount] at h
    cases hht : hd.hasTerminal
    · simp only [hht, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have hhd0 : hd.frontier = [] := hd.hasTerminal_eq_false_iff.mp hht
      obtain ⟨pre, sv, suf, hss, fPre, v, fSuf, hvsz, hv, hf, hd_eq, hrep⟩ :=
        forest_split_unique_term tl h
      refine ⟨s :: pre, sv, suf, by simp [hss], .cons hd fPre, v, fSuf,
        by simp only [DerivationForest.size_cons]; omega, hv, ?_, ?_, fun v' ↦ ?_⟩
      · simp [hhd0, hf]
      · simp only [DerivationForest.depth_cons]
        omega
      · obtain ⟨tl', htl'f, hPf, hSf, htl'd⟩ := hrep v'
        exact ⟨.cons hd tl', by
          simp only [DerivationForest.frontier_cons, List.length_append, hhd0, List.length_nil]
          omega, by simp [hhd0, hPf], hSf, by
          simp only [DerivationForest.depth_cons]
          omega⟩
    · simp only [hht, ↓reduceIte] at h
      have htl0 : tl.termChildCount = 0 := by omega
      have htlf : tl.frontier = [] :=
        tl.hasTerminal_eq_false_iff.mp (tl.termChildCount_eq_zero_iff.mp htl0)
      refine ⟨[], s, ss, rfl, .nil, hd, tl, by simp, hht, by simp [htlf], by simp [max_comm],
        fun v' ↦ ⟨.cons v' tl, by simp, by simp, by simp [htlf], by simp [max_comm]⟩⟩

/-- Either pump inside `u` with a short terminal belt (increasing depth by `≤ 4M`) or produce a
context from `u`'s root down to some nonterminal already in `seen`. -/
private theorem pump_subtree_aux {T : Type u} {G : ContextFreeGrammar T} :
    ∀ (n : ℕ) (seen : Finset G.NT), seen ⊆ activeNTs G →
    ∀ {s : Symbol T G.NT} (u : DerivationTree G s),
      u.size ≤ n →
      (cfgK G) ^ (cfgM G - seen.card) < u.frontier.length →
      (∃ u' : DerivationTree G s,
        u.frontier.length < u'.frontier.length ∧
        u'.frontier.length ≤ u.frontier.length + 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) ∧
        u'.depth ≤ u.depth + 4 * cfgM G) ∨
      (∃ (A : G.NT), s = .nonterminal A ∧
        ∃ nt ∈ seen, Nonempty (DerivationContext G A nt)) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ u hsz _
    have := u.size_pos
    omega
  | succ n ih =>
    intro seen hsub s u hsz h
    cases u with
    | term a =>
      have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
      have h1 : 1 ≤ (cfgK G) ^ (cfgM G - seen.card) := Nat.one_le_pow _ _ hK
      simp only [DerivationTree.frontier_term, List.length_singleton] at h
      omega
    | nodeEps nt hr => simp at h
    | @node nt rhs hne hr cs =>
      classical
      have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
      simp only [DerivationTree.size_node] at hsz
      by_cases hbr : 2 ≤ cs.termChildCount
      · by_cases hmem : nt ∈ seen
        · exact Or.inr ⟨nt, rfl, nt, hmem, ⟨.hole nt⟩⟩
        · have hins : insert nt seen ⊆ activeNTs G :=
            Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, hsub⟩
          have hcard : (insert nt seen).card ≤ cfgM G :=
            le_trans (Finset.card_le_card hins) (card_activeNTs_le_cfgM G)
          have hcard' : (insert nt seen).card = seen.card + 1 := Finset.card_insert_of_notMem hmem
          have hpow_eq : (cfgK G) ^ (cfgM G - seen.card) =
              cfgK G * (cfgK G) ^ (cfgM G - (insert nt seen).card) := by
            have hexp : cfgM G - seen.card = (cfgM G - (insert nt seen).card) + 1 := by omega
            rw [hexp, Nat.pow_succ, Nat.mul_comm]
          have hR := rule_output_length_le_cfgK hr
          have hgt_mul : rhs.length * (cfgK G) ^ (cfgM G - (insert nt seen).card) <
              cs.frontier.length := by
            have h1 : rhs.length * (cfgK G) ^ (cfgM G - (insert nt seen).card) ≤
                cfgK G * (cfgK G) ^ (cfgM G - (insert nt seen).card) :=
              Nat.mul_le_mul_right _ hR
            simp only [DerivationTree.frontier_node] at h
            omega
          obtain ⟨pre, sv, suf, hss, fPre, v, fSuf, hvsz, hvgt, hf_eq, hd_eq, htcc_eq, hrep⟩ :=
            forest_split_gt cs ((cfgK G) ^ (cfgM G - (insert nt seen).card)) hgt_mul
          rcases ih (insert nt seen) hins v (by omega) hvgt with
            ⟨v', hv'lt, hv'le, hv'd⟩ | ⟨B, rfl, tgt, htgt, ⟨cv⟩⟩
          · obtain ⟨cs', hcs'f, hcs'd⟩ := hrep v'
            refine Or.inl ⟨.node nt hne hr cs', ?_, ?_, ?_⟩
            · simp only [DerivationTree.frontier_node]; omega
            · simp only [DerivationTree.frontier_node]; omega
            · simp only [DerivationTree.depth_node]; omega
          · have hr' : ⟨nt, pre ++ [.nonterminal B] ++ suf⟩ ∈ G.rules := hss ▸ hr
            let cu : DerivationContext G nt tgt := .step hr' fPre cv fSuf
            have hside : cu.hasSideTerminal = true := by
              have h1 : 1 ≤ fPre.termChildCount + fSuf.termChildCount := by
                split_ifs at htcc_eq <;> omega
              by_cases hP : fPre.termChildCount = 0
              · have hS : fSuf.hasTerminal = true := by
                  cases hSf : fSuf.hasTerminal
                  · have := fSuf.termChildCount_eq_zero_iff.mpr hSf
                    omega
                  · rfl
                simp [cu, hS]
              · have hP' : fPre.hasTerminal = true := by
                  cases hPf : fPre.hasTerminal
                  · have := fPre.termChildCount_eq_zero_iff.mpr hPf
                    omega
                  · rfl
                simp [cu, hP']
            rcases Finset.mem_insert.mp htgt with rfl | htgt_old
            · obtain ⟨cStar, _, hsp, hmd, hfp, hfl⟩ := exists_short_term_belt cu hside
              refine Or.inl ⟨cStar.plug (.node tgt hne hr cs), ?_, ?_, ?_⟩
              · rw [cStar.frontier_length_plug]; omega
              · rw [cStar.frontier_length_plug]; omega
              · rw [cStar.depth_plug]; omega
            · exact Or.inr ⟨nt, rfl, tgt, htgt_old, ⟨cu⟩⟩
      · have hpos_tcc : 1 ≤ cs.termChildCount := by
          by_contra h0
          have hz : cs.termChildCount = 0 := by omega
          have hnf : cs.frontier = [] :=
            cs.hasTerminal_eq_false_iff.mp (cs.termChildCount_eq_zero_iff.mp hz)
          simp only [DerivationTree.frontier_node, hnf, List.length_nil] at h
          omega
        have htcc1 : cs.termChildCount = 1 := by omega
        obtain ⟨pre, sv, suf, hss, fPre, v, fSuf, hvsz, _, hf_eq, hd_eq, hrep⟩ :=
          forest_split_unique_term cs htcc1
        have hvgt : (cfgK G) ^ (cfgM G - seen.card) < v.frontier.length := by
          simp only [DerivationTree.frontier_node] at h
          omega
        rcases ih seen hsub v (by omega) hvgt with
          ⟨v', hv'lt, hv'le, hv'd⟩ | ⟨B, rfl, tgt, htgt, ⟨cv⟩⟩
        · obtain ⟨cs', hcs'f, hP0, hS0, hcs'd⟩ := hrep v'
          refine Or.inl ⟨.node nt hne hr cs', ?_, ?_, ?_⟩
          · simp only [DerivationTree.frontier_node]; omega
          · simp only [DerivationTree.frontier_node]; omega
          · simp only [DerivationTree.depth_node]; omega
        · have hr' : ⟨nt, pre ++ [.nonterminal B] ++ suf⟩ ∈ G.rules := hss ▸ hr
          exact Or.inr ⟨nt, rfl, tgt, htgt, ⟨.step hr' fPre cv fSuf⟩⟩

/-- Any subtree whose frontier length exceeds `(cfgK G) ^ (cfgM G)` can be pumped with a short
terminal belt increasing depth by at most `4 * cfgM G` and frontier length by at most
`2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1)`. -/
private theorem pump_subtree_of_frontier_gt {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} (u : DerivationTree G s)
    (hgt : (cfgK G) ^ (cfgM G) < u.frontier.length) :
    ∃ u' : DerivationTree G s,
      u.frontier.length < u'.frontier.length ∧
      u'.frontier.length ≤ u.frontier.length + 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) ∧
      u'.depth ≤ u.depth + 4 * cfgM G := by
  have hgt' : (cfgK G) ^ (cfgM G - (∅ : Finset G.NT).card) < u.frontier.length := by
    simpa using hgt
  rcases pump_subtree_aux u.size (∅ : Finset G.NT) (Finset.empty_subset _) u le_rfl hgt' with
    hleft | ⟨_, _, _, hmem, _⟩
  · exact hleft
  · simp at hmem

mutual
/-- Predicate asserting that every subtree at depth `d` with `d + depth ≤ m_cut` has frontier
length at most `(cfgK G) ^ (cfgM G)`. -/
private def NoLargeShallowTree {T : Type u} {G : ContextFreeGrammar T} (m_cut : ℕ) (d : ℕ) :
    ∀ {s : Symbol T G.NT}, DerivationTree G s → Prop
  | _, .term _ => True
  | _, .nodeEps _ _ => True
  | _, .node _ _ _ cs =>
      (d + (1 + cs.depth) ≤ m_cut → cs.frontier.length ≤ (cfgK G) ^ (cfgM G)) ∧
      NoLargeShallowForest m_cut (d + 1) cs

/-- Forest version of `NoLargeShallowTree`. -/
private def NoLargeShallowForest {T : Type u} {G : ContextFreeGrammar T} (m_cut : ℕ) (d : ℕ) :
    ∀ {ss : List (Symbol T G.NT)}, DerivationForest G ss → Prop
  | _, .nil => True
  | _, .cons hd tl => NoLargeShallowTree m_cut d hd ∧ NoLargeShallowForest m_cut d tl
end

private theorem noLargeShallowTree_bound {T : Type u} {G : ContextFreeGrammar T}
    {m_cut d : ℕ} {s : Symbol T G.NT} :
    ∀ (u : DerivationTree G s), NoLargeShallowTree m_cut d u →
      d + u.depth ≤ m_cut → u.frontier.length ≤ (cfgK G) ^ (cfgM G)
  | .term _, _, _ => by
    have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
    simpa using Nat.one_le_pow (cfgM G) (cfgK G) hK
  | .nodeEps _ _, _, _ => by simp
  | .node _ _ _ _, h, hle => by
    simp only [DerivationTree.depth_node] at hle
    simpa using h.1 hle

mutual
/-- Either `u` has no large shallow subtree, or we can pump a shallow subtree inside `u`
without disturbing `depth`, `generativeDepth`, or any level strictly above `m_cut + 4 * cfgM G`. -/
private theorem shallow_pump_or_bound_tree {T : Type u} {G : ContextFreeGrammar T} (m_cut : ℕ) :
    ∀ (d : ℕ) {s : Symbol T G.NT} (u : DerivationTree G s),
      NoLargeShallowTree m_cut d u ∨
      ∃ u' : DerivationTree G s,
        u.frontier.length < u'.frontier.length ∧
        u'.frontier.length ≤ u.frontier.length + 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) ∧
        u'.hasTerminal = u.hasTerminal ∧
        max (d + u'.depth) (m_cut + 4 * cfgM G) = max (d + u.depth) (m_cut + 4 * cfgM G) ∧
        (u.hasTerminal = true →
          max (d + u'.generativeDepth) (m_cut + 4 * cfgM G) =
            max (d + u.generativeDepth) (m_cut + 4 * cfgM G)) ∧
        (∀ i : ℕ, m_cut + 4 * cfgM G < d + i → u'.level i = u.level i)
  | _, _, .term _ => Or.inl trivial
  | _, _, .nodeEps _ _ => Or.inl trivial
  | d, _, .node nt hne hr cs => by
    by_cases hloc : d + (1 + cs.depth) ≤ m_cut ∧ (cfgK G) ^ (cfgM G) < cs.frontier.length
    · obtain ⟨u', hlt, hle, hd'⟩ :=
        pump_subtree_of_frontier_gt (.node nt hne hr cs) (by simpa using hloc.2)
      have hu_ht : (DerivationTree.node nt hne hr cs).hasTerminal = true :=
        (DerivationTree.node nt hne hr cs).hasTerminal_eq_true_iff.mpr (by
          intro hn
          simp only [DerivationTree.frontier_node] at hn
          rw [hn] at hloc
          simp at hloc)
      have hu'_ht : u'.hasTerminal = true :=
        u'.hasTerminal_eq_true_iff.mpr (by
          intro hn
          rw [hn] at hlt
          simp at hlt)
      have hgd : (DerivationTree.node nt hne hr cs).generativeDepth ≤
          (DerivationTree.node nt hne hr cs).depth :=
        (DerivationTree.node nt hne hr cs).generativeDepth_le_depth
      have hgd' : u'.generativeDepth ≤ u'.depth := u'.generativeDepth_le_depth
      refine Or.inr ⟨u', hlt, hle, by rw [hu'_ht, hu_ht], ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [DerivationTree.depth_node] at hd' ⊢
        omega
      · simp only [DerivationTree.depth_node] at hd' hgd ⊢
        omega
      · simp only [DerivationTree.depth_node] at hd'
        have h1 : u'.level i = [] := u'.level_eq_nil_of_gt_depth (by omega)
        have h2 : (DerivationTree.node nt hne hr cs).level i = [] :=
          (DerivationTree.node nt hne hr cs).level_eq_nil_of_gt_depth
            (by simp only [DerivationTree.depth_node]; omega)
        rw [h1, h2]
    · rcases shallow_pump_or_bound_forest m_cut (d + 1) cs with hno |
        ⟨cs', hlt, hle, hht, hd_eq, hgd_eq, hlev⟩
      · exact Or.inl ⟨fun hdm ↦ by
          by_contra hgt
          exact hloc ⟨hdm, Nat.lt_of_not_ge hgt⟩, hno⟩
      · refine Or.inr ⟨.node nt hne hr cs', ?_, ?_, ?_, ?_, fun ht ↦ ?_, fun i hi ↦ ?_⟩
        · simp only [DerivationTree.frontier_node]; exact hlt
        · simp only [DerivationTree.frontier_node]; exact hle
        · simp only [DerivationTree.hasTerminal_node]; exact hht
        · simp only [DerivationTree.depth_node]
          have : d + (1 + cs'.depth) = (d + 1) + cs'.depth := by omega
          have : d + (1 + cs.depth) = (d + 1) + cs.depth := by omega
          omega
        · simp only [DerivationTree.hasTerminal_node] at ht
          have hcs'_ht : cs'.hasTerminal = true := hht.trans ht
          simp only [DerivationTree.generativeDepth_node, ht, hcs'_ht, ↓reduceIte]
          have := hgd_eq ht
          omega
        · cases i with
          | zero => simp
          | succ j =>
            simp only [DerivationTree.level_node_succ]
            exact hlev j (by omega)

/-- Forest version of `shallow_pump_or_bound_tree`. -/
private theorem shallow_pump_or_bound_forest {T : Type u} {G : ContextFreeGrammar T} (m_cut : ℕ) :
    ∀ (d : ℕ) {ss : List (Symbol T G.NT)} (f : DerivationForest G ss),
      NoLargeShallowForest m_cut d f ∨
      ∃ f' : DerivationForest G ss,
        f.frontier.length < f'.frontier.length ∧
        f'.frontier.length ≤ f.frontier.length + 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) ∧
        f'.hasTerminal = f.hasTerminal ∧
        max (d + f'.depth) (m_cut + 4 * cfgM G) = max (d + f.depth) (m_cut + 4 * cfgM G) ∧
        (f.hasTerminal = true →
          max (d + f'.generativeDepth) (m_cut + 4 * cfgM G) =
            max (d + f.generativeDepth) (m_cut + 4 * cfgM G)) ∧
        (∀ i : ℕ, m_cut + 4 * cfgM G < d + i → f'.level i = f.level i)
  | _, _, .nil => Or.inl trivial
  | d, _, .cons hd tl => by
    rcases shallow_pump_or_bound_tree m_cut d hd with hno_hd |
      ⟨hd', hlt, hle, hht, hd_eq, hgd_eq, hlev⟩
    · rcases shallow_pump_or_bound_forest m_cut d tl with hno_tl |
        ⟨tl', hlt, hle, hht, hd_eq, hgd_eq, hlev⟩
      · exact Or.inl ⟨hno_hd, hno_tl⟩
      · refine Or.inr ⟨.cons hd tl', ?_, ?_, ?_, ?_, fun ht ↦ ?_, fun i hi ↦ ?_⟩
        · simp only [DerivationForest.frontier_cons, List.length_append]; omega
        · simp only [DerivationForest.frontier_cons, List.length_append]; omega
        · simp only [DerivationForest.hasTerminal_cons, hht]
        · simp only [DerivationForest.depth_cons]; omega
        · simp only [DerivationForest.generativeDepth_cons, hht]
          cases h1 : hd.hasTerminal <;> cases h2 : tl.hasTerminal
          · simp [h1, h2] at ht
          · exact hgd_eq h2
          · rfl
          · have := hgd_eq h2
            dsimp only
            omega
        · simp only [DerivationForest.level_cons, hlev i hi]
    · refine Or.inr ⟨.cons hd' tl, ?_, ?_, ?_, ?_, fun ht ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [DerivationForest.frontier_cons, List.length_append]; omega
      · simp only [DerivationForest.frontier_cons, List.length_append]; omega
      · simp only [DerivationForest.hasTerminal_cons, hht]
      · simp only [DerivationForest.depth_cons]; omega
      · simp only [DerivationForest.generativeDepth_cons, hht]
        cases h1 : hd.hasTerminal <;> cases h2 : tl.hasTerminal
        · simp [h1, h2] at ht
        · rfl
        · exact hgd_eq h1
        · have := hgd_eq h1
          dsimp only
          omega
      · simp only [DerivationForest.level_cons, hlev i hi]
end

/-! ### Case 2: Uniform `Δ`-Shift on the Active Cutset (`δ = Δ`) -/

/-- Ancestor nonterminal sets and corresponding contexts down to a node labeled `s`. -/
private structure ShiftAncestors {T : Type u} (G : ContextFreeGrammar T) (s : Symbol T G.NT) where
  seenNil : Finset G.NT
  seenPostFloor : Finset G.NT
  seenTerm : Finset G.NT
  hasBranched : Finset G.NT
  subNil : seenNil ⊆ activeNTs G
  subPost : seenPostFloor ⊆ activeNTs G
  subTerm : seenTerm ⊆ activeNTs G
  brSubTerm : hasBranched ⊆ seenTerm
  ctxNil : ∀ X ∈ seenNil, ∀ A : G.NT, s = .nonterminal A →
    ∃ c : DerivationContext G X A, 1 ≤ c.spineDepth ∧ c.hasSideTerminal = false
  ctxPost : ∀ X ∈ seenPostFloor, ∀ A : G.NT, s = .nonterminal A →
    ∃ c : DerivationContext G X A, 1 ≤ c.spineDepth
  ctxTerm : ∀ X ∈ seenTerm, ∀ A : G.NT, s = .nonterminal A →
    ∃ c : DerivationContext G X A, 1 ≤ c.spineDepth
  ctxBr : ∀ X ∈ hasBranched, ∀ A : G.NT, s = .nonterminal A →
    ∃ c : DerivationContext G X A, c.hasSideTerminal = true

private def ShiftAncestors.empty {T : Type u} (G : ContextFreeGrammar T)
    (s : Symbol T G.NT) : ShiftAncestors G s where
  seenNil := ∅
  seenPostFloor := ∅
  seenTerm := ∅
  hasBranched := ∅
  subNil := Finset.empty_subset _
  subPost := Finset.empty_subset _
  subTerm := Finset.empty_subset _
  brSubTerm := Finset.empty_subset _
  ctxNil := fun _ h ↦ absurd h (Finset.notMem_empty _)
  ctxPost := fun _ h ↦ absurd h (Finset.notMem_empty _)
  ctxTerm := fun _ h ↦ absurd h (Finset.notMem_empty _)
  ctxBr := fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- Extend `ShiftAncestors` across a single production step `nt → pre ++ [sv] ++ suf` into child
`sv`, updating `seenNil`, `seenPostFloor`, `seenTerm`, and `hasBranched`. -/
private noncomputable def ShiftAncestors.stepChild {T : Type u} {G : ContextFreeGrammar T}
    {nt : G.NT} {pre suf : List (Symbol T G.NT)} {sv : Symbol T G.NT}
    (anc : ShiftAncestors G (.nonterminal nt))
    (hr : ⟨nt, pre ++ [sv] ++ suf⟩ ∈ G.rules)
    (fPre : DerivationForest G pre) (fSuf : DerivationForest G suf)
    (parentHasTerm : Bool) (parentPostFloor : Bool) (isBranch : Bool)
    (hNilSide : parentHasTerm = false → fPre.hasTerminal = false ∧ fSuf.hasTerminal = false)
    (hBrSide : isBranch = true → fPre.hasTerminal = true ∨ fSuf.hasTerminal = true) :
    ShiftAncestors G sv := by
  classical
  have hnt : nt ∈ activeNTs G := mem_activeNTs_of_rule hr
  let sNil := if parentHasTerm then ∅ else insert nt anc.seenNil
  let sPost := if parentHasTerm && parentPostFloor then insert nt anc.seenPostFloor
    else anc.seenPostFloor
  let sTerm := if parentHasTerm then insert nt anc.seenTerm else ∅
  let sBr := if parentHasTerm then (if isBranch then insert nt anc.seenTerm else anc.hasBranched)
    else ∅
  refine
    { seenNil := sNil
      seenPostFloor := sPost
      seenTerm := sTerm
      hasBranched := sBr
      subNil := ?_
      subPost := ?_
      subTerm := ?_
      brSubTerm := ?_
      ctxNil := ?_
      ctxPost := ?_
      ctxTerm := ?_
      ctxBr := ?_ }
  · dsimp only [sNil]
    split_ifs
    · exact Finset.empty_subset _
    · exact Finset.insert_subset_iff.mpr ⟨hnt, anc.subNil⟩
  · dsimp only [sPost]
    split_ifs
    · exact Finset.insert_subset_iff.mpr ⟨hnt, anc.subPost⟩
    · exact anc.subPost
  · dsimp only [sTerm]
    split_ifs
    · exact Finset.insert_subset_iff.mpr ⟨hnt, anc.subTerm⟩
    · exact Finset.empty_subset _
  · dsimp only [sBr, sTerm]
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.Subset.trans anc.brSubTerm (Finset.subset_insert nt anc.seenTerm)
    · exact Finset.empty_subset _
  · intro X hX B hB
    subst hB
    dsimp only [sNil] at hX
    cases hp : parentHasTerm
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hX
      have hside := hNilSide hp
      let st : DerivationContext G nt B := .step hr fPre (.hole B) fSuf
      have hst_nf : st.hasSideTerminal = false := by
        simp [st, hside.1, hside.2]
      rcases Finset.mem_insert.mp hX with rfl | hXold
      · exact ⟨st, by simp [st], hst_nf⟩
      · obtain ⟨c, hsp, hnf⟩ := anc.ctxNil X hXold nt rfl
        exact ⟨c.comp st, by
          rw [c.spineDepth_comp st]
          simp only [st, DerivationContext.spineDepth_step, DerivationContext.spineDepth_hole]
          omega, by rw [c.hasSideTerminal_comp st, hnf, hst_nf]; rfl⟩
    · simp [hp] at hX
  · intro X hX B hB
    subst hB
    let st : DerivationContext G nt B := .step hr fPre (.hole B) fSuf
    dsimp only [sPost] at hX
    cases hpp : (parentHasTerm && parentPostFloor)
    · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hX
      obtain ⟨c, hsp⟩ := anc.ctxPost X hX nt rfl
      exact ⟨c.comp st, by
        rw [c.spineDepth_comp st]
        simp only [st, DerivationContext.spineDepth_step, DerivationContext.spineDepth_hole]
        omega⟩
    · simp only [hpp, ↓reduceIte] at hX
      rcases Finset.mem_insert.mp hX with rfl | hXold
      · exact ⟨st, by simp [st]⟩
      · obtain ⟨c, hsp⟩ := anc.ctxPost X hXold nt rfl
        exact ⟨c.comp st, by
          rw [c.spineDepth_comp st]
          simp only [st, DerivationContext.spineDepth_step, DerivationContext.spineDepth_hole]
          omega⟩
  · intro X hX B hB
    subst hB
    let st : DerivationContext G nt B := .step hr fPre (.hole B) fSuf
    dsimp only [sTerm] at hX
    cases hp : parentHasTerm
    · simp [hp] at hX
    · simp only [hp, ↓reduceIte] at hX
      rcases Finset.mem_insert.mp hX with rfl | hXold
      · exact ⟨st, by simp [st]⟩
      · obtain ⟨c, hsp⟩ := anc.ctxTerm X hXold nt rfl
        exact ⟨c.comp st, by
          rw [c.spineDepth_comp st]
          simp only [st, DerivationContext.spineDepth_step, DerivationContext.spineDepth_hole]
          omega⟩
  · intro X hX B hB
    subst hB
    let st : DerivationContext G nt B := .step hr fPre (.hole B) fSuf
    dsimp only [sBr] at hX
    cases hp : parentHasTerm
    · simp [hp] at hX
    · simp only [hp, ↓reduceIte] at hX
      cases hb : isBranch
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hX
        obtain ⟨c, hct⟩ := anc.ctxBr X hX nt rfl
        exact ⟨c.comp st, by rw [c.hasSideTerminal_comp st, hct]; rfl⟩
      · simp only [hb, ↓reduceIte] at hX
        have hst_ht : st.hasSideTerminal = true := by
          rcases hBrSide hb with hP | hS
          · simp [st, hP]
          · simp [st, hS]
        rcases Finset.mem_insert.mp hX with rfl | hXold
        · exact ⟨st, hst_ht⟩
        · obtain ⟨c, _⟩ := anc.ctxTerm X hXold nt rfl
          exact ⟨c.comp st, by rw [c.hasSideTerminal_comp st, hst_ht, Bool.or_true]⟩

/-- Result bundle returned by the uniform `Δ`-shift pass on a subtree or forest. -/
private structure ShiftTreeResult {T : Type u} {G : ContextFreeGrammar T}
    (m : ℕ) (d : ℕ) {s : Symbol T G.NT} (u : DerivationTree G s) (brCard : ℕ) where
  tree' : DerivationTree G s
  stops : ℕ
  hitB : Bool
  frontier_ge : u.frontier.length ≤ tree'.frontier.length
  frontier_le : tree'.frontier.length ≤ u.frontier.length + stops * stepBound G
  frontier_gt_of_hitB : hitB = true → u.frontier.length < tree'.frontier.length
  hasTerminal_eq : tree'.hasTerminal = u.hasTerminal
  stops_le : stops ≤ if u.hasTerminal then (cfgK G) ^ (cfgM G - brCard) else 0
  frontier_bound_of_noHitB : hitB = false → u.hasTerminal = true →
    d + u.generativeDepth ≤ m →
    u.frontier.length ≤ (cfgK G) ^ ((cfgM G - brCard) + (cfgDelta G + 6 * cfgM G + 1))
  depth_shift :
    max (d + tree'.depth) ((m - 1) + cfgDelta G) =
      max (d + u.depth + cfgDelta G) ((m - 1) + cfgDelta G)
  genDepth_shift : u.hasTerminal = true →
    max (d + tree'.generativeDepth) ((m - 1) + cfgDelta G) =
      max (d + u.generativeDepth + cfgDelta G) ((m - 1) + cfgDelta G)
  level_shift : ∀ i : ℕ, m ≤ i → d ≤ i →
    tree'.level (i + cfgDelta G - d) = u.level (i - d)

/-- Forest counterpart of `ShiftTreeResult`. -/
private structure ShiftForestResult {T : Type u} {G : ContextFreeGrammar T}
    (m : ℕ) (d : ℕ) {ss : List (Symbol T G.NT)} (f : DerivationForest G ss)
    (brCard : ℕ) where
  forest' : DerivationForest G ss
  stops : ℕ
  hitB : Bool
  frontier_ge : f.frontier.length ≤ forest'.frontier.length
  frontier_le : forest'.frontier.length ≤ f.frontier.length + stops * stepBound G
  frontier_gt_of_hitB : hitB = true → f.frontier.length < forest'.frontier.length
  hasTerminal_eq : forest'.hasTerminal = f.hasTerminal
  stops_le : stops ≤ if f.hasTerminal then ss.length * (cfgK G) ^ (cfgM G - brCard) else 0
  stops_le_single : f.termChildCount = 1 → stops ≤ (cfgK G) ^ (cfgM G - brCard)
  frontier_bound_of_noHitB : hitB = false → f.hasTerminal = true →
    d + f.generativeDepth ≤ m →
    f.frontier.length ≤
      ss.length * (cfgK G) ^ ((cfgM G - brCard) + (cfgDelta G + 6 * cfgM G + 1))
  frontier_bound_single_of_noHitB : hitB = false → f.termChildCount = 1 →
    d + f.generativeDepth ≤ m →
    f.frontier.length ≤ (cfgK G) ^ ((cfgM G - brCard) + (cfgDelta G + 6 * cfgM G + 1))
  depth_shift :
    max (d + forest'.depth) ((m - 1) + cfgDelta G) =
      max (d + f.depth + cfgDelta G) ((m - 1) + cfgDelta G)
  genDepth_shift : f.hasTerminal = true →
    max (d + forest'.generativeDepth) ((m - 1) + cfgDelta G) =
      max (d + f.generativeDepth + cfgDelta G) ((m - 1) + cfgDelta G)
  level_shift : ∀ i : ℕ, m ≤ i → d ≤ i →
    forest'.level (i + cfgDelta G - d) = f.level (i - d)

/-- Main uniform `Δ`-shift pass on a tree under `NoLargeShallowTree` (by strong induction on
`u.size`). -/
private theorem shiftTree_exists {T : Type u} {G : ContextFreeGrammar T}
    (m : ℕ) (hm : cfgDelta G + 7 * cfgM G + 1 < m) :
    ∀ {s : Symbol T G.NT} (u : DerivationTree G s) (d : ℕ) (anc : ShiftAncestors G s),
      NoLargeShallowTree (m - 4 * cfgM G - 1) d u →
      d ≤ (m - cfgDelta G - 6 * cfgM G - 1) + anc.seenPostFloor.card +
        (if u.hasTerminal then 0 else anc.seenNil.card) →
      Nonempty (ShiftTreeResult m d u anc.hasBranched.card) := by
  classical
  have hM := one_le_cfgM G
  have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
  have hD := one_le_cfgDelta G
  have h2MD := two_mul_cfgM_le_cfgDelta G
  set m_cut := m - 4 * cfgM G - 1
  set d_floor := m - cfgDelta G - 6 * cfgM G - 1
  suffices hmain : ∀ (n : ℕ) {s : Symbol T G.NT} (u : DerivationTree G s) (d : ℕ)
      (anc : ShiftAncestors G s),
      u.size ≤ n →
      NoLargeShallowTree m_cut d u →
      d ≤ d_floor + anc.seenPostFloor.card + (if u.hasTerminal then 0 else anc.seenNil.card) →
      Nonempty (ShiftTreeResult m d u anc.hasBranched.card) from
    fun {_} u d anc hno hd_inv ↦ hmain u.size u d anc le_rfl hno hd_inv
  intro n
  induction n with
  | zero =>
    intro _ u _ _ hsz _ _
    have := u.size_pos
    omega
  | succ n ih_tree =>
    intro s u d anc hsz hno hd_inv
    have hcPost : anc.seenPostFloor.card ≤ cfgM G :=
      le_trans (Finset.card_le_card anc.subPost) (card_activeNTs_le_cfgM G)
    have hcNil : anc.seenNil.card ≤ cfgM G :=
      le_trans (Finset.card_le_card anc.subNil) (card_activeNTs_le_cfgM G)
    have hcBr : anc.hasBranched.card ≤ cfgM G :=
      le_trans (Finset.card_le_card (Finset.Subset.trans anc.brSubTerm anc.subTerm))
        (card_activeNTs_le_cfgM G)
    have hd_le_max : d ≤ d_floor + 2 * cfgM G := by split_ifs at hd_inv <;> omega
    -- Case 0: safely shallow (`d + u.depth ≤ m_cut`).
    by_cases h0 : d + u.depth ≤ m_cut
    · have hfr_le : u.frontier.length ≤ (cfgK G) ^ (cfgM G) :=
        noLargeShallowTree_bound u hno h0
      have hgd_le := u.generativeDepth_le_depth
      refine ⟨⟨u, 0, false, le_rfl, by simp, by simp, rfl, by simp,
        fun _ _ _ ↦ le_trans hfr_le (Nat.pow_le_pow_right hK (by omega)),
        by omega, fun _ ↦ by omega, fun i hi hdi ↦ ?_⟩⟩
      rw [u.level_eq_nil_of_gt_depth (by omega), u.level_eq_nil_of_gt_depth (by omega)]
    · -- Since `d + u.depth > m_cut` and `d + 1 ≤ m_cut`, `u` must be a `.node`.
      cases u with
      | term a =>
        simp only [DerivationTree.depth_term] at h0
        omega
      | nodeEps nt hr =>
        simp only [DerivationTree.depth_nodeEps] at h0
        omega
      | @node nt rhs hne hr cs =>
        simp only [DerivationTree.size_node] at hsz
        -- Case (a'): `cs.hasTerminal = false` and `nt ∈ anc.seenNil`.
        by_cases ha : cs.hasTerminal = false ∧ nt ∈ anc.seenNil
        · obtain ⟨c, hsp, hnf⟩ := anc.ctxNil nt ha.2 nt rfl
          obtain ⟨cStar, hspS, hsfS, hmdS⟩ := exists_delta_nil_belt c hsp hnf
          have hu'_ht : (cStar.plug (.node nt hne hr cs)).hasTerminal = false := by
            rw [cStar.hasTerminal_plug]
            have hcs : cStar.hasSideTerminal = false := by
              cases hst : cStar.hasSideTerminal
              · rfl
              · have := cStar.hasSideTerminal_eq_true_iff.mp hst
                omega
            simp [hcs, ha.1]
          refine ⟨⟨cStar.plug (.node nt hne hr cs), 0, false, ?_, ?_, by simp,
            by simp [hu'_ht, ha.1], by simp [ha.1], by simp [ha.1], ?_, by simp [ha.1],
            fun i hi hdi ↦ ?_⟩⟩
          · rw [cStar.frontier_length_plug]; omega
          · rw [cStar.frontier_length_plug]; omega
          · rw [cStar.depth_plug, hspS]; omega
          · rw [cStar.level_plug _ (by omega), hspS]
            congr 1; omega
        · -- Case (b'): `cs.hasTerminal = true` and `nt ∈ anc.hasBranched`.
          by_cases hb : cs.hasTerminal = true ∧ nt ∈ anc.hasBranched
          · obtain ⟨c, hct⟩ := anc.ctxBr nt hb.2 nt rfl
            obtain ⟨cStar, hspS, hmdS, hfpS, hflS⟩ := exists_delta_term_belt c hct
            have hu'_ht : (cStar.plug (.node nt hne hr cs)).hasTerminal = true := by
              rw [cStar.hasTerminal_plug]
              simp [hb.1]
            have hgd_lo :=
              cStar.le_generativeDepth_plug_of_hasTerminal (t := .node nt hne hr cs)
                (by simp [hb.1])
            have hgd_hi := cStar.generativeDepth_plug_le (.node nt hne hr cs)
            refine ⟨⟨cStar.plug (.node nt hne hr cs), 1, true, ?_, ?_, fun _ ↦ ?_,
              by simp [hu'_ht, hb.1],
              by simp only [DerivationTree.hasTerminal_node, hb.1, ↓reduceIte]
                 exact Nat.one_le_pow _ _ hK,
              by simp, ?_, fun _ ↦ ?_, fun i hi hdi ↦ ?_⟩⟩
            · rw [cStar.frontier_length_plug]; omega
            · rw [cStar.frontier_length_plug, Nat.one_mul]; unfold stepBound; omega
            · rw [cStar.frontier_length_plug]; omega
            · rw [cStar.depth_plug, hspS]; omega
            · rw [hspS] at hgd_lo hgd_hi; omega
            · rw [cStar.level_plug _ (by omega), hspS]
              congr 1; omega
          · -- Case (c'): `cs.hasTerminal = true`, `d_floor ≤ d`, and `nt ∈ anc.seenPostFloor`.
            by_cases hc : cs.hasTerminal = true ∧ d_floor ≤ d ∧ nt ∈ anc.seenPostFloor
            · obtain ⟨c, hsp⟩ := anc.ctxPost nt hc.2.2 nt rfl
              obtain ⟨cStar, hspS, hmdS, hflS⟩ := exists_delta_any_belt c hsp
              have hu'_ht : (cStar.plug (.node nt hne hr cs)).hasTerminal = true := by
                rw [cStar.hasTerminal_plug]
                simp [hc.1]
              have hgd_lo :=
                cStar.le_generativeDepth_plug_of_hasTerminal (t := .node nt hne hr cs)
                  (by simp [hc.1])
              have hgd_hi := cStar.generativeDepth_plug_le (.node nt hne hr cs)
              refine ⟨⟨cStar.plug (.node nt hne hr cs), 1, false, ?_, ?_, by simp,
                by simp [hu'_ht, hc.1],
                by simp only [DerivationTree.hasTerminal_node, hc.1, ↓reduceIte]
                   exact Nat.one_le_pow _ _ hK,
                fun _ _ hdm ↦ ?_, ?_, fun _ ↦ ?_, fun i hi hdi ↦ ?_⟩⟩
              · rw [cStar.frontier_length_plug]; omega
              · rw [cStar.frontier_length_plug, Nat.one_mul]; unfold stepBound; omega
              · have hfr_gd :=
                  (DerivationTree.node nt hne hr cs).frontier_length_le_pow_generativeDepth
                have hgd_bound :
                    (DerivationTree.node nt hne hr cs).generativeDepth ≤
                      cfgDelta G + 6 * cfgM G + 1 := by omega
                exact le_trans hfr_gd (Nat.pow_le_pow_right hK (by omega))
              · rw [cStar.depth_plug, hspS]; omega
              · rw [hspS] at hgd_lo hgd_hi; omega
              · rw [cStar.level_plug _ (by omega), hspS]
                congr 1; omega
            · -- Recursive case: step into every child of `cs`.
              have hc_ins : (insert nt anc.seenTerm).card ≤ cfgM G :=
                le_trans (Finset.card_le_card
                  (Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, anc.subTerm⟩))
                  (card_activeNTs_le_cfgM G)
              have hbr_card_inc : cs.hasTerminal = true → 2 ≤ cs.termChildCount →
                  anc.hasBranched.card + 1 ≤ (insert nt anc.seenTerm).card := by
                intro ht _
                have hnt_not_br : nt ∉ anc.hasBranched := fun hm ↦ hb ⟨ht, hm⟩
                have hsub1 : insert nt anc.hasBranched ⊆ insert nt anc.seenTerm :=
                  Finset.insert_subset_insert nt anc.brSubTerm
                have hle1 := Finset.card_le_card hsub1
                rw [Finset.card_insert_of_notMem hnt_not_br] at hle1
                exact hle1
              let childBrCard :=
                if cs.hasTerminal then
                  (if decide (2 ≤ cs.termChildCount) then (insert nt anc.seenTerm).card
                   else anc.hasBranched.card)
                else 0
              have hcs_res : Nonempty (ShiftForestResult m (d + 1) cs childBrCard) := by
                have hwalk : ∀ (cur pre : List (Symbol T G.NT))
                    (_ : pre ++ cur = rhs)
                    (fPre : DerivationForest G pre) (fCur : DerivationForest G cur),
                    fCur.size ≤ cs.size →
                    (cs.hasTerminal = false →
                      fPre.hasTerminal = false ∧ fCur.hasTerminal = false) →
                    (2 ≤ cs.termChildCount →
                      2 ≤ fPre.termChildCount + fCur.termChildCount) →
                    NoLargeShallowForest m_cut (d + 1) fCur →
                    Nonempty (ShiftForestResult m (d + 1) fCur childBrCard) := by
                  intro cur
                  induction cur with
                  | nil =>
                    intro pre _ _ fCur _ _ _ _
                    have hnil : fCur = .nil := match fCur with | .nil => rfl
                    subst hnil
                    exact ⟨⟨.nil, 0, false, le_rfl, by simp, by simp, rfl, by simp,
                      fun h ↦ by simp [DerivationForest.termChildCount] at h,
                      by simp, fun _ h _ ↦ by simp [DerivationForest.termChildCount] at h,
                      by simp; omega, by simp, fun _ _ _ ↦ by simp⟩⟩
                  | cons sv suf ih =>
                    intro pre hsplit fPre fCur hcsz hnil_p hbr_p hno_c
                    have hcons : ∃ (hd : DerivationTree G sv) (tl : DerivationForest G suf),
                        fCur = .cons hd tl := match fCur with | .cons hd tl => ⟨hd, tl, rfl⟩
                    obtain ⟨hd, tl, rfl⟩ := hcons
                    simp only [DerivationForest.size_cons] at hcsz
                    have hr_sv : ⟨nt, pre ++ [sv] ++ suf⟩ ∈ G.rules := by
                      have : pre ++ [sv] ++ suf = pre ++ sv :: suf := by simp
                      rw [this, hsplit]
                      exact hr
                    let pPost : Bool := decide (d_floor ≤ d)
                    let isBr : Bool := decide (2 ≤ cs.termChildCount)
                    let ancChild := anc.stepChild hr_sv fPre tl cs.hasTerminal pPost isBr
                      (fun hnf ↦ by
                        have h1 := hnil_p hnf
                        simp only [DerivationForest.hasTerminal_cons,
                          Bool.or_eq_false_iff] at h1
                        exact ⟨h1.1, h1.2.2⟩)
                      (fun hbt ↦ by
                        have h2 := hbr_p (of_decide_eq_true hbt)
                        simp only [DerivationForest.termChildCount] at h2
                        have hsum : 1 ≤ fPre.termChildCount + tl.termChildCount := by
                          split_ifs at h2 <;> omega
                        by_cases hP : fPre.termChildCount = 0
                        · right
                          cases htf : tl.hasTerminal
                          · have := tl.termChildCount_eq_zero_iff.mpr htf; omega
                          · rfl
                        · left
                          cases hPf : fPre.hasTerminal
                          · have := fPre.termChildCount_eq_zero_iff.mpr hPf; omega
                          · rfl)
                    have hchild_br_eq : ancChild.hasBranched.card = childBrCard := by
                      simp only [ancChild, ShiftAncestors.stepChild, childBrCard, isBr]
                      cases cs.hasTerminal
                      · simp
                      · simp only [↓reduceIte]
                        split_ifs <;> rfl
                    have hd_child : d + 1 ≤ d_floor + ancChild.seenPostFloor.card +
                        (if hd.hasTerminal then 0 else ancChild.seenNil.card) := by
                      simp only [ancChild, ShiftAncestors.stepChild, pPost]
                      cases hcs_t : cs.hasTerminal
                      · have hnot_nil : nt ∉ anc.seenNil := fun hm ↦ ha ⟨hcs_t, hm⟩
                        have hhd_f : hd.hasTerminal = false := by
                          have h1 := (hnil_p hcs_t).2
                          simp only [DerivationForest.hasTerminal_cons,
                            Bool.or_eq_false_iff] at h1
                          exact h1.1
                        simp only [DerivationTree.hasTerminal_node, hcs_t, Bool.false_eq_true,
                          ↓reduceIte, Bool.false_and, hhd_f,
                          Finset.card_insert_of_notMem hnot_nil] at hd_inv ⊢
                        omega
                      · simp only [DerivationTree.hasTerminal_node, hcs_t, ↓reduceIte,
                          Bool.true_and] at hd_inv ⊢
                        by_cases hdf : d_floor ≤ d
                        · have hnot_post : nt ∉ anc.seenPostFloor :=
                            fun hm ↦ hc ⟨hcs_t, hdf, hm⟩
                          simp only [decide_eq_true hdf, ↓reduceIte,
                            Finset.card_insert_of_notMem hnot_post, Finset.card_empty]
                          split_ifs <;> omega
                        · simp only [decide_eq_false hdf, Bool.false_eq_true, ↓reduceIte,
                            Finset.card_empty]
                          split_ifs <;> omega
                    obtain ⟨rHd⟩ := ih_tree hd (d + 1) ancChild (by omega) hno_c.1 hd_child
                    have hsplit' : (pre ++ [sv]) ++ suf = rhs := by
                      simpa [List.append_assoc] using hsplit
                    obtain ⟨rTl⟩ := ih (pre ++ [sv]) hsplit'
                      (fPre.append (.cons hd .nil)) tl (by omega)
                      (fun hnf ↦ by
                        have h1 := hnil_p hnf
                        simp only [DerivationForest.hasTerminal_cons,
                          Bool.or_eq_false_iff] at h1
                        exact ⟨by simp [DerivationForest.hasTerminal_append, h1.1, h1.2.1],
                          h1.2.2⟩)
                      (fun h2 ↦ by
                        have h := hbr_p h2
                        simp only [DerivationForest.termChildCount_append,
                          DerivationForest.termChildCount] at h ⊢
                        omega)
                      hno_c.2
                    refine ⟨⟨.cons rHd.tree' rTl.forest', rHd.stops + rTl.stops,
                      rHd.hitB || rTl.hitB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
                    · simp only [DerivationForest.frontier_cons, List.length_append]
                      have := rHd.frontier_ge
                      have := rTl.frontier_ge
                      omega
                    · simp only [DerivationForest.frontier_cons, List.length_append]
                      have h1 := rHd.frontier_le
                      have h2 := rTl.frontier_le
                      rw [Nat.add_mul]
                      omega
                    · intro hhit
                      simp only [Bool.or_eq_true] at hhit
                      simp only [DerivationForest.frontier_cons, List.length_append]
                      rcases hhit with h1 | h2
                      · have := rHd.frontier_gt_of_hitB h1
                        have := rTl.frontier_ge
                        omega
                      · have := rHd.frontier_ge
                        have := rTl.frontier_gt_of_hitB h2
                        omega
                    · simp only [DerivationForest.hasTerminal_cons, rHd.hasTerminal_eq,
                        rTl.hasTerminal_eq]
                    · have h1 := rHd.stops_le
                      have h2 := rTl.stops_le
                      have hpow_br : (cfgK G) ^ (cfgM G - ancChild.hasBranched.card) =
                          (cfgK G) ^ (cfgM G - childBrCard) := by rw [hchild_br_eq]
                      rw [hpow_br] at h1
                      simp only [DerivationForest.hasTerminal_cons, List.length_cons,
                        Nat.add_mul, Nat.one_mul]
                      cases hhd_t : hd.hasTerminal <;> cases htl_t : tl.hasTerminal <;>
                        simp only [hhd_t, htl_t, Bool.or_false,
                          Bool.or_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
                        omega
                    · intro htcc1
                      simp only [DerivationForest.termChildCount] at htcc1
                      have h1 := rHd.stops_le
                      have hpow_br : (cfgK G) ^ (cfgM G - ancChild.hasBranched.card) =
                          (cfgK G) ^ (cfgM G - childBrCard) := by rw [hchild_br_eq]
                      rw [hpow_br] at h1
                      cases hhd_t : hd.hasTerminal
                      · simp only [hhd_t, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at htcc1 h1
                        have h2 := rTl.stops_le_single htcc1
                        omega
                      · simp only [hhd_t, ↓reduceIte] at htcc1 h1
                        have htl0 : tl.termChildCount = 0 := by omega
                        have htlf : tl.hasTerminal = false :=
                          tl.termChildCount_eq_zero_iff.mp htl0
                        have h2 := rTl.stops_le
                        simp only [htlf, Bool.false_eq_true, ↓reduceIte] at h2
                        omega
                    · intro hnoB hht hdm
                      simp only [Bool.or_eq_false_iff] at hnoB
                      simp only [DerivationForest.frontier_cons, List.length_append,
                        List.length_cons, Nat.add_mul, Nat.one_mul]
                      simp only [DerivationForest.generativeDepth_cons] at hdm
                      cases h1 : hd.hasTerminal <;> cases h2 : tl.hasTerminal
                      · simp [h1, h2] at hht
                      · have hn1 : hd.frontier = [] := hd.hasTerminal_eq_false_iff.mp h1
                        have htlB := rTl.frontier_bound_of_noHitB hnoB.2 h2
                          (by simpa [h1, h2] using hdm)
                        simp only [hn1, List.length_nil]
                        omega
                      · have hn2 : tl.frontier = [] := tl.hasTerminal_eq_false_iff.mp h2
                        have hhdB := rHd.frontier_bound_of_noHitB hnoB.1 h1
                          (by simpa [h1, h2] using hdm)
                        rw [hchild_br_eq] at hhdB
                        simp only [hn2, List.length_nil]
                        omega
                      · have hhdB := rHd.frontier_bound_of_noHitB hnoB.1 h1
                          (by simp only [h1, h2] at hdm; omega)
                        have htlB := rTl.frontier_bound_of_noHitB hnoB.2 h2
                          (by simp only [h1, h2] at hdm; omega)
                        rw [hchild_br_eq] at hhdB
                        omega
                    · intro hnoB htcc1 hdm
                      simp only [Bool.or_eq_false_iff] at hnoB
                      simp only [DerivationForest.termChildCount] at htcc1
                      simp only [DerivationForest.generativeDepth_cons] at hdm
                      cases h1 : hd.hasTerminal
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at htcc1
                        have hn1 : hd.frontier = [] := hd.hasTerminal_eq_false_iff.mp h1
                        have h2 : tl.hasTerminal = true := by
                          cases htf : tl.hasTerminal
                          · have := tl.termChildCount_eq_zero_iff.mpr htf; omega
                          · rfl
                        have htlB := rTl.frontier_bound_single_of_noHitB hnoB.2 htcc1
                          (by simpa [h1, h2] using hdm)
                        simp only [DerivationForest.frontier_cons, hn1, List.nil_append]
                        exact htlB
                      · simp only [h1, ↓reduceIte] at htcc1
                        have htl0 : tl.termChildCount = 0 := by omega
                        have h2 : tl.hasTerminal = false :=
                          tl.termChildCount_eq_zero_iff.mp htl0
                        have hn2 : tl.frontier = [] := tl.hasTerminal_eq_false_iff.mp h2
                        have hhdB := rHd.frontier_bound_of_noHitB hnoB.1 h1
                          (by simpa [h1, h2] using hdm)
                        rw [hchild_br_eq] at hhdB
                        simp only [DerivationForest.frontier_cons, hn2, List.append_nil]
                        exact hhdB
                    · have h1 := rHd.depth_shift
                      have h2 := rTl.depth_shift
                      simp only [DerivationForest.depth_cons]
                      omega
                    · intro hht
                      simp only [DerivationForest.generativeDepth_cons, rHd.hasTerminal_eq,
                        rTl.hasTerminal_eq]
                      cases h1 : hd.hasTerminal <;> cases h2 : tl.hasTerminal
                      · simp [h1, h2] at hht
                      · exact rTl.genDepth_shift h2
                      · exact rHd.genDepth_shift h1
                      · have g1 := rHd.genDepth_shift h1
                        have g2 := rTl.genDepth_shift h2
                        dsimp only
                        omega
                    · intro i hi hdi
                      simp only [DerivationForest.level_cons, rHd.level_shift i hi hdi,
                        rTl.level_shift i hi hdi]
                exact hwalk rhs [] rfl .nil cs le_rfl (fun hnf ↦ ⟨by simp, hnf⟩) (fun h2 ↦ by
                  simp only [DerivationForest.termChildCount, Nat.zero_add]; exact h2) hno.2
              obtain ⟨rCs⟩ := hcs_res
              have hR := rule_output_length_le_cfgK hr
              refine ⟨⟨.node nt hne hr rCs.forest', rCs.stops, rCs.hitB,
                by simpa using rCs.frontier_ge, by simpa using rCs.frontier_le,
                by simpa using rCs.frontier_gt_of_hitB,
                by simpa using rCs.hasTerminal_eq, ?_, ?_, ?_, ?_, fun i hi hdi ↦ ?_⟩⟩
              · simp only [DerivationTree.hasTerminal_node]
                cases hcs_t : cs.hasTerminal
                · have h1 := rCs.stops_le
                  simp only [hcs_t, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                  exact h1
                · simp only [↓reduceIte]
                  by_cases h2 : 2 ≤ cs.termChildCount
                  · have h1 := rCs.stops_le
                    simp only [hcs_t, ↓reduceIte, childBrCard, decide_eq_true h2] at h1
                    have hinc := hbr_card_inc hcs_t h2
                    have hstep : rhs.length * (cfgK G) ^ (cfgM G - (insert nt anc.seenTerm).card) ≤
                        cfgK G * (cfgK G) ^ (cfgM G - (insert nt anc.seenTerm).card) :=
                      Nat.mul_le_mul_right _ hR
                    have hpow : cfgK G * (cfgK G) ^ (cfgM G - (insert nt anc.seenTerm).card) =
                        (cfgK G) ^ (cfgM G - (insert nt anc.seenTerm).card + 1) := by
                      rw [Nat.pow_succ, Nat.mul_comm]
                    exact le_trans (le_trans h1 hstep)
                      (hpow ▸ Nat.pow_le_pow_right hK (by omega))
                  · have htcc1 : cs.termChildCount = 1 := by
                      have hnz : cs.termChildCount ≠ 0 := by
                        intro hz
                        have := cs.termChildCount_eq_zero_iff.mp hz
                        rw [hcs_t] at this
                        cases this
                      omega
                    have h1 := rCs.stops_le_single htcc1
                    simpa [childBrCard, hcs_t, decide_eq_false h2] using h1
              · intro hnoB hht hdm
                simp only [DerivationTree.hasTerminal_node] at hht
                simp only [DerivationTree.generativeDepth_node, hht, ↓reduceIte] at hdm
                rw [DerivationTree.frontier_node]
                by_cases h2 : 2 ≤ cs.termChildCount
                · have h1 := rCs.frontier_bound_of_noHitB hnoB hht (by omega)
                  simp only [childBrCard, hht, decide_eq_true h2, ↓reduceIte] at h1
                  have hinc := hbr_card_inc hht h2
                  set e := (cfgM G - (insert nt anc.seenTerm).card) + (cfgDelta G + 6 * cfgM G + 1)
                  have hstep : rhs.length * (cfgK G) ^ e ≤ cfgK G * (cfgK G) ^ e :=
                    Nat.mul_le_mul_right _ hR
                  have hpow : cfgK G * (cfgK G) ^ e = (cfgK G) ^ (e + 1) := by
                    rw [Nat.pow_succ, Nat.mul_comm]
                  exact le_trans (le_trans h1 hstep)
                    (hpow ▸ Nat.pow_le_pow_right hK (by omega))
                · have htcc1 : cs.termChildCount = 1 := by
                    have hnz : cs.termChildCount ≠ 0 := by
                      intro hz
                      have := cs.termChildCount_eq_zero_iff.mp hz
                      rw [hht] at this
                      cases this
                    omega
                  have h1 := rCs.frontier_bound_single_of_noHitB hnoB htcc1 (by omega)
                  simpa [childBrCard, hht, decide_eq_false h2] using h1
              · have h1 := rCs.depth_shift
                simp only [DerivationTree.depth_node]
                omega
              · intro hht
                simp only [DerivationTree.hasTerminal_node] at hht
                have h1 := rCs.genDepth_shift hht
                simp only [DerivationTree.generativeDepth_node, hht, rCs.hasTerminal_eq,
                  ↓reduceIte]
                omega
              · have hstep1 : i + cfgDelta G - d = (i + cfgDelta G - (d + 1)) + 1 := by omega
                have hstep2 : i - d = (i - (d + 1)) + 1 := by omega
                rw [hstep1, hstep2, DerivationTree.level_node_succ, DerivationTree.level_node_succ]
                exact rCs.level_shift i hi (by omega)

/-! ### Main Pumping Theorems -/

/-- General derivation-tree pumping lemma: for any derivation tree `t` of a CFG `G` with
`pumpingBound G < t.frontier.length`, there exist a derivation tree `t'` with the same root and
a shift `δ : ℕ` such that `t'` strictly extends `t.frontier` by at most `pumpingBound G`, shifts
both `generativeDepth` and `depth` by `δ`, and preserves all conclusive levels shifted by `δ`. -/
theorem derivationTree_pumping {T : Type u} (G : ContextFreeGrammar T)
    (t : DerivationTree G (.nonterminal G.initial))
    (hgt : pumpingBound G < t.frontier.length) :
    ∃ (t' : DerivationTree G (.nonterminal G.initial)) (δ : ℕ),
      t.frontier.length < t'.frontier.length ∧
      t'.frontier.length ≤ t.frontier.length + pumpingBound G ∧
      t'.generativeDepth = t.generativeDepth + δ ∧
      t'.depth = t.depth + δ ∧
      ∀ i : ℕ, t.generativeDepth < i → i ≤ t.depth → t'.level (i + δ) = t.level i := by
  have hM := one_le_cfgM G
  have hK : 2 ≤ cfgK G := two_le_cfgK G
  have hD := one_le_cfgDelta G
  have h2MD := two_mul_cfgM_le_cfgDelta G
  have hgt_pow : (cfgK G) ^ (cfgDelta G + 7 * cfgM G + 1) < t.frontier.length :=
    lt_of_le_of_lt (le_max_left _ _) hgt
  have hfr_gd := t.frontier_length_le_pow_generativeDepth
  have hm_gt : cfgDelta G + 7 * cfgM G + 1 < t.generativeDepth := by
    by_contra hle
    have hpow := Nat.pow_le_pow_right (le_trans (by decide) hK) (Nat.le_of_not_gt hle)
    omega
  have ht_ht : t.hasTerminal = true :=
    t.hasTerminal_eq_true_iff.mpr (by
      intro hn
      have h1 := one_le_pumpingBound G
      rw [hn] at hgt
      simp at hgt)
  have ht_gd_le_d := t.generativeDepth_le_depth
  set m := t.generativeDepth
  set m_cut := m - 4 * cfgM G - 1
  rcases shallow_pump_or_bound_tree m_cut 0 t with hno |
    ⟨t', hlt, hle, _, hd_eq, hgd_eq, hlev⟩
  · -- Case 2: uniform `Δ`-shift on the active cutset.
    obtain ⟨res⟩ := shiftTree_exists m hm_gt t 0 (ShiftAncestors.empty G _) hno (by omega)
    have hhit : res.hitB = true := by
      cases hb : res.hitB
      · have hfr_b := res.frontier_bound_of_noHitB hb ht_ht (by omega)
        simp only [ShiftAncestors.empty, Finset.card_empty, Nat.sub_zero] at hfr_b
        have hexp : cfgM G + (cfgDelta G + 6 * cfgM G + 1) = cfgDelta G + 7 * cfgM G + 1 := by
          omega
        rw [hexp] at hfr_b
        omega
      · rfl
    have hstops : res.stops ≤ (cfgK G) ^ (cfgM G) := by
      have hs := res.stops_le
      simpa [ShiftAncestors.empty, ht_ht] using hs
    have hfr_le : res.tree'.frontier.length ≤ t.frontier.length + pumpingBound G := by
      have h1 := res.frontier_le
      have h2 : res.stops * stepBound G ≤ (cfgK G) ^ (cfgM G) * stepBound G :=
        Nat.mul_le_mul_right _ hstops
      have h3 : (cfgK G) ^ (cfgM G) * stepBound G ≤ pumpingBound G := le_max_right _ _
      omega
    have hgd' : res.tree'.generativeDepth = m + cfgDelta G := by
      have h := res.genDepth_shift ht_ht
      simp only [Nat.zero_add] at h
      omega
    have hd' : res.tree'.depth = t.depth + cfgDelta G := by
      have h := res.depth_shift
      simp only [Nat.zero_add] at h
      omega
    refine ⟨res.tree', cfgDelta G, res.frontier_gt_of_hitB hhit, hfr_le, hgd', hd',
      fun i hi _ ↦ ?_⟩
    simpa using res.level_shift i (by omega) (Nat.zero_le _)
  · -- Case 1: safely-shallow pumping (`δ = 0`).
    have hle_B : t'.frontier.length ≤ t.frontier.length + pumpingBound G := by
      have := single_belt_le_pumpingBound G
      omega
    have hgd' : t'.generativeDepth = m := by
      have h := hgd_eq ht_ht
      simp only [Nat.zero_add] at h
      omega
    have hd' : t'.depth = t.depth := by
      simp only [Nat.zero_add] at hd_eq
      omega
    refine ⟨t', 0, hlt, hle_B, by simpa using hgd', by simpa using hd', fun i hi _ ↦ ?_⟩
    simpa using hlev i (by omega)

/-- Bounded-gap pumping lemma for `_c L(G, R)` with *arbitrary* control language `R`. -/
theorem conclusiveLanguageOf_pumping {T : Type u} (G : ContextFreeGrammar T)
    (R : Language (Symbol T G.NT)) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ x ∈ conclusiveLanguageOf G R, B < x.length →
        ∃ y ∈ conclusiveLanguageOf G R, x.length < y.length ∧ y.length ≤ x.length + B := by
  refine ⟨pumpingBound G, one_le_pumpingBound G, fun x hx hgt ↦ ?_⟩
  rw [mem_conclusiveLanguageOf_iff] at hx
  obtain ⟨t, rfl, hcc⟩ := hx
  obtain ⟨t', δ, hlt, hle, hgd, hd, hlev⟩ := derivationTree_pumping G t hgt
  refine ⟨t'.frontier, mem_conclusiveLanguageOf_iff.mpr ⟨t', rfl, ?_⟩, hlt, hle⟩
  rw [conclusiveCondition_iff] at hcc ⊢
  intro j hj1 hj2
  have hj_sub : t.generativeDepth < j - δ := by omega
  have hj_le : j - δ ≤ t.depth := by omega
  have hmem := hcc (j - δ) hj_sub hj_le
  have heq : (j - δ) + δ = j := by omega
  rw [← heq, hlev (j - δ) hj_sub hj_le]
  exact hmem

/-- Bounded-gap pumping lemma for `_{sc} L(G, R)` with *arbitrary* control language `R`. -/
theorem shortConclusiveLanguageOf_pumping {T : Type u} (G : ContextFreeGrammar T)
    (R : Language (Symbol T G.NT)) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ x ∈ shortConclusiveLanguageOf G R, B < x.length →
        ∃ y ∈ shortConclusiveLanguageOf G R, x.length < y.length ∧ y.length ≤ x.length + B := by
  refine ⟨pumpingBound G, one_le_pumpingBound G, fun x hx hgt ↦ ?_⟩
  rw [mem_shortConclusiveLanguageOf_iff] at hx
  obtain ⟨t, rfl, hshort, hcc⟩ := hx
  obtain ⟨t', δ, hlt, hle, hgd, hd, hlev⟩ := derivationTree_pumping G t hgt
  refine ⟨t'.frontier, mem_shortConclusiveLanguageOf_iff.mpr ⟨t', rfl, ?_, ?_⟩, hlt, hle⟩
  · rw [DerivationTree.isShortConclusion_iff, DerivationTree.conclusiveDepth_eq] at hshort ⊢
    omega
  · rw [conclusiveCondition_iff] at hcc ⊢
    intro j hj1 hj2
    have hj_sub : t.generativeDepth < j - δ := by omega
    have hj_le : j - δ ≤ t.depth := by omega
    have hmem := hcc (j - δ) hj_sub hj_le
    have heq : (j - δ) + δ = j := by omega
    rw [← heq, hlev (j - δ) hj_sub hj_le]
    exact hmem

/-- Bounded-gap pumping lemma for the conclusive language `_c L(H)` of any CTCG `H`. -/
theorem TreeControlledGrammar.conclusiveLanguage_pumping {T : Type}
    (H : TreeControlledGrammar T) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ x ∈ H.conclusiveLanguage, B < x.length →
        ∃ y ∈ H.conclusiveLanguage, x.length < y.length ∧ y.length ≤ x.length + B := by
  obtain ⟨B, hB, hP⟩ := conclusiveLanguageOf_pumping H.G H.R
  refine ⟨B, hB, fun x hx hgt ↦ ?_⟩
  rw [mem_conclusiveLanguage_iff] at hx
  obtain ⟨y, hy, h1, h2⟩ := hP x (mem_conclusiveLanguageOf_iff.mpr hx) hgt
  exact ⟨y, mem_conclusiveLanguage_iff.mpr (mem_conclusiveLanguageOf_iff.mp hy), h1, h2⟩

/-- Bounded-gap pumping lemma for the short-conclusive language `_{sc} L(H)` of any CTCG `H`. -/
theorem TreeControlledGrammar.shortConclusiveLanguage_pumping {T : Type}
    (H : TreeControlledGrammar T) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ x ∈ H.shortConclusiveLanguage, B < x.length →
        ∃ y ∈ H.shortConclusiveLanguage, x.length < y.length ∧ y.length ≤ x.length + B := by
  obtain ⟨B, hB, hP⟩ := shortConclusiveLanguageOf_pumping H.G H.R
  refine ⟨B, hB, fun x hx hgt ↦ ?_⟩
  rw [mem_shortConclusiveLanguage_iff] at hx
  obtain ⟨y, hy, h1, h2⟩ := hP x (mem_shortConclusiveLanguageOf_iff.mpr hx) hgt
  exact ⟨y, mem_shortConclusiveLanguage_iff.mpr (mem_shortConclusiveLanguageOf_iff.mp hy), h1, h2⟩

end

end Papers.arxiv_2208_14728
