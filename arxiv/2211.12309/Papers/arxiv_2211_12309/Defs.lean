module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay, "Some
   invariants related to threshold and chain graphs", arXiv:2211.12309,
   https://arxiv.org/abs/2211.12309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.DistanceLabeling
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph

/-!
# Shared Definitions and Normal Forms for `Papers.arxiv_2211_12309`

Shared canonical graph constructions, block-coordinate normal forms, and exact combinatorial
recurrences for Rameez Raja & Samir Ahmad Wagay, *Some invariants related to threshold and chain
graphs* (`arXiv:2211.12309`, 2022-11-22).

## Main declarations

* `Papers.arxiv_2211_12309.creationChainGraph`: chain graph obtained from a binary creation
  sequence `b : List Bool` by deleting edges among dominating vertices.
* `Papers.arxiv_2211_12309.blockThresholdGraph`,
  `Papers.arxiv_2211_12309.blockIndexEquiv`,
  `Papers.arxiv_2211_12309.creationThresholdGraphBlockIso`,
  `Papers.arxiv_2211_12309.creationChainGraphBlockIso`: explicit block-coordinate normal forms
  identifying `creationThresholdGraph (blockBinaryString s t)` with `blockThresholdGraph s t` and
  `creationChainGraph (blockBinaryString s t)` with `doubleNestedGraph s (t ∘ Fin.rev)`.
* `Papers.arxiv_2211_12309.algAThresh`, `Papers.arxiv_2211_12309.hasPrefixDiff`,
  `Papers.arxiv_2211_12309.betaChain`: exact linear-time metric-dimension recurrences for
  connected threshold graphs and chain graphs (repaired `Algorithm-(a)` and Remark 2.2).
* `Papers.arxiv_2211_12309.minThresholdCover`, `Papers.arxiv_2211_12309.sharpTauTwo`:
  exact threshold-dimension formulas (Lemma 3.1, Theorem 3.3).
* `Papers.arxiv_2211_12309.lambdaThreshFormula`, `Papers.arxiv_2211_12309.lambdaChainFormula`:
  exact $\lambda$-chromatic number formulas for threshold graphs and double nested chain graphs
  (Theorem 4.2, `Algorithm-(b)`, Theorem 4.3).

## Source correspondence

* `main.tex`:
  * `§2` (`main.tex:199-227`): `creationThresholdGraph`, `blockBinaryString`, `creationChainGraph`,
    `creationChainGraph_le_creationThresholdGraph`, `creationThresholdGraphBlockIso`,
    `creationChainGraphBlockIso`.
  * `§2` (`main.tex:298-308`, `360-363`): `algAThresh`, `hasPrefixDiff`, `betaChain`.
  * `§3` (`main.tex:377-395`): `minThresholdCover`, `sharpTauTwo`.
  * `§4` (`main.tex:482-531`): `lambdaThreshFormula`, `lambdaChainFormula`.
-/

public section

namespace Papers.arxiv_2211_12309

open SimpleGraph

/-! ### 1. Binary Creation Chain Graphs and Block Normal Forms -/

section CreationGraphs

/-- The chain graph constructed from a binary creation code `b : List Bool` (`main.tex:206-210`):
a `true` vertex connects exclusively to all earlier `false` vertices, so edges exist only between
vertices of opposite bit values with the later vertex having bit `true`. -/
def creationChainGraph (b : List Bool) : SimpleGraph (Fin b.length) where
  Adj u v := b[u.1] ≠ b[v.1] ∧ b[max u.1 v.1] = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `creationChainGraph`. -/
theorem creationChainGraph_def (b : List Bool) :
    creationChainGraph b =
      { Adj := fun u v ↦ b[u.1] ≠ b[v.1] ∧ b[max u.1 v.1] = true
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [max_comm] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization of `creationChainGraph`. -/
@[simp, grind =]
theorem creationChainGraph_adj {b : List Bool} {u v : Fin b.length} :
    (creationChainGraph b).Adj u v ↔ b[u.1] ≠ b[v.1] ∧ b[max u.1 v.1] = true := Iff.rfl

/-- Decidable adjacency instance for `creationChainGraph`. -/
instance instDecidableRelCreationChainGraphAdj (b : List Bool) :
    DecidableRel (creationChainGraph b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (b[u.1] ≠ b[v.1] ∧ b[max u.1 v.1] = true))

/-- Deleting the edges inside the complete part turns `creationThresholdGraph b` into the
spanning subgraph `creationChainGraph b`. -/
theorem creationChainGraph_le_creationThresholdGraph (b : List Bool) :
    creationChainGraph b ≤ creationThresholdGraph b := fun u v h ↦ by
  rw [creationThresholdGraph_adj]
  refine ⟨fun heq ↦ h.1 (congrArg (fun x : Fin b.length ↦ b[x.1]) heq), h.2⟩

/-- Block-coordinate threshold graph on `DoubleNestedVert s t`: left vertices `(i, a)` are
independent, right vertices `(j, b)` form a clique, and `(i, a)` is adjacent to `(j, b)` iff
`i ≤ j`. -/
def blockThresholdGraph {k : ℕ} (s t : Fin k → ℕ) :
    SimpleGraph (DoubleNestedVert s t) where
  Adj
    | .inl _, .inl _ => False
    | .inl u, .inr w => u.1 ≤ w.1
    | .inr w, .inl u => u.1 ≤ w.1
    | .inr w₁, .inr w₂ => w₁ ≠ w₂
  symm := ⟨fun x y h ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | _ <;> simp_all⟩

/-- Definitional expansion of `blockThresholdGraph`. -/
theorem blockThresholdGraph_def {k : ℕ} (s t : Fin k → ℕ) :
    (blockThresholdGraph s t).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False
      | .inl u, .inr w => u.1 ≤ w.1
      | .inr w, .inl u => u.1 ≤ w.1
      | .inr w₁, .inr w₂ => w₁ ≠ w₂ := by rfl

@[simp]
theorem not_blockThresholdGraph_adj_inl_inl {k : ℕ} {s t : Fin k → ℕ}
    (u₁ u₂ : Σ i : Fin k, Fin (s i)) :
    ¬ (blockThresholdGraph s t).Adj (.inl u₁) (.inl u₂) := id

@[simp, grind =]
theorem blockThresholdGraph_adj_inl_inr {k : ℕ} {s t : Fin k → ℕ}
    {u : Σ i : Fin k, Fin (s i)} {w : Σ j : Fin k, Fin (t j)} :
    (blockThresholdGraph s t).Adj (.inl u) (.inr w) ↔ u.1 ≤ w.1 := Iff.rfl

@[simp, grind =]
theorem blockThresholdGraph_adj_inr_inl {k : ℕ} {s t : Fin k → ℕ}
    {w : Σ j : Fin k, Fin (t j)} {u : Σ i : Fin k, Fin (s i)} :
    (blockThresholdGraph s t).Adj (.inr w) (.inl u) ↔ u.1 ≤ w.1 := Iff.rfl

@[simp, grind =]
theorem blockThresholdGraph_adj_inr_inr {k : ℕ} {s t : Fin k → ℕ}
    {w₁ w₂ : Σ j : Fin k, Fin (t j)} :
    (blockThresholdGraph s t).Adj (.inr w₁) (.inr w₂) ↔ w₁ ≠ w₂ := Iff.rfl

/-- Decidable adjacency instance for `blockThresholdGraph`. -/
instance instDecidableRelBlockThresholdGraphAdj {k : ℕ} (s t : Fin k → ℕ) :
    DecidableRel (blockThresholdGraph s t).Adj
  | .inl u₁, .inl u₂ => isFalse (not_blockThresholdGraph_adj_inl_inl u₁ u₂)
  | .inl u, .inr w => decidable_of_iff (u.1 ≤ w.1) blockThresholdGraph_adj_inl_inr.symm
  | .inr w, .inl u => decidable_of_iff (u.1 ≤ w.1) blockThresholdGraph_adj_inr_inl.symm
  | .inr w₁, .inr w₂ => decidable_of_iff (w₁ ≠ w₂) blockThresholdGraph_adj_inr_inr.symm

private def blockSumCons {k : ℕ} {s t : Fin (k + 1) → ℕ} :
    (Fin (s 0) ⊕ Fin (t 0)) ⊕ DoubleNestedVert (s ∘ Fin.succ) (t ∘ Fin.succ) ≃
      DoubleNestedVert s t where
  toFun
    | .inl (.inl a) => .inl ⟨0, a⟩
    | .inl (.inr b) => .inr ⟨0, b⟩
    | .inr (.inl ⟨i, a⟩) => .inl ⟨i.succ, a⟩
    | .inr (.inr ⟨j, b⟩) => .inr ⟨j.succ, b⟩
  invFun
    | .inl ⟨⟨0, _⟩, a⟩ => .inl (.inl a)
    | .inl ⟨⟨i + 1, hi⟩, a⟩ => .inr (.inl ⟨⟨i, Nat.succ_lt_succ_iff.mp hi⟩, a⟩)
    | .inr ⟨⟨0, _⟩, b⟩ => .inl (.inr b)
    | .inr ⟨⟨j + 1, hj⟩, b⟩ => .inr (.inr ⟨⟨j, Nat.succ_lt_succ_iff.mp hj⟩, b⟩)
  left_inv
    | .inl (.inl _) | .inl (.inr _) | .inr (.inl ⟨_, _⟩) | .inr (.inr ⟨_, _⟩) => rfl
  right_inv
    | .inl ⟨⟨0, _⟩, _⟩ | .inl ⟨⟨_ + 1, _⟩, _⟩
    | .inr ⟨⟨0, _⟩, _⟩ | .inr ⟨⟨_ + 1, _⟩, _⟩ => rfl

/-- Canonical equivalence between the vertex set `Fin (blockBinaryString s t).length` and the
partitioned block-coordinate type `DoubleNestedVert s t`. -/
def blockIndexEquiv :
    ∀ {k : ℕ} (s t : Fin k → ℕ),
      Fin (blockBinaryString s t).length ≃ DoubleNestedVert s t
  | 0, s, t =>
    (finCongr (by rw [blockBinaryString_zero]; rfl)).trans
      { toFun := fun i ↦ Fin.elim0 i
        invFun
          | .inl u => Fin.elim0 u.1
          | .inr w => Fin.elim0 w.1
        left_inv := fun i ↦ Fin.elim0 i
        right_inv
          | .inl u => Fin.elim0 u.1
          | .inr w => Fin.elim0 w.1 }
  | k + 1, s, t =>
    let eqlen : (blockBinaryString s t).length =
        (s 0 + t 0) + (blockBinaryString (s ∘ Fin.succ) (t ∘ Fin.succ)).length := by
      rw [blockBinaryString_succ, List.length_append, List.length_append,
        List.length_replicate, List.length_replicate]
    ((finCongr eqlen).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr finSumFinEquiv.symm
        (blockIndexEquiv (s ∘ Fin.succ) (t ∘ Fin.succ))).trans blockSumCons)

private lemma blockBinaryString_getElem_and_val {k : ℕ} (s t : Fin k → ℕ) :
    (∀ u : Σ i : Fin k, Fin (s i),
      (blockBinaryString s t)[((blockIndexEquiv s t).symm (.inl u)).1]'
        ((blockIndexEquiv s t).symm (.inl u)).isLt = false) ∧
    (∀ w : Σ j : Fin k, Fin (t j),
      (blockBinaryString s t)[((blockIndexEquiv s t).symm (.inr w)).1]'
        ((blockIndexEquiv s t).symm (.inr w)).isLt = true) ∧
    (∀ (u : Σ i : Fin k, Fin (s i)) (w : Σ j : Fin k, Fin (t j)),
      ((blockIndexEquiv s t).symm (.inl u)).1 < ((blockIndexEquiv s t).symm (.inr w)).1 ↔
        u.1 ≤ w.1) ∧
    (∀ (w : Σ j : Fin k, Fin (t j)) (u : Σ i : Fin k, Fin (s i)),
      ((blockIndexEquiv s t).symm (.inr w)).1 < ((blockIndexEquiv s t).symm (.inl u)).1 ↔
        w.1 < u.1) := by
  induction k with
  | zero =>
    refine ⟨fun u ↦ Fin.elim0 u.1, fun w ↦ Fin.elim0 w.1,
      fun u _ ↦ Fin.elim0 u.1, fun w _ ↦ Fin.elim0 w.1⟩
  | succ m ih =>
    obtain ⟨ihF, ihT, ihLT, ihGT⟩ := ih (s ∘ Fin.succ) (t ∘ Fin.succ)
    have hsucc : blockBinaryString s t =
        (List.replicate (s 0) false ++ List.replicate (t 0) true) ++
          blockBinaryString (s ∘ Fin.succ) (t ∘ Fin.succ) := by
      rw [blockBinaryString_succ, List.append_assoc]
    have hval_inl0 (a : Fin (s 0)) :
        ((blockIndexEquiv s t).symm (.inl ⟨0, a⟩)).1 = a.1 := rfl
    have hval_inr0 (b : Fin (t 0)) :
        ((blockIndexEquiv s t).symm (.inr ⟨0, b⟩)).1 = s 0 + b.1 := rfl
    have hval_inl_succ (i : Fin m) (a : Fin (s i.succ)) :
        ((blockIndexEquiv s t).symm (.inl ⟨i.succ, a⟩)).1 =
          (s 0 + t 0) + ((blockIndexEquiv (s ∘ Fin.succ) (t ∘ Fin.succ)).symm (.inl ⟨i, a⟩)).1 :=
      rfl
    have hval_inr_succ (j : Fin m) (b : Fin (t j.succ)) :
        ((blockIndexEquiv s t).symm (.inr ⟨j.succ, b⟩)).1 =
          (s 0 + t 0) + ((blockIndexEquiv (s ∘ Fin.succ) (t ∘ Fin.succ)).symm (.inr ⟨j, b⟩)).1 :=
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨i, a⟩
      refine Fin.cases (fun a ↦ ?_) (fun i a ↦ ?_) i a
      · simp only [hval_inl0]
        rw [List.getElem_of_eq hsucc, List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp), List.getElem_replicate]
      · simp only [hval_inl_succ]
        rw [List.getElem_of_eq hsucc, List.getElem_append_right (by simp)]
        have := ihF ⟨i, a⟩
        simpa [List.length_append, List.length_replicate, Nat.add_sub_cancel_left] using this
    · rintro ⟨j, b⟩
      refine Fin.cases (fun b ↦ ?_) (fun j b ↦ ?_) j b
      · simp only [hval_inr0]
        rw [List.getElem_of_eq hsucc, List.getElem_append_left (by simp),
          List.getElem_append_right (by simp), List.getElem_replicate]
      · simp only [hval_inr_succ]
        rw [List.getElem_of_eq hsucc, List.getElem_append_right (by simp)]
        have := ihT ⟨j, b⟩
        simpa [List.length_append, List.length_replicate, Nat.add_sub_cancel_left] using this
    · rintro ⟨i, a⟩ ⟨j, b⟩
      refine Fin.cases (fun a ↦ Fin.cases (fun b ↦ ?_) (fun j b ↦ ?_) j b)
        (fun i a ↦ Fin.cases (fun b ↦ ?_) (fun j b ↦ ?_) j b) i a
      · simp only [hval_inl0, hval_inr0, Fin.le_refl, iff_true]; omega
      · simp only [hval_inl0, hval_inr_succ]
        exact iff_of_true (by omega) (Fin.zero_le _)
      · simp only [hval_inl_succ, hval_inr0]
        exact iff_of_false (by omega) (Fin.not_le.mpr (Fin.succ_pos i))
      · simp only [hval_inl_succ, hval_inr_succ, Nat.add_lt_add_iff_left, Fin.succ_le_succ_iff]
        exact ihLT ⟨i, a⟩ ⟨j, b⟩
    · rintro ⟨j, b⟩ ⟨i, a⟩
      refine Fin.cases (fun b ↦ Fin.cases (fun a ↦ ?_) (fun i a ↦ ?_) i a)
        (fun j b ↦ Fin.cases (fun a ↦ ?_) (fun i a ↦ ?_) i a) j b
      · simp only [hval_inr0, hval_inl0, Fin.not_lt_zero, iff_false]; omega
      · simp only [hval_inr0, hval_inl_succ]
        exact iff_of_true (by omega) (Fin.succ_pos i)
      · simp only [hval_inr_succ, hval_inl0]
        exact iff_of_false (by omega) (Fin.not_lt_zero _)
      · simp only [hval_inr_succ, hval_inl_succ, Nat.add_lt_add_iff_left, Fin.succ_lt_succ_iff]
        exact ihGT ⟨j, b⟩ ⟨i, a⟩

@[simp]
theorem blockBinaryString_getElem_symm_inl {k : ℕ} (s t : Fin k → ℕ)
    (u : Σ i : Fin k, Fin (s i)) :
    (blockBinaryString s t)[((blockIndexEquiv s t).symm (.inl u)).1]'
      ((blockIndexEquiv s t).symm (.inl u)).isLt = false :=
  (blockBinaryString_getElem_and_val s t).1 u

@[simp]
theorem blockBinaryString_getElem_symm_inr {k : ℕ} (s t : Fin k → ℕ)
    (w : Σ j : Fin k, Fin (t j)) :
    (blockBinaryString s t)[((blockIndexEquiv s t).symm (.inr w)).1]'
      ((blockIndexEquiv s t).symm (.inr w)).isLt = true :=
  (blockBinaryString_getElem_and_val s t).2.1 w

theorem blockIndexEquiv_symm_inl_lt_inr_iff {k : ℕ} (s t : Fin k → ℕ)
    (u : Σ i : Fin k, Fin (s i)) (w : Σ j : Fin k, Fin (t j)) :
    ((blockIndexEquiv s t).symm (.inl u)).1 < ((blockIndexEquiv s t).symm (.inr w)).1 ↔
      u.1 ≤ w.1 :=
  (blockBinaryString_getElem_and_val s t).2.2.1 u w

theorem blockIndexEquiv_symm_inr_lt_inl_iff {k : ℕ} (s t : Fin k → ℕ)
    (w : Σ j : Fin k, Fin (t j)) (u : Σ i : Fin k, Fin (s i)) :
    ((blockIndexEquiv s t).symm (.inr w)).1 < ((blockIndexEquiv s t).symm (.inl u)).1 ↔
      w.1 < u.1 :=
  (blockBinaryString_getElem_and_val s t).2.2.2 w u

/-- Explicit graph isomorphism `creationThresholdGraph (blockBinaryString s t) ≃g
blockThresholdGraph s t`. -/
def creationThresholdGraphBlockIso {k : ℕ} (s t : Fin k → ℕ) :
    creationThresholdGraph (blockBinaryString s t) ≃g blockThresholdGraph s t where
  toEquiv := blockIndexEquiv s t
  map_rel_iff' {x y} := by
    rw [← (blockIndexEquiv s t).symm_apply_apply x,
      ← (blockIndexEquiv s t).symm_apply_apply y]
    generalize blockIndexEquiv s t x = x'
    generalize blockIndexEquiv s t y = y'
    simp only [Equiv.apply_symm_apply, creationThresholdGraph_adj]
    rcases x' with u | w <;> rcases y' with u' | w'
    · refine iff_of_false (not_blockThresholdGraph_adj_inl_inl u u') ?_
      rintro ⟨_, hmax⟩
      cases le_total ((blockIndexEquiv s t).symm (.inl u)).1
          ((blockIndexEquiv s t).symm (.inl u')).1 with
      | inl h =>
        simp only [max_eq_right h, blockBinaryString_getElem_symm_inl] at hmax
        exact Bool.false_ne_true hmax
      | inr h =>
        simp only [max_eq_left h, blockBinaryString_getElem_symm_inl] at hmax
        exact Bool.false_ne_true hmax
    · simp only [blockThresholdGraph_adj_inl_inr, ne_eq,
        (blockIndexEquiv s t).symm.injective.eq_iff, reduceCtorEq, not_false_eq_true, true_and]
      cases lt_or_gt_of_ne (Fin.val_ne_of_ne ((blockIndexEquiv s t).symm.injective.ne
          (by simp : (Sum.inl u : DoubleNestedVert s t) ≠ .inr w'))) with
      | inl hlt =>
        simp only [max_eq_right hlt.le, blockBinaryString_getElem_symm_inr]
        exact iff_of_true ((blockIndexEquiv_symm_inl_lt_inr_iff s t u w').mp hlt) trivial
      | inr hgt =>
        simp only [max_eq_left hgt.le, blockBinaryString_getElem_symm_inl]
        have hlt : w'.1 < u.1 := (blockIndexEquiv_symm_inr_lt_inl_iff s t w' u).mp hgt
        exact iff_of_false (Fin.not_le.mpr hlt) (by decide)
    · simp only [blockThresholdGraph_adj_inr_inl, ne_eq,
        (blockIndexEquiv s t).symm.injective.eq_iff, reduceCtorEq, not_false_eq_true, true_and]
      cases lt_or_gt_of_ne (Fin.val_ne_of_ne ((blockIndexEquiv s t).symm.injective.ne
          (by simp : (Sum.inr w : DoubleNestedVert s t) ≠ .inl u'))) with
      | inl hlt =>
        simp only [max_eq_right hlt.le, blockBinaryString_getElem_symm_inl]
        have hgt : w.1 < u'.1 := (blockIndexEquiv_symm_inr_lt_inl_iff s t w u').mp hlt
        exact iff_of_false (Fin.not_le.mpr hgt) (by decide)
      | inr hgt =>
        simp only [max_eq_left hgt.le, blockBinaryString_getElem_symm_inr]
        exact iff_of_true ((blockIndexEquiv_symm_inl_lt_inr_iff s t u' w).mp hgt) trivial
    · simp only [blockThresholdGraph_adj_inr_inr, ne_eq,
        (blockIndexEquiv s t).symm.injective.eq_iff, Sum.inr.injEq]
      refine ⟨fun hne ↦ ⟨hne, ?_⟩, And.left⟩
      cases le_total ((blockIndexEquiv s t).symm (.inr w)).1
          ((blockIndexEquiv s t).symm (.inr w')).1 with
      | inl h => simp only [max_eq_right h, blockBinaryString_getElem_symm_inr]
      | inr h => simp only [max_eq_left h, blockBinaryString_getElem_symm_inr]

/-- Image of `x` under `creationThresholdGraphBlockIso`. -/
@[simp]
theorem creationThresholdGraphBlockIso_apply {k : ℕ} (s t : Fin k → ℕ)
    (x : Fin (blockBinaryString s t).length) :
    creationThresholdGraphBlockIso s t x = blockIndexEquiv s t x := by rfl

/-- Inverse image of `y` under `creationThresholdGraphBlockIso`. -/
@[simp]
theorem creationThresholdGraphBlockIso_symm_apply {k : ℕ} (s t : Fin k → ℕ)
    (y : DoubleNestedVert s t) :
    (creationThresholdGraphBlockIso s t).symm y = (blockIndexEquiv s t).symm y := by rfl

/-- Explicit graph isomorphism between `creationChainGraph (blockBinaryString s t)` and
`doubleNestedGraph s (t ∘ Fin.rev)`. -/
def creationChainGraphBlockIso {k : ℕ} (s t : Fin k → ℕ) :
    creationChainGraph (blockBinaryString s t) ≃g doubleNestedGraph s (t ∘ Fin.rev) where
  toEquiv := (blockIndexEquiv s t).trans
    { toFun
        | .inl u => .inl u
        | .inr ⟨j, b⟩ => .inr ⟨j.rev, cast (by simp) b⟩
      invFun
        | .inl u => .inl u
        | .inr ⟨j, b⟩ => .inr ⟨j.rev, cast (by simp) b⟩
      left_inv
        | .inl _ => rfl
        | .inr ⟨j, b⟩ => by dsimp only; congr 1; apply Sigma.ext (Fin.rev_rev j); simp
      right_inv
        | .inl _ => rfl
        | .inr ⟨j, b⟩ => by dsimp only; congr 1; apply Sigma.ext (Fin.rev_rev j); simp }
  map_rel_iff' {x y} := by
    rw [← (blockIndexEquiv s t).symm_apply_apply x,
      ← (blockIndexEquiv s t).symm_apply_apply y]
    generalize blockIndexEquiv s t x = x'
    generalize blockIndexEquiv s t y = y'
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply, creationChainGraph_adj]
    rcases x' with u | ⟨j, b⟩ <;> rcases y' with u' | ⟨j', b'⟩
    · simp
    · simp only [doubleNestedGraph_adj_inl_inr, Fin.val_rev, blockBinaryString_getElem_symm_inl,
        blockBinaryString_getElem_symm_inr, ne_eq, Bool.false_eq_true, not_false_eq_true, true_and]
      have hlt : u.1.1 + (k - (j'.1 + 1)) < k ↔ u.1 ≤ j' := by
        have hu := u.1.isLt; have hj := j'.isLt; rw [Fin.le_def]; omega
      rw [hlt]
      cases lt_or_gt_of_ne (Fin.val_ne_of_ne
          ((blockIndexEquiv s t).symm.injective.ne
            (by simp : (Sum.inl u : DoubleNestedVert s t) ≠ .inr ⟨j', b'⟩))) with
      | inl h =>
        simp only [max_eq_right h.le, blockBinaryString_getElem_symm_inr]
        exact iff_of_true ((blockIndexEquiv_symm_inl_lt_inr_iff s t u ⟨j', b'⟩).mp h) trivial
      | inr h =>
        simp only [max_eq_left h.le, blockBinaryString_getElem_symm_inl]
        have hlt' := (blockIndexEquiv_symm_inr_lt_inl_iff s t ⟨j', b'⟩ u).mp h
        exact iff_of_false (Fin.not_le.mpr hlt') (by decide)
    · simp only [doubleNestedGraph_adj_inr_inl, Fin.val_rev, blockBinaryString_getElem_symm_inr,
        blockBinaryString_getElem_symm_inl, ne_eq, Bool.true_eq_false, not_false_eq_true, true_and]
      have hlt : u'.1.1 + (k - (j.1 + 1)) < k ↔ u'.1 ≤ j := by
        have hu := u'.1.isLt; have hj := j.isLt; rw [Fin.le_def]; omega
      rw [hlt]
      cases lt_or_gt_of_ne (Fin.val_ne_of_ne
          ((blockIndexEquiv s t).symm.injective.ne
            (by simp : (Sum.inr ⟨j, b⟩ : DoubleNestedVert s t) ≠ .inl u'))) with
      | inl h =>
        simp only [max_eq_right h.le, blockBinaryString_getElem_symm_inl]
        have hlt' := (blockIndexEquiv_symm_inr_lt_inl_iff s t ⟨j, b⟩ u').mp h
        exact iff_of_false (Fin.not_le.mpr hlt') (by decide)
      | inr h =>
        simp only [max_eq_left h.le, blockBinaryString_getElem_symm_inr]
        exact iff_of_true ((blockIndexEquiv_symm_inl_lt_inr_iff s t u' ⟨j, b⟩).mp h) trivial
    · simp

/-- Cardinality of `DoubleNestedVert s t` equals `∑ i, s i + ∑ j, t j`. -/
theorem card_doubleNestedVert {k : ℕ} (s t : Fin k → ℕ) :
    Fintype.card (DoubleNestedVert s t) = (∑ i : Fin k, s i) + ∑ j : Fin k, t j := by
  rw [← Fintype.card_congr (blockIndexEquiv s t), Fintype.card_fin, length_blockBinaryString,
    Finset.sum_add_distrib]

/-- Every `blockThresholdGraph s t` is a threshold graph. -/
@[simp]
theorem isThresholdGraph_blockThresholdGraph {k : ℕ} (s t : Fin k → ℕ) :
    (blockThresholdGraph s t).IsThresholdGraph :=
  (creationThresholdGraphBlockIso s t).symm.isThresholdGraph_iff.mpr
    (isThresholdGraph_creationThresholdGraph _)

/-- For `1 ≤ k` and positive right block sizes `1 ≤ t i`, `blockThresholdGraph s t` is
connected (the vertex `.inr ⟨Fin.last _, ⟨0, _⟩⟩` is universal). -/
theorem blockThresholdGraph_connected {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (ht : ∀ i, 1 ≤ t i) : (blockThresholdGraph s t).Connected := by
  rcases k with _ | m
  · omega
  · let u₀ : DoubleNestedVert s t := .inr ⟨Fin.last m, ⟨0, ht (Fin.last m)⟩⟩
    refine Connected.of_isUniversal (v := u₀) fun w hw ↦ ?_
    rcases w with ⟨i, a⟩ | w
    · rw [blockThresholdGraph_adj_inr_inl]; exact Fin.le_last i
    · rw [blockThresholdGraph_adj_inr_inr]
      exact fun h ↦ hw (congrArg Sum.inr h)

/-- For `1 ≤ k` and positive right block sizes `1 ≤ t i`, `blockThresholdGraph s t` has extended
diameter at most `2`. -/
theorem blockThresholdGraph_ediam_le_two {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (ht : ∀ i, 1 ≤ t i) : (blockThresholdGraph s t).ediam ≤ 2 :=
  (isThresholdGraph_blockThresholdGraph s t).ediam_le_two (blockThresholdGraph_connected hk ht)

/-- Every connected block creation threshold graph has extended diameter at most `2`. -/
theorem creationThresholdGraph_blockBinaryString_ediam_le_two {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationThresholdGraph (blockBinaryString s t)).ediam ≤ 2 :=
  (isThresholdGraph_creationThresholdGraph _).ediam_le_two
    (connected_creationThresholdGraph_blockBinaryString hk hs ht)

/-- Every positive block chain graph `creationChainGraph (blockBinaryString s t)` is a chain
graph. -/
theorem isChainGraph_creationChainGraph_blockBinaryString {k : ℕ} (s t : Fin k → ℕ) :
    (creationChainGraph (blockBinaryString s t)).IsChainGraph :=
  (creationChainGraphBlockIso s t).isChainGraph_iff.mpr
    (isChainGraph_doubleNestedGraph s (t ∘ Fin.rev))

/-- For `1 ≤ k` and positive block sizes `1 ≤ s i, t i`, `creationChainGraph
(blockBinaryString s t)` is connected. -/
theorem connected_creationChainGraph_blockBinaryString {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationChainGraph (blockBinaryString s t)).Connected :=
  (creationChainGraphBlockIso s t).symm.connected_iff.mp
    (connected_doubleNestedGraph hk hs (fun j ↦ ht j.rev))

/-- A `1`-block binary chain graph `creationChainGraph (blockBinaryString ![s] ![t])` is
isomorphic to `completeBipartiteGraph (Fin s) (Fin t)`. -/
def creationChainGraphOneIsoCompleteBipartite (s t : ℕ) :
    creationChainGraph (blockBinaryString ![s] ![t]) ≃g completeBipartiteGraph (Fin s) (Fin t) :=
  (creationChainGraphBlockIso ![s] ![t]).trans
    ((doubleNestedGraphCongrIso rfl (fun _ ↦ rfl) (fun j ↦ by
      have : j = 0 := Fin.eq_zero j; subst this; rfl)).trans
      (doubleNestedGraphOneIsoCompleteBipartite s t))

end CreationGraphs

/-! ### 2. Exact Combinatorial Formulas and Recurrences -/

section Formulas

/-- Combined state transition `(sr, acc)` for `algAThreshAux`, useful for block-wise
concatenation and `snoc` induction. -/
def algAThreshState : List (ℕ × ℕ) → Bool → ℕ → Bool × ℕ
  | [], sr, acc => (sr, acc)
  | (s, t) :: rest, sr, acc =>
      if 1 < s then
        algAThreshState rest (decide (t = 1)) (acc + s + t - if sr then 1 else 2)
      else
        algAThreshState rest (sr && decide (t = 1)) (acc + t)

@[simp]
theorem algAThreshState_nil (sr : Bool) (acc : ℕ) : algAThreshState [] sr acc = (sr, acc) := by
  rfl

@[simp]
theorem algAThreshState_cons (s t : ℕ) (rest : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    algAThreshState ((s, t) :: rest) sr acc =
      if 1 < s then
        algAThreshState rest (decide (t = 1)) (acc + s + t - if sr then 1 else 2)
      else
        algAThreshState rest (sr && decide (t = 1)) (acc + t) := by
  rfl

/-- Concatenation law for `algAThreshState`. -/
theorem algAThreshState_append (l₁ l₂ : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    algAThreshState (l₁ ++ l₂) sr acc =
      let p := algAThreshState l₁ sr acc
      algAThreshState l₂ p.1 p.2 := by
  induction l₁ generalizing sr acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩
    simp only [List.cons_append, algAThreshState_cons]
    split_ifs <;> exact ih _ _

/-- Auxiliary state transition for computing the metric dimension of a threshold graph from a list
of `(s_i, t_i)` blocks: tracks `(sr : Bool, acc : ℕ)` where `sr` is true iff the preceding run
ended with a `0^{>1} 1^1` star-like block followed only by `(1, 1)` blocks. -/
def algAThreshAux : List (ℕ × ℕ) → Bool → ℕ → ℕ
  | [], _, acc => acc
  | (s, t) :: rest, sr, acc =>
      if 1 < s then
        algAThreshAux rest (decide (t = 1)) (acc + s + t - if sr then 1 else 2)
      else
        algAThreshAux rest (sr && decide (t = 1)) (acc + t)

/-- Definitional expansion of `algAThreshAux`. -/
theorem algAThreshAux_def (l : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    algAThreshAux l sr acc = match l with
      | [] => acc
      | (s, t) :: rest =>
          if 1 < s then
            algAThreshAux rest (decide (t = 1)) (acc + s + t - if sr then 1 else 2)
          else
            algAThreshAux rest (sr && decide (t = 1)) (acc + t) := by
  cases l <;> rfl

@[simp]
theorem algAThreshAux_nil (sr : Bool) (acc : ℕ) : algAThreshAux [] sr acc = acc := by rfl

@[simp]
theorem algAThreshAux_cons (s t : ℕ) (rest : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    algAThreshAux ((s, t) :: rest) sr acc =
      if 1 < s then
        algAThreshAux rest (decide (t = 1)) (acc + s + t - if sr then 1 else 2)
      else
        algAThreshAux rest (sr && decide (t = 1)) (acc + t) := by
  rfl

/-- `algAThreshAux` equals the second coordinate of `algAThreshState`. -/
theorem algAThreshAux_eq_state_snd (l : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    algAThreshAux l sr acc = (algAThreshState l sr acc).2 := by
  induction l generalizing sr acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩
    simp only [algAThreshAux_cons, algAThreshState_cons]
    split_ifs <;> exact ih _ _

/-- Exact metric dimension formula (corrected `Algorithm-(a)`) for a connected threshold graph
realized by `blockBinaryString s t`. -/
def algAThresh {k : ℕ} (s t : Fin k → ℕ) : ℕ :=
  algAThreshAux (List.ofFn fun i : Fin k ↦ (s i, t i)) false 0

/-- Definitional expansion of `algAThresh`. -/
theorem algAThresh_def {k : ℕ} (s t : Fin k → ℕ) :
    algAThresh s t = algAThreshAux (List.ofFn fun i : Fin k ↦ (s i, t i)) false 0 := by
  rfl

@[simp]
theorem algAThresh_zero (s t : Fin 0 → ℕ) : algAThresh s t = 0 := by
  rw [algAThresh_def]; rfl

theorem algAThresh_one (s₀ t₀ : ℕ) :
    algAThresh ![s₀] ![t₀] = if 1 < s₀ then s₀ + t₀ - 2 else t₀ := by
  rw [algAThresh_def, List.ofFn_succ, List.ofFn_zero]
  simp

theorem algAThresh_two (s₀ s₁ t₀ t₁ : ℕ) :
    algAThresh ![s₀, s₁] ![t₀, t₁] =
      if 1 < s₀ then
        if 1 < s₁ then s₀ + t₀ - 2 + s₁ + t₁ - (if t₀ = 1 then 1 else 2)
        else s₀ + t₀ - 2 + t₁
      else
        if 1 < s₁ then t₀ + s₁ + t₁ - 2 else t₀ + t₁ := by
  rw [algAThresh_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  by_cases hs₀ : 1 < s₀ <;> by_cases hs₁ : 1 < s₁ <;> by_cases ht₀ : t₀ = 1 <;>
    simp [Fin.succ_zero_eq_one, hs₀, hs₁, ht₀]

/-- Auxiliary traversal used by `hasPrefixDiff` to scan past a leading prefix of `(1, 1)`
blocks. -/
def hasPrefixDiffAux : List (ℕ × ℕ) → Bool → Bool
  | [], allOneOne => allOneOne
  | (s, t) :: rest, allOneOne =>
      if s = 1 ∧ t = 1 then hasPrefixDiffAux rest allOneOne
      else decide (s = 1)

@[simp]
theorem hasPrefixDiffAux_nil (b : Bool) : hasPrefixDiffAux [] b = b := by rfl

@[simp]
theorem hasPrefixDiffAux_cons (s t : ℕ) (rest : List (ℕ × ℕ)) (b : Bool) :
    hasPrefixDiffAux ((s, t) :: rest) b =
      if s = 1 ∧ t = 1 then hasPrefixDiffAux rest b else decide (s = 1) := by
  rfl

/-- `hasPrefixDiff s t` holds iff the first block `(s i, t i) ≠ (1, 1)` has `s i = 1`, or `2 ≤ k`
and all blocks equal `(1, 1)`. -/
def hasPrefixDiff {k : ℕ} (s t : Fin k → ℕ) : Bool :=
  match List.ofFn fun i : Fin k ↦ (s i, t i) with
  | [] => false
  | (s₀, t₀) :: rest =>
      if s₀ = 1 ∧ t₀ = 1 then
        if rest.isEmpty then false else hasPrefixDiffAux rest true
      else decide (s₀ = 1)

/-- Definitional expansion of `hasPrefixDiff`. -/
theorem hasPrefixDiff_def {k : ℕ} (s t : Fin k → ℕ) :
    hasPrefixDiff s t =
      match List.ofFn fun i : Fin k ↦ (s i, t i) with
      | [] => false
      | (s₀, t₀) :: rest =>
          if s₀ = 1 ∧ t₀ = 1 then
            if rest.isEmpty then false else hasPrefixDiffAux rest true
          else decide (s₀ = 1) := by
  rfl

@[simp]
theorem hasPrefixDiff_zero (s t : Fin 0 → ℕ) : hasPrefixDiff s t = false := by
  rw [hasPrefixDiff_def]; rfl

theorem hasPrefixDiff_one (s₀ t₀ : ℕ) :
    hasPrefixDiff ![s₀] ![t₀] = (decide (s₀ = 1) && !decide (t₀ = 1)) := by
  rw [hasPrefixDiff_def, List.ofFn_succ, List.ofFn_zero]
  by_cases hs : s₀ = 1 <;> by_cases ht : t₀ = 1 <;> simp [hs, ht]

theorem hasPrefixDiff_two (s₀ s₁ t₀ t₁ : ℕ) :
    hasPrefixDiff ![s₀, s₁] ![t₀, t₁] =
      if s₀ = 1 ∧ t₀ = 1 then
        if s₁ = 1 ∧ t₁ = 1 then true else decide (s₁ = 1)
      else decide (s₀ = 1) := by
  rw [hasPrefixDiff_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp [Fin.succ_zero_eq_one]
  rfl

/-- Exact metric dimension formula for a connected chain graph `creationChainGraph
(blockBinaryString s t)`. -/
def betaChain {k : ℕ} (s t : Fin k → ℕ) : ℕ :=
  algAThresh s t - if hasPrefixDiff s t then 1 else 0

/-- Definitional expansion of `betaChain`. -/
theorem betaChain_def {k : ℕ} (s t : Fin k → ℕ) :
    betaChain s t = algAThresh s t - if hasPrefixDiff s t then 1 else 0 := by rfl

/-- The least integer `k ≥ 2` such that `s ≤ 2 ^ k - 1 + k` (Lemma 3.1). -/
noncomputable def minThresholdCover (s : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ s ≤ 2 ^ k - 1 + k}

/-- Definitional expansion of `minThresholdCover`. -/
theorem minThresholdCover_def (s : ℕ) :
    minThresholdCover s = sInf {k : ℕ | 2 ≤ k ∧ s ≤ 2 ^ k - 1 + k} := by rfl

/-- Sharp threshold dimension formula for `0^{s₁} 1^{t₁} 0^{s₂} 1^{t₂}` (Theorem 3.3). -/
noncomputable def sharpTauTwo (s₁ t₁ s₂ t₂ : ℕ) : ℕ :=
  if s₁ + t₁ ≤ 2 ^ s₂ - 1 then
    (t₂ - 1) + sInf {k₁ : ℕ | 1 ≤ k₁ ∧ k₁ ≤ s₂ ∧ s₁ + t₁ + s₂ - k₁ ≤ 2 ^ k₁ - 1}
  else if 2 ^ s₂ - 1 ≤ t₁ then
    (t₂ - 1) + s₂ + (t₁ - (2 ^ s₂ - 1)) +
      sInf {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂}
  else
    (t₂ - 1) + s₂ +
      sInf {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - (2 ^ s₂ - 1 - t₁) - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂}

/-- Definitional expansion of `sharpTauTwo`. -/
theorem sharpTauTwo_def (s₁ t₁ s₂ t₂ : ℕ) :
    sharpTauTwo s₁ t₁ s₂ t₂ =
      if s₁ + t₁ ≤ 2 ^ s₂ - 1 then
        (t₂ - 1) + sInf {k₁ : ℕ | 1 ≤ k₁ ∧ k₁ ≤ s₂ ∧ s₁ + t₁ + s₂ - k₁ ≤ 2 ^ k₁ - 1}
      else if 2 ^ s₂ - 1 ≤ t₁ then
        (t₂ - 1) + s₂ + (t₁ - (2 ^ s₂ - 1)) +
          sInf {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂}
      else
        (t₂ - 1) + s₂ +
          sInf {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - (2 ^ s₂ - 1 - t₁) - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂} := by
  rfl

/-- Combined state transition `(h, acc)` for `lambdaThreshAux`. -/
def lambdaThreshState : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], h, acc => (h, acc)
  | (s, t) :: rest, h, acc => lambdaThreshState rest (t + (h - s)) (acc + 2 * t + (s - h))

@[simp]
theorem lambdaThreshState_nil (h acc : ℕ) : lambdaThreshState [] h acc = (h, acc) := by rfl

@[simp]
theorem lambdaThreshState_cons (s t : ℕ) (rest : List (ℕ × ℕ)) (h acc : ℕ) :
    lambdaThreshState ((s, t) :: rest) h acc =
      lambdaThreshState rest (t + (h - s)) (acc + 2 * t + (s - h)) := by
  rfl

/-- Concatenation law for `lambdaThreshState`. -/
theorem lambdaThreshState_append (l₁ l₂ : List (ℕ × ℕ)) (h acc : ℕ) :
    lambdaThreshState (l₁ ++ l₂) h acc =
      let p := lambdaThreshState l₁ h acc
      lambdaThreshState l₂ p.1 p.2 := by
  induction l₁ generalizing h acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩
    simp only [List.cons_append, lambdaThreshState_cons]
    exact ih _ _

/-- Auxiliary list recursion for the repaired $\lambda$-chromatic number of threshold graphs
(Theorem 4.2): carries the cumulative available hole count `h`. -/
def lambdaThreshAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (s, t) :: rest, h, acc =>
      lambdaThreshAux rest (t + (h - s)) (acc + 2 * t + (s - h))

@[simp]
theorem lambdaThreshAux_nil (h acc : ℕ) : lambdaThreshAux [] h acc = acc := by rfl

@[simp]
theorem lambdaThreshAux_cons (s t : ℕ) (rest : List (ℕ × ℕ)) (h acc : ℕ) :
    lambdaThreshAux ((s, t) :: rest) h acc =
      lambdaThreshAux rest (t + (h - s)) (acc + 2 * t + (s - h)) := by
  rfl

/-- `lambdaThreshAux` equals the second coordinate of `lambdaThreshState`. -/
theorem lambdaThreshAux_eq_state_snd (l : List (ℕ × ℕ)) (h acc : ℕ) :
    lambdaThreshAux l h acc = (lambdaThreshState l h acc).2 := by
  induction l generalizing h acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩
    exact ih _ _

/-- Exact $\lambda$-chromatic number of a connected threshold graph `creationThresholdGraph
(blockBinaryString s t)` (Theorem 4.2 repaired with cumulative holes). -/
def lambdaThreshFormula : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, s, t =>
      lambdaThreshAux (List.ofFn fun i ↦ (s i.succ, t i.succ)) (t 0) (2 * t 0 + (s 0 - 1))

/-- Definitional expansion of `lambdaThreshFormula`. -/
@[simp]
theorem lambdaThreshFormula_zero (s t : Fin 0 → ℕ) : lambdaThreshFormula s t = 0 := by rfl

theorem lambdaThreshFormula_succ {k : ℕ} (s t : Fin (k + 1) → ℕ) :
    lambdaThreshFormula s t =
      lambdaThreshAux (List.ofFn fun i ↦ (s i.succ, t i.succ)) (t 0) (2 * t 0 + (s 0 - 1)) := by
  rfl

theorem lambdaThreshFormula_one (s₀ t₀ : ℕ) :
    lambdaThreshFormula ![s₀] ![t₀] = 2 * t₀ + (s₀ - 1) := by
  rw [lambdaThreshFormula_succ]
  simp

/-- Exact $\lambda$-chromatic number formula for a double nested chain graph
`doubleNestedGraph m n` (`Algorithm-(b)` / Theorem 4.3):
$\max_{0 \le r < l} \bigl(\sum_{i \le r} m_i + \sum_{j < l - r} n_j\bigr)$. -/
def lambdaChainFormula {l : ℕ} (m n : Fin l → ℕ) : ℕ :=
  if h : 0 < l then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun r : Fin l ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j)
  else 0

/-- Definitional expansion of `lambdaChainFormula`. -/
theorem lambdaChainFormula_def {l : ℕ} (m n : Fin l → ℕ) :
    lambdaChainFormula m n =
      if h : 0 < l then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun r : Fin l ↦
          (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j)
      else 0 := by
  rfl

@[simp]
theorem lambdaChainFormula_of_pos {l : ℕ} (hl : 0 < l) (m n : Fin l → ℕ) :
    lambdaChainFormula m n =
      Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun r : Fin l ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ≤ r), m i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < l - r.1), n j) := by
  rw [lambdaChainFormula_def]
  split_ifs
  rfl

theorem lambdaChainFormula_one (m₀ n₀ : ℕ) :
    lambdaChainFormula ![m₀] ![n₀] = m₀ + n₀ := by
  rw [lambdaChainFormula_of_pos Nat.one_pos]
  simp [Fin.eq_zero]

end Formulas

end Papers.arxiv_2211_12309
