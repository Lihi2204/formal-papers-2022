module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, "On the Wiener Index of
   Orientations of Graphs", arXiv:2209.08946, https://arxiv.org/abs/2209.08946v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08946.Defs

/-!
# Counterexample Tree $T_k$, Exact Wiener Polynomials, and Zig-Zag Properties

This module establishes the structural, metric, partial-orientation, Wiener-index, and zig-zag
properties of Peter Dankelmann's counterexample tree family $T_k$ and its orientations $D_k$,
$D_k'$, $D_k''$, and $D_k'''$ in Section 2 of *On the Wiener Index of Orientations of Graphs*
(`arXiv:2209.08946v1`, `main.tex` lines 192–505):

1. **Vertex partition and spine tail**:
   cardinalities, pairwise disjointness, and universe-covering of `tkSetU k`, `tkSetW k`,
   `tkSetX k`, `tkSetY k`, together with `tkSpineTail k` ($W \setminus \{w_1, w_2, w_3\}$) and
   `sum_tkVert`.
2. **Tree structure of $T_k$**:
   `arcCount_orientDk`, `card_edgeFinset_treeTk`, `treeTk_connected`, and `treeTk_isTree`.
3. **Partial orientation chain and classification of orientations of $D_k''$**:
   `partialDkPrime_isPartialOrientationOf`, `partialDkDoublePrime_isPartialOrientationOf`,
   `orientDk_isPartialOrientationOf_doublePrime`, `orientDkTriplePrime_isOrientationOf`,
   `orientDkTriplePrime_isPartialOrientationOf_doublePrime`, and
   `eq_orientDk_or_orientDkTriplePrime_of_partialDkDoublePrime`.
4. **Undirected distances, $W(T_k)$, and the Claim 1 cut sum**:
   closed-form tree distances on `TkVert k`, `wienerIndex_treeTk`,
   and `wienerMaxBetween_tkSetU_tkSpineTail` (`main.tex` line 430).
5. **Directed distances and polynomial Wiener formulas for $D_k$, $D_k'$, and $D_k'''$**:
   exact reachability and distances in `orientDk k`, `partialDkPrime k`, and
   `orientDkTriplePrime k`, `wienerIndex_orientDk`,
   `wienerMax_partialDkPrime` (line 466), `wienerIndex_orientDk_diff_triplePrime`,
   `wienerIndex_orientDkTriplePrime`, and `wienerIndex_orientDkTriplePrime_lt_orientDk`.
6. **Absence of core vertex and zig-zag property**:
   `orientDk_not_hasCoreVertex`, `orientDk_isZigZag`, and `orientDk_ne_reverse`.
-/

@[expose] public section

namespace Papers.arxiv_2209_08946

open Finset Function Relation

/-! ### 1. Vertex Partition, Spine Tail, and Summation Decomposition -/

/-- Cardinality of $U = \{u_1, \dots, u_{k^2/9}\}$ in $T_k$. -/
@[simp] theorem card_tkSetU (k : ℕ) : #(tkSetU k) = k ^ 2 / 9 := by
  rw [tkSetU_def, Finset.card_image_of_injective _ (fun _ _ h ↦ TkVert.u.inj h), Finset.card_fin]

/-- Cardinality of $W = \{w_1, \dots, w_k\}$ in $T_k$. -/
@[simp] theorem card_tkSetW (k : ℕ) : #(tkSetW k) = k := by
  rw [tkSetW_def, Finset.card_image_of_injective _ (fun _ _ h ↦ TkVert.w.inj h), Finset.card_fin]

/-- Cardinality of $X = \{x_1, x_2, x_3, x_4, x_5\}$ in $T_k$. -/
@[simp] theorem card_tkSetX (k : ℕ) : #(tkSetX k) = 5 := by
  rw [tkSetX_def, Finset.card_image_of_injective _ (fun _ _ h ↦ TkVert.x.inj h), Finset.card_fin]

/-- Cardinality of $Y = \{y_1\}$ in $T_k$. -/
@[simp] theorem card_tkSetY (k : ℕ) : #(tkSetY k) = 1 :=
  Finset.card_singleton _

/-- `tkSetU k` and `tkSetW k` are disjoint. -/
theorem disjoint_tkSetU_tkSetW (k : ℕ) : Disjoint (tkSetU k) (tkSetW k) := by
  rw [Finset.disjoint_left]; rintro _ hu hw
  rcases mem_tkSetU_iff.mp hu with ⟨_, rfl⟩; rcases mem_tkSetW_iff.mp hw with ⟨_, h⟩; cases h

/-- `tkSetU k` and `tkSetX k` are disjoint. -/
theorem disjoint_tkSetU_tkSetX (k : ℕ) : Disjoint (tkSetU k) (tkSetX k) := by
  rw [Finset.disjoint_left]; rintro _ hu hx
  rcases mem_tkSetU_iff.mp hu with ⟨_, rfl⟩; rcases mem_tkSetX_iff.mp hx with ⟨_, h⟩; cases h

/-- `tkSetU k` and `tkSetY k` are disjoint. -/
theorem disjoint_tkSetU_tkSetY (k : ℕ) : Disjoint (tkSetU k) (tkSetY k) := by
  rw [Finset.disjoint_left]; rintro _ hu hy
  rcases mem_tkSetU_iff.mp hu with ⟨_, rfl⟩; cases mem_tkSetY_iff.mp hy

/-- `tkSetW k` and `tkSetX k` are disjoint. -/
theorem disjoint_tkSetW_tkSetX (k : ℕ) : Disjoint (tkSetW k) (tkSetX k) := by
  rw [Finset.disjoint_left]; rintro _ hw hx
  rcases mem_tkSetW_iff.mp hw with ⟨_, rfl⟩; rcases mem_tkSetX_iff.mp hx with ⟨_, h⟩; cases h

/-- `tkSetW k` and `tkSetY k` are disjoint. -/
theorem disjoint_tkSetW_tkSetY (k : ℕ) : Disjoint (tkSetW k) (tkSetY k) := by
  rw [Finset.disjoint_left]; rintro _ hw hy
  rcases mem_tkSetW_iff.mp hw with ⟨_, rfl⟩; cases mem_tkSetY_iff.mp hy

/-- `tkSetX k` and `tkSetY k` are disjoint. -/
theorem disjoint_tkSetX_tkSetY (k : ℕ) : Disjoint (tkSetX k) (tkSetY k) := by
  rw [Finset.disjoint_left]; rintro _ hx hy
  rcases mem_tkSetX_iff.mp hx with ⟨_, rfl⟩; cases mem_tkSetY_iff.mp hy

/-- The four vertex sets $U, W, X, Y$ cover `TkVert k` (`main.tex` lines 419–421). -/
theorem tkSetU_union_tkSetW_union_tkSetX_union_tkSetY (k : ℕ) :
    tkSetU k ∪ tkSetW k ∪ tkSetX k ∪ tkSetY k = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_tkSetU_iff, mem_tkSetW_iff, mem_tkSetX_iff, mem_tkSetY_iff,
    Finset.mem_univ, iff_true]
  rcases v with i | j | r | _
  · exact .inl (.inl (.inl ⟨i, rfl⟩))
  · exact .inl (.inl (.inr ⟨j, rfl⟩))
  · exact .inl (.inr ⟨r, rfl⟩)
  · exact .inr rfl

/-- The spine tail $W \setminus \{w_1, w_2, w_3\} = \{w_4, \dots, w_k\}$ (0-indexed: `3 ≤ j.1`)
used in Claim 1 (`main.tex` lines 425–430). -/
def tkSpineTail (k : ℕ) : Finset (TkVert k) :=
  (Finset.univ.filter fun j : Fin k ↦ 3 ≤ j.1).image TkVert.w

lemma tkSpineTail_def (k : ℕ) :
    tkSpineTail k = (Finset.univ.filter fun j : Fin k ↦ 3 ≤ j.1).image TkVert.w := rfl

@[simp] theorem mem_tkSpineTail_iff {k : ℕ} {v : TkVert k} :
    v ∈ tkSpineTail k ↔ ∃ j : Fin k, 3 ≤ j.1 ∧ v = .w j := by
  simp only [tkSpineTail_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hv⟩ ↦ ⟨j, hj, hv.symm⟩, fun ⟨j, hj, hv⟩ ↦ ⟨j, hj, hv.symm⟩⟩

/-- `tkSetU k` and `tkSpineTail k` are disjoint. -/
theorem disjoint_tkSetU_tkSpineTail (k : ℕ) : Disjoint (tkSetU k) (tkSpineTail k) := by
  refine Disjoint.mono_right ?_ (disjoint_tkSetU_tkSetW k)
  intro v hv
  rcases mem_tkSpineTail_iff.mp hv with ⟨j, _, rfl⟩
  exact mem_tkSetW_iff.mpr ⟨j, rfl⟩

/-- Decomposition of any sum over `TkVert k` across its four constructors `u`, `w`, `x`, `y`. -/
theorem sum_tkVert {M : Type*} [AddCommMonoid M] (k : ℕ) (f : TkVert k → M) :
    (∑ v : TkVert k, f v) =
      (∑ i : Fin (k ^ 2 / 9), f (.u i)) + (∑ j : Fin k, f (.w j)) +
        (∑ r : Fin 5, f (.x r)) + f .y := by
  rw [← (tkVertEquivSum k).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, ← add_assoc]
  rfl

/-! ### 2. Connectedness, Edge Count, and Tree Structure of $T_k$ -/

private lemma sum_fin_ite_eq {k a : ℕ} (ha : a < k) :
    (∑ j : Fin k, if j.1 = a then (1 : ℕ) else 0) = 1 := by
  have heq : (fun j : Fin k ↦ if j.1 = a then (1 : ℕ) else 0) =
      fun j : Fin k ↦ if j = ⟨a, ha⟩ then 1 else 0 := by
    ext j; simp [Fin.ext_iff]
  rw [heq]; simp

private lemma sum_fin_succ_eq_count (k : ℕ) :
    (∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₁.1 + 1 = j₂.1 then (1 : ℕ) else 0) = k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin n,
        (∑ j₂ : Fin (n + 1), if (Fin.castSucc i).1 + 1 = j₂.1 then (1 : ℕ) else 0) =
          (∑ j₂ : Fin n, if i.1 + 1 = j₂.1 then 1 else 0) + (if i.1 + 1 = n then 1 else 0) :=
      fun i ↦ by rw [Fin.sum_univ_castSucc]; rfl
    simp_rw [h1, Finset.sum_add_distrib]
    rw [ih]
    have hlast : (∑ j₂ : Fin (n + 1), if (Fin.last n).1 + 1 = j₂.1 then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun j₂ _ ↦ by simp only [Fin.val_last, ite_eq_right_iff]; omega
    rw [hlast, add_zero]
    rcases n with _ | m
    · simp
    · have hm : (∑ j : Fin (m + 1), if j.1 + 1 = m + 1 then (1 : ℕ) else 0) =
          ∑ j : Fin (m + 1), if j.1 = m then 1 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by congr 1; exact propext ⟨by omega, by omega⟩
      rw [hm, sum_fin_ite_eq (Nat.lt_succ_self m)]
      omega

/-- Exact arc count of $D_k$ for $k \ge 3$: `(orientDk k).arcCount = k ^ 2 / 9 + k + 5`. -/
theorem arcCount_orientDk {k : ℕ} (hk : 3 ≤ k) :
    (orientDk k).arcCount = k ^ 2 / 9 + k + 5 := by
  have hsum : (orientDk k).arcCount =
      ∑ a : TkVert k, ∑ b : TkVert k, if (orientDk k).Adj a b then 1 else 0 := by
    rw [Digraph.arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum, sum_tkVert]
  simp_rw [sum_tkVert]
  have hu : (∑ i : Fin (k ^ 2 / 9),
      ((∑ i₂ : Fin (k ^ 2 / 9), if (orientDk k).Adj (.u i) (.u i₂) then 1 else 0) +
        (∑ j : Fin k, if (orientDk k).Adj (.u i) (.w j) then 1 else 0) +
        (∑ r : Fin 5, if (orientDk k).Adj (.u i) (.x r) then 1 else 0) +
        if (orientDk k).Adj (.u i) .y then 1 else 0)) = k ^ 2 / 9 := by
    have hrow : ∀ i : Fin (k ^ 2 / 9),
        (∑ i₂ : Fin (k ^ 2 / 9), if (orientDk k).Adj (.u i) (.u i₂) then 1 else 0) +
          (∑ j : Fin k, if (orientDk k).Adj (.u i) (.w j) then 1 else 0) +
          (∑ r : Fin 5, if (orientDk k).Adj (.u i) (.x r) then 1 else 0) +
          (if (orientDk k).Adj (.u i) .y then 1 else 0) = 1 := fun i ↦ by
      simp only [orientDk_adj, orientDkAdj_def]
      rw [sum_fin_ite_eq (by omega : 0 < k)]; simp
    simp_rw [hrow]; simp
  have hw : (∑ j₁ : Fin k,
      ((∑ i : Fin (k ^ 2 / 9), if (orientDk k).Adj (.w j₁) (.u i) then 1 else 0) +
        (∑ j₂ : Fin k, if (orientDk k).Adj (.w j₁) (.w j₂) then 1 else 0) +
        (∑ r : Fin 5, if (orientDk k).Adj (.w j₁) (.x r) then 1 else 0) +
        if (orientDk k).Adj (.w j₁) .y then 1 else 0)) = k := by
    have hsimp : ∀ j₁ : Fin k,
        (∑ i : Fin (k ^ 2 / 9), if (orientDk k).Adj (.w j₁) (.u i) then 1 else 0) +
          (∑ j₂ : Fin k, if (orientDk k).Adj (.w j₁) (.w j₂) then 1 else 0) +
          (∑ r : Fin 5, if (orientDk k).Adj (.w j₁) (.x r) then 1 else 0) +
          (if (orientDk k).Adj (.w j₁) .y then 1 else 0) =
        (∑ j₂ : Fin k, if j₁.1 + 1 = j₂.1 then 1 else 0) +
          (if j₁.1 = 1 then 1 else 0) := fun j₁ ↦ by
      simp only [orientDk_adj, orientDkAdj_def, ↓reduceIte, Finset.sum_const_zero, zero_add,
        add_zero]
      congr 1; rw [Fin.sum_univ_five]; split_ifs <;> simp_all
    simp_rw [hsimp, Finset.sum_add_distrib]
    rw [sum_fin_succ_eq_count, sum_fin_ite_eq (by omega : 1 < k)]; omega
  have hx : (∑ r₁ : Fin 5,
      ((∑ i : Fin (k ^ 2 / 9), if (orientDk k).Adj (.x r₁) (.u i) then 1 else 0) +
        (∑ j : Fin k, if (orientDk k).Adj (.x r₁) (.w j) then 1 else 0) +
        (∑ r₂ : Fin 5, if (orientDk k).Adj (.x r₁) (.x r₂) then 1 else 0) +
        if (orientDk k).Adj (.x r₁) .y then 1 else 0)) = 4 := by
    have hsimp : ∀ r₁ : Fin 5,
        (∑ i : Fin (k ^ 2 / 9), if (orientDk k).Adj (.x r₁) (.u i) then 1 else 0) +
          (∑ j : Fin k, if (orientDk k).Adj (.x r₁) (.w j) then 1 else 0) +
          (∑ r₂ : Fin 5, if (orientDk k).Adj (.x r₁) (.x r₂) then 1 else 0) +
          (if (orientDk k).Adj (.x r₁) .y then 1 else 0) =
        ∑ r₂ : Fin 5, if r₁.1 + 1 = r₂.1 then 1 else 0 := fun r₁ ↦ by
      simp [orientDk_adj, orientDkAdj_def]
    simp_rw [hsimp]; decide
  have hy : (∑ i : Fin (k ^ 2 / 9), if (orientDk k).Adj .y (.u i) then 1 else 0) +
      (∑ j : Fin k, if (orientDk k).Adj .y (.w j) then 1 else 0) +
      (∑ r : Fin 5, if (orientDk k).Adj .y (.x r) then 1 else 0) +
      (if (orientDk k).Adj .y .y then 1 else 0) = 1 := by
    simp only [orientDk_adj, orientDkAdj_def, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
    exact sum_fin_ite_eq (by omega : 2 < k)
  rw [hu, hw, hx, hy]

/-- Edge count of $T_k$ for $k \ge 3$: `#(treeTk k).edgeFinset = k ^ 2 / 9 + k + 5`. -/
theorem card_edgeFinset_treeTk {k : ℕ} (hk : 3 ≤ k) :
    #(treeTk k).edgeFinset = k ^ 2 / 9 + k + 5 := by
  rw [← (orientDk_isOrientationOf k).arcCount_eq_card_edgeFinset, arcCount_orientDk hk]

private lemma treeTk_reachable_w0_w {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) (hn : n < k), (treeTk k).Reachable (.w ⟨0, by omega⟩) (.w ⟨n, hn⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | n + 1, hn =>
    (treeTk_reachable_w0_w hk n (by omega)).trans
      (SimpleGraph.Adj.reachable (by simp [treeTk_adj, orientDkAdj_def]))

private lemma treeTk_reachable_w1_x {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) (hn : n < 5), (treeTk k).Reachable (.w ⟨1, by omega⟩) (.x ⟨n, hn⟩)
  | 0, _ => SimpleGraph.Adj.reachable (by simp [treeTk_adj, orientDkAdj_def])
  | n + 1, hn =>
    (treeTk_reachable_w1_x hk n (by omega)).trans
      (SimpleGraph.Adj.reachable (by simp [treeTk_adj, orientDkAdj_def]))

/-- For $k \ge 3$, $T_k$ is connected. -/
theorem treeTk_connected {k : ℕ} (hk : 3 ≤ k) : (treeTk k).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.w ⟨0, by omega⟩, fun v ↦ ?_⟩
  rcases v with i | ⟨n, hn⟩ | ⟨r, hr⟩ | _
  · exact SimpleGraph.Adj.reachable (by simp [treeTk_adj, orientDkAdj_def])
  · exact treeTk_reachable_w0_w hk n hn
  · exact (treeTk_reachable_w0_w hk 1 (by omega)).trans (treeTk_reachable_w1_x hk r hr)
  · exact (treeTk_reachable_w0_w hk 2 (by omega)).trans
      (SimpleGraph.Adj.reachable (by simp [treeTk_adj, orientDkAdj_def]))

/-- For $k \ge 3$, $T_k$ is a tree (`main.tex` lines 193–197). -/
theorem treeTk_isTree {k : ℕ} (hk : 3 ≤ k) : (treeTk k).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treeTk_connected hk, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, (treeTk k).card_edgeSet,
    card_edgeFinset_treeTk hk, card_tkVert]

/-! ### 3. Partial Orientation Chain and Classification of Orientations of $D_k''$ -/

lemma partialDkPrimeDigonRel_def (k : ℕ) (a b : TkVert k) :
    partialDkPrimeDigonRel k a b =
      match a, b with
      | .w j, .x r => j.1 = 1 ∧ r.1 = 0
      | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
      | .y, .w j => j.1 = 2
      | _, _ => False := rfl

lemma partialDkPrimeArc_def (k : ℕ) (a b : TkVert k) :
    partialDkPrimeArc k a b =
      match a, b with
      | .u _, .w j => j.1 = 0
      | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
      | _, _ => False := rfl

lemma partialDkDoublePrimeDigonRel_def (k : ℕ) (a b : TkVert k) :
    partialDkDoublePrimeDigonRel k a b =
      match a, b with
      | .y, .w j => j.1 = 2
      | _, _ => False := rfl

lemma partialDkDoublePrimeArc_def (k : ℕ) (a b : TkVert k) :
    partialDkDoublePrimeArc k a b =
      match a, b with
      | .u _, .w j => j.1 = 0
      | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
      | .w j, .x r => j.1 = 1 ∧ r.1 = 0
      | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
      | _, _ => False := rfl

/-- The underlying simple graph of `partialDkPrime k` is `treeTk k`. -/
@[simp] theorem partialDkPrime_underlyingGraph (k : ℕ) :
    (partialDkPrime k).underlyingGraph = treeTk k := by
  ext a b
  rw [MixedGraph.underlyingGraph_adj, partialDkPrime_digon_adj, partialDkPrime_arc,
    partialDkPrime_arc, treeTk_adj]
  cases a <;> cases b <;>
    simp only [partialDkPrimeDigonRel_def, partialDkPrimeArc_def, orientDkAdj_def, ne_eq,
      TkVert.u.injEq, TkVert.w.injEq, TkVert.x.injEq, Fin.ext_iff, reduceCtorEq, not_false_eq_true,
      not_true_eq_false, true_and, false_and, or_false, false_or] <;>
    first | tauto | omega

/-- `partialDkPrime k` ($D_k'$) is a partial orientation of `treeTk k` (`main.tex` lines 461–465).
-/
theorem partialDkPrime_isPartialOrientationOf (k : ℕ) :
    (partialDkPrime k).IsPartialOrientationOf (MixedGraph.ofSimpleGraph (treeTk k)) := by
  rw [MixedGraph.isPartialOrientationOf_ofSimpleGraph_iff, partialDkPrime_underlyingGraph]

/-- The underlying simple graph of `partialDkDoublePrime k` is `treeTk k`. -/
@[simp] theorem partialDkDoublePrime_underlyingGraph (k : ℕ) :
    (partialDkDoublePrime k).underlyingGraph = treeTk k := by
  ext a b
  rw [MixedGraph.underlyingGraph_adj, partialDkDoublePrime_digon_adj, partialDkDoublePrime_arc,
    partialDkDoublePrime_arc, treeTk_adj]
  cases a <;> cases b <;>
    simp only [partialDkDoublePrimeDigonRel_def, partialDkDoublePrimeArc_def, orientDkAdj_def,
      ne_eq, TkVert.u.injEq, TkVert.w.injEq, TkVert.x.injEq, Fin.ext_iff, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_and, false_and, or_false, false_or] <;>
    tauto

/-- `partialDkDoublePrime k` ($D_k''$) is a partial orientation of `partialDkPrime k`
(`main.tex` lines 482–484). -/
theorem partialDkDoublePrime_isPartialOrientationOf (k : ℕ) :
    (partialDkDoublePrime k).IsPartialOrientationOf (partialDkPrime k) := by
  rw [MixedGraph.isPartialOrientationOf_iff, partialDkDoublePrime_underlyingGraph,
    partialDkPrime_underlyingGraph]
  refine ⟨rfl, fun a b hd ↦ ?_, fun a b ha ↦ ?_⟩
  · rw [partialDkDoublePrime_digon_adj] at hd; rw [partialDkPrime_digon_adj]
    cases a <;> cases b <;> simp_all [partialDkDoublePrimeDigonRel_def, partialDkPrimeDigonRel_def]
  · cases a <;> cases b <;> simp_all [partialDkPrimeArc_def, partialDkDoublePrimeArc_def]

/-- `orientDk k` ($D_k$) embeds as a partial orientation of `partialDkDoublePrime k` ($D_k''$). -/
theorem orientDk_isPartialOrientationOf_doublePrime (k : ℕ) :
    (MixedGraph.ofOrientedDigraph (orientDk k)
      (orientDk_isOrientationOf k).isOriented).IsPartialOrientationOf
      (partialDkDoublePrime k) := by
  rw [MixedGraph.isPartialOrientationOf_iff, MixedGraph.underlyingGraph_ofOrientedDigraph,
    partialDkDoublePrime_underlyingGraph]
  refine ⟨rfl, fun _ _ hd ↦ False.elim hd, fun a b ha ↦ ?_⟩
  cases a <;> cases b <;> simp_all [partialDkDoublePrimeArc_def, orientDkAdj_def]

private theorem orientDkTriplePrimeAdj_asymm {k : ℕ} {a b : TkVert k}
    (h : orientDkTriplePrimeAdj k a b) : ¬ orientDkTriplePrimeAdj k b a := by
  cases a <;> cases b <;> simp_all [orientDkTriplePrimeAdj_def] <;> omega

/-- `orientDkTriplePrime k` ($D_k'''$) is an orientation of `treeTk k` (`main.tex` lines 486–489).
-/
theorem orientDkTriplePrime_isOrientationOf (k : ℕ) :
    (orientDkTriplePrime k).IsOrientationOf (treeTk k) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun _ _ ↦ orientDkTriplePrimeAdj_asymm, ?_⟩
  ext a b
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, treeTk_adj]
  cases a <;> cases b <;>
    simp only [orientDkTriplePrime_adj, orientDkTriplePrimeAdj_def, orientDkAdj_def, ne_eq,
      TkVert.u.injEq, TkVert.w.injEq, TkVert.x.injEq, Fin.ext_iff, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_and, false_and, or_false, false_or] <;>
    first | tauto | omega

/-- `orientDkTriplePrime k` ($D_k'''$) embeds as a partial orientation of `partialDkDoublePrime k`
($D_k''$). -/
theorem orientDkTriplePrime_isPartialOrientationOf_doublePrime (k : ℕ) :
    (MixedGraph.ofOrientedDigraph (orientDkTriplePrime k)
      (orientDkTriplePrime_isOrientationOf k).isOriented).IsPartialOrientationOf
      (partialDkDoublePrime k) := by
  rw [MixedGraph.isPartialOrientationOf_iff, MixedGraph.underlyingGraph_ofOrientedDigraph,
    (orientDkTriplePrime_isOrientationOf k).2, partialDkDoublePrime_underlyingGraph]
  refine ⟨rfl, fun _ _ hd ↦ False.elim hd, fun a b ha ↦ ?_⟩
  cases a <;> cases b <;> simp_all [partialDkDoublePrimeArc_def, orientDkTriplePrimeAdj_def]

/-- Every orientation $D$ of $T_k$ ($k \ge 3$) that is a partial orientation of $D_k''$ equals
either $D_k$ or $D_k'''$ (`main.tex` lines 486–489). -/
theorem eq_orientDk_or_orientDkTriplePrime_of_partialDkDoublePrime {k : ℕ} (hk : 3 ≤ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hD : (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkDoublePrime k)) :
    D = orientDk k ∨ D = orientDkTriplePrime k := by
  have hk2 : 2 < k := by omega
  let w₂ : TkVert k := .w ⟨2, hk2⟩
  have hadj_yw : (treeTk k).Adj .y w₂ := by simp [w₂, treeTk_adj, orientDkAdj_def]
  rcases hDT.adj_or_adj_of_adj hadj_yw with hyw | hwy
  · left
    have himp : ∀ a b : TkVert k, orientDkAdj k a b → D.Adj a b := fun a b hab ↦ by
      cases a <;> cases b <;> simp only [orientDkAdj_def] at hab
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · rename_i j; rw [show j = ⟨2, hk2⟩ from Fin.ext hab]; exact hyw
    ext a b; refine ⟨fun hab ↦ ?_, himp a b⟩
    rcases (treeTk_adj k a b).mp (hDT.adj_of_adj hab) with h1 | h2
    · exact h1
    · exact absurd (himp b a h2) (hDT.isOriented.not_adj_symm hab)
  · right
    have himp : ∀ a b : TkVert k, orientDkTriplePrimeAdj k a b → D.Adj a b := fun a b hab ↦ by
      cases a <;> cases b <;> simp only [orientDkTriplePrimeAdj_def] at hab
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
      · rename_i j; rw [show j = ⟨2, hk2⟩ from Fin.ext hab]; exact hwy
      · exact hD.arc_of_arc (by simp [partialDkDoublePrimeArc_def, hab])
    ext a b; refine ⟨fun hab ↦ ?_, himp a b⟩
    have hT := hDT.adj_of_adj hab
    rw [← (orientDkTriplePrime_isOrientationOf k).2, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj] at hT
    rcases hT.2 with h1 | h2
    · exact h1
    · exact absurd (himp b a h2) (hDT.isOriented.not_adj_symm hab)

/-! ### 4. Undirected Distances, $W(T_k)$, and the Claim 1 Cut Sum -/

/-- Symmetric `ℕ`-distance `|m - n| = (m - n) + (n - m)`. -/
def natDist (m n : ℕ) : ℕ := (m - n) + (n - m)

lemma natDist_def (m n : ℕ) : natDist m n = (m - n) + (n - m) := rfl

@[simp] theorem natDist_self (n : ℕ) : natDist n n = 0 := by simp [natDist]

theorem natDist_comm (m n : ℕ) : natDist m n = natDist n m := by unfold natDist; omega

private def tkDistFormula (k : ℕ) (a b : TkVert k) : ℕ :=
  match a, b with
  | .u i₁, .u i₂ => if i₁ = i₂ then 0 else 2
  | .u _, .w j | .w j, .u _ => j.1 + 1
  | .u _, .x r | .x r, .u _ => r.1 + 3
  | .u _, .y | .y, .u _ => 4
  | .w j₁, .w j₂ => natDist j₁.1 j₂.1
  | .w j, .x r | .x r, .w j => natDist j.1 1 + r.1 + 1
  | .w j, .y | .y, .w j => natDist j.1 2 + 1
  | .x r₁, .x r₂ => natDist r₁.1 r₂.1
  | .x r, .y | .y, .x r => r.1 + 3
  | .y, .y => 0

private lemma tkDistFormula_self {k : ℕ} (a : TkVert k) : tkDistFormula k a a = 0 := by
  cases a <;> simp [tkDistFormula]

private lemma tkDistFormula_symm {k : ℕ} (a b : TkVert k) :
    tkDistFormula k a b = tkDistFormula k b a := by
  cases a <;> cases b <;> simp [tkDistFormula, eq_comm, natDist_comm]

private lemma tkDistFormula_lip_orientDkAdj {k : ℕ} (a z₁ z₂ : TkVert k)
    (hz : orientDkAdj k z₁ z₂) :
    tkDistFormula k a z₂ ≤ tkDistFormula k a z₁ + 1 ∧
      tkDistFormula k a z₁ ≤ tkDistFormula k a z₂ + 1 := by
  cases z₁ <;> cases z₂ <;> simp only [orientDkAdj_def] at hz
  · cases a <;> simp only [tkDistFormula, natDist] <;> (try split_ifs) <;> omega
  all_goals cases a <;> simp only [tkDistFormula, natDist] <;> omega

private lemma tkDistFormula_le_walk_length {k : ℕ} (a : TkVert k) :
    ∀ {z₁ z₂ : TkVert k} (p : (treeTk k).Walk z₁ z₂),
      tkDistFormula k a z₂ ≤ tkDistFormula k a z₁ + p.length
  | _, _, .nil => by simp
  | z₁, _, .cons (v := z₂) h q => by
    have hstep : tkDistFormula k a z₂ ≤ tkDistFormula k a z₁ + 1 :=
      ((treeTk_adj k z₁ z₂).mp h).elim (fun h1 ↦ (tkDistFormula_lip_orientDkAdj a z₁ z₂ h1).1)
        (fun h2 ↦ (tkDistFormula_lip_orientDkAdj a z₂ z₁ h2).2)
    have ih := tkDistFormula_le_walk_length a q
    simp only [SimpleGraph.Walk.length_cons]; omega

private lemma tkDistFormula_le_dist {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    tkDistFormula k a b ≤ (treeTk k).dist a b := by
  obtain ⟨p, hp⟩ := (treeTk_connected hk).exists_walk_length_eq_dist a b
  have h := tkDistFormula_le_walk_length a p
  rw [tkDistFormula_self, zero_add, hp] at h; exact h

private lemma walk_w_of_le {k : ℕ} :
    ∀ (d a : ℕ) (ha : a < k) (hb : a + d < k),
      ∃ p : (treeTk k).Walk (.w ⟨a, ha⟩) (.w ⟨a + d, hb⟩), p.length = d
  | 0, _, _, _ => ⟨.nil, rfl⟩
  | d + 1, a, ha, hb => by
    obtain ⟨q, hq⟩ := walk_w_of_le d a ha (by omega)
    exact ⟨q.concat (by simp only [treeTk_adj, orientDkAdj_def]; omega), by simp [hq]⟩

private lemma treeTk_dist_w_w_le {k : ℕ} (j₁ j₂ : Fin k) :
    (treeTk k).dist (.w j₁) (.w j₂) ≤ natDist j₁.1 j₂.1 := by
  rcases le_total j₁.1 j₂.1 with hle | hle
  · obtain ⟨p, hp⟩ := walk_w_of_le (k := k) (j₂.1 - j₁.1) j₁.1 j₁.2 (by omega)
    have hd := SimpleGraph.dist_le p
    rw [hp, (Fin.ext (by simp; omega) : (⟨j₁.1 + (j₂.1 - j₁.1), _⟩ : Fin k) = j₂)] at hd
    exact hd.trans (by unfold natDist; omega)
  · rw [SimpleGraph.dist_comm]
    obtain ⟨p, hp⟩ := walk_w_of_le (k := k) (j₁.1 - j₂.1) j₂.1 j₂.2 (by omega)
    have hd := SimpleGraph.dist_le p
    rw [hp, (Fin.ext (by simp; omega) : (⟨j₂.1 + (j₁.1 - j₂.1), _⟩ : Fin k) = j₁)] at hd
    exact hd.trans (by unfold natDist; omega)

private lemma walk_x_of_le {k : ℕ} :
    ∀ (d a : ℕ) (ha : a < 5) (hb : a + d < 5),
      ∃ p : (treeTk k).Walk (.x ⟨a, ha⟩) (.x ⟨a + d, hb⟩), p.length = d
  | 0, _, _, _ => ⟨.nil, rfl⟩
  | d + 1, a, ha, hb => by
    obtain ⟨q, hq⟩ := walk_x_of_le d a ha (by omega)
    exact ⟨q.concat (by simp only [treeTk_adj, orientDkAdj_def]; omega), by simp [hq]⟩

private lemma treeTk_dist_x_x_le {k : ℕ} (r₁ r₂ : Fin 5) :
    (treeTk k).dist (.x r₁) (.x r₂) ≤ natDist r₁.1 r₂.1 := by
  rcases le_total r₁.1 r₂.1 with hle | hle
  · obtain ⟨p, hp⟩ := walk_x_of_le (k := k) (r₂.1 - r₁.1) r₁.1 r₁.2 (by omega)
    have hd := SimpleGraph.dist_le p
    have heq : (⟨r₁.1 + (r₂.1 - r₁.1), by omega⟩ : Fin 5) = r₂ := Fin.ext (by simp; omega)
    rw [hp, heq] at hd
    exact hd.trans (by unfold natDist; omega)
  · rw [SimpleGraph.dist_comm]
    obtain ⟨p, hp⟩ := walk_x_of_le (k := k) (r₁.1 - r₂.1) r₂.1 r₂.2 (by omega)
    have hd := SimpleGraph.dist_le p
    have heq : (⟨r₂.1 + (r₁.1 - r₂.1), by omega⟩ : Fin 5) = r₁ := Fin.ext (by simp; omega)
    rw [hp, heq] at hd
    exact hd.trans (by unfold natDist; omega)

private lemma treeTk_dist_eq_formula {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    (treeTk k).dist a b = tkDistFormula k a b := by
  refine le_antisymm ?_ (tkDistFormula_le_dist hk a b)
  have hconn := treeTk_connected hk
  let w₀ : TkVert k := .w ⟨0, by omega⟩
  let w₁ : TkVert k := .w ⟨1, by omega⟩
  let w₂ : TkVert k := .w ⟨2, by omega⟩
  have hadj_uw0 : ∀ i : Fin (k ^ 2 / 9), (treeTk k).dist (.u i) w₀ ≤ 1 := fun i ↦
    SimpleGraph.dist_le (.cons ((treeTk_adj k (.u i) w₀).mpr (.inl rfl)) .nil)
  have hadj_w1x0 : (treeTk k).dist w₁ (.x 0) ≤ 1 :=
    SimpleGraph.dist_le (.cons ((treeTk_adj k w₁ (.x 0)).mpr (.inl ⟨rfl, rfl⟩)) .nil)
  have hadj_yw2 : (treeTk k).dist .y w₂ ≤ 1 :=
    SimpleGraph.dist_le (.cons ((treeTk_adj k .y w₂).mpr (.inl rfl)) .nil)
  have hadj_w2y : (treeTk k).dist w₂ .y ≤ 1 := by
    rwa [SimpleGraph.dist_comm (u := w₂) (v := .y)]
  have hdist_w1x : ∀ r : Fin 5, (treeTk k).dist w₁ (.x r) ≤ r.1 + 1 := fun r ↦
    (hconn.dist_triangle.trans (Nat.add_le_add hadj_w1x0 (treeTk_dist_x_x_le 0 r))).trans_eq
      (by unfold natDist; dsimp; omega)
  have huw : ∀ i j, (treeTk k).dist (.u i) (.w j) ≤ j.1 + 1 := fun i j ↦
    (hconn.dist_triangle.trans
      (Nat.add_le_add (hadj_uw0 i) (treeTk_dist_w_w_le ⟨0, by omega⟩ j))).trans_eq
      (by unfold natDist; dsimp; omega)
  have hux : ∀ i (r : Fin 5), (treeTk k).dist (.u i) (.x r) ≤ r.1 + 3 := fun i r ↦
    (hconn.dist_triangle.trans (Nat.add_le_add_left hconn.dist_triangle _)).trans
      ((Nat.add_le_add (hadj_uw0 i)
        (Nat.add_le_add (treeTk_dist_w_w_le ⟨0, by omega⟩ ⟨1, by omega⟩)
          (hdist_w1x r))).trans_eq (by unfold natDist; dsimp; omega))
  have huy : ∀ i, (treeTk k).dist (.u i) .y ≤ 4 := fun i ↦
    (hconn.dist_triangle.trans (Nat.add_le_add_left hconn.dist_triangle _)).trans
      ((Nat.add_le_add (hadj_uw0 i)
        (Nat.add_le_add (treeTk_dist_w_w_le ⟨0, by omega⟩ ⟨2, by omega⟩) hadj_w2y)).trans_eq
        (by unfold natDist; dsimp))
  have hwx : ∀ j (r : Fin 5), (treeTk k).dist (.w j) (.x r) ≤ natDist j.1 1 + r.1 + 1 :=
    fun j r ↦ (hconn.dist_triangle.trans
      (Nat.add_le_add (treeTk_dist_w_w_le j ⟨1, by omega⟩) (hdist_w1x r))).trans_eq
      (by dsimp; omega)
  have hwy : ∀ j, (treeTk k).dist (.w j) .y ≤ natDist j.1 2 + 1 := fun j ↦
    (hconn.dist_triangle.trans
      (Nat.add_le_add (treeTk_dist_w_w_le j ⟨2, by omega⟩) hadj_w2y)).trans_eq rfl
  have hxy : ∀ r : Fin 5, (treeTk k).dist (.x r) .y ≤ r.1 + 3 := fun r ↦ by
    have hxr_w1 : (treeTk k).dist (.x r) w₁ ≤ r.1 + 1 := by
      rw [SimpleGraph.dist_comm (u := .x r) (v := w₁)]; exact hdist_w1x r
    exact (hconn.dist_triangle.trans (Nat.add_le_add_left hconn.dist_triangle _)).trans
      ((Nat.add_le_add hxr_w1
        (Nat.add_le_add (treeTk_dist_w_w_le ⟨1, by omega⟩ ⟨2, by omega⟩) hadj_w2y)).trans_eq
        (by unfold natDist; dsimp))
  rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _
  · rcases eq_or_ne i₁ i₂ with rfl | hne
    · simp [tkDistFormula]
    · simp only [tkDistFormula, hne, ↓reduceIte]
      have hw0_u : (treeTk k).dist w₀ (.u i₂) ≤ 1 := by
        rw [SimpleGraph.dist_comm (u := w₀) (v := .u i₂)]; exact hadj_uw0 i₂
      exact hconn.dist_triangle.trans (Nat.add_le_add (hadj_uw0 i₁) hw0_u)
  · exact huw i₁ j₂
  · exact hux i₁ r₂
  · exact huy i₁
  · rw [SimpleGraph.dist_comm]; exact huw i₂ j₁
  · exact treeTk_dist_w_w_le j₁ j₂
  · exact hwx j₁ r₂
  · exact hwy j₁
  · rw [SimpleGraph.dist_comm]; exact hux i₂ r₁
  · rw [SimpleGraph.dist_comm]; exact hwx j₂ r₁
  · exact treeTk_dist_x_x_le r₁ r₂
  · exact hxy r₁
  · rw [SimpleGraph.dist_comm]; exact huy i₂
  · rw [SimpleGraph.dist_comm]; exact hwy j₂
  · rw [SimpleGraph.dist_comm]; exact hxy r₂
  · simp [tkDistFormula]

/-- Tree distance between `u i₁` and `u i₂` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_u_u {k : ℕ} (hk : 3 ≤ k) (i₁ i₂ : Fin (k ^ 2 / 9)) :
    (treeTk k).dist (.u i₁) (.u i₂) = if i₁ = i₂ then 0 else 2 :=
  treeTk_dist_eq_formula hk (.u i₁) (.u i₂)

/-- Tree distance between `u i` and `w j` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_u_w {k : ℕ} (hk : 3 ≤ k) (i : Fin (k ^ 2 / 9)) (j : Fin k) :
    (treeTk k).dist (.u i) (.w j) = j.1 + 1 :=
  treeTk_dist_eq_formula hk (.u i) (.w j)

/-- Tree distance between `u i` and `x r` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_u_x {k : ℕ} (hk : 3 ≤ k) (i : Fin (k ^ 2 / 9)) (r : Fin 5) :
    (treeTk k).dist (.u i) (.x r) = r.1 + 3 :=
  treeTk_dist_eq_formula hk (.u i) (.x r)

/-- Tree distance between `u i` and `y` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_u_y {k : ℕ} (hk : 3 ≤ k) (i : Fin (k ^ 2 / 9)) :
    (treeTk k).dist (.u i) .y = 4 :=
  treeTk_dist_eq_formula hk (.u i) .y

/-- Tree distance between `w j₁` and `w j₂` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_w_w {k : ℕ} (hk : 3 ≤ k) (j₁ j₂ : Fin k) :
    (treeTk k).dist (.w j₁) (.w j₂) = natDist j₁.1 j₂.1 :=
  treeTk_dist_eq_formula hk (.w j₁) (.w j₂)

/-- Tree distance between `w j` and `x r` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_w_x {k : ℕ} (hk : 3 ≤ k) (j : Fin k) (r : Fin 5) :
    (treeTk k).dist (.w j) (.x r) = natDist j.1 1 + r.1 + 1 :=
  treeTk_dist_eq_formula hk (.w j) (.x r)

/-- Tree distance between `w j` and `y` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_w_y {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    (treeTk k).dist (.w j) .y = natDist j.1 2 + 1 :=
  treeTk_dist_eq_formula hk (.w j) .y

/-- Tree distance between `x r₁` and `x r₂` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_x_x {k : ℕ} (hk : 3 ≤ k) (r₁ r₂ : Fin 5) :
    (treeTk k).dist (.x r₁) (.x r₂) = natDist r₁.1 r₂.1 :=
  treeTk_dist_eq_formula hk (.x r₁) (.x r₂)

/-- Tree distance between `x r` and `y` in $T_k$ ($k \ge 3$). -/
theorem treeTk_dist_x_y {k : ℕ} (hk : 3 ≤ k) (r : Fin 5) :
    (treeTk k).dist (.x r) .y = r.1 + 3 :=
  treeTk_dist_eq_formula hk (.x r) .y

/-! #### Elementary `Fin`-sum identities -/

private lemma two_mul_sum_fin_val (k : ℕ) :
    2 * (∑ j : Fin k, j.1) + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith [ih]

private lemma two_mul_sum_fin_val_succ (k : ℕ) :
    2 * (∑ j : Fin k, (j.1 + 1)) = k ^ 2 + k := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  linarith [two_mul_sum_fin_val k]

private lemma two_mul_sum_fin_sub_from (n : ℕ) :
    2 * (∑ a : Fin n, (n - a.1)) = n ^ 2 + n := by
  have hsum : (∑ a : Fin n, (n - a.1)) + (∑ a : Fin n, a.1) = n * n := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ (by omega : (n - a.1) + a.1 = n)]
    simp
  linarith [two_mul_sum_fin_val n]

private lemma six_mul_sum_fin_sub_le (k : ℕ) :
    6 * (∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₁.1 ≤ j₂.1 then j₂.1 - j₁.1 else 0) + k = k ^ 3 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrow : ∀ a : Fin n,
        (∑ j₂ : Fin (n + 1), if (Fin.castSucc a).1 ≤ j₂.1 then j₂.1 - (Fin.castSucc a).1 else 0) =
          (∑ b : Fin n, if a.1 ≤ b.1 then b.1 - a.1 else 0) + (n - a.1) := fun a ↦ by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.le_of_lt a.2, ↓reduceIte]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hlast : (∑ j₂ : Fin (n + 1),
        if (Fin.last n).1 ≤ j₂.1 then j₂.1 - (Fin.last n).1 else 0) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.sub_self, le_refl, ↓reduceIte, add_zero]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Nat.not_le.mpr b.2]
    rw [hlast, add_zero]
    linarith [ih, two_mul_sum_fin_sub_from n]

private lemma three_mul_sum_fin_natDist (k : ℕ) :
    3 * (∑ j₁ : Fin k, ∑ j₂ : Fin k, natDist j₁.1 j₂.1) + k = k ^ 3 := by
  have hpoint : ∀ j₁ j₂ : Fin k,
      natDist j₁.1 j₂.1 =
        (if j₁.1 ≤ j₂.1 then j₂.1 - j₁.1 else 0) +
          (if j₂.1 ≤ j₁.1 then j₁.1 - j₂.1 else 0) := fun _ _ ↦ by
    unfold natDist; split_ifs <;> omega
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hcomm : (∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₂.1 ≤ j₁.1 then j₁.1 - j₂.1 else 0) =
      ∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₁.1 ≤ j₂.1 then j₂.1 - j₁.1 else 0 := Finset.sum_comm
  linarith [six_mul_sum_fin_sub_le k]

private lemma two_mul_sum_fin_natDist_one {k : ℕ} (hk : 3 ≤ k) :
    2 * (∑ j : Fin k, natDist j.1 1) + 3 * k = k ^ 2 + 4 := by
  have hpoint : ∀ j : Fin k, natDist j.1 1 + 1 = j.1 + 2 * (if j.1 = 0 then 1 else 0) := fun j ↦ by
    unfold natDist; split_ifs <;> omega
  have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    fun j _ ↦ hpoint j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fin_ite_eq (by omega : 0 < k)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  linarith [two_mul_sum_fin_val k]

private lemma two_mul_sum_fin_natDist_two {k : ℕ} (hk : 3 ≤ k) :
    2 * (∑ j : Fin k, natDist j.1 2) + 5 * k = k ^ 2 + 12 := by
  have hpoint : ∀ j : Fin k,
      natDist j.1 2 + 2 =
        j.1 + 4 * (if j.1 = 0 then 1 else 0) + 2 * (if j.1 = 1 then 1 else 0) := fun j ↦ by
    unfold natDist; split_ifs <;> omega
  have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    fun j _ ↦ hpoint j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_fin_ite_eq (by omega : 0 < k),
    sum_fin_ite_eq (by omega : 1 < k)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  linarith [two_mul_sum_fin_val k]

private lemma sum_off_diag_two (m : ℕ) :
    (∑ i₁ : Fin m, ∑ i₂ : Fin m, if i₁ = i₂ then 0 else 2) + 2 * m = 2 * m ^ 2 := by
  have hrow : ∀ i₁ : Fin m,
      (∑ i₂ : Fin m, if i₁ = i₂ then 0 else 2) + 2 = 2 * m := fun i₁ ↦ by
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
      fun i₂ _ ↦ (by split_ifs <;> rfl :
        (if i₁ = i₂ then 0 else 2) + (if i₁ = i₂ then 2 else 0) = 2)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i₁] at hs
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    omega
  have hall := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
    fun i₁ _ ↦ hrow i₁
  rw [Finset.sum_add_distrib] at hall
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hall
  nlinarith

/-- **Equation `eq:value-of-W(Tk)`** (`main.tex` lines 404–406): for $k \ge 3$ divisible by $3$,
$W(T_k) = \frac{11}{162} k^4 + \frac{2}{9} k^3 + \frac{55}{9} k^2 + \frac{35}{6} k + 61$. -/
theorem wienerIndex_treeTk {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    162 * (treeTk k).wienerIndex =
      11 * k ^ 4 + 36 * k ^ 3 + 990 * k ^ 2 + 945 * k + 9882 := by
  have h2 := (treeTk k).two_mul_wienerIndex
  simp_rw [SimpleGraph.transmission_def, treeTk_dist_eq_formula hk, sum_tkVert] at h2
  simp only [tkDistFormula] at h2
  have hu_split : (∑ i : Fin (k ^ 2 / 9),
      ((∑ i₂ : Fin (k ^ 2 / 9), if i = i₂ then 0 else 2) + (∑ j : Fin k, (j.1 + 1)) +
        (∑ r : Fin 5, (r.1 + 3)) + 4)) =
      (∑ i₁ : Fin (k ^ 2 / 9), ∑ i₂ : Fin (k ^ 2 / 9), if i₁ = i₂ then 0 else 2) +
        (k ^ 2 / 9) * (∑ j : Fin k, (j.1 + 1)) + 29 * (k ^ 2 / 9) := by
    have h5 : (∑ r : Fin 5, (r.1 + 3)) = 25 := by decide
    simp_rw [h5]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hw_split : (∑ j₁ : Fin k,
      ((∑ _i : Fin (k ^ 2 / 9), (j₁.1 + 1)) + (∑ j₂ : Fin k, natDist j₁.1 j₂.1) +
        (∑ r : Fin 5, (natDist j₁.1 1 + r.1 + 1)) + (natDist j₁.1 2 + 1))) =
      (k ^ 2 / 9) * (∑ j : Fin k, (j.1 + 1)) +
        (∑ j₁ : Fin k, ∑ j₂ : Fin k, natDist j₁.1 j₂.1) +
        5 * (∑ j : Fin k, natDist j.1 1) + (∑ j : Fin k, natDist j.1 2) + 16 * k := by
    have hr : ∀ j : Fin k, (∑ r : Fin 5, (natDist j.1 1 + r.1 + 1)) = 5 * natDist j.1 1 + 15 :=
      fun j ↦ by rw [Fin.sum_univ_five]; simp; omega
    simp_rw [hr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hx_split : (∑ r₁ : Fin 5,
      ((∑ _i : Fin (k ^ 2 / 9), (r₁.1 + 3)) + (∑ j : Fin k, (natDist j.1 1 + r₁.1 + 1)) +
        (∑ r₂ : Fin 5, natDist r₁.1 r₂.1) + (r₁.1 + 3))) =
      25 * (k ^ 2 / 9) + 5 * (∑ j : Fin k, natDist j.1 1) + 15 * k + 65 := by
    have hux : (∑ r : Fin 5, ∑ _i : Fin (k ^ 2 / 9), (r.1 + 3)) = 25 * (k ^ 2 / 9) := by
      rw [Finset.sum_comm]
      have h5 : (∑ r : Fin 5, (r.1 + 3)) = 25 := by decide
      simp [h5, mul_comm]
    have hxw : (∑ r : Fin 5, ∑ j : Fin k, (natDist j.1 1 + r.1 + 1)) =
        5 * (∑ j : Fin k, natDist j.1 1) + 15 * k := by
      rw [Finset.sum_comm]
      have hr : ∀ j : Fin k, (∑ r : Fin 5, (natDist j.1 1 + r.1 + 1)) = 5 * natDist j.1 1 + 15 :=
        fun j ↦ by rw [Fin.sum_univ_five]; simp; omega
      simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [mul_comm]
    have hxx : (∑ r₁ : Fin 5, ∑ r₂ : Fin 5, natDist r₁.1 r₂.1) = 40 := by decide
    have hxy : (∑ r : Fin 5, (r.1 + 3)) = 25 := by decide
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hux, hxw, hxx, hxy]
    omega
  have hy_split : (∑ _i : Fin (k ^ 2 / 9), (4 : ℕ)) + (∑ j : Fin k, (natDist j.1 2 + 1)) +
      (∑ r : Fin 5, (r.1 + 3)) + 0 =
      4 * (k ^ 2 / 9) + (∑ j : Fin k, natDist j.1 2) + k + 25 := by
    have hxy : (∑ r : Fin 5, (r.1 + 3)) = 25 := by decide
    rw [Finset.sum_add_distrib, hxy]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
    ring
  rw [hu_split, hw_split, hx_split, hy_split] at h2
  have huu := sum_off_diag_two (k ^ 2 / 9)
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    have h9 : (3 * q) ^ 2 = q ^ 2 * 9 := by ring
    rw [h9, Nat.mul_div_cancel _ (by positivity)]
  let suu := ∑ i₁ : Fin ((3 * q) ^ 2 / 9), ∑ i₂ : Fin ((3 * q) ^ 2 / 9), if i₁ = i₂ then 0 else 2
  change 2 * (treeTk (3 * q)).wienerIndex =
    suu + _ + _ + (_ + _ + _ + _ + _) + (_ + _ + _ + _) + (_ + _ + _ + _) at h2
  change suu + 2 * ((3 * q) ^ 2 / 9) = 2 * ((3 * q) ^ 2 / 9) ^ 2 at huu
  rw [hm] at h2 huu
  have hs_val := two_mul_sum_fin_val_succ (3 * q)
  have hs_ww := three_mul_sum_fin_natDist (3 * q)
  have hs_d1 := two_mul_sum_fin_natDist_one hk
  have hs_d2 := two_mul_sum_fin_natDist_two hk
  nlinarith

/-- **Claim 1 cut sum** (`main.tex` line 430): for $k \ge 3$ divisible by $3$,
$W^{\max}_{T_k}(U, W \setminus \{w_1, w_2, w_3\}) = \frac{1}{18} k^4 + \frac{1}{18} k^3 -
\frac{2}{3} k^2$. -/
theorem wienerMaxBetween_tkSetU_tkSpineTail {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    18 * wienerMaxBetween (MixedGraph.ofSimpleGraph (treeTk k)) (tkSetU k) (tkSpineTail k) +
      12 * k ^ 2 = k ^ 4 + k ^ 3 := by
  rw [wienerMaxBetween_def]
  simp only [MixedGraph.dist_ofSimpleGraph]
  have hsymm : ∀ a b : TkVert k,
      max ((treeTk k).dist a b) ((treeTk k).dist b a) = (treeTk k).dist a b := fun a b ↦ by
    rw [SimpleGraph.dist_comm (u := b) (v := a), max_self]
  simp_rw [hsymm, tkSetU_def, tkSpineTail_def]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ TkVert.u.inj h)]
  have hinner : ∀ i : Fin (k ^ 2 / 9),
      (∑ b ∈ (Finset.univ.filter fun j : Fin k ↦ 3 ≤ j.1).image TkVert.w,
        (treeTk k).dist (.u i) b) =
        ∑ j : Fin k, if 3 ≤ j.1 then j.1 + 1 else 0 := fun i ↦ by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ TkVert.w.inj h)]
    simp_rw [treeTk_dist_u_w hk, Finset.sum_filter]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htail : 2 * (∑ j : Fin k, if 3 ≤ j.1 then j.1 + 1 else 0) + 12 = k ^ 2 + k := by
    have hpt : ∀ j : Fin k,
        (if 3 ≤ j.1 then j.1 + 1 else 0) +
          (1 * (if j.1 = 0 then 1 else 0) + 2 * (if j.1 = 1 then 1 else 0) +
            3 * (if j.1 = 2 then 1 else 0)) = j.1 + 1 := fun _ ↦ by split_ifs <;> omega
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
      fun j _ ↦ hpt j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_fin_ite_eq (by omega : 0 < k), sum_fin_ite_eq (by omega : 1 < k),
      sum_fin_ite_eq (by omega : 2 < k)] at hs
    linarith [two_mul_sum_fin_val_succ k]
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    have h9 : (3 * q) ^ 2 = q ^ 2 * 9 := by ring
    rw [h9, Nat.mul_div_cancel _ (by positivity)]
  rw [hm]
  nlinarith

/-! ### 5. Directed Distances and Polynomial Wiener Formulas for $D_k$, $D_k'$, and $D_k'''$ -/

private lemma reflTransGen_spine_step {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hw : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → R (.w j₁) (.w j₂)) :
    ∀ (d a : ℕ) (ha : a < k) (hb : a + d < k),
      ReflTransGen R (.w ⟨a, ha⟩) (.w ⟨a + d, hb⟩)
  | 0, _, _, _ => .refl
  | d + 1, a, ha, hb =>
    (reflTransGen_spine_step hw d a ha (by omega)).tail (hw _ _ (by simp; omega))

private lemma reflTransGen_spine_le {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hw : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → R (.w j₁) (.w j₂)) {j₁ j₂ : Fin k}
    (h : j₁.1 ≤ j₂.1) : ReflTransGen R (.w j₁) (.w j₂) := by
  have heq : (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin k) = j₂ := Fin.ext (by simp; omega)
  exact heq ▸ reflTransGen_spine_step hw (j₂.1 - j₁.1) j₁.1 j₁.2 (by omega)

private lemma reflTransGen_x_fwd_step {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hx : ∀ r₁ r₂ : Fin 5, r₁.1 + 1 = r₂.1 → R (.x r₁) (.x r₂)) :
    ∀ (d a : ℕ) (ha : a < 5) (hb : a + d < 5),
      ReflTransGen R (.x ⟨a, ha⟩) (.x ⟨a + d, hb⟩)
  | 0, _, _, _ => .refl
  | d + 1, a, ha, hb =>
    (reflTransGen_x_fwd_step hx d a ha (by omega)).tail (hx _ _ (by simp; omega))

private lemma reflTransGen_x_fwd_le {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hx : ∀ r₁ r₂ : Fin 5, r₁.1 + 1 = r₂.1 → R (.x r₁) (.x r₂)) {r₁ r₂ : Fin 5}
    (h : r₁.1 ≤ r₂.1) : ReflTransGen R (.x r₁) (.x r₂) := by
  have heq : (⟨r₁.1 + (r₂.1 - r₁.1), by omega⟩ : Fin 5) = r₂ := Fin.ext (by simp; omega)
  exact heq ▸ reflTransGen_x_fwd_step hx (r₂.1 - r₁.1) r₁.1 r₁.2 (by omega)

private lemma reflTransGen_x_bwd_step {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hx : ∀ r₁ r₂ : Fin 5, r₂.1 + 1 = r₁.1 → R (.x r₁) (.x r₂)) :
    ∀ (d a : ℕ) (hb : a + d < 5),
      ReflTransGen R (.x ⟨a + d, hb⟩) (.x ⟨a, by omega⟩)
  | 0, _, _ => .refl
  | d + 1, a, hb =>
    ReflTransGen.head (hx _ _ (by simp; omega)) (reflTransGen_x_bwd_step hx d a (by omega))

private lemma reflTransGen_x_bwd_ge {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hx : ∀ r₁ r₂ : Fin 5, r₂.1 + 1 = r₁.1 → R (.x r₁) (.x r₂)) {r₁ r₂ : Fin 5}
    (h : r₂.1 ≤ r₁.1) : ReflTransGen R (.x r₁) (.x r₂) := by
  have heq : (⟨r₂.1 + (r₁.1 - r₂.1), by omega⟩ : Fin 5) = r₁ := Fin.ext (by simp; omega)
  exact heq ▸ reflTransGen_x_bwd_step hx (r₁.1 - r₂.1) r₂.1 (by omega)

/-- Exact directed reachability relation in $D_k$ ($k \ge 3$). -/
def orientDkReach (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u i₁, .u i₂ => i₁ = i₂
  | .u _, .w _ => True
  | .u _, .x _ => True
  | .w j₁, .w j₂ => j₁.1 ≤ j₂.1
  | .w j, .x _ => j.1 ≤ 1
  | .x r₁, .x r₂ => r₁.1 ≤ r₂.1
  | .y, .w j => 2 ≤ j.1
  | .y, .y => True
  | _, _ => False

lemma orientDkReach_def (k : ℕ) (a b : TkVert k) :
    orientDkReach k a b =
      match a, b with
      | .u i₁, .u i₂ => i₁ = i₂
      | .u _, .w _ => True
      | .u _, .x _ => True
      | .w j₁, .w j₂ => j₁.1 ≤ j₂.1
      | .w j, .x _ => j.1 ≤ 1
      | .x r₁, .x r₂ => r₁.1 ≤ r₂.1
      | .y, .w j => 2 ≤ j.1
      | .y, .y => True
      | _, _ => False := rfl

instance instDecidableRelOrientDkReach (k : ℕ) : DecidableRel (orientDkReach k) := fun a b ↦ by
  cases a <;> cases b <;> unfold orientDkReach <;> infer_instance

/-- Characterization of directed reachability in `orientDk k` for $k \ge 3$. -/
theorem orientDk_reflTransGen_iff {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    ReflTransGen (orientDk k).Adj a b ↔ orientDkReach k a b := by
  have hw : ∀ {j₁ j₂ : Fin k}, j₁.1 ≤ j₂.1 → ReflTransGen (orientDk k).Adj (.w j₁) (.w j₂) :=
    reflTransGen_spine_le fun _ _ h ↦ h
  have hx : ∀ {r₁ r₂ : Fin 5}, r₁.1 ≤ r₂.1 → ReflTransGen (orientDk k).Adj (.x r₁) (.x r₂) :=
    reflTransGen_x_fwd_le fun _ _ h ↦ h
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => cases a <;> simp [orientDkReach]
    | @tail b' c _ hbc ih =>
      rcases b' with i | j | r | _ <;> rcases c with i' | j' | r' | _ <;>
        simp only [orientDk_adj, orientDkAdj_def] at hbc
      · cases a <;> simp_all [orientDkReach]
      · cases a <;> simp_all [orientDkReach] <;> omega
      · cases a <;> simp_all [orientDkReach]
      · cases a <;> simp_all [orientDkReach]; omega
      · cases a <;> simp_all [orientDkReach]
  · rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _ <;>
      simp only [orientDkReach] at h
    · subst h; exact .refl
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkAdj_def])
        (hw (Nat.zero_le _))
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkAdj_def])
        ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨1, by omega⟩) (by simp)).trans
          (ReflTransGen.head (b := .x 0) (by simp [orientDkAdj_def]) (hx (Nat.zero_le _))))
    · exact hw h
    · exact (hw (j₂ := ⟨1, by omega⟩) h).trans
        (ReflTransGen.head (b := .x 0) (by simp [orientDkAdj_def]) (hx (Nat.zero_le _)))
    · exact hx h
    · exact ReflTransGen.head (b := .w ⟨2, by omega⟩) (by simp [orientDkAdj_def]) (hw h)
    · exact .refl

/-- Exact directed distance formula in `orientDk k` for $k \ge 3$. -/
theorem orientDk_dist_eq {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    (orientDk k).dist a b = if orientDkReach k a b then (treeTk k).dist a b else 0 := by
  by_cases h : orientDkReach k a b
  · simp only [h, ↓reduceIte]
    exact (orientDk_isOrientationOf k).dist_eq_dist_of_reflTransGen (treeTk_isTree hk)
      ((orientDk_reflTransGen_iff hk a b).mpr h)
  · simp only [h, ↓reduceIte]
    exact Digraph.dist_eq_zero_of_not_reflTransGen
      (fun hr ↦ h ((orientDk_reflTransGen_iff hk a b).mp hr))

/-- Sum of directed distances out of `y` in `orientDk k`:
$\sum_v d_{D_k}(y_1, v) = \frac{1}{2} k^2 - \frac{3}{2} k + 1$. -/
theorem sum_dist_orientDk_from_y {k : ℕ} (hk : 3 ≤ k) :
    2 * (∑ v : TkVert k, (orientDk k).dist .y v) + 3 * k = k ^ 2 + 2 := by
  rw [sum_tkVert]
  simp only [orientDk_dist_eq hk, orientDkReach, ↓reduceIte, Finset.sum_const_zero, zero_add,
    add_zero, SimpleGraph.dist_self]
  have hwy : ∀ j : Fin k,
      (if 2 ≤ j.1 then (treeTk k).dist .y (.w j) else 0) =
        if 2 ≤ j.1 then j.1 - 1 else 0 := fun j ↦ by
    rw [SimpleGraph.dist_comm, treeTk_dist_w_y hk]; unfold natDist; split_ifs <;> omega
  simp_rw [hwy]
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    fun j _ ↦ (by split_ifs <;> omega :
      (if 2 ≤ j.1 then j.1 - 1 else 0) + 1 = j.1 + if j.1 = 0 then 1 else 0)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fin_ite_eq (by omega : 0 < k)] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  linarith [two_mul_sum_fin_val k]

/-- **Equation `eq:value-of-W(Dk)`** (`main.tex` lines 408–410): for $k \ge 3$ divisible by $3$,
$W(D_k) = \frac{1}{18} k^4 + \frac{2}{9} k^3 + \frac{59}{18} k^2 - \frac{5}{3} k + 56$. -/
theorem wienerIndex_orientDk {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    18 * (orientDk k).wienerIndex + 30 * k =
      k ^ 4 + 4 * k ^ 3 + 59 * k ^ 2 + 1008 := by
  have hw : (orientDk k).wienerIndex =
      (∑ i : Fin (k ^ 2 / 9), ∑ v : TkVert k, (orientDk k).dist (.u i) v) +
        (∑ j : Fin k, ∑ v : TkVert k, (orientDk k).dist (.w j) v) +
        (∑ r : Fin 5, ∑ v : TkVert k, (orientDk k).dist (.x r) v) +
        (∑ v : TkVert k, (orientDk k).dist .y v) := by
    rw [Digraph.wienerIndex_def, sum_tkVert]
  have hu : (∑ i : Fin (k ^ 2 / 9), ∑ v : TkVert k, (orientDk k).dist (.u i) v) =
      (k ^ 2 / 9) * (∑ j : Fin k, (j.1 + 1)) + 25 * (k ^ 2 / 9) := by
    have hrow : ∀ i : Fin (k ^ 2 / 9),
        (∑ v : TkVert k, (orientDk k).dist (.u i) v) = (∑ j : Fin k, (j.1 + 1)) + 25 := fun i ↦ by
      rw [sum_tkVert]
      simp only [orientDk_dist_eq hk, orientDkReach, ↓reduceIte, treeTk_dist_u_u hk,
        treeTk_dist_u_w hk, treeTk_dist_u_x hk, add_zero]
      have hu0 : (∑ i₂ : Fin (k ^ 2 / 9), if i = i₂ then (if i = i₂ then 0 else 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i₂ _ ↦ by split_ifs <;> rfl
      have hx5 : (∑ r : Fin 5, (r.1 + 3)) = 25 := by decide
      rw [hu0, hx5, zero_add]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hW : (∑ j : Fin k, ∑ v : TkVert k, (orientDk k).dist (.w j) v) =
      (∑ j₁ : Fin k, ∑ j₂ : Fin k, if j₁.1 ≤ j₂.1 then j₂.1 - j₁.1 else 0) + 35 := by
    have hrow : ∀ j₁ : Fin k,
        (∑ v : TkVert k, (orientDk k).dist (.w j₁) v) =
          (∑ j₂ : Fin k, if j₁.1 ≤ j₂.1 then j₂.1 - j₁.1 else 0) +
            (20 * (if j₁.1 = 0 then 1 else 0) + 15 * (if j₁.1 = 1 then 1 else 0)) := fun j₁ ↦ by
      rw [sum_tkVert]
      simp only [orientDk_dist_eq hk, orientDkReach, ↓reduceIte, Finset.sum_const_zero, zero_add,
        add_zero, treeTk_dist_w_w hk, treeTk_dist_w_x hk]
      congr 1
      · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_; unfold natDist; split_ifs <;> omega
      · rw [Fin.sum_univ_five]; unfold natDist; split_ifs <;> simp <;> omega
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_fin_ite_eq (by omega : 0 < k), sum_fin_ite_eq (by omega : 1 < k)]
    omega
  have hx : (∑ r : Fin 5, ∑ v : TkVert k, (orientDk k).dist (.x r) v) = 20 := by
    have hrow : ∀ r₁ : Fin 5,
        (∑ v : TkVert k, (orientDk k).dist (.x r₁) v) =
          ∑ r₂ : Fin 5, if r₁.1 ≤ r₂.1 then natDist r₁.1 r₂.1 else 0 := fun r₁ ↦ by
      rw [sum_tkVert]; simp [orientDk_dist_eq hk, orientDkReach, treeTk_dist_x_x hk]
    simp_rw [hrow]; decide
  rw [hw, hu, hW, hx]
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    have h9 : (3 * q) ^ 2 = q ^ 2 * 9 := by ring
    rw [h9, Nat.mul_div_cancel _ (by positivity)]
  rw [hm]
  have hs_val := two_mul_sum_fin_val_succ (3 * q)
  have hs_ww := six_mul_sum_fin_sub_le (3 * q)
  have hs_yw := sum_dist_orientDk_from_y hk
  nlinarith

/-! #### Exact $W^{\max}(D_k')$ via comparison with $T_k$ -/

private lemma partialDkPrime_not_reflTransGen_to_u {k : ℕ} {a : TkVert k} {i : Fin (k ^ 2 / 9)}
    (hne : a ≠ .u i) : ¬ ReflTransGen (partialDkPrime k).toDigraph.Adj a (.u i) := by
  intro h
  cases h with
  | refl => exact hne rfl
  | @tail b _ _ hbu =>
    rw [MixedGraph.toDigraph_adj, partialDkPrime_digon_adj, partialDkPrime_arc] at hbu
    cases b <;> simp [partialDkPrimeDigonRel_def, partialDkPrimeArc_def] at hbu

private lemma partialOrientation_dist_eq_tree_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {X : MixedGraph V} (hX : X.IsPartialOrientationOf (MixedGraph.ofSimpleGraph T)) {a b : V}
    (hab : ReflTransGen X.toDigraph.Adj a b) :
    X.dist a b = T.dist a b := by
  have hle := (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT hX (.refl X) a b).2
  have hXT : ∀ ⦃z₁ z₂ : V⦄, X.toDigraph.Adj z₁ z₂ → T.Adj z₁ z₂ := fun z₁ z₂ hz ↦ by
    have hne : z₁ ≠ z₂ := fun h ↦ X.isLoopless_toDigraph z₂ (h ▸ hz)
    have hu : X.underlyingGraph.Adj z₁ z₂ := by
      rw [← X.toSimpleGraphInclusive_toDigraph]; exact ⟨hne, .inl hz⟩
    have hEq := hX.underlyingGraph_eq
    rw [MixedGraph.underlyingGraph_ofSimpleGraph] at hEq; exact hEq ▸ hu
  have hed : X.toDigraph.edist a b ≠ ⊤ := Digraph.edist_ne_top_iff_reflTransGen.mpr hab
  have hcast : (X.dist a b : ℕ∞) = X.toDigraph.edist a b := by
    rw [MixedGraph.dist_def, Digraph.dist_def, ENat.natCast_toNat hed]
  obtain ⟨p, _, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hcast.symm
  have hw_walk : ∀ {c d : V} (q : TauCeti.ArrowWalk X.toDigraph.AdjHom c d),
      ∃ p' : T.Walk c d, p'.length = q.length := by
    intro c d q; induction q with
    | nil => exact ⟨.nil, rfl⟩
    | @cons _ _ r e ih =>
      obtain ⟨p', hp'⟩ := ih
      exact ⟨p'.concat (hXT e.down), by rw [SimpleGraph.Walk.length_concat, hp']; rfl⟩
  obtain ⟨p', hp'⟩ := hw_walk p
  exact le_antisymm hle ((SimpleGraph.dist_le p').trans_eq (hp'.trans hlen))

private lemma partialDkPrime_max_dist_eq {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    max ((partialDkPrime k).dist a b) ((partialDkPrime k).dist b a) +
      (match a, b with
        | .u i₁, .u i₂ => if i₁ = i₂ then 0 else 2
        | _, _ => 0) =
      (treeTk k).dist a b := by
  have hT := treeTk_isTree hk
  have hP := partialDkPrime_isPartialOrientationOf k
  have hreach_eq : ∀ {c d : TkVert k},
      ReflTransGen (partialDkPrime k).toDigraph.Adj c d ∨
        ReflTransGen (partialDkPrime k).toDigraph.Adj d c →
      max ((partialDkPrime k).dist c d) ((partialDkPrime k).dist d c) = (treeTk k).dist c d := by
    intro c d hcd
    have hle1 := (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT hP (.refl _) c d).2
    have hle2 := ((MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT hP (.refl _) d c).2)
      |>.trans_eq SimpleGraph.dist_comm
    rcases hcd with h1 | h2
    · rw [partialOrientation_dist_eq_tree_dist hT hP h1]; exact max_eq_left hle2
    · rw [partialOrientation_dist_eq_tree_dist hT hP h2, SimpleGraph.dist_comm (u := d) (v := c)]
      exact max_eq_right hle1
  have hw : ∀ {j₁ j₂ : Fin k}, j₁.1 ≤ j₂.1 →
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.w j₁) (.w j₂) :=
    reflTransGen_spine_le fun _ _ h ↦ .inr h
  have hxf : ∀ {r₁ r₂ : Fin 5}, r₁.1 ≤ r₂.1 →
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.x r₁) (.x r₂) :=
    reflTransGen_x_fwd_le fun _ _ h ↦ .inl (by
      simp [partialDkPrime_digon_adj, partialDkPrimeDigonRel_def, Fin.ext_iff]; omega)
  have hxb : ∀ {r₁ r₂ : Fin 5}, r₂.1 ≤ r₁.1 →
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.x r₁) (.x r₂) :=
    reflTransGen_x_bwd_ge fun _ _ h ↦ .inl (by
      simp [partialDkPrime_digon_adj, partialDkPrimeDigonRel_def, Fin.ext_iff]; omega)
  have hu_w0 : ∀ i : Fin (k ^ 2 / 9),
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.u i) (.w ⟨0, by omega⟩) := fun _ ↦
    .single (.inr (by simp [partialDkPrimeArc_def]))
  have hw1_xr : ∀ r : Fin 5,
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.w ⟨1, by omega⟩) (.x r) := fun r ↦
    ReflTransGen.head (b := .x 0) (.inl (by simp [partialDkPrimeDigonRel_def]))
      (hxf (Nat.zero_le _))
  have hxr_w1 : ∀ r : Fin 5,
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.x r) (.w ⟨1, by omega⟩) := fun r ↦
    (hxb (r₂ := 0) (Nat.zero_le _)).tail (.inl (by simp [partialDkPrimeDigonRel_def]))
  have hw2_y : ReflTransGen (partialDkPrime k).toDigraph.Adj (.w ⟨2, by omega⟩) .y :=
    .single (.inl (by simp [partialDkPrimeDigonRel_def]))
  have hy_w2 : ReflTransGen (partialDkPrime k).toDigraph.Adj .y (.w ⟨2, by omega⟩) :=
    .single (.inl (by simp [partialDkPrimeDigonRel_def]))
  rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _
  · rcases eq_or_ne i₁ i₂ with rfl | hne
    · simp
    · have h1 := MixedGraph.dist_eq_zero_of_not_reflTransGen
        (partialDkPrime_not_reflTransGen_to_u (a := .u i₁) (i := i₂) (by simp [hne]))
      have h2 := MixedGraph.dist_eq_zero_of_not_reflTransGen
        (partialDkPrime_not_reflTransGen_to_u (a := .u i₂) (i := i₁) (by simp [hne.symm]))
      simp [h1, h2, hne, treeTk_dist_u_u hk]
  · simp only [add_zero]; exact hreach_eq (.inl ((hu_w0 i₁).trans (hw (Nat.zero_le _))))
  · simp only [add_zero]
    exact hreach_eq (.inl ((hu_w0 i₁).trans
      ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨1, by omega⟩) (by simp)).trans (hw1_xr r₂))))
  · simp only [add_zero]
    exact hreach_eq (.inl ((hu_w0 i₁).trans
      ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans hw2_y)))
  · simp only [add_zero]; exact hreach_eq (.inr ((hu_w0 i₂).trans (hw (Nat.zero_le _))))
  · simp only [add_zero]
    exact (le_total j₁.1 j₂.1).elim (fun h ↦ hreach_eq (.inl (hw h)))
      (fun h ↦ hreach_eq (.inr (hw h)))
  · simp only [add_zero]
    exact (le_total j₁.1 1).elim
      (fun h ↦ hreach_eq (.inl ((hw (j₂ := ⟨1, by omega⟩) h).trans (hw1_xr r₂))))
      (fun h ↦ hreach_eq (.inr ((hxr_w1 r₂).trans (hw (j₁ := ⟨1, by omega⟩) h))))
  · simp only [add_zero]
    exact (le_total j₁.1 2).elim
      (fun h ↦ hreach_eq (.inl ((hw (j₂ := ⟨2, by omega⟩) h).trans hw2_y)))
      (fun h ↦ hreach_eq (.inr (hy_w2.trans (hw (j₁ := ⟨2, by omega⟩) h))))
  · simp only [add_zero]
    exact hreach_eq (.inr ((hu_w0 i₂).trans
      ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨1, by omega⟩) (by simp)).trans (hw1_xr r₁))))
  · simp only [add_zero]
    exact (le_total j₂.1 1).elim
      (fun h ↦ hreach_eq (.inr ((hw (j₂ := ⟨1, by omega⟩) h).trans (hw1_xr r₁))))
      (fun h ↦ hreach_eq (.inl ((hxr_w1 r₁).trans (hw (j₁ := ⟨1, by omega⟩) h))))
  · simp only [add_zero]
    exact (le_total r₁.1 r₂.1).elim (fun h ↦ hreach_eq (.inl (hxf h)))
      (fun h ↦ hreach_eq (.inr (hxf h)))
  · simp only [add_zero]
    exact hreach_eq (.inl ((hxr_w1 r₁).trans
      ((hw (j₁ := ⟨1, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans hw2_y)))
  · simp only [add_zero]
    exact hreach_eq (.inr ((hu_w0 i₂).trans
      ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans hw2_y)))
  · simp only [add_zero]
    exact (le_total j₂.1 2).elim
      (fun h ↦ hreach_eq (.inr ((hw (j₂ := ⟨2, by omega⟩) h).trans hw2_y)))
      (fun h ↦ hreach_eq (.inl (hy_w2.trans (hw (j₁ := ⟨2, by omega⟩) h))))
  · simp only [add_zero]
    exact hreach_eq (.inr ((hxr_w1 r₂).trans
      ((hw (j₁ := ⟨1, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans hw2_y)))
  · simp

/-- Exact directed distance in `partialDkPrime k` from `u i` to `x r` ($k \ge 3$). -/
theorem partialDkPrime_dist_u_x {k : ℕ} (hk : 3 ≤ k) (i : Fin (k ^ 2 / 9)) (r : Fin 5) :
    (partialDkPrime k).dist (.u i) (.x r) = r.1 + 3 := by
  have h0 : (partialDkPrime k).dist (.x r) (.u i) = 0 :=
    MixedGraph.dist_eq_zero_of_not_reflTransGen (partialDkPrime_not_reflTransGen_to_u (by simp))
  have hmax := partialDkPrime_max_dist_eq hk (.u i) (.x r)
  rw [h0, max_eq_left (Nat.zero_le _), add_zero, treeTk_dist_u_x hk] at hmax; exact hmax

/-- Exact directed distance in `partialDkPrime k` from `x r` to `u i` is `0`. -/
theorem partialDkPrime_dist_x_u (k : ℕ) (r : Fin 5) (i : Fin (k ^ 2 / 9)) :
    (partialDkPrime k).dist (.x r) (.u i) = 0 :=
  MixedGraph.dist_eq_zero_of_not_reflTransGen (partialDkPrime_not_reflTransGen_to_u (by simp))

/-- **Exact $W^{\max}(D_k')$** (`main.tex` line 466): for $k \ge 3$ divisible by $3$,
$W^{\max}(D_k') = \frac{1}{18} k^4 + \frac{2}{9} k^3 + \frac{56}{9} k^2 + \frac{35}{6} k + 61$. -/
theorem wienerMax_partialDkPrime {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    18 * wienerMax (partialDkPrime k) =
      k ^ 4 + 4 * k ^ 3 + 112 * k ^ 2 + 105 * k + 1098 := by
  have hsum : 2 * wienerMax (partialDkPrime k) +
      (∑ i₁ : Fin (k ^ 2 / 9), ∑ i₂ : Fin (k ^ 2 / 9), if i₁ = i₂ then 0 else 2) =
      2 * (treeTk k).wienerIndex := by
    rw [two_mul_wienerMax, (treeTk k).two_mul_wienerIndex]
    simp_rw [SimpleGraph.transmission_def]
    have hall : (∑ a : TkVert k, ∑ b : TkVert k, (treeTk k).dist a b) =
        (∑ a : TkVert k, ∑ b : TkVert k,
          max ((partialDkPrime k).dist a b) ((partialDkPrime k).dist b a)) +
        ∑ a : TkVert k, ∑ b : TkVert k,
          (match a, b with | .u i₁, .u i₂ => if i₁ = i₂ then 0 else 2 | _, _ => 0) := by
      simp_rw [← partialDkPrime_max_dist_eq hk, Finset.sum_add_distrib]
    rw [hall]; congr 1; rw [sum_tkVert]; simp_rw [sum_tkVert]; simp
  have huu := sum_off_diag_two (k ^ 2 / 9)
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    have h9 : (3 * q) ^ 2 = q ^ 2 * 9 := by ring
    rw [h9, Nat.mul_div_cancel _ (by positivity)]
  let suu := ∑ i₁ : Fin ((3 * q) ^ 2 / 9), ∑ i₂ : Fin ((3 * q) ^ 2 / 9), if i₁ = i₂ then 0 else 2
  change 2 * wienerMax (partialDkPrime (3 * q)) + suu = 2 * (treeTk (3 * q)).wienerIndex at hsum
  change suu + 2 * ((3 * q) ^ 2 / 9) = 2 * ((3 * q) ^ 2 / 9) ^ 2 at huu
  rw [hm] at huu
  have hT := wienerIndex_treeTk hk ⟨q, rfl⟩
  nlinarith

/-! #### Reachability and Wiener Index of $D_k'''$ -/

/-- Exact directed reachability relation in $D_k'''$ ($k \ge 3$). -/
def orientDkTriplePrimeReach (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u i₁, .u i₂ => i₁ = i₂
  | .u _, .w _ => True
  | .u _, .x _ => True
  | .u _, .y => True
  | .w j₁, .w j₂ => j₁.1 ≤ j₂.1
  | .w j, .x _ => j.1 ≤ 1
  | .w j, .y => j.1 ≤ 2
  | .x r₁, .x r₂ => r₁.1 ≤ r₂.1
  | .y, .y => True
  | _, _ => False

lemma orientDkTriplePrimeReach_def (k : ℕ) (a b : TkVert k) :
    orientDkTriplePrimeReach k a b =
      match a, b with
      | .u i₁, .u i₂ => i₁ = i₂
      | .u _, .w _ => True
      | .u _, .x _ => True
      | .u _, .y => True
      | .w j₁, .w j₂ => j₁.1 ≤ j₂.1
      | .w j, .x _ => j.1 ≤ 1
      | .w j, .y => j.1 ≤ 2
      | .x r₁, .x r₂ => r₁.1 ≤ r₂.1
      | .y, .y => True
      | _, _ => False := rfl

instance instDecidableRelOrientDkTriplePrimeReach (k : ℕ) :
    DecidableRel (orientDkTriplePrimeReach k) := fun a b ↦ by
  cases a <;> cases b <;> unfold orientDkTriplePrimeReach <;> infer_instance

/-- Characterization of directed reachability in `orientDkTriplePrime k` for $k \ge 3$. -/
theorem orientDkTriplePrime_reflTransGen_iff {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    ReflTransGen (orientDkTriplePrime k).Adj a b ↔ orientDkTriplePrimeReach k a b := by
  have hw : ∀ {j₁ j₂ : Fin k}, j₁.1 ≤ j₂.1 →
      ReflTransGen (orientDkTriplePrime k).Adj (.w j₁) (.w j₂) :=
    reflTransGen_spine_le fun _ _ h ↦ h
  have hx : ∀ {r₁ r₂ : Fin 5}, r₁.1 ≤ r₂.1 →
      ReflTransGen (orientDkTriplePrime k).Adj (.x r₁) (.x r₂) :=
    reflTransGen_x_fwd_le fun _ _ h ↦ h
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => cases a <;> simp [orientDkTriplePrimeReach]
    | @tail b' c _ hbc ih =>
      rcases b' with i | j | r | _ <;> rcases c with i' | j' | r' | _ <;>
        simp only [orientDkTriplePrime_adj, orientDkTriplePrimeAdj_def] at hbc
      · cases a <;> simp_all [orientDkTriplePrimeReach]
      · cases a <;> simp_all [orientDkTriplePrimeReach]; omega
      · cases a <;> simp_all [orientDkTriplePrimeReach]
      · cases a <;> simp_all [orientDkTriplePrimeReach]
      · cases a <;> simp_all [orientDkTriplePrimeReach]; omega
  · rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _ <;>
      simp only [orientDkTriplePrimeReach] at h
    · subst h; exact .refl
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkTriplePrimeAdj_def])
        (hw (Nat.zero_le _))
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkTriplePrimeAdj_def])
        ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨1, by omega⟩) (by simp)).trans
          (ReflTransGen.head (b := .x 0) (by simp [orientDkTriplePrimeAdj_def])
            (hx (Nat.zero_le _))))
    · exact ReflTransGen.head (b := .w ⟨0, by omega⟩) (by simp [orientDkTriplePrimeAdj_def])
        ((hw (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2, by omega⟩) (by simp)).trans
          (.single (by simp [orientDkTriplePrimeAdj_def])))
    · exact hw h
    · exact (hw (j₂ := ⟨1, by omega⟩) h).trans
        (ReflTransGen.head (b := .x 0) (by simp [orientDkTriplePrimeAdj_def])
          (hx (Nat.zero_le _)))
    · exact (hw (j₂ := ⟨2, by omega⟩) h).trans (.single (by simp [orientDkTriplePrimeAdj_def]))
    · exact hx h
    · exact .refl

/-- Exact directed distance formula in `orientDkTriplePrime k` for $k \ge 3$. -/
theorem orientDkTriplePrime_dist_eq {k : ℕ} (hk : 3 ≤ k) (a b : TkVert k) :
    (orientDkTriplePrime k).dist a b =
      if orientDkTriplePrimeReach k a b then (treeTk k).dist a b else 0 := by
  by_cases h : orientDkTriplePrimeReach k a b
  · simp only [h, ↓reduceIte]
    exact (orientDkTriplePrime_isOrientationOf k).dist_eq_dist_of_reflTransGen (treeTk_isTree hk)
      ((orientDkTriplePrime_reflTransGen_iff hk a b).mpr h)
  · simp only [h, ↓reduceIte]
    exact Digraph.dist_eq_zero_of_not_reflTransGen
      (fun hr ↦ h ((orientDkTriplePrime_reflTransGen_iff hk a b).mp hr))

/-- Agreement of directed distances on $V(T_k) \setminus \{y_1\}$ (`main.tex` lines 489–490). -/
theorem orientDk_dist_eq_orientDkTriplePrime_of_ne_y {k : ℕ} (hk : 3 ≤ k) {a b : TkVert k}
    (ha : a ≠ .y) (hb : b ≠ .y) :
    (orientDk k).dist a b = (orientDkTriplePrime k).dist a b := by
  rw [orientDk_dist_eq hk, orientDkTriplePrime_dist_eq hk]
  rcases a with i₁ | j₁ | r₁ | _ <;> rcases b with i₂ | j₂ | r₂ | _ <;>
    first | exact absurd rfl ha | exact absurd rfl hb | rfl

/-- Sum of directed distances into `y` in `orientDkTriplePrime k`:
$\sum_v d_{D_k'''}(v, y_1) = 4 (k^2 / 9) + 6$. -/
theorem sum_dist_orientDkTriplePrime_to_y {k : ℕ} (hk : 3 ≤ k) :
    (∑ v : TkVert k, (orientDkTriplePrime k).dist v .y) = 4 * (k ^ 2 / 9) + 6 := by
  rw [sum_tkVert]
  simp only [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach, ↓reduceIte,
    treeTk_dist_u_y hk, treeTk_dist_w_y hk, Finset.sum_const_zero, SimpleGraph.dist_self, add_zero]
  have hu : (∑ _i : Fin (k ^ 2 / 9), (4 : ℕ)) = 4 * (k ^ 2 / 9) := by simp [mul_comm]
  have hw : (∑ j : Fin k, if j.1 ≤ 2 then natDist j.1 2 + 1 else 0) = 6 := by
    have hpt : ∀ j : Fin k, (if j.1 ≤ 2 then natDist j.1 2 + 1 else 0) =
        3 * (if j.1 = 0 then 1 else 0) + 2 * (if j.1 = 1 then 1 else 0) +
          1 * (if j.1 = 2 then 1 else 0) := fun _ ↦ by unfold natDist; split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_ite_eq (by omega : 0 < k),
      sum_fin_ite_eq (by omega : 1 < k), sum_fin_ite_eq (by omega : 2 < k)]; omega
  rw [hu, hw]

/-- **Sharp Claim 5 difference identity** (`main.tex` lines 491–497): for $k \ge 3$ divisible by
$3$, $18 W(D_k) + 90 + 27 k = 18 W(D_k''') + k^2$. -/
theorem wienerIndex_orientDk_diff_triplePrime {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    18 * (orientDk k).wienerIndex + 90 + 27 * k =
      18 * (orientDkTriplePrime k).wienerIndex + k ^ 2 := by
  let nonY (D : Digraph (TkVert k)) : ℕ :=
    ∑ a ∈ Finset.univ.filter (· ≠ .y), ∑ b ∈ Finset.univ.filter (· ≠ .y), D.dist a b
  have hsplit : ∀ D : Digraph (TkVert k),
      D.wienerIndex = nonY D + (∑ v : TkVert k, D.dist .y v) + (∑ v : TkVert k, D.dist v .y) := by
    intro D; simp only [nonY, Finset.sum_filter]
    rw [Digraph.wienerIndex_def, sum_tkVert]; simp_rw [sum_tkVert]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, not_true_eq_false,
      add_zero, D.dist_self .y, Finset.sum_add_distrib]; omega
  have hcore_eq : nonY (orientDk k) = nonY (orientDkTriplePrime k) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
      orientDk_dist_eq_orientDkTriplePrime_of_ne_y hk
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have h1_to_y : (∑ v : TkVert k, (orientDk k).dist v .y) = 0 := by
    rw [sum_tkVert]; simp [orientDk_dist_eq hk, orientDkReach]
  have h3_from_y : (∑ v : TkVert k, (orientDkTriplePrime k).dist .y v) = 0 := by
    rw [sum_tkVert]; simp [orientDkTriplePrime_dist_eq hk, orientDkTriplePrimeReach]
  have hw1 := hsplit (orientDk k); have hw3 := hsplit (orientDkTriplePrime k)
  rw [hcore_eq, h1_to_y, add_zero] at hw1
  rw [h3_from_y, add_zero, sum_dist_orientDkTriplePrime_to_y hk] at hw3
  have hy1 := sum_dist_orientDk_from_y hk
  obtain ⟨q, rfl⟩ := hdvd
  have hm : 4 * ((3 * q) ^ 2 / 9) = 4 * q ^ 2 := by
    rw [show (3 * q) ^ 2 = q ^ 2 * 9 by ring, Nat.mul_div_cancel _ (by positivity)]
  nlinarith

/-- **Exact Wiener index of $D_k'''$**: for $k \ge 3$ divisible by $3$,
$18 W(D_k''') + 3 k = k^4 + 4 k^3 + 58 k^2 + 1098$. -/
theorem wienerIndex_orientDkTriplePrime {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    18 * (orientDkTriplePrime k).wienerIndex + 3 * k =
      k ^ 4 + 4 * k ^ 3 + 58 * k ^ 2 + 1098 := by
  have h1 := wienerIndex_orientDk hk hdvd; have h2 := wienerIndex_orientDk_diff_triplePrime hk hdvd
  omega

/-- For $k \ge 33$ divisible by $3$, $W(D_k''') < W(D_k)$ (`main.tex` line 498). -/
theorem wienerIndex_orientDkTriplePrime_lt_orientDk {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k) :
    (orientDkTriplePrime k).wienerIndex < (orientDk k).wienerIndex := by
  have hdiff := wienerIndex_orientDk_diff_triplePrime (by omega) hdvd; nlinarith

/-! ### 6. Absence of Core Vertex, Zig-Zag Property, and Asymmetry of $D_k$ -/

/-- For every $k \ge 3$, $D_k$ has no core vertex (`main.tex` lines 319–320, 502–504). -/
theorem orientDk_not_hasCoreVertex {k : ℕ} (hk : 3 ≤ k) : ¬ (orientDk k).HasCoreVertex := by
  rintro ⟨v, hv⟩; rcases v with i | j | r | _
  · have hy := hv .y; rw [orientDk_reflTransGen_iff hk, orientDk_reflTransGen_iff hk] at hy
    simp [orientDkReach] at hy
  · rcases le_or_gt j.1 1 with hj | hj
    · have hy := hv .y; rw [orientDk_reflTransGen_iff hk, orientDk_reflTransGen_iff hk] at hy
      simp only [orientDkReach, or_false] at hy; omega
    · have hx := hv (.x 0); rw [orientDk_reflTransGen_iff hk, orientDk_reflTransGen_iff hk] at hx
      simp only [orientDkReach, false_or] at hx; omega
  · have hy := hv .y; rw [orientDk_reflTransGen_iff hk, orientDk_reflTransGen_iff hk] at hy
    simp [orientDkReach] at hy
  · have hx := hv (.x 0); rw [orientDk_reflTransGen_iff hk, orientDk_reflTransGen_iff hk] at hx
    simp [orientDkReach] at hx

/-- For every $k \ge 3$, $D_k$ is a zig-zag orientation of $T_k$ (`main.tex` lines 319–320). -/
theorem orientDk_isZigZag {k : ℕ} (hk : 3 ≤ k) : (orientDk k).IsZigZag (treeTk k) :=
  not_not.mp (((orientDk_isOrientationOf k).hasCoreVertex_iff_not_isZigZag
    (treeTk_isTree hk)).not.mp (orientDk_not_hasCoreVertex hk))

/-- For every $k \ge 3$, $D_k$ is distinct from its converse `(orientDk k).reverse`. -/
theorem orientDk_ne_reverse {k : ℕ} (hk : 3 ≤ k) : orientDk k ≠ (orientDk k).reverse := by
  intro h; have hadj : (orientDk k).Adj .y (.w ⟨2, by omega⟩) := by simp [orientDkAdj_def]
  rw [h, Digraph.reverse_adj] at hadj; simp [orientDkAdj_def] at hadj

end Papers.arxiv_2209_08946
