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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2 (`la:Hamilton-if-large-W`) and the $G^{a,b}$ Karp Reduction (`arXiv:2209.08946`)

Formalizes Section 3 (`\label{la:Hamilton-if-large-W}` and the polynomial-time many-one reduction
map from `Hamiltonian (a, b)-Path` to `Wiener-Orientation`) of Peter Dankelmann,
*On the Wiener Index of Orientations of Graphs* (`arXiv:2209.08946v1`, lines 508–674):

1. **Vertex Partition and Cut-Sum Decomposition on $G^{a,b}$**:
   - Disjoint vertex subsets `gabSetV n` ($V$), `gabSetA n` ($A = \{a_0, \dots, a_{n^3}\}$), and
     `gabSetB n` ($B = \{b_0, \dots, b_{n^3}\}$) of `GabVert n`, with cardinalities `n`,
     `n^3 + 1`, and `n^3 + 1` and union `Finset.univ`.
   - Exact 9-term cut-sum decomposition `wienerIndex_gab_eq_sum` of `D.wienerIndex`.
2. **Forward Direction of Lemma 2 (`main.tex` lines 593–603)**:
   - Explicit orientation `orientGabForward G a b f` orienting consecutive edges along an
     `(a, b)`-Hamiltonian enumeration `f` forward, non-consecutive chords of `G` backward,
     `a i → a 0 → v a`, and `v b → b 0 → b j`.
   - Exact cut distance sum `wienerBetween (orientGabForward G a b f) (gabSetA n) (gabSetB n) =
     wienerThresholdM n`, yielding `wienerThresholdM n ≤ D.wienerIndex`.
3. **Converse Direction and Full Lemma 2 (`main.tex` lines 605–650)**:
   - Cut-arc reachability and shortest-path distance bounds on $G^{a,b}$, showing that for `4 ≤ n`
     any orientation `D` with `D.dist (.v a) (.v b) ≤ n - 2` satisfies
     `D.wienerIndex < wienerThresholdM n`, whereas `D.dist (.v a) (.v b) = n - 1` yields a
     Hamiltonian `(a, b)`-path in `G`.
   - Equivalence `la_hamilton_iff_large_wiener` (`N₀ = 4`) and existential paper form
     `exists_nat_hasHamiltonianPathBetween_iff_large_wiener`.
4. **Canonical `Fin (2 * n ^ 3 + n + 2)` Graph and Karp Reduction Map (`main.tex` lines 657–673)**:
   - Arithmetic bijection `gabVertEquivFin n : GabVert n ≃ Fin (2 * n ^ 3 + n + 2)`, transported
     simple graph `graphGabFin G a b`, and index-level adjacency formula `graphGabFin_adj_iff`.
   - Constant instances `yesWienerInstance` and `noWienerInstance`, bounded-order Boolean solver
     `smallHamSTBool` for `n < 4`, total reduction `hamSTToWienerOrientation`, and exact language
     equivalence `hamSTToWienerOrientation_mem_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2209_08946

open Computability Finset Function Relation

/-! ### 1. Vertex Partition of $G^{a,b}$ and 9-Term Cut-Sum Decomposition -/

/-- Original-graph vertex subset $V = \{\mathsf{v}(u) \mid u \in \mathrm{Fin}\ n\}$ of $G^{a,b}$
(`main.tex` line 592). -/
def gabSetV (n : ℕ) : Finset (GabVert n) := Finset.univ.image GabVert.v

/-- Left star vertex subset $A = \{a_0, a_1, \dots, a_{n^3}\}$ of $G^{a,b}$ (`main.tex` line 591).
-/
def gabSetA (n : ℕ) : Finset (GabVert n) := Finset.univ.image GabVert.a

/-- Right star vertex subset $B = \{b_0, b_1, \dots, b_{n^3}\}$ of $G^{a,b}$ (`main.tex` line 592).
-/
def gabSetB (n : ℕ) : Finset (GabVert n) := Finset.univ.image GabVert.b

lemma gabSetV_def (n : ℕ) : gabSetV n = Finset.univ.image GabVert.v := rfl
lemma gabSetA_def (n : ℕ) : gabSetA n = Finset.univ.image GabVert.a := rfl
lemma gabSetB_def (n : ℕ) : gabSetB n = Finset.univ.image GabVert.b := rfl

private lemma gabVert_v_inj (n : ℕ) : Function.Injective (GabVert.v (n := n)) :=
  fun _ _ h ↦ by cases h; rfl
private lemma gabVert_a_inj (n : ℕ) : Function.Injective (GabVert.a (n := n)) :=
  fun _ _ h ↦ by cases h; rfl
private lemma gabVert_b_inj (n : ℕ) : Function.Injective (GabVert.b (n := n)) :=
  fun _ _ h ↦ by cases h; rfl

@[simp] theorem mem_gabSetV_iff {n : ℕ} {x : GabVert n} :
    x ∈ gabSetV n ↔ ∃ u, x = .v u := by simp [gabSetV, eq_comm]

@[simp] theorem mem_gabSetA_iff {n : ℕ} {x : GabVert n} :
    x ∈ gabSetA n ↔ ∃ i, x = .a i := by simp [gabSetA, eq_comm]

@[simp] theorem mem_gabSetB_iff {n : ℕ} {x : GabVert n} :
    x ∈ gabSetB n ↔ ∃ j, x = .b j := by simp [gabSetB, eq_comm]

@[simp] theorem card_gabSetV (n : ℕ) : (gabSetV n).card = n := by
  rw [gabSetV_def, Finset.card_image_of_injective _ (gabVert_v_inj n), Finset.card_fin]

@[simp] theorem card_gabSetA (n : ℕ) : (gabSetA n).card = n ^ 3 + 1 := by
  rw [gabSetA_def, Finset.card_image_of_injective _ (gabVert_a_inj n), Finset.card_fin]

@[simp] theorem card_gabSetB (n : ℕ) : (gabSetB n).card = n ^ 3 + 1 := by
  rw [gabSetB_def, Finset.card_image_of_injective _ (gabVert_b_inj n), Finset.card_fin]

theorem disjoint_gabSetV_gabSetA (n : ℕ) : Disjoint (gabSetV n) (gabSetA n) :=
  Finset.disjoint_left.mpr fun _ hx ha ↦ by
    obtain ⟨_, rfl⟩ := mem_gabSetV_iff.mp hx; obtain ⟨_, h⟩ := mem_gabSetA_iff.mp ha; cases h

theorem disjoint_gabSetV_gabSetB (n : ℕ) : Disjoint (gabSetV n) (gabSetB n) :=
  Finset.disjoint_left.mpr fun _ hx hb ↦ by
    obtain ⟨_, rfl⟩ := mem_gabSetV_iff.mp hx; obtain ⟨_, h⟩ := mem_gabSetB_iff.mp hb; cases h

theorem disjoint_gabSetA_gabSetB (n : ℕ) : Disjoint (gabSetA n) (gabSetB n) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦ by
    obtain ⟨_, rfl⟩ := mem_gabSetA_iff.mp ha; obtain ⟨_, h⟩ := mem_gabSetB_iff.mp hb; cases h

theorem gabSetV_union_gabSetA_union_gabSetB (n : ℕ) :
    gabSetV n ∪ gabSetA n ∪ gabSetB n = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_gabSetV_iff, mem_gabSetA_iff, mem_gabSetB_iff, Finset.mem_univ,
    iff_true]
  cases x with
  | v u => exact Or.inl (Or.inl ⟨u, rfl⟩)
  | a i => exact Or.inl (Or.inr ⟨i, rfl⟩)
  | b j => exact Or.inr ⟨j, rfl⟩

private lemma wienerBetween_union_left {V : Type*} [DecidableEq V] (D : Digraph V)
    {S₁ S₂ T : Finset V} (h : Disjoint S₁ S₂) :
    wienerBetween D (S₁ ∪ S₂) T = wienerBetween D S₁ T + wienerBetween D S₂ T := by
  simp only [wienerBetween_def, Finset.sum_union h]

private lemma wienerBetween_union_right {V : Type*} [DecidableEq V] (D : Digraph V)
    (S : Finset V) {T₁ T₂ : Finset V} (h : Disjoint T₁ T₂) :
    wienerBetween D S (T₁ ∪ T₂) = wienerBetween D S T₁ + wienerBetween D S T₂ := by
  simp only [wienerBetween_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_union h

/-- Exact 9-term partition of `D.wienerIndex` across `V = gabSetV n`, `A = gabSetA n`, and
`B = gabSetB n` on `GabVert n` (`main.tex` lines 521–525, 615–618). -/
theorem wienerIndex_gab_eq_sum {n : ℕ} (D : Digraph (GabVert n)) :
    D.wienerIndex =
      wienerWithin D (gabSetV n) + wienerWithin D (gabSetA n) + wienerWithin D (gabSetB n) +
      wienerBetween D (gabSetA n) (gabSetB n) + wienerBetween D (gabSetB n) (gabSetA n) +
      wienerBetween D (gabSetA n) (gabSetV n) + wienerBetween D (gabSetV n) (gabSetA n) +
      wienerBetween D (gabSetV n) (gabSetB n) + wienerBetween D (gabSetB n) (gabSetV n) := by
  have huniv : D.wienerIndex = wienerBetween D Finset.univ Finset.univ := rfl
  have hVA := disjoint_gabSetV_gabSetA n
  have hVAB : Disjoint (gabSetV n ∪ gabSetA n) (gabSetB n) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_gabSetV_gabSetB n, disjoint_gabSetA_gabSetB n⟩
  rw [huniv, ← gabSetV_union_gabSetA_union_gabSetB n, wienerBetween_union_left D hVAB,
    wienerBetween_union_left D hVA, wienerBetween_union_right D _ hVAB,
    wienerBetween_union_right D _ hVA, wienerBetween_union_right D _ hVAB,
    wienerBetween_union_right D _ hVA, wienerBetween_union_right D _ hVAB,
    wienerBetween_union_right D _ hVA]
  simp only [wienerWithin_def]; omega

theorem wienerBetween_gabSetA_gabSetB_le_wienerIndex {n : ℕ} (D : Digraph (GabVert n)) :
    wienerBetween D (gabSetA n) (gabSetB n) ≤ D.wienerIndex := by
  rw [wienerIndex_gab_eq_sum D]; omega

/-! ### 2. Forward Construction for Lemma 2 (`main.tex` lines 593–603) -/

private lemma edist_triangle4 {V : Type*} (D : Digraph V) (x y z w : V) :
    D.edist x w ≤ D.edist x y + D.edist y z + D.edist z w :=
  (D.edist_triangle x z w).trans (add_le_add (D.edist_triangle x y z) le_rfl)

/-- Arc relation of Dankelmann's forward orientation of $G^{a,b}$ associated with a vertex
enumeration `f : Fin n ≃ Fin n` (`main.tex` lines 595–600):
- consecutive edges `f k — f (k + 1)` of $G$ are oriented forward as `v (f k) → v (f (k + 1))`,
- all other edges `f k — f m` (`k + 1 < m`) of $G$ are oriented backward as `v (f m) → v (f k)`,
- star edges on $A$ are oriented `a i → a 0` (`1 ≤ i`) and `a 0 → v a`,
- star edges on $B$ are oriented `v b → b 0` and `b 0 → b j` (`1 ≤ j`). -/
def orientGabForwardAdj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n ≃ Fin n)
    (x y : GabVert n) : Prop :=
  match x, y with
  | .v u₁, .v u₂ =>
    G.Adj u₁ u₂ ∧ ((f.symm u₁).1 + 1 = (f.symm u₂).1 ∨ (f.symm u₂).1 + 1 < (f.symm u₁).1)
  | .a i₁, .a i₂ => 0 < i₁.1 ∧ i₂.1 = 0
  | .a i, .v u => i.1 = 0 ∧ u = a
  | .v u, .b j => u = b ∧ j.1 = 0
  | .b j₁, .b j₂ => j₁.1 = 0 ∧ 0 < j₂.1
  | _, _ => False

lemma orientGabForwardAdj_def {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n ≃ Fin n)
    (x y : GabVert n) :
    orientGabForwardAdj G a b f x y =
      match x, y with
      | .v u₁, .v u₂ =>
        G.Adj u₁ u₂ ∧ ((f.symm u₁).1 + 1 = (f.symm u₂).1 ∨ (f.symm u₂).1 + 1 < (f.symm u₁).1)
      | .a i₁, .a i₂ => 0 < i₁.1 ∧ i₂.1 = 0
      | .a i, .v u => i.1 = 0 ∧ u = a
      | .v u, .b j => u = b ∧ j.1 = 0
      | .b j₁, .b j₂ => j₁.1 = 0 ∧ 0 < j₂.1
      | _, _ => False := rfl

/-- Forward orientation $D$ of $G^{a,b}$ induced by a vertex bijection `f : Fin n ≃ Fin n`
(`main.tex` lines 595–600). -/
def orientGabForward {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n ≃ Fin n) :
    Digraph (GabVert n) where
  Adj := orientGabForwardAdj G a b f

lemma orientGabForward_def {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n ≃ Fin n) :
    orientGabForward G a b f = ⟨orientGabForwardAdj G a b f⟩ := rfl

@[simp] theorem orientGabForward_adj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n)
    (f : Fin n ≃ Fin n) (x y : GabVert n) :
    (orientGabForward G a b f).Adj x y ↔ orientGabForwardAdj G a b f x y := .rfl

/-- `orientGabForward G a b f` is a valid orientation of `graphGab G a b`. -/
theorem orientGabForward_isOrientationOf {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n)
    (f : Fin n ≃ Fin n) :
    (orientGabForward G a b f).IsOrientationOf (graphGab G a b) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun x y hxy hyx ↦ ?_, ?_⟩
  · rcases x with u₁ | i₁ | j₁ <;> rcases y with u₂ | i₂ | j₂ <;>
      simp only [orientGabForward_adj, orientGabForwardAdj] at hxy hyx <;> omega
  · ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientGabForward_adj,
      graphGab_adj]
    rcases x with u₁ | i₁ | j₁ <;> rcases y with u₂ | i₂ | j₂ <;>
      simp only [orientGabForwardAdj, graphGabAdj_def]
    · constructor
      · rintro ⟨_, ⟨hg, _⟩ | ⟨hg, _⟩⟩; exacts [hg, hg.symm]
      · intro hg
        have hne : u₁ ≠ u₂ := G.ne_of_adj hg
        have hne_idx : (f.symm u₁).1 ≠ (f.symm u₂).1 := fun heq ↦
          hne (f.symm.injective (Fin.ext heq))
        refine ⟨fun h ↦ by cases h; exact hne rfl, ?_⟩
        by_cases h1 : (f.symm u₁).1 + 1 = (f.symm u₂).1
        · exact Or.inl ⟨hg, Or.inl h1⟩
        · by_cases h2 : (f.symm u₂).1 + 1 < (f.symm u₁).1
          · exact Or.inl ⟨hg, Or.inr h2⟩
          · exact Or.inr ⟨hg.symm, by omega⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left False.elim,
        fun h ↦ ⟨(fun hc ↦ by cases hc), Or.inr h⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) False.elim,
        fun ⟨h1, h2⟩ ↦ ⟨(fun hc ↦ by cases hc), Or.inl ⟨h2, h1⟩⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.resolve_right False.elim,
        fun h ↦ ⟨(fun hc ↦ by cases hc), Or.inl h⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨fun hc ↦ by cases hc; omega, Or.inr ⟨h2, h1⟩⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨fun hc ↦ by cases hc; omega, Or.inl ⟨h2, h1⟩⟩)⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim False.elim False.elim, False.elim⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim False.elim (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩),
        fun ⟨h1, h2⟩ ↦ ⟨(fun hc ↦ by cases hc), Or.inr ⟨h2, h1⟩⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim False.elim False.elim, False.elim⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim Or.inl Or.inr, fun h ↦
        h.elim (fun ⟨h1, h2⟩ ↦ ⟨fun hc ↦ by cases hc; omega, Or.inl ⟨h1, h2⟩⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨fun hc ↦ by cases hc; omega, Or.inr ⟨h1, h2⟩⟩)⟩

private def gabPot {n : ℕ} (f : Fin n ≃ Fin n) : GabVert n → ℕ
  | .a i => if i.1 = 0 then 1 else 0
  | .v u => 2 + (f.symm u).1
  | .b j => if j.1 = 0 then n + 2 else n + 3

private lemma gabPot_step {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n} {f : Fin n ≃ Fin n}
    (hfa : f ⟨0, a.pos⟩ = a) (hfb : f ⟨n - 1, Nat.sub_lt a.pos Nat.zero_lt_one⟩ = b)
    {x y : GabVert n} (hadj : (orientGabForward G a b f).Adj x y) :
    gabPot f y ≤ gabPot f x + 1 := by
  have hsa : (f.symm a).1 = 0 :=
    congrArg Fin.val ((congrArg f.symm hfa).symm.trans (Equiv.symm_apply_apply f _))
  have hsb : (f.symm b).1 = n - 1 :=
    congrArg Fin.val ((congrArg f.symm hfb).symm.trans (Equiv.symm_apply_apply f _))
  have hpos : 0 < n := a.pos
  rcases x with u₁ | i₁ | j₁ <;> rcases y with u₂ | i₂ | j₂ <;>
    simp only [orientGabForward_adj, orientGabForwardAdj] at hadj
  · rcases hadj with ⟨_, h1 | h2⟩ <;> simp only [gabPot] <;> omega
  · rcases hadj with ⟨hu, hj0⟩; subst hu; simp only [gabPot, hj0, ↓reduceIte, hsb]; omega
  · rcases hadj with ⟨hi0, hu⟩; subst hu; simp only [gabPot, hi0, ↓reduceIte, hsa]; omega
  · rcases hadj with ⟨hi1, hi2⟩; simp only [gabPot, hi2, ↓reduceIte]; split_ifs <;> omega
  · rcases hadj with ⟨hj1, hj2⟩; simp only [gabPot, hj1, ↓reduceIte]; split_ifs <;> omega

private lemma gabPot_le_add_length {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {f : Fin n ≃ Fin n} (hfa : f ⟨0, a.pos⟩ = a)
    (hfb : f ⟨n - 1, Nat.sub_lt a.pos Nat.zero_lt_one⟩ = b)
    {x y : GabVert n} (p : TauCeti.ArrowWalk (orientGabForward G a b f).AdjHom x y) :
    gabPot f y ≤ gabPot f x + p.length := by
  induction p with
  | nil => simp
  | @cons _ w q e ih =>
    have hstep := gabPot_step hfa hfb e.down
    change gabPot f w ≤ gabPot f x + (TauCeti.ArrowWalk.length q + 1); omega

private lemma sub_gabPot_le_edist {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {f : Fin n ≃ Fin n} (hfa : f ⟨0, a.pos⟩ = a)
    (hfb : f ⟨n - 1, Nat.sub_lt a.pos Nat.zero_lt_one⟩ = b) (x y : GabVert n) :
    ((gabPot f y - gabPot f x : ℕ) : ℕ∞) ≤ (orientGabForward G a b f).edist x y := by
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  have hp := gabPot_le_add_length hfa hfb p; omega

private lemma edist_orientGabForward_spine {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {f : Fin n ≃ Fin n} (hfa : f ⟨0, a.pos⟩ = a)
    (hfadj : ∀ i : Fin (n - 1),
      G.Adj (f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)
        (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) :
    ∀ r (hr : r < n), (orientGabForward G a b f).edist (.v a) (.v (f ⟨r, hr⟩)) ≤ r := by
  intro r; induction r with
  | zero => intro hr; rw [show f ⟨0, hr⟩ = a from hfa, Digraph.edist_self, Nat.cast_zero]
  | succ r ih =>
    intro hr1; have hr : r < n := Nat.lt_of_succ_lt hr1
    have hadj_D : (orientGabForward G a b f).Adj (.v (f ⟨r, hr⟩)) (.v (f ⟨r + 1, hr1⟩)) := by
      simp only [orientGabForward_adj, orientGabForwardAdj, Equiv.symm_apply_apply]
      exact ⟨hfadj ⟨r, by omega⟩, Or.inl trivial⟩
    calc
      (orientGabForward G a b f).edist (.v a) (.v (f ⟨r + 1, hr1⟩))
        ≤ (orientGabForward G a b f).edist (.v a) (.v (f ⟨r, hr⟩)) +
            (orientGabForward G a b f).edist (.v (f ⟨r, hr⟩)) (.v (f ⟨r + 1, hr1⟩)) :=
          (orientGabForward G a b f).edist_triangle _ _ _
      _ ≤ (r : ℕ∞) + 1 := add_le_add (ih hr) (Digraph.edist_le_of_adj hadj_D)
      _ = ((r + 1 : ℕ) : ℕ∞) := by norm_cast

private lemma dist_orientGabForward_a_b {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {f : Fin n ≃ Fin n} (hfa : f ⟨0, a.pos⟩ = a)
    (hfb : f ⟨n - 1, Nat.sub_lt a.pos Nat.zero_lt_one⟩ = b)
    (hfadj : ∀ i : Fin (n - 1),
      G.Adj (f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)
        (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩))
    (i j : Fin (n ^ 3 + 1)) :
    (orientGabForward G a b f).dist (.a i) (.b j) =
      (if i.1 = 0 then 0 else 1) + (n + 1) + (if j.1 = 0 then 0 else 1) := by
  let D := orientGabForward G a b f
  have hpos : 0 < n := a.pos
  have hed_vb : D.edist (.v a) (.v b) ≤ ((n - 1 : ℕ) : ℕ∞) := by
    have hsp := edist_orientGabForward_spine (b := b) hfa hfadj (n - 1)
      (Nat.sub_lt hpos Nat.zero_lt_one)
    rwa [hfb] at hsp
  have hed_a0_b0 : D.edist (.a 0) (.b 0) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    calc
      D.edist (.a 0) (.b 0) ≤ D.edist (.a 0) (.v a) + D.edist (.v a) (.v b) +
          D.edist (.v b) (.b 0) := edist_triangle4 D _ _ _ _
      _ ≤ 1 + ((n - 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add (add_le_add (Digraph.edist_le_of_adj ⟨rfl, rfl⟩) hed_vb)
            (Digraph.edist_le_of_adj ⟨rfl, rfl⟩)
      _ = ((1 + (n - 1) + 1 : ℕ) : ℕ∞) := by norm_cast
      _ = ((n + 1 : ℕ) : ℕ∞) := by congr 1; omega
  have hed_ai_a0 : D.edist (.a i) (.a 0) ≤ ((if i.1 = 0 then 0 else 1 : ℕ) : ℕ∞) := by
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi; subst hi0; simp
    · simp only [hi, ↓reduceIte, Nat.cast_one]
      exact Digraph.edist_le_of_adj ⟨Nat.pos_of_ne_zero hi, rfl⟩
  have hed_b0_bj : D.edist (.b 0) (.b j) ≤ ((if j.1 = 0 then 0 else 1 : ℕ) : ℕ∞) := by
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0; simp
    · simp only [hj, ↓reduceIte, Nat.cast_one]
      exact Digraph.edist_le_of_adj ⟨rfl, Nat.pos_of_ne_zero hj⟩
  let target : ℕ := (if i.1 = 0 then 0 else 1) + (n + 1) + (if j.1 = 0 then 0 else 1)
  have hpot_eq : gabPot f (.b j) - gabPot f (.a i) = target := by
    dsimp only [gabPot, target]; split_ifs <;> omega
  have hle : D.edist (.a i) (.b j) ≤ (target : ℕ∞) := by
    calc
      D.edist (.a i) (.b j) ≤ D.edist (.a i) (.a 0) + D.edist (.a 0) (.b 0) +
          D.edist (.b 0) (.b j) := edist_triangle4 D _ _ _ _
      _ ≤ ((if i.1 = 0 then 0 else 1 : ℕ) : ℕ∞) + ((n + 1 : ℕ) : ℕ∞) +
            ((if j.1 = 0 then 0 else 1 : ℕ) : ℕ∞) :=
          add_le_add (add_le_add hed_ai_a0 hed_a0_b0) hed_b0_bj
      _ = (target : ℕ∞) := by dsimp only [target]; push_cast; ring
  have hge : (target : ℕ∞) ≤ D.edist (.a i) (.b j) :=
    hpot_eq ▸ sub_gabPot_le_edist hfa hfb (.a i) (.b j)
  rw [Digraph.dist_def, le_antisymm hle hge, ENat.toNat_natCast]

/-- Exact $A \to B$ cut-sum identity `W_D(A, B) = M(n)` for Dankelmann's forward orientation of
$G^{a,b}$ (`main.tex` line 602). -/
theorem wienerBetween_orientGabForward_eq_wienerThresholdM {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b : Fin n} {f : Fin n ≃ Fin n} (hfa : f ⟨0, a.pos⟩ = a)
    (hfb : f ⟨n - 1, Nat.sub_lt a.pos Nat.zero_lt_one⟩ = b)
    (hfadj : ∀ i : Fin (n - 1),
      G.Adj (f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)
        (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) :
    wienerBetween (orientGabForward G a b f) (gabSetA n) (gabSetB n) = wienerThresholdM n := by
  have hinner : ∀ c : ℕ, (∑ j : Fin (n ^ 3 + 1), (c + if j.1 = 0 then 0 else 1)) =
      c + n ^ 3 * (c + 1) := fun c ↦ by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, add_zero, Fin.val_succ, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [wienerBetween_def, gabSetA_def, gabSetB_def,
    Finset.sum_image (fun _ _ _ _ h ↦ gabVert_a_inj n h)]
  conv_lhs => arg 2; ext i; rw [Finset.sum_image (fun _ _ _ _ h ↦ gabVert_b_inj n h)]
  simp_rw [dist_orientGabForward_a_b hfa hfb hfadj, hinner]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [wienerThresholdM_def]; ring

/-- **Lemma 2, forward implication** (`main.tex` lines 593–603):
if `G` has a Hamiltonian path from `a` to `b`, then `graphGab G a b` admits an orientation `D` with
`wienerThresholdM n ≤ D.wienerIndex`. -/
theorem exists_orientation_wienerIndex_ge_of_hasHamiltonianPathBetween {n : ℕ}
    {G : SimpleGraph (Fin n)} {a b : Fin n} (h : G.HasHamiltonianPathBetween a b) :
    ∃ D : Digraph (GabVert n),
      D.IsOrientationOf (graphGab G a b) ∧ wienerThresholdM n ≤ D.wienerIndex := by
  obtain ⟨f, hfa, hfb, hfadj⟩ :=
    (SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv G a b).mp h
  refine ⟨orientGabForward G a b f, orientGabForward_isOrientationOf G a b f, ?_⟩
  rw [← wienerBetween_orientGabForward_eq_wienerThresholdM hfa hfb hfadj]
  exact wienerBetween_gabSetA_gabSetB_le_wienerIndex _

/-! ### 3. Converse Direction and Full Proof of Lemma 2 (`main.tex` lines 605–650) -/

private lemma reflTransGen_exit_A {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {i : Fin (n ^ 3 + 1)} {w : GabVert n} (hw : ReflTransGen D.Adj (.a i) w) :
    (∃ k, w = .a k) ∨
      (ReflTransGen D.Adj (.a i) (.a 0) ∧ D.Adj (.a 0) (.v a) ∧ ReflTransGen D.Adj (.v a) w) := by
  induction hw with
  | refl => exact Or.inl ⟨i, rfl⟩
  | @tail u z huz hadj ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨h1, h2, h3⟩
    · have hg := hD.adj_of_adj hadj
      cases z with
      | a k' => exact Or.inl ⟨k', rfl⟩
      | b _ => simp only [graphGab_adj, graphGabAdj_def] at hg
      | v _ =>
        simp only [graphGab_adj, graphGabAdj_def] at hg
        have hk0 : k = 0 := Fin.ext hg.1; subst hk0; rcases hg with ⟨_, rfl⟩
        exact Or.inr ⟨huz, hadj, .refl⟩
    · exact Or.inr ⟨h1, h2, h3.tail hadj⟩

private lemma reflTransGen_enter_A {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {x w : GabVert n} (hx : ∀ k, x ≠ .a k) (hw : ReflTransGen D.Adj x w) :
    (∀ k, w ≠ .a k) ∨
      (ReflTransGen D.Adj x (.v a) ∧ D.Adj (.v a) (.a 0) ∧ ReflTransGen D.Adj (.a 0) w) := by
  induction hw with
  | refl => exact Or.inl hx
  | @tail u z huz hadj ih =>
    rcases ih with hu | ⟨h1, h2, h3⟩
    · cases z with
      | v _ => exact Or.inl fun _ h ↦ by cases h
      | b _ => exact Or.inl fun _ h ↦ by cases h
      | a k =>
        have hg := hD.adj_of_adj hadj
        cases u with
        | a k' => exact absurd rfl (hu k')
        | b _ => simp only [graphGab_adj, graphGabAdj_def] at hg
        | v _ =>
          simp only [graphGab_adj, graphGabAdj_def] at hg
          have hk0 : k = 0 := Fin.ext hg.1; subst hk0; rcases hg with ⟨_, rfl⟩
          exact Or.inr ⟨huz, hadj, .refl⟩
    · exact Or.inr ⟨h1, h2, h3.tail hadj⟩

private lemma reflTransGen_exit_B {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {j : Fin (n ^ 3 + 1)} {w : GabVert n} (hw : ReflTransGen D.Adj (.b j) w) :
    (∃ k, w = .b k) ∨
      (ReflTransGen D.Adj (.b j) (.b 0) ∧ D.Adj (.b 0) (.v b) ∧ ReflTransGen D.Adj (.v b) w) := by
  induction hw with
  | refl => exact Or.inl ⟨j, rfl⟩
  | @tail u z huz hadj ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨h1, h2, h3⟩
    · have hg := hD.adj_of_adj hadj
      cases z with
      | b k' => exact Or.inl ⟨k', rfl⟩
      | a _ => simp only [graphGab_adj, graphGabAdj_def] at hg
      | v _ =>
        simp only [graphGab_adj, graphGabAdj_def] at hg
        have hk0 : k = 0 := Fin.ext hg.1; subst hk0; rcases hg with ⟨_, rfl⟩
        exact Or.inr ⟨huz, hadj, .refl⟩
    · exact Or.inr ⟨h1, h2, h3.tail hadj⟩

private lemma reflTransGen_enter_B {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {x w : GabVert n} (hx : ∀ k, x ≠ .b k) (hw : ReflTransGen D.Adj x w) :
    (∀ k, w ≠ .b k) ∨
      (ReflTransGen D.Adj x (.v b) ∧ D.Adj (.v b) (.b 0) ∧ ReflTransGen D.Adj (.b 0) w) := by
  induction hw with
  | refl => exact Or.inl hx
  | @tail u z huz hadj ih =>
    rcases ih with hu | ⟨h1, h2, h3⟩
    · cases z with
      | v _ => exact Or.inl fun _ h ↦ by cases h
      | a _ => exact Or.inl fun _ h ↦ by cases h
      | b k =>
        have hg := hD.adj_of_adj hadj
        cases u with
        | b k' => exact absurd rfl (hu k')
        | a _ => simp only [graphGab_adj, graphGabAdj_def] at hg
        | v _ =>
          simp only [graphGab_adj, graphGabAdj_def] at hg
          have hk0 : k = 0 := Fin.ext hg.1; subst hk0; rcases hg with ⟨_, rfl⟩
          exact Or.inr ⟨huz, hadj, .refl⟩
    · exact Or.inr ⟨h1, h2, h3.tail hadj⟩

private lemma eq_v_of_reflTransGen_between_v {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {u₁ u₂ : Fin n} {z : GabVert n}
    (h1 : ReflTransGen D.Adj (.v u₁) z) (h2 : ReflTransGen D.Adj z (.v u₂)) :
    ∃ u : Fin n, z = .v u := by
  cases z with
  | v u => exact ⟨u, rfl⟩
  | a i =>
    rcases reflTransGen_enter_A hD (fun _ h ↦ by cases h) h1 with hno | ⟨_, hin, _⟩
    · exact absurd rfl (hno i)
    · rcases reflTransGen_exit_A hD h2 with ⟨_, hk⟩ | ⟨_, hout, _⟩
      · cases hk
      · exact absurd hin (hD.isOriented.not_adj_symm hout)
  | b j =>
    rcases reflTransGen_enter_B hD (fun _ h ↦ by cases h) h1 with hno | ⟨_, hin, _⟩
    · exact absurd rfl (hno j)
    · rcases reflTransGen_exit_B hD h2 with ⟨_, hk⟩ | ⟨_, hout, _⟩
      · cases hk
      · exact absurd hin (hD.isOriented.not_adj_symm hout)

private def gabProjV {n : ℕ} (u₀ : Fin n) : GabVert n → Fin n
  | .v u => u
  | .a _ => u₀
  | .b _ => u₀

private def arrowWalkVToWalk {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b)) {u₁ u₂ : Fin n} :
    ∀ {z : GabVert n}, TauCeti.ArrowWalk D.AdjHom (.v u₁) z →
      ReflTransGen D.Adj z (.v u₂) → G.Walk u₁ (gabProjV u₁ z)
  | _, @Quiver.Path.nil _ .(_) _, _ => .nil
  | z, @Quiver.Path.cons _ .(_) _ x _ q e, hz =>
    have hx_to : ReflTransGen D.Adj x (.v u₂) := Relation.ReflTransGen.head e.down hz
    have hx_from : ReflTransGen D.Adj (.v u₁) x :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
    have hadj : G.Adj (gabProjV u₁ x) (gabProjV u₁ z) := by
      obtain ⟨_, rfl⟩ := eq_v_of_reflTransGen_between_v hD hx_from hx_to
      obtain ⟨_, rfl⟩ := eq_v_of_reflTransGen_between_v hD (hx_from.tail e.down) hz
      exact hD.adj_of_adj e.down
    (arrowWalkVToWalk hD q hx_to).concat hadj

private lemma length_arrowWalkVToWalk {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b)) {u₁ u₂ : Fin n}
    {z : GabVert n} (p : TauCeti.ArrowWalk D.AdjHom (.v u₁) z)
    (hz : ReflTransGen D.Adj z (.v u₂)) :
    (arrowWalkVToWalk hD p hz).length = p.length := by
  induction p with
  | nil => rfl
  | @cons _ _ q _ ih => rw [arrowWalkVToWalk, SimpleGraph.Walk.length_concat, ih]; rfl

private lemma map_support_arrowWalkVToWalk {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b)) {u₁ u₂ : Fin n}
    {z : GabVert n} (p : TauCeti.ArrowWalk D.AdjHom (.v u₁) z)
    (hz : ReflTransGen D.Adj z (.v u₂)) :
    (arrowWalkVToWalk hD p hz).support.map GabVert.v = p.vertices := by
  induction p with
  | nil => rfl
  | @cons x w q e ih =>
    have hx_from : ReflTransGen D.Adj (.v u₁) x :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
    obtain ⟨_, rfl⟩ := eq_v_of_reflTransGen_between_v hD (hx_from.tail e.down) hz
    rw [arrowWalkVToWalk, SimpleGraph.Walk.support_concat, List.map_append, ih,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]; rfl

private lemma dist_v_le_pred_n {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b)) (u₁ u₂ : Fin n) :
    D.dist (.v u₁) (.v u₂) ≤ n - 1 := by
  by_cases href : ReflTransGen D.Adj (.v u₁) (.v u₂)
  · obtain ⟨p, hp, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe
      (Digraph.natCast_dist_eq_edist_of_reflTransGen href).symm
    let w : G.Walk u₁ u₂ := arrowWalkVToWalk hD p .refl
    have hw_nodup : w.support.Nodup := List.Nodup.of_map GabVert.v
      ((map_support_arrowWalkVToWalk hD p .refl).symm ▸ (TauCeti.ArrowWalk.isPath_def p).mp hp)
    have hcard : w.support.length ≤ Fintype.card (Fin n) := hw_nodup.length_le_card
    have hw_len : w.length = p.length := length_arrowWalkVToWalk hD p .refl
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin, hw_len, hlen] at hcard
    omega
  · rw [Digraph.dist_eq_zero_of_not_reflTransGen href]; exact Nat.zero_le _

private lemma hasHamiltonianPathBetween_of_dist_v_ge {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b : Fin n} {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    (hpos : 1 ≤ D.dist (.v a) (.v b)) (hge : n - 1 ≤ D.dist (.v a) (.v b)) :
    G.HasHamiltonianPathBetween a b := by
  have href : ReflTransGen D.Adj (.v a) (.v b) := by
    by_contra hnr; have h0 := Digraph.dist_eq_zero_of_not_reflTransGen hnr; omega
  obtain ⟨p, hp, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe
    (Digraph.natCast_dist_eq_edist_of_reflTransGen href).symm
  let w : G.Walk a b := arrowWalkVToWalk hD p .refl
  have hw_nodup : w.support.Nodup := List.Nodup.of_map GabVert.v
    ((map_support_arrowWalkVToWalk hD p .refl).symm ▸ (TauCeti.ArrowWalk.isPath_def p).mp hp)
  have hw_len_le := dist_v_le_pred_n hD a b
  have hn_pos : 1 ≤ n := a.pos
  have hw_len : w.length = p.length := length_arrowWalkVToWalk hD p .refl
  have hw_sup_len : w.support.length = n := by
    rw [SimpleGraph.Walk.length_support, hw_len, hlen]; omega
  have huniv : w.support.toFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup hw_nodup, hw_sup_len, Fintype.card_fin])
  exact SimpleGraph.hasHamiltonianPathBetween_iff.mpr
    ⟨w, (SimpleGraph.Walk.IsPath.mk' hw_nodup).isHamiltonian_of_mem fun u ↦
      List.mem_toFinset.mp (huniv ▸ Finset.mem_univ u)⟩

private lemma leaf_a_out_only_zero {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {i : Fin (n ^ 3 + 1)} (hi : 0 < i.1) {w : GabVert n} (hadj : D.Adj (.a i) w) :
    w = .a 0 := by
  have hg := hD.adj_of_adj hadj
  cases w with
  | v _ => simp only [graphGab_adj, graphGabAdj_def] at hg; omega
  | b _ => simp only [graphGab_adj, graphGabAdj_def] at hg
  | a k =>
    simp only [graphGab_adj, graphGabAdj_def] at hg
    exact hg.elim (fun ⟨h0, _⟩ ↦ by omega) (fun ⟨h0, _⟩ ↦ congrArg GabVert.a (Fin.ext h0))

private lemma leaf_b_out_only_zero {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {j : Fin (n ^ 3 + 1)} (hj : 0 < j.1) {w : GabVert n} (hadj : D.Adj (.b j) w) :
    w = .b 0 := by
  have hg := hD.adj_of_adj hadj
  cases w with
  | v _ => simp only [graphGab_adj, graphGabAdj_def] at hg; omega
  | a _ => simp only [graphGab_adj, graphGabAdj_def] at hg
  | b k =>
    simp only [graphGab_adj, graphGabAdj_def] at hg
    exact hg.elim (fun ⟨h0, _⟩ ↦ by omega) (fun ⟨h0, _⟩ ↦ congrArg GabVert.b (Fin.ext h0))

private lemma dist_leaf_a_sink {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {i : Fin (n ^ 3 + 1)} (hi : 0 < i.1) (hnadj : ¬ D.Adj (.a i) (.a 0)) (z : GabVert n) :
    D.dist (.a i) z = 0 := by
  rcases eq_or_ne (.a i) z with rfl | hne; · exact D.dist_self _
  refine Digraph.dist_eq_zero_of_not_reflTransGen fun hr ↦ ?_
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨w, hw, _⟩
  · exact hne rfl
  · exact hnadj (leaf_a_out_only_zero hD hi hw ▸ hw)

private lemma dist_leaf_a_source {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {i : Fin (n ^ 3 + 1)} (hi : 0 < i.1) (hadj : D.Adj (.a i) (.a 0)) (z : GabVert n) :
    D.dist z (.a i) = 0 := by
  rw [← Digraph.dist_reverse]
  exact dist_leaf_a_sink (Digraph.isOrientationOf_reverse_iff.mpr hD) hi
    (hD.isOriented.not_adj_symm hadj) z

private lemma dist_leaf_b_sink {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {j : Fin (n ^ 3 + 1)} (hj : 0 < j.1) (hadj : D.Adj (.b 0) (.b j)) (z : GabVert n) :
    D.dist (.b j) z = 0 := by
  rcases eq_or_ne (.b j) z with rfl | hne; · exact D.dist_self _
  refine Digraph.dist_eq_zero_of_not_reflTransGen fun hr ↦ ?_
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨w, hw, _⟩
  · exact hne rfl
  · exact hD.isOriented.not_adj_symm hadj (leaf_b_out_only_zero hD hj hw ▸ hw)

private lemma dist_leaf_b_source {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    {j : Fin (n ^ 3 + 1)} (hj : 0 < j.1) (hnadj : ¬ D.Adj (.b 0) (.b j)) (z : GabVert n) :
    D.dist z (.b j) = 0 := by
  have hrev : D.reverse.Adj (.b 0) (.b j) :=
    (hD.adj_or_adj_of_adj (show (graphGab G a b).Adj (.b 0) (.b j) from
      Or.inl ⟨rfl, hj⟩)).resolve_left hnadj
  rw [← Digraph.dist_reverse]
  exact dist_leaf_b_sink (Digraph.isOrientationOf_reverse_iff.mpr hD) hj hrev z

private lemma dist_le_of_edist_le_nat {V : Type*} {D : Digraph V} {x y : V} {k : ℕ}
    (h : D.edist x y ≤ (k : ℕ∞)) : D.dist x y ≤ k := by
  rw [Digraph.dist_def]
  have hle := ENat.toNat_le_toNat h (ENat.natCast_ne_top k)
  rwa [ENat.toNat_natCast] at hle

private lemma sum_le_card_mul {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ s, f x ≤ c) : (∑ x ∈ s, f x) ≤ s.card * c :=
  (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

private lemma wienerWithin_star_le {V : Type*} [DecidableEq V] {m : ℕ} {D : Digraph V}
    {emb : Fin (m + 1) → V} (hemb : Function.Injective emb)
    {Sin Sout : Finset (Fin (m + 1))}
    (hpart : Disjoint Sin Sout ∧ Sin ∪ Sout = Finset.univ.erase 0)
    (hSin : ∀ i ∈ Sin, D.Adj (emb i) (emb 0) ∧ ∀ z, D.dist z (emb i) = 0)
    (hSout : ∀ i ∈ Sout, D.Adj (emb 0) (emb i) ∧ ∀ z, D.dist (emb i) z = 0) :
    wienerWithin D (Finset.univ.image emb) ≤ m + 2 * Sin.card * Sout.card := by
  have hsum_card : Sin.card + Sout.card = m := by
    have hc := congrArg Finset.card hpart.2
    rw [Finset.card_union_of_disjoint hpart.1, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin] at hc; omega
  have huniv : (Finset.univ : Finset (Fin (m + 1))) = insert 0 (Sin ∪ Sout) := by
    rw [hpart.2, Finset.insert_erase (Finset.mem_univ 0)]
  have h0_not : (0 : Fin (m + 1)) ∉ Sin ∪ Sout := hpart.2 ▸ Finset.notMem_erase 0 _
  rw [wienerWithin_def, wienerBetween_def, Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]
  conv_lhs => arg 2; ext i; rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]
  conv_lhs => arg 1; rw [huniv]
  rw [Finset.sum_insert h0_not, Finset.sum_union hpart.1]
  have hrow0 : (∑ j : Fin (m + 1), D.dist (emb 0) (emb j)) ≤ Sout.card := by
    rw [huniv, Finset.sum_insert h0_not, D.dist_self, zero_add, Finset.sum_union hpart.1,
      Finset.sum_eq_zero fun j hj ↦ (hSin j hj).2 _]
    have h0_out := sum_le_card_mul Sout (fun j ↦ D.dist (emb 0) (emb j)) 1 fun j hj ↦
      Digraph.dist_le_of_adj (hSout j hj).1
    omega
  have hrow_out : (∑ i ∈ Sout, ∑ j : Fin (m + 1), D.dist (emb i) (emb j)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ (hSout i hi).2 _
  have hrow_in : (∑ i ∈ Sin, ∑ j : Fin (m + 1), D.dist (emb i) (emb j)) ≤
      Sin.card * (1 + 2 * Sout.card) := by
    refine sum_le_card_mul Sin _ _ fun i hi ↦ ?_
    rw [huniv, Finset.sum_insert h0_not, Finset.sum_union hpart.1,
      Finset.sum_eq_zero fun j hj ↦ (hSin j hj).2 _]
    have hi0 : D.dist (emb i) (emb 0) ≤ 1 := Digraph.dist_le_of_adj (hSin i hi).1
    have hi_out : (∑ j ∈ Sout, D.dist (emb i) (emb j)) ≤ Sout.card * 2 :=
      sum_le_card_mul Sout _ 2 fun j hj ↦ dist_le_of_edist_le_nat <| by
        calc
          D.edist (emb i) (emb j) ≤ D.edist (emb i) (emb 0) + D.edist (emb 0) (emb j) :=
            D.edist_triangle _ _ _
          _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj (hSin i hi).1)
              (Digraph.edist_le_of_adj (hSout j hj).1)
          _ = ((2 : ℕ) : ℕ∞) := by norm_cast
    omega
  nlinarith

private lemma wienerBetween_gabSetA_gabSetB_le_of_short {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin n)} {a b : Fin n} {D : Digraph (GabVert n)}
    (hD : D.IsOrientationOf (graphGab G a b)) (hdab : D.dist (.v a) (.v b) ≤ n - 2)
    {Ain Aout Bout Bin : Finset (Fin (n ^ 3 + 1))}
    (hpartA : Disjoint Ain Aout ∧ Ain ∪ Aout = Finset.univ.erase 0)
    (hAin : ∀ i ∈ Ain, 0 < i.1 ∧ D.Adj (.a i) (.a 0))
    (hAout : ∀ i ∈ Aout, 0 < i.1 ∧ ¬ D.Adj (.a i) (.a 0))
    (hpartB : Disjoint Bout Bin ∧ Bout ∪ Bin = Finset.univ.erase 0)
    (hBout : ∀ j ∈ Bout, 0 < j.1 ∧ D.Adj (.b 0) (.b j))
    (hBin : ∀ j ∈ Bin, 0 < j.1 ∧ ¬ D.Adj (.b 0) (.b j)) :
    wienerBetween D (gabSetA n) (gabSetB n) ≤
      Ain.card * Bout.card * (n + 2) + (Ain.card + Bout.card) * (n + 1) + n := by
  by_cases hr0 : ReflTransGen D.Adj (.a 0) (.b 0)
  · rcases reflTransGen_exit_A hD hr0 with ⟨_, hk⟩ | ⟨_, ha0_va, hva_b0⟩; · cases hk
    rcases reflTransGen_enter_B hD (fun _ h ↦ by cases h) hva_b0 with hno | ⟨hva_vb, hvb_b0, _⟩
    · exact absurd rfl (hno 0)
    have hed_ab : D.edist (.v a) (.v b) ≤ ((n - 2 : ℕ) : ℕ∞) := by
      rw [← Digraph.natCast_dist_eq_edist_of_reflTransGen hva_vb]; exact Nat.cast_le.mpr hdab
    have hed00 : D.edist (.a 0) (.b 0) ≤ (n : ℕ∞) := by
      calc
        D.edist (.a 0) (.b 0) ≤ D.edist (.a 0) (.v a) + D.edist (.v a) (.v b) +
            D.edist (.v b) (.b 0) := edist_triangle4 D _ _ _ _
        _ ≤ 1 + ((n - 2 : ℕ) : ℕ∞) + 1 :=
            add_le_add (add_le_add (Digraph.edist_le_of_adj ha0_va) hed_ab)
              (Digraph.edist_le_of_adj hvb_b0)
        _ = ((1 + (n - 2) + 1 : ℕ) : ℕ∞) := by norm_cast
        _ = (n : ℕ∞) := by congr 1; omega
    have hunivA : (Finset.univ : Finset (Fin (n ^ 3 + 1))) = insert 0 (Ain ∪ Aout) := by
      rw [hpartA.2, Finset.insert_erase (Finset.mem_univ 0)]
    have hunivB : (Finset.univ : Finset (Fin (n ^ 3 + 1))) = insert 0 (Bout ∪ Bin) := by
      rw [hpartB.2, Finset.insert_erase (Finset.mem_univ 0)]
    have h0A : (0 : Fin (n ^ 3 + 1)) ∉ Ain ∪ Aout := hpartA.2 ▸ Finset.notMem_erase 0 _
    have h0B : (0 : Fin (n ^ 3 + 1)) ∉ Bout ∪ Bin := hpartB.2 ▸ Finset.notMem_erase 0 _
    rw [wienerBetween_def, gabSetA_def, gabSetB_def,
      Finset.sum_image (fun _ _ _ _ h ↦ gabVert_a_inj n h)]
    conv_lhs => arg 2; ext i; rw [Finset.sum_image (fun _ _ _ _ h ↦ gabVert_b_inj n h)]
    conv_lhs => arg 1; rw [hunivA]
    rw [Finset.sum_insert h0A, Finset.sum_union hpartA.1]
    have hrow_out : (∑ i ∈ Aout, ∑ j : Fin (n ^ 3 + 1), D.dist (.a i) (.b j)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦
        dist_leaf_a_sink hD (hAout i hi).1 (hAout i hi).2 _
    have hrow0 : (∑ j : Fin (n ^ 3 + 1), D.dist (.a 0) (.b j)) ≤ n + Bout.card * (n + 1) := by
      rw [hunivB, Finset.sum_insert h0B, Finset.sum_union hpartB.1,
        Finset.sum_eq_zero fun j hj ↦ dist_leaf_b_source hD (hBin j hj).1 (hBin j hj).2 _]
      have hd00 : D.dist (.a 0) (.b 0) ≤ n := dist_le_of_edist_le_nat hed00
      have h0_out : (∑ j ∈ Bout, D.dist (.a 0) (.b j)) ≤ Bout.card * (n + 1) :=
        sum_le_card_mul Bout _ (n + 1) fun j hj ↦ dist_le_of_edist_le_nat <| by
          calc
            D.edist (.a 0) (.b j) ≤ D.edist (.a 0) (.b 0) + D.edist (.b 0) (.b j) :=
              D.edist_triangle _ _ _
            _ ≤ (n : ℕ∞) + 1 := add_le_add hed00 (Digraph.edist_le_of_adj (hBout j hj).2)
            _ = ((n + 1 : ℕ) : ℕ∞) := by norm_cast
      omega
    have hrow_in : (∑ i ∈ Ain, ∑ j : Fin (n ^ 3 + 1), D.dist (.a i) (.b j)) ≤
        Ain.card * ((n + 1) + Bout.card * (n + 2)) := by
      refine sum_le_card_mul Ain _ _ fun i hi ↦ ?_
      rw [hunivB, Finset.sum_insert h0B, Finset.sum_union hpartB.1,
        Finset.sum_eq_zero fun j hj ↦ dist_leaf_b_source hD (hBin j hj).1 (hBin j hj).2 _]
      have hed_i0 : D.edist (.a i) (.b 0) ≤ ((n + 1 : ℕ) : ℕ∞) := by
        calc
          D.edist (.a i) (.b 0) ≤ D.edist (.a i) (.a 0) + D.edist (.a 0) (.b 0) :=
            D.edist_triangle _ _ _
          _ ≤ 1 + (n : ℕ∞) := add_le_add (Digraph.edist_le_of_adj (hAin i hi).2) hed00
          _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; ring
      have hdi0 : D.dist (.a i) (.b 0) ≤ n + 1 := dist_le_of_edist_le_nat hed_i0
      have hi_out : (∑ j ∈ Bout, D.dist (.a i) (.b j)) ≤ Bout.card * (n + 2) :=
        sum_le_card_mul Bout _ (n + 2) fun j hj ↦ dist_le_of_edist_le_nat <| by
          calc
            D.edist (.a i) (.b j) ≤ D.edist (.a i) (.b 0) + D.edist (.b 0) (.b j) :=
              D.edist_triangle _ _ _
            _ ≤ ((n + 1 : ℕ) : ℕ∞) + 1 :=
                add_le_add hed_i0 (Digraph.edist_le_of_adj (hBout j hj).2)
            _ = ((n + 2 : ℕ) : ℕ∞) := by norm_cast
      omega
    nlinarith
  · have hzero : wienerBetween D (gabSetA n) (gabSetB n) = 0 := by
      rw [wienerBetween_def]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨i, rfl⟩ := mem_gabSetA_iff.mp hx; obtain ⟨j, rfl⟩ := mem_gabSetB_iff.mp hy
      refine Digraph.dist_eq_zero_of_not_reflTransGen fun hij ↦ hr0 ?_
      rcases reflTransGen_exit_A hD hij with ⟨_, hk⟩ | ⟨_, ha0_va, hva_bj⟩; · cases hk
      rcases reflTransGen_enter_B hD (fun _ h ↦ by cases h) hva_bj with hno | ⟨hva_vb, hvb_b0, _⟩
      · exact absurd rfl (hno j)
      · exact ((ReflTransGen.single ha0_va).trans hva_vb).tail hvb_b0
    rw [hzero]; exact Nat.zero_le _

private lemma star_tradeoff_bound {n m p r q s : ℕ} (hn : 4 ≤ n) (hp : p + r = m)
    (hq : q + s = m) :
    (m + 2 * p * r) + (m + 2 * q * s) + (p * q * (n + 2) + (p + q) * (n + 1) + n) ≤
      m * m * (n + 2) + 2 * m * (n + 1) + 2 * m + n := by
  have hpq_sq : 2 * (p * q) ≤ p * p + q * q := by
    rcases le_total p q with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h <;> nlinarith
  have hfour : 2 * p * r + 2 * q * s + 4 * (p * q) ≤ 4 * (m * m) := by
    have hm1 : (p + r) * (p + r) = m * m := by rw [hp]
    have hm2 : (q + s) * (q + s) = m * m := by rw [hq]
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpq_le : p * q ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
  have hmain : 2 * p * r + 2 * q * s + p * q * (k + 4 + 2) ≤ m * m * (k + 4 + 2) := by
    calc
      2 * p * r + 2 * q * s + p * q * (k + 4 + 2)
        = (2 * p * r + 2 * q * s + 4 * (p * q)) + p * q * (k + 2) := by ring
      _ ≤ 4 * (m * m) + m * m * (k + 2) := add_le_add hfour (Nat.mul_le_mul_right _ hpq_le)
      _ = m * m * (k + 4 + 2) := by ring
  have hpq_sum : (p + q) * (k + 4 + 1) ≤ 2 * m * (k + 4 + 1) := Nat.mul_le_mul_right _ (by omega)
  linarith

private lemma dist_a_v_le {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    (i : Fin (n ^ 3 + 1)) (u : Fin n) : D.dist (.a i) (.v u) ≤ n + 1 := by
  by_cases hr : ReflTransGen D.Adj (.a i) (.v u)
  · rcases reflTransGen_exit_A hD hr with ⟨_, hk⟩ | ⟨hai_a0, ha0_va, hva_vu⟩; · cases hk
    have hed_i0 : D.edist (.a i) (.a 0) ≤ 1 := by
      by_cases hi0 : i.1 = 0
      · have heq : i = 0 := Fin.ext hi0; subst heq; simp
      · rcases Relation.ReflTransGen.cases_head hai_a0 with heq | ⟨w, hw, _⟩
        · cases heq; simp at hi0
        · exact Digraph.edist_le_of_adj (leaf_a_out_only_zero hD (Nat.pos_of_ne_zero hi0) hw ▸ hw)
    have hed_v : D.edist (.v a) (.v u) ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rw [← Digraph.natCast_dist_eq_edist_of_reflTransGen hva_vu]
      exact Nat.cast_le.mpr (dist_v_le_pred_n hD a u)
    have hn_pos : 1 ≤ n := u.pos
    refine dist_le_of_edist_le_nat ?_
    calc
      D.edist (.a i) (.v u) ≤ D.edist (.a i) (.a 0) + D.edist (.a 0) (.v a) +
          D.edist (.v a) (.v u) := edist_triangle4 D _ _ _ _
      _ ≤ 1 + 1 + ((n - 1 : ℕ) : ℕ∞) :=
          add_le_add (add_le_add hed_i0 (Digraph.edist_le_of_adj ha0_va)) hed_v
      _ = ((1 + 1 + (n - 1) : ℕ) : ℕ∞) := by norm_cast
      _ = ((n + 1 : ℕ) : ℕ∞) := by congr 1; omega
  · rw [Digraph.dist_eq_zero_of_not_reflTransGen hr]; exact Nat.zero_le _

private lemma dist_b_v_le {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    (j : Fin (n ^ 3 + 1)) (u : Fin n) : D.dist (.b j) (.v u) ≤ n + 1 := by
  by_cases hr : ReflTransGen D.Adj (.b j) (.v u)
  · rcases reflTransGen_exit_B hD hr with ⟨_, hk⟩ | ⟨hbj_b0, hb0_vb, hvb_vu⟩; · cases hk
    have hed_j0 : D.edist (.b j) (.b 0) ≤ 1 := by
      by_cases hj0 : j.1 = 0
      · have heq : j = 0 := Fin.ext hj0; subst heq; simp
      · rcases Relation.ReflTransGen.cases_head hbj_b0 with heq | ⟨w, hw, _⟩
        · cases heq; simp at hj0
        · exact Digraph.edist_le_of_adj (leaf_b_out_only_zero hD (Nat.pos_of_ne_zero hj0) hw ▸ hw)
    have hed_v : D.edist (.v b) (.v u) ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rw [← Digraph.natCast_dist_eq_edist_of_reflTransGen hvb_vu]
      exact Nat.cast_le.mpr (dist_v_le_pred_n hD b u)
    have hn_pos : 1 ≤ n := u.pos
    refine dist_le_of_edist_le_nat ?_
    calc
      D.edist (.b j) (.v u) ≤ D.edist (.b j) (.b 0) + D.edist (.b 0) (.v b) +
          D.edist (.v b) (.v u) := edist_triangle4 D _ _ _ _
      _ ≤ 1 + 1 + ((n - 1 : ℕ) : ℕ∞) :=
          add_le_add (add_le_add hed_j0 (Digraph.edist_le_of_adj hb0_vb)) hed_v
      _ = ((1 + 1 + (n - 1) : ℕ) : ℕ∞) := by norm_cast
      _ = ((n + 1 : ℕ) : ℕ∞) := by congr 1; omega
  · rw [Digraph.dist_eq_zero_of_not_reflTransGen hr]; exact Nat.zero_le _

private lemma dist_v_b_le {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {D : Digraph (GabVert n)} (hD : D.IsOrientationOf (graphGab G a b))
    (u : Fin n) (j : Fin (n ^ 3 + 1)) : D.dist (.v u) (.b j) ≤ n + 1 := by
  rw [← Digraph.dist_reverse]
  exact dist_b_v_le (Digraph.isOrientationOf_reverse_iff.mpr hD) j u

private lemma filter_part {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    Disjoint (s.filter P) (s.filter fun x ↦ ¬ P x) ∧
      s.filter P ∪ s.filter (fun x ↦ ¬ P x) = s := by
  refine ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_filter.mp h2).2
    (Finset.mem_filter.mp h1).2, ?_⟩
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ if hp : P x then Or.inl ⟨hx, hp⟩
    else Or.inr ⟨hx, hp⟩⟩

private lemma wienerIndex_lt_wienerThresholdM_of_short {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin n)} {a b : Fin n} {D : Digraph (GabVert n)}
    (hD : D.IsOrientationOf (graphGab G a b)) (ha0 : D.Adj (.a 0) (.v a))
    (hdab : D.dist (.v a) (.v b) ≤ n - 2) :
    D.wienerIndex < wienerThresholdM n := by
  classical
  let leaves : Finset (Fin (n ^ 3 + 1)) := Finset.univ.erase 0
  let Ain : Finset (Fin (n ^ 3 + 1)) := leaves.filter fun i ↦ D.Adj (.a i) (.a 0)
  let Aout : Finset (Fin (n ^ 3 + 1)) := leaves.filter fun i ↦ ¬ D.Adj (.a i) (.a 0)
  let Bout : Finset (Fin (n ^ 3 + 1)) := leaves.filter fun j ↦ D.Adj (.b 0) (.b j)
  let Bin : Finset (Fin (n ^ 3 + 1)) := leaves.filter fun j ↦ ¬ D.Adj (.b 0) (.b j)
  have hpartA : Disjoint Ain Aout ∧ Ain ∪ Aout = leaves :=
    filter_part leaves fun i ↦ D.Adj (.a i) (.a 0)
  have hpartB : Disjoint Bout Bin ∧ Bout ∪ Bin = leaves :=
    filter_part leaves fun j ↦ D.Adj (.b 0) (.b j)
  have hpos : ∀ {P : Fin (n ^ 3 + 1) → Prop} [DecidablePred P] {k : Fin (n ^ 3 + 1)},
      k ∈ leaves.filter P → 0 < k.1 ∧ P k := fun hk ↦
    ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1),
      (Finset.mem_filter.mp hk).2⟩
  have hAin : ∀ i ∈ Ain, 0 < i.1 ∧ D.Adj (.a i) (.a 0) := fun _ hi ↦ hpos hi
  have hAout : ∀ i ∈ Aout, 0 < i.1 ∧ ¬ D.Adj (.a i) (.a 0) := fun _ hi ↦ hpos hi
  have hBout : ∀ j ∈ Bout, 0 < j.1 ∧ D.Adj (.b 0) (.b j) := fun _ hj ↦ hpos hj
  have hBin : ∀ j ∈ Bin, 0 < j.1 ∧ ¬ D.Adj (.b 0) (.b j) := fun _ hj ↦ hpos hj
  have hleaves_card : leaves.card = n ^ 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]; omega
  have hcardA : Ain.card + Aout.card = n ^ 3 := by
    rw [← Finset.card_union_of_disjoint hpartA.1, hpartA.2, hleaves_card]
  have hcardB : Bout.card + Bin.card = n ^ 3 := by
    rw [← Finset.card_union_of_disjoint hpartB.1, hpartB.2, hleaves_card]
  have hwA : wienerWithin D (gabSetA n) ≤ n ^ 3 + 2 * Ain.card * Aout.card :=
    wienerWithin_star_le (gabVert_a_inj n) hpartA
      (fun i hi ↦ ⟨(hAin i hi).2, dist_leaf_a_source hD (hAin i hi).1 (hAin i hi).2⟩)
      (fun i hi ↦ ⟨(hD.adj_or_adj_of_adj
        (show (graphGab G a b).Adj (.a 0) (.a i) from Or.inl ⟨rfl, (hAout i hi).1⟩)).resolve_right
        (hAout i hi).2, dist_leaf_a_sink hD (hAout i hi).1 (hAout i hi).2⟩)
  have hwB : wienerWithin D (gabSetB n) ≤ n ^ 3 + 2 * Bout.card * Bin.card := by
    have hB := wienerWithin_star_le (gabVert_b_inj n)
      ⟨hpartB.1.symm, Finset.union_comm Bout Bin ▸ hpartB.2⟩
      (fun j hj ↦ ⟨(hD.adj_or_adj_of_adj
        (show (graphGab G a b).Adj (.b 0) (.b j) from Or.inl ⟨rfl, (hBin j hj).1⟩)).resolve_left
        (hBin j hj).2, dist_leaf_b_source hD (hBin j hj).1 (hBin j hj).2⟩)
      (fun j hj ↦ ⟨(hBout j hj).2, dist_leaf_b_sink hD (hBout j hj).1 (hBout j hj).2⟩)
    rw [gabSetB_def]; nlinarith
  have hwAB := wienerBetween_gabSetA_gabSetB_le_of_short hn hD hdab
    hpartA hAin hAout hpartB hBout hBin
  have hstar := star_tradeoff_bound hn hcardA hcardB
  have hcut_le : ∀ (S T : Finset (GabVert n)) (c : ℕ),
      (∀ x ∈ S, ∀ y ∈ T, D.dist x y ≤ c) → wienerBetween D S T ≤ S.card * (T.card * c) :=
    fun S T c hc ↦ sum_le_card_mul S _ (T.card * c) fun x hx ↦ sum_le_card_mul T _ c (hc x hx)
  have hno_in_A : ∀ {x : GabVert n}, (∀ k, x ≠ .a k) → ∀ y ∈ gabSetA n, D.dist x y = 0 := by
    intro x hx y hy; obtain ⟨i, rfl⟩ := mem_gabSetA_iff.mp hy
    refine Digraph.dist_eq_zero_of_not_reflTransGen fun hr ↦ ?_
    rcases reflTransGen_enter_A hD hx hr with hno | ⟨_, hin, _⟩
    · exact absurd rfl (hno i)
    · exact hD.isOriented.not_adj_symm ha0 hin
  have hw_VA : wienerBetween D (gabSetV n) (gabSetA n) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
      obtain ⟨_, rfl⟩ := mem_gabSetV_iff.mp hx; exact hno_in_A (fun _ h ↦ by cases h) y hy
  have hw_BA : wienerBetween D (gabSetB n) (gabSetA n) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
      obtain ⟨_, rfl⟩ := mem_gabSetB_iff.mp hx; exact hno_in_A (fun _ h ↦ by cases h) y hy
  have hw_V : wienerWithin D (gabSetV n) ≤ n ^ 3 := by
    refine (hcut_le (gabSetV n) (gabSetV n) n fun x hx y hy ↦ ?_).trans
      (by rw [card_gabSetV]; ring_nf; exact le_rfl)
    obtain ⟨u₁, rfl⟩ := mem_gabSetV_iff.mp hx; obtain ⟨u₂, rfl⟩ := mem_gabSetV_iff.mp hy
    exact (dist_v_le_pred_n hD u₁ u₂).trans (Nat.sub_le _ _)
  have hw_AV : wienerBetween D (gabSetA n) (gabSetV n) ≤ (n ^ 3 + 1) * n * (n + 1) := by
    refine (hcut_le (gabSetA n) (gabSetV n) (n + 1) fun x hx y hy ↦ ?_).trans
      (by rw [card_gabSetA, card_gabSetV]; ring_nf; exact le_rfl)
    obtain ⟨i, rfl⟩ := mem_gabSetA_iff.mp hx; obtain ⟨u, rfl⟩ := mem_gabSetV_iff.mp hy
    exact dist_a_v_le hD i u
  have hw_BV_VB :
      wienerBetween D (gabSetV n) (gabSetB n) + wienerBetween D (gabSetB n) (gabSetV n) ≤
        (n ^ 3 + 1) * n * (n + 1) := by
    by_cases hvb : D.Adj (.v b) (.b 0)
    · have hw_BV0 : wienerBetween D (gabSetB n) (gabSetV n) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
          obtain ⟨_, rfl⟩ := mem_gabSetB_iff.mp hx; obtain ⟨_, rfl⟩ := mem_gabSetV_iff.mp hy
          refine Digraph.dist_eq_zero_of_not_reflTransGen fun hr ↦ ?_
          rcases reflTransGen_exit_B hD hr with ⟨_, hk⟩ | ⟨_, hout, _⟩
          · cases hk
          · exact hD.isOriented.not_adj_symm hvb hout
      rw [hw_BV0, add_zero]
      refine (hcut_le (gabSetV n) (gabSetB n) (n + 1) fun x hx y hy ↦ ?_).trans
        (by rw [card_gabSetV, card_gabSetB]; ring_nf; exact le_rfl)
      obtain ⟨u, rfl⟩ := mem_gabSetV_iff.mp hx; obtain ⟨j, rfl⟩ := mem_gabSetB_iff.mp hy
      exact dist_v_b_le hD u j
    · have hw_VB0 : wienerBetween D (gabSetV n) (gabSetB n) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
          obtain ⟨_, rfl⟩ := mem_gabSetV_iff.mp hx; obtain ⟨j, rfl⟩ := mem_gabSetB_iff.mp hy
          refine Digraph.dist_eq_zero_of_not_reflTransGen fun hr ↦ ?_
          rcases reflTransGen_enter_B hD (fun _ h ↦ by cases h) hr with hno | ⟨_, hin, _⟩
          · exact absurd rfl (hno j)
          · exact hvb hin
      rw [hw_VB0, zero_add]
      refine (hcut_le (gabSetB n) (gabSetV n) (n + 1) fun x hx y hy ↦ ?_).trans
        (by rw [card_gabSetB, card_gabSetV]; ring_nf; exact le_rfl)
      obtain ⟨j, rfl⟩ := mem_gabSetB_iff.mp hx; obtain ⟨u, rfl⟩ := mem_gabSetV_iff.mp hy
      exact dist_b_v_le hD j u
  have hw_tot :
      D.wienerIndex ≤
        n ^ 7 + 2 * n ^ 6 + 2 * n ^ 5 + 4 * n ^ 4 + 5 * n ^ 3 + 2 * n ^ 2 + 3 * n := by
    rw [wienerIndex_gab_eq_sum D, hw_VA, hw_BA]
    have hpoly_eq :
        (n ^ 3 * n ^ 3 * (n + 2) + 2 * n ^ 3 * (n + 1) + 2 * n ^ 3 + n) +
          n ^ 3 + 2 * ((n ^ 3 + 1) * n * (n + 1)) =
          n ^ 7 + 2 * n ^ 6 + 2 * n ^ 5 + 4 * n ^ 4 + 5 * n ^ 3 + 2 * n ^ 2 + 3 * n := by ring
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hgap :
      ((k + 4) ^ 7 + 2 * (k + 4) ^ 6 + 2 * (k + 4) ^ 5 + 4 * (k + 4) ^ 4 +
        5 * (k + 4) ^ 3 + 2 * (k + 4) ^ 2 + 3 * (k + 4)) +
      (k ^ 6 + 22 * k ^ 5 + 198 * k ^ 4 + 927 * k ^ 3 + 2354 * k ^ 2 + 3006 * k + 1433) =
      wienerThresholdM (k + 4) := by rw [wienerThresholdM_def]; ring
  omega

private lemma hasHamiltonianPathBetween_of_wienerIndex_ge_of_adj_a0 {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin n)} {a b : Fin n} {D : Digraph (GabVert n)}
    (hD : D.IsOrientationOf (graphGab G a b)) (ha0 : D.Adj (.a 0) (.v a))
    (hM : wienerThresholdM n ≤ D.wienerIndex) :
    G.HasHamiltonianPathBetween a b := by
  by_cases hshort : D.dist (.v a) (.v b) ≤ n - 2
  · exact absurd (wienerIndex_lt_wienerThresholdM_of_short hn hD ha0 hshort) (not_lt.mpr hM)
  · exact hasHamiltonianPathBetween_of_dist_v_ge hD (by omega) (by omega)

/-- **Lemma 2, converse implication** (`main.tex` lines 605–650):
for `4 ≤ n`, if `graphGab G a b` admits an orientation `D` with
`wienerThresholdM n ≤ D.wienerIndex`, then `G` has a Hamiltonian path from `a` to `b`. -/
theorem hasHamiltonianPathBetween_of_wienerIndex_ge {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin n)} {a b : Fin n} {D : Digraph (GabVert n)}
    (hD : D.IsOrientationOf (graphGab G a b)) (hM : wienerThresholdM n ≤ D.wienerIndex) :
    G.HasHamiltonianPathBetween a b := by
  have hadj_a0 : (graphGab G a b).Adj (.a 0) (.v a) := ⟨rfl, rfl⟩
  rcases hD.adj_or_adj_of_adj hadj_a0 with ha0 | hva0
  · exact hasHamiltonianPathBetween_of_wienerIndex_ge_of_adj_a0 hn hD ha0 hM
  · exact hasHamiltonianPathBetween_of_wienerIndex_ge_of_adj_a0 hn
      (Digraph.isOrientationOf_reverse_iff.mpr hD) hva0
      (by rwa [Digraph.wienerIndex_reverse])

/-- **Lemma 2** (`main.tex` lines 583–589, with explicit threshold
`N₀ = 4`): for every simple graph `G` on `Fin n` with `4 ≤ n` and vertices `a, b : Fin n`, `G` has
a Hamiltonian path from `a` to `b` if and only if `graphGab G a b` admits an orientation `D` with
`wienerThresholdM n ≤ D.wienerIndex`. -/
theorem la_hamilton_iff_large_wiener {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (a b : Fin n) :
    G.HasHamiltonianPathBetween a b ↔
      ∃ D : Digraph (GabVert n),
        D.IsOrientationOf (graphGab G a b) ∧ wienerThresholdM n ≤ D.wienerIndex :=
  ⟨exists_orientation_wienerIndex_ge_of_hasHamiltonianPathBetween,
    fun ⟨_, hD, hM⟩ ↦ hasHamiltonianPathBetween_of_wienerIndex_ge hn hD hM⟩

/-- Existential-threshold statement of **Lemma 2** (`main.tex` lines 584–589), witnessed
explicitly by `N₀ = 4`. -/
theorem exists_nat_hasHamiltonianPathBetween_iff_large_wiener :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) (a b : Fin n),
      G.HasHamiltonianPathBetween a b ↔
        ∃ D : Digraph (GabVert n),
          D.IsOrientationOf (graphGab G a b) ∧ wienerThresholdM n ≤ D.wienerIndex :=
  ⟨4, fun _ hn G a b ↦ la_hamilton_iff_large_wiener hn G a b⟩

/-! ### 4. Canonical `Fin (2 * n ^ 3 + n + 2)` Graph and Karp Reduction Map -/

/-- Canonical arithmetic bijection `GabVert n ≃ Fin (2 * n ^ 3 + n + 2)`:
- `.v u` maps to `u.1` (`< n`),
- `.a i` maps to `n + i.1` (`n ≤ idx < n + (n^3 + 1)`),
- `.b j` maps to `n + (n^3 + 1) + j.1` (`n + (n^3 + 1) ≤ idx < 2 * n^3 + n + 2`). -/
def gabVertEquivFin (n : ℕ) : GabVert n ≃ Fin (2 * n ^ 3 + n + 2) where
  toFun
    | .v u => ⟨u.1, by omega⟩
    | .a i => ⟨n + i.1, by omega⟩
    | .b j => ⟨n + (n ^ 3 + 1) + j.1, by omega⟩
  invFun k :=
    if h₁ : k.1 < n then .v ⟨k.1, h₁⟩
    else if h₂ : k.1 < n + (n ^ 3 + 1) then .a ⟨k.1 - n, by omega⟩
    else .b ⟨k.1 - (n + (n ^ 3 + 1)), by omega⟩
  left_inv x := by
    cases x with
    | v u => simp [u.2]
    | a i =>
      have h1 : ¬ (n + i.1 < n) := by omega
      have h2 : n + i.1 < n + (n ^ 3 + 1) := by omega
      simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
    | b j =>
      have h1 : ¬ (n + (n ^ 3 + 1) + j.1 < n) := by omega
      have h2 : ¬ (n + (n ^ 3 + 1) + j.1 < n + (n ^ 3 + 1)) := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  right_inv k := by
    by_cases h1 : k.1 < n
    · simp [h1]
    · by_cases h2 : k.1 < n + (n ^ 3 + 1) <;>
        simp only [h1, h2, ↓reduceDIte] <;> apply Fin.ext <;> dsimp only <;> omega

@[simp] theorem gabVertEquivFin_v_val {n : ℕ} (u : Fin n) :
    (gabVertEquivFin n (.v u)).1 = u.1 := rfl
@[simp] theorem gabVertEquivFin_a_val {n : ℕ} (i : Fin (n ^ 3 + 1)) :
    (gabVertEquivFin n (.a i)).1 = n + i.1 := rfl
@[simp] theorem gabVertEquivFin_b_val {n : ℕ} (j : Fin (n ^ 3 + 1)) :
    (gabVertEquivFin n (.b j)).1 = n + (n ^ 3 + 1) + j.1 := rfl

theorem gabVertEquivFin_symm_of_lt_n {n : ℕ} (k : Fin (2 * n ^ 3 + n + 2)) (hk : k.1 < n) :
    (gabVertEquivFin n).symm k = .v ⟨k.1, hk⟩ := by simp [gabVertEquivFin, hk]

theorem gabVertEquivFin_symm_of_mem_A {n : ℕ} (k : Fin (2 * n ^ 3 + n + 2))
    (hlo : n ≤ k.1) (hhi : k.1 < n + (n ^ 3 + 1)) :
    (gabVertEquivFin n).symm k = .a ⟨k.1 - n, by omega⟩ := by
  have h1 : ¬ (k.1 < n) := by omega
  simp [gabVertEquivFin, h1, hhi]

theorem gabVertEquivFin_symm_of_ge_B {n : ℕ} (k : Fin (2 * n ^ 3 + n + 2))
    (hlo : n + (n ^ 3 + 1) ≤ k.1) :
    (gabVertEquivFin n).symm k = .b ⟨k.1 - (n + (n ^ 3 + 1)), by omega⟩ := by
  have h1 : ¬ (k.1 < n) := by omega
  have h2 : ¬ (k.1 < n + (n ^ 3 + 1)) := by omega
  simp [gabVertEquivFin, h1, h2]

/-- Canonical `Fin (2 * n ^ 3 + n + 2)` presentation of the reduction graph $G^{a,b}$, transported
along `gabVertEquivFin n`. -/
def graphGabFin {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    SimpleGraph (Fin (2 * n ^ 3 + n + 2)) where
  Adj x y := (graphGab G a b).Adj ((gabVertEquivFin n).symm x) ((gabVertEquivFin n).symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (graphGab G a b).loopless.irrefl _ h⟩

lemma graphGabFin_def {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    graphGabFin G a b =
      { Adj := fun x y ↦
          (graphGab G a b).Adj ((gabVertEquivFin n).symm x) ((gabVertEquivFin n).symm y)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ (graphGab G a b).loopless.irrefl _ h⟩ } := rfl

@[simp] theorem graphGabFin_adj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n)
    (x y : Fin (2 * n ^ 3 + n + 2)) :
    (graphGabFin G a b).Adj x y ↔
      (graphGab G a b).Adj ((gabVertEquivFin n).symm x) ((gabVertEquivFin n).symm y) := .rfl

/-- Graph isomorphism between `graphGab G a b` and `graphGabFin G a b` via `gabVertEquivFin n`. -/
def graphGabIsoFin {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    graphGab G a b ≃g graphGabFin G a b where
  toEquiv := gabVertEquivFin n
  map_rel_iff' := by simp

/-- Explicit arithmetic characterization of `(graphGabFin G a b).Adj x y` in terms of index ranges
on `Fin (2 * n ^ 3 + n + 2)` (`0 .. n - 1` for $V$, `n` for $a_0$, `n + 1 .. n + n^3` for
$A \setminus \{a_0\}$, `n + n^3 + 1` for $b_0$, and `n + n^3 + 2 .. 2 n^3 + n + 1` for
$B \setminus \{b_0\}$). -/
theorem graphGabFin_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n)
    (x y : Fin (2 * n ^ 3 + n + 2)) :
    (graphGabFin G a b).Adj x y ↔
      (∃ (hx : x.1 < n) (hy : y.1 < n), G.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (x.1 = n ∧ y.1 = a.1) ∨ (y.1 = n ∧ x.1 = a.1) ∨
      (x.1 = n ∧ n < y.1 ∧ y.1 < n + (n ^ 3 + 1)) ∨
      (y.1 = n ∧ n < x.1 ∧ x.1 < n + (n ^ 3 + 1)) ∨
      (x.1 = n + (n ^ 3 + 1) ∧ y.1 = b.1) ∨
      (y.1 = n + (n ^ 3 + 1) ∧ x.1 = b.1) ∨
      (x.1 = n + (n ^ 3 + 1) ∧ n + (n ^ 3 + 1) < y.1) ∨
      (y.1 = n + (n ^ 3 + 1) ∧ n + (n ^ 3 + 1) < x.1) := by
  rw [graphGabFin_adj]
  obtain ⟨ux, rfl⟩ := (gabVertEquivFin n).surjective x
  obtain ⟨uy, rfl⟩ := (gabVertEquivFin n).surjective y
  simp only [Equiv.symm_apply_apply, graphGab_adj]
  have ha_lt := a.2; have hb_lt := b.2
  rcases ux with u₁ | i₁ | j₁ <;> rcases uy with u₂ | i₂ | j₂ <;>
    simp only [graphGabAdj_def, gabVertEquivFin_v_val, gabVertEquivFin_a_val,
      gabVertEquivFin_b_val]
  · exact ⟨fun hg ↦ Or.inl ⟨u₁.2, u₂.2, hg⟩,
      fun h ↦ h.elim (fun ⟨_, _, hg⟩ ↦ hg) fun _ ↦ by have := u₁.2; have := u₂.2; omega⟩
  · refine ⟨fun ⟨_, h⟩ ↦ by subst h; omega, fun h ↦ ?_⟩
    rcases h with ⟨_, _, _⟩ | h; · omega
    have hiu : i₂.1 = 0 ∧ u₁.1 = a.1 := by have := u₁.2; have := i₂.2; omega
    exact ⟨hiu.1, Fin.ext hiu.2⟩
  · refine ⟨fun ⟨_, h⟩ ↦ by subst h; omega, fun h ↦ ?_⟩
    rcases h with ⟨_, _, _⟩ | h; · omega
    have hju : j₂.1 = 0 ∧ u₁.1 = b.1 := by have := u₁.2; have := j₂.2; omega
    exact ⟨hju.1, Fin.ext hju.2⟩
  · refine ⟨fun ⟨_, h⟩ ↦ by subst h; omega, fun h ↦ ?_⟩
    rcases h with ⟨_, _, _⟩ | h; · omega
    have hiu : i₁.1 = 0 ∧ u₂.1 = a.1 := by have := i₁.2; have := u₂.2; omega
    exact ⟨hiu.1, Fin.ext hiu.2⟩
  · have := i₁.2; have := i₂.2
    exact ⟨fun _ ↦ by omega, fun h ↦ by rcases h with ⟨_, _, _⟩ | h <;> omega⟩
  · have := i₁.2; have := j₂.2
    exact ⟨False.elim, fun h ↦ by rcases h with ⟨_, _, _⟩ | h <;> omega⟩
  · refine ⟨fun ⟨_, h⟩ ↦ by subst h; omega, fun h ↦ ?_⟩
    rcases h with ⟨_, _, _⟩ | h; · omega
    have hju : j₁.1 = 0 ∧ u₂.1 = b.1 := by have := j₁.2; have := u₂.2; omega
    exact ⟨hju.1, Fin.ext hju.2⟩
  · have := j₁.2; have := i₂.2
    exact ⟨False.elim, fun h ↦ by rcases h with ⟨_, _, _⟩ | h <;> omega⟩
  · have := j₁.2; have := j₂.2
    exact ⟨fun _ ↦ by omega, fun h ↦ by rcases h with ⟨_, _, _⟩ | h <;> omega⟩

private lemma orientation_wienerIndex_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {M : ℕ}
    {DW : Digraph W} (hDW : DW.IsOrientationOf H) (hM : M ≤ DW.wienerIndex) :
    ∃ DV : Digraph V, DV.IsOrientationOf G ∧ M ≤ DV.wienerIndex := by
  let DV : Digraph V := ⟨fun x₁ x₂ ↦ DW.Adj (e x₁) (e x₂)⟩
  let φ : DV.Iso DW := { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  refine ⟨DV, Digraph.isOrientationOf_iff.mpr ⟨φ.isOriented_iff.mpr hDW.isOriented, ?_⟩,
    φ.wienerIndex_eq.symm ▸ hM⟩
  ext x₁ x₂
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, DV]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ha ↦ e.map_rel_iff.mp (hDW.adj_of_adj ha))
    (fun ha ↦ (e.map_rel_iff.mp (hDW.adj_of_adj ha)).symm),
    fun hg ↦ ⟨G.ne_of_adj hg, hDW.adj_or_adj_of_adj (e.map_rel_iff.mpr hg)⟩⟩

/-- Orientation Wiener-index equivalence between `graphGabFin G a b` and `graphGab G a b`. -/
theorem exists_orientation_graphGabFin_iff {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n)
    (M : ℕ) :
    (∃ D : Digraph (Fin (2 * n ^ 3 + n + 2)),
      D.IsOrientationOf (graphGabFin G a b) ∧ M ≤ D.wienerIndex) ↔
      (∃ D : Digraph (GabVert n), D.IsOrientationOf (graphGab G a b) ∧ M ≤ D.wienerIndex) :=
  ⟨fun ⟨_, hD, hM⟩ ↦ orientation_wienerIndex_of_iso (graphGabIsoFin G a b) hD hM,
    fun ⟨_, hD, hM⟩ ↦ orientation_wienerIndex_of_iso (graphGabIsoFin G a b).symm hD hM⟩

/-- **Lemma 2** transported to `graphGabFin G a b` on `Fin (2 * n ^ 3 + n + 2)`. -/
theorem la_hamilton_iff_large_wiener_fin {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (a b : Fin n) :
    G.HasHamiltonianPathBetween a b ↔
      ∃ D : Digraph (Fin (2 * n ^ 3 + n + 2)),
        D.IsOrientationOf (graphGabFin G a b) ∧ wienerThresholdM n ≤ D.wienerIndex :=
  (la_hamilton_iff_large_wiener hn G a b).trans
    (exists_orientation_graphGabFin_iff G a b (wienerThresholdM n)).symm

/-- Fixed positive `WienerOrientationInstance` on `Fin 1` (`M = 0`) used for small yes-instances. -/
def yesWienerInstance : WienerOrientationInstance := (⟨1, ⊥⟩, 0)

lemma yesWienerInstance_def : yesWienerInstance = (⟨1, ⊥⟩, 0) := rfl

theorem yesWienerInstance_mem : yesWienerInstance ∈ wienerOrientationLanguage :=
  ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, Nat.zero_le _⟩

/-- Fixed negative `WienerOrientationInstance` on `Fin 1` (`M = 1`) used for small no-instances. -/
def noWienerInstance : WienerOrientationInstance := (⟨1, ⊥⟩, 1)

lemma noWienerInstance_def : noWienerInstance = (⟨1, ⊥⟩, 1) := rfl

theorem noWienerInstance_not_mem : noWienerInstance ∉ wienerOrientationLanguage := by
  rintro ⟨D : Digraph (Fin 1), _, hle⟩
  have hz : D.wienerIndex = 0 := Digraph.wienerIndex_eq_zero_of_subsingleton D
  change 1 ≤ D.wienerIndex at hle
  omega

/-- Constant-time Boolean decision formula for `(s, t)`-Hamiltonian paths on graphs of order
`n < 4` (`main.tex` lines 663–665). -/
def smallHamSTBool (n s t : ℕ) (adj : ℕ → ℕ → Bool) : Bool :=
  if n = 1 then true
  else if n = 2 then decide (s ≠ t) && adj s t
  else if n = 3 then decide (s ≠ t) && adj s (3 - s - t) && adj (3 - s - t) t
  else false

lemma smallHamSTBool_def (n s t : ℕ) (adj : ℕ → ℕ → Bool) :
    smallHamSTBool n s t adj =
      if n = 1 then true
      else if n = 2 then decide (s ≠ t) && adj s t
      else if n = 3 then decide (s ≠ t) && adj s (3 - s - t) && adj (3 - s - t) t
      else false := rfl

/-- Boolean adjacency lookup on `I : HamSTInstance`, returning `false` out of range. -/
noncomputable def hamSTAdjBool (I : HamSTInstance) (i j : ℕ) : Bool :=
  let _ := Classical.decRel I.graph.Adj
  if hi : i < I.n then
    if hj : j < I.n then decide (I.graph.Adj ⟨i, hi⟩ ⟨j, hj⟩)
    else false
  else false

lemma hamSTAdjBool_def (I : HamSTInstance) (i j : ℕ) :
    hamSTAdjBool I i j =
      let _ := Classical.decRel I.graph.Adj
      if hi : i < I.n then
        if hj : j < I.n then decide (I.graph.Adj ⟨i, hi⟩ ⟨j, hj⟩)
        else false
      else false := rfl

theorem hamSTAdjBool_eq_getD (I : HamSTInstance) {i j : ℕ} (hi : i < I.n) (hj : j < I.n) :
    hamSTAdjBool I i j = (encodeHamST I).getD (2 * I.n + (i * I.n + j)) false := by
  rw [hamSTAdjBool_def, getD_encodeHamST_adj I hi hj]
  simp only [hi, hj, ↓reduceDIte]

/-- Exact correctness of `smallHamSTBool` on all `HamSTInstance`s of order `I.n < 4`. -/
theorem smallHamSTBool_eq_true_iff (I : HamSTInstance) (hlt : I.n < 4) :
    smallHamSTBool I.n I.source.1 I.target.1 (hamSTAdjBool I) = true ↔
      I.graph.HasHamiltonianPathBetween I.source I.target := by
  classical
  rcases I with ⟨n, G, s, t⟩
  dsimp only at hlt ⊢
  have hpos : 0 < n := s.pos
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · simp only [smallHamSTBool, ↓reduceIte, true_iff, SimpleGraph.hasHamiltonianPathBetween_iff]
    obtain rfl : s = t := Subsingleton.elim s t
    exact ⟨.nil, SimpleGraph.Walk.IsHamiltonian.of_subsingleton⟩
  · simp only [smallHamSTBool, OfNat.ofNat_ne_one, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [hamSTAdjBool_eq_getD ⟨2, G, s, t⟩ s.2 t.2, getD_encodeHamST_adj ⟨2, G, s, t⟩ s.2 t.2]
    simp only [decide_eq_true_eq]
    rw [SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv]
    constructor
    · rintro ⟨hne, hadj⟩
      let g : Fin 2 → Fin 2 := fun i ↦ if i.1 = 0 then s else t
      have hginj : Function.Injective g := by
        intro i j hij
        have hg_val := congrArg Fin.val hij
        fin_cases i <;> fin_cases j <;>
          simp only [g, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
            ↓reduceIte] at hg_val ⊢ <;> omega
      let f : Fin 2 ≃ Fin 2 :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
      refine ⟨f, rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      exact hadj
    · rintro ⟨f, hf0, hf1, hfadj⟩
      have hne : s.1 ≠ t.1 := fun heq ↦ by
        have hst : s = t := Fin.ext heq
        rw [← hf0, ← hf1] at hst
        cases f.injective hst
      exact ⟨hne, by simpa only [hf0, hf1] using hfadj ⟨0, by omega⟩⟩
  · simp only [smallHamSTBool, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv]
    constructor
    · rintro ⟨⟨hne, hadj1⟩, hadj2⟩
      have hm_lt : 3 - s.1 - t.1 < 3 := by omega
      let m : Fin 3 := ⟨3 - s.1 - t.1, hm_lt⟩
      rw [hamSTAdjBool_def] at hadj1 hadj2
      simp only [s.2, hm_lt, t.2, ↓reduceDIte, decide_eq_true_eq] at hadj1 hadj2
      let g : Fin 3 → Fin 3 := fun i ↦ if i.1 = 0 then s else if i.1 = 1 then m else t
      have hginj : Function.Injective g := by
        intro i j hij
        have hs_lt := s.2; have ht_lt := t.2
        have hg_val := congrArg Fin.val hij
        fin_cases i <;> fin_cases j <;>
          simp only [g, m, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
            Fin.val_two, Nat.reduceEqDiff, ↓reduceIte] at hg_val ⊢ <;> omega
      let f : Fin 3 ≃ Fin 3 :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
      refine ⟨f, rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      · exact hadj1
      · exact hadj2
    · rintro ⟨f, hf0, hf2, hfadj⟩
      have h01 : (f 0).1 ≠ (f 1).1 := fun h ↦ by cases f.injective (Fin.ext h)
      have h02 : (f 0).1 ≠ (f 2).1 := fun h ↦ by cases f.injective (Fin.ext h)
      have h12 : (f 1).1 ≠ (f 2).1 := fun h ↦ by cases f.injective (Fin.ext h)
      have hf0_eq : f 0 = s := hf0
      have hf2_eq : f 2 = t := hf2
      have hf1_lt := (f 1).2; have hs_lt := s.2; have ht_lt := t.2
      have hne : s.1 ≠ t.1 := by rw [← hf0_eq, ← hf2_eq]; exact h02
      have hm_val : (f 1).1 = 3 - s.1 - t.1 := by
        rw [hf0_eq] at h01 h02; rw [hf2_eq] at h02 h12; omega
      have hm_lt : 3 - s.1 - t.1 < 3 := by omega
      have hf1_eq : f 1 = ⟨3 - s.1 - t.1, hm_lt⟩ := Fin.ext hm_val
      have hsm : G.Adj s ⟨3 - s.1 - t.1, hm_lt⟩ := by
        simpa only [Fin.zero_eta, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, hf0_eq, hf1_eq]
          using hfadj ⟨0, by omega⟩
      have hmt : G.Adj ⟨3 - s.1 - t.1, hm_lt⟩ t := by
        simpa only [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
          show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, hf1_eq, hf2_eq] using hfadj ⟨1, by omega⟩
      refine ⟨⟨hne, ?_⟩, ?_⟩ <;> rw [hamSTAdjBool_def]
      · simp only [s.2, hm_lt, ↓reduceDIte, decide_eq_true_eq]; exact hsm
      · simp only [hm_lt, t.2, ↓reduceDIte, decide_eq_true_eq]; exact hmt

/-- Dankelmann's Karp reduction map from `HamSTInstance` (`Hamiltonian (a, b)-Path`) to
`WienerOrientationInstance` (`Wiener-Orientation`, `main.tex` lines 657–673):
- for `4 ≤ I.n`, maps `I` to `(⟨2 * I.n ^ 3 + I.n + 2, graphGabFin I.graph I.source I.target⟩,
  wienerThresholdM I.n)`,
- for `I.n < 4`, decides `(I.source, I.target)`-Hamiltonicity via `smallHamSTBool` and outputs
  `yesWienerInstance` or `noWienerInstance`. -/
noncomputable def hamSTToWienerOrientation (I : HamSTInstance) : WienerOrientationInstance :=
  if 4 ≤ I.n then
    (⟨2 * I.n ^ 3 + I.n + 2, graphGabFin I.graph I.source I.target⟩, wienerThresholdM I.n)
  else if smallHamSTBool I.n I.source.1 I.target.1 (hamSTAdjBool I) then
    yesWienerInstance
  else
    noWienerInstance

lemma hamSTToWienerOrientation_def (I : HamSTInstance) :
    hamSTToWienerOrientation I =
      if 4 ≤ I.n then
        (⟨2 * I.n ^ 3 + I.n + 2, graphGabFin I.graph I.source I.target⟩, wienerThresholdM I.n)
      else if smallHamSTBool I.n I.source.1 I.target.1 (hamSTAdjBool I) then
        yesWienerInstance
      else
        noWienerInstance := rfl

theorem hamSTToWienerOrientation_of_ge_four {I : HamSTInstance} (h : 4 ≤ I.n) :
    hamSTToWienerOrientation I =
      (⟨2 * I.n ^ 3 + I.n + 2, graphGabFin I.graph I.source I.target⟩, wienerThresholdM I.n) := by
  simp only [hamSTToWienerOrientation_def, h, ↓reduceIte]

theorem hamSTToWienerOrientation_of_lt_four {I : HamSTInstance} (h : I.n < 4) :
    hamSTToWienerOrientation I =
      if smallHamSTBool I.n I.source.1 I.target.1 (hamSTAdjBool I) then
        yesWienerInstance
      else
        noWienerInstance := by
  have hnot : ¬ (4 ≤ I.n) := not_le.mpr h
  simp only [hamSTToWienerOrientation_def, hnot, ↓reduceIte]

/-- Exact soundness and completeness of Dankelmann's Section 3 Karp reduction (`main.tex`
lines 657–673): `hamSTToWienerOrientation I ∈ wienerOrientationLanguage` if and only if
`I ∈ hamSTLanguage`. -/
theorem hamSTToWienerOrientation_mem_iff (I : HamSTInstance) :
    hamSTToWienerOrientation I ∈ wienerOrientationLanguage ↔ I ∈ hamSTLanguage := by
  by_cases hn : 4 ≤ I.n
  · rw [hamSTToWienerOrientation_of_ge_four hn, mem_wienerOrientationLanguage_iff,
      mem_hamSTLanguage_iff]
    exact (la_hamilton_iff_large_wiener_fin hn I.graph I.source I.target).symm
  · have hlt : I.n < 4 := Nat.lt_of_not_ge hn
    rw [hamSTToWienerOrientation_of_lt_four hlt, mem_hamSTLanguage_iff]
    cases hbool : smallHamSTBool I.n I.source.1 I.target.1 (hamSTAdjBool I)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun hm ↦ absurd hm noWienerInstance_not_mem, fun hham ↦
        absurd ((smallHamSTBool_eq_true_iff I hlt).mpr hham) (by simp [hbool])⟩
    · simp only [↓reduceIte]
      exact ⟨fun _ ↦ (smallHamSTBool_eq_true_iff I hlt).mp hbool, fun _ ↦ yesWienerInstance_mem⟩

end Papers.arxiv_2209_08946
