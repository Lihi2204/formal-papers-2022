module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, "On the Erd\H{o}s-Tuza-Valtr
   Conjecture", arXiv:2206.04260, https://arxiv.org/abs/2206.04260. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2206_04260.GonsAndConjectures

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Slope Labelings, the $\alpha$-Statistic, the $(\alpha, \beta)$-Plane, and Laced Cups

This module formalizes slope labelings, the $\alpha$-statistic, the grid simplex upper bound for
$a$-cap, $b$-cup free configurations, the $(\alpha, \beta)$-plane structure of 4-cap free
configurations, and interweaved and laced cups in Lean with standard axioms:

1. **Slope labelings on $a$-cap free configurations**: `SlopeLabeling`
   (`Configuration.SlopeLabeling`), maximum cap lengths starting with a given edge
   (`Configuration.maxCapLenStartingWithEdge`), canonical slope labeling existence
   (`Configuration.canonicalSlopeLabeling`, `Configuration.exists_slopeLabeling`), subconfiguration
   restriction (`SlopeLabeling.restrict`), and mirror reflection (`SlopeLabeling.op`).
2. **The $\alpha$-statistic, grid simplex $T_{a, b}$, and set-theoretic cups-caps upper bound**:
   coordinate map `SlopeLabeling.alphaCoord`, tuple map `SlopeLabeling.alphaStat`, leftmost-vertex
   evaluation `SlopeLabeling.alphaCoord_min_eq_one`, grid simplex `GridSimplex` with cardinality
   $\binom{a + b - 4}{a - 2}$ (`card_gridSimplex`), monotonicity and injectivity of the
   $\alpha$-statistic (`SlopeLabeling.alphaStat_mem_gridSimplex`, `SlopeLabeling.injOn_alphaStat`),
   and the set-theoretic cups-caps bound `Configuration.card_le_choose_of_isCapFree_isCupFree`.
3. **The $(\alpha, \beta)$-plane, interweaved cups, and laced cups**: label-1 left cup extension and
   label-2 right cup extension in 4-cap free configurations, $(\alpha, \beta)$ coordinate aliases
   (`SlopeLabeling.alpha`, `SlopeLabeling.beta`) and labeling-independent maximum cup length ending
   at a vertex (`Configuration.maxCupLenEndingAt`), horizontal and vertical sorting in the
   $(\alpha, \beta)$-plane, interweaved cups (`Configuration.AreInterweaved`), laced cups
   (`Configuration.IsLaced`) with truncation characterization `Configuration.isLaced_iff_exists_ge`,
   and mirror-reflection symmetry (`Configuration.areInterweaved_op_iff`,
   `Configuration.isLaced_op_iff`).

## Main declarations

- `Papers.arxiv_2206_04260.SlopeLabeling`,
  `Papers.arxiv_2206_04260.Configuration.canonicalSlopeLabeling`,
  `Papers.arxiv_2206_04260.Configuration.exists_slopeLabeling`,
  `Papers.arxiv_2206_04260.SlopeLabeling.restrict`,
  `Papers.arxiv_2206_04260.SlopeLabeling.op`: slope labelings, canonical construction,
  restriction, and mirror reflection.
- `Papers.arxiv_2206_04260.SlopeLabeling.alphaCoord`,
  `Papers.arxiv_2206_04260.SlopeLabeling.alphaStat`,
  `Papers.arxiv_2206_04260.GridSimplex`,
  `Papers.arxiv_2206_04260.card_gridSimplex`,
  `Papers.arxiv_2206_04260.SlopeLabeling.injOn_alphaStat`,
  `Papers.arxiv_2206_04260.Configuration.card_le_choose_of_isCapFree_isCupFree`: the
  $\alpha$-statistic, grid simplex cardinality, injectivity, and set-theoretic cups-caps upper
  bound.
- `Papers.arxiv_2206_04260.SlopeLabeling.alpha`,
  `Papers.arxiv_2206_04260.SlopeLabeling.beta`,
  `Papers.arxiv_2206_04260.Configuration.maxCupLenEndingAt`,
  `Papers.arxiv_2206_04260.SlopeLabeling.lt_iff_alpha_lt_of_beta_eq`,
  `Papers.arxiv_2206_04260.SlopeLabeling.lt_iff_beta_lt_of_alpha_eq`: $(\alpha, \beta)$-plane
  coordinates and row/column monotonicity.
- `Papers.arxiv_2206_04260.Configuration.AreInterweaved`,
  `Papers.arxiv_2206_04260.Configuration.IsLaced`,
  `Papers.arxiv_2206_04260.Configuration.isLaced_iff_exists_ge`,
  `Papers.arxiv_2206_04260.Configuration.areInterweaved_op_iff`,
  `Papers.arxiv_2206_04260.Configuration.isLaced_op_iff`: interweaved and laced cups and mirror
  symmetry.

## Source correspondence

- Section `\label{sec:statistic}`:
  - `\label{def:label}`: `SlopeLabeling`.
  - `\label{thm:label}`: `Configuration.maxCapLenStartingWithEdge`,
    `Configuration.canonicalSlopeLabeling`, `Configuration.exists_slopeLabeling`.
  - Restriction and reflection: `SlopeLabeling.restrict`, `SlopeLabeling.op`.
  - $\alpha$-statistic and grid simplex: `SlopeLabeling.alphaCoord`, `SlopeLabeling.alphaStat`,
    `SlopeLabeling.alphaCoord_min_eq_one`, `GridSimplex`, `card_gridSimplex`.
  - `\label{thm:inj}` and `\label{thm:capcup-set}` (upper bound):
    `SlopeLabeling.alphaStat_mem_gridSimplex`, `SlopeLabeling.injOn_alphaStat`,
    `Configuration.card_le_choose_of_isCapFree_isCupFree`,
    `Configuration.exists_isACap_or_isACup_of_choose_lt_card`.
- Section `\label{sec:alpha-beta}`:
  - Cup extensions and $(\alpha, \beta)$ aliases: `SlopeLabeling.insert_left_isCup_of_eq_one`,
    `SlopeLabeling.insert_right_isCup_of_eq_two`, `SlopeLabeling.alpha`, `SlopeLabeling.beta`,
    `Configuration.maxCupLenEndingAt`.
  - `\label{lem:4capfree}`: `SlopeLabeling.label_eq_one_of_beta_eq`,
    `SlopeLabeling.lt_iff_alpha_lt_of_beta_eq`, `SlopeLabeling.label_eq_two_of_alpha_eq`,
    `SlopeLabeling.lt_iff_beta_lt_of_alpha_eq`.
  - `\label{def:inter-laced}`, `\label{lem:laced-mirror}`:
    `Configuration.AreInterweaved`, `Configuration.IsLaced`,
    `Configuration.isLaced_iff_exists_ge`, `Configuration.areInterweaved_op_iff`,
    `Configuration.isLaced_op_iff`.

## Formalization Notes

- In Section `\label{sec:statistic}` (`arXiv:2206.04260`, line 605), the remark following the
  definition of $\alpha_i(p)$ states that the *rightmost* point $p$ satisfies $\alpha_i(p) = 1$ for
  every $i$. Because $\alpha_i(p)$ counts cups *ending* at $p$ (i.e. with maximum vertex $p$), it is
  instead the *leftmost* vertex `S.verts.min' h` that admits no cup of size at least 2 ending at it
  and therefore satisfies $\alpha_i(p) = 1$ (`SlopeLabeling.alphaCoord_min_eq_one`), whereas the
  rightmost vertex of a 2-element 4-cap, 3-cup free configuration has $\alpha_1(p) = 2$
  (`exists_alphaCoord_max_ne_one`). No subsequent proof in the paper uses the line-605 remark.
-/

public section

namespace Papers.arxiv_2206_04260

/-! ### Preliminary cap, cup, and edge lemmas -/

section Preliminaries

variable {V : Type*} [LinearOrder V]

/-- Every two-element subset `{x, y}` with `x < y` starts with the edge `(x, y)`. -/
lemma startsWithEdge_pair {x y : V} (hxy : x < y) : StartsWithEdge x y {x, y} := by
  rw [startsWithEdge_iff]
  refine ⟨by simp, by simp, hxy, fun w hw ↦ ?_, fun w hw hwne ↦ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · rcases hw with rfl | rfl; exacts [le_rfl, hxy.le]
  · rcases hw with rfl | rfl; exacts [(hwne rfl).elim, le_rfl]

/-- Every two-element subset `{x, y}` with `x < y` ends with the edge `(x, y)`. -/
lemma endsWithEdge_pair {x y : V} (hxy : x < y) : EndsWithEdge x y {x, y} := by
  rw [endsWithEdge_iff]
  refine ⟨by simp, by simp, hxy, fun w hw ↦ ?_, fun w hw hwne ↦ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · rcases hw with rfl | rfl; exacts [hxy.le, le_rfl]
  · rcases hw with rfl | rfl; exacts [le_rfl, (hwne rfl).elim]

@[simp] lemma Configuration.restrict_isEdge_iff {S : Configuration V} {S' : Finset V} {x y : V} :
    (S.restrict S').IsEdge x y ↔ x ∈ S' ∧ y ∈ S' ∧ S.IsEdge x y := by
  rw [isEdge_iff, isEdge_iff, restrict_verts, Finset.mem_inter, Finset.mem_inter]; tauto
@[simp] lemma Configuration.op_isEdge_toDual_iff {S : Configuration V} {x y : V} :
    S.op.IsEdge (OrderDual.toDual y) (OrderDual.toDual x) ↔ S.IsEdge x y := by
  rw [isEdge_iff, isEdge_iff, op_verts, mem_finsetOp_toDual, mem_finsetOp_toDual,
    OrderDual.toDual_lt_toDual]; tauto
lemma Configuration.op_isEdge_iff {S : Configuration V} {u v : Vᵒᵈ} :
    S.op.IsEdge u v ↔ S.IsEdge (OrderDual.ofDual v) (OrderDual.ofDual u) := by
  conv_lhs => rw [← OrderDual.toDual_ofDual u, ← OrderDual.toDual_ofDual v]
  exact S.op_isEdge_toDual_iff
@[simp] lemma Configuration.restrict_isCupEndingAt_iff {S : Configuration V} {S' C : Finset V}
    {x : V} : (S.restrict S').IsCupEndingAt x C ↔ C ⊆ S' ∧ S.IsCupEndingAt x C := by
  rw [isCupEndingAt_iff, isCupEndingAt_iff, restrict_isCup_iff, and_assoc]
@[simp] lemma Configuration.restrict_isCupStartingAt_iff {S : Configuration V} {S' C : Finset V}
    {x : V} : (S.restrict S').IsCupStartingAt x C ↔ C ⊆ S' ∧ S.IsCupStartingAt x C := by
  rw [isCupStartingAt_iff, isCupStartingAt_iff, restrict_isCup_iff, and_assoc]

/-- Any `k`-cap in `S` with `1 ≤ a ≤ k` contains an `a`-cap subset. -/
lemma Configuration.IsACap.exists_le {S : Configuration V} {k a : ℕ} {C : Finset V}
    (hC : S.IsACap k C) (ha1 : 1 ≤ a) (hak : a ≤ k) : ∃ C' ⊆ C, S.IsACap a C' := by
  classical
  induction k generalizing C with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hak with rfl | hlt
    · exact ⟨C, Finset.Subset.rfl, hC⟩
    · obtain ⟨_, _, hcap'⟩ := Configuration.IsCap.erase_min hC (by omega) hC.nonempty
      obtain ⟨C', hsub, hC'⟩ := ih hcap'.isACap (by omega)
      exact ⟨C', hsub.trans (Finset.erase_subset _ _), hC'⟩

/-- In an `a`-cap free configuration (`1 ≤ a`), every `k`-cap satisfies `k < a`. -/
lemma Configuration.IsACap.lt_of_isCapFree {S : Configuration V} {k a : ℕ} {C : Finset V}
    (hC : S.IsACap k C) (ha : 1 ≤ a) (hfree : S.IsCapFree a) : k < a := by
  by_contra hge; obtain ⟨C', _, hC'⟩ := hC.exists_le ha (by omega)
  exact (Configuration.isCapFree_iff.mp hfree) ⟨C', hC'⟩

/-- In a `b`-cup free configuration (`1 ≤ b`), every `k`-cup satisfies `k < b`. -/
lemma Configuration.IsACup.lt_of_isCupFree {S : Configuration V} {k b : ℕ} {C : Finset V}
    (hC : S.IsACup k C) (hb : 1 ≤ b) (hfree : S.IsCupFree b) : k < b := by
  by_contra hge; have hne := hC.nonempty
  have hstart : S.IsCupStartingAt (C.min' hne) C :=
    Configuration.isCupStartingAt_iff.mpr ⟨hC.isCup, hne, rfl⟩
  obtain ⟨C', _, hC', _, _⟩ :=
    Configuration.IsCup.exists_prefix_of_le hstart hb (by rw [hC.card_eq]; omega)
  exact (Configuration.isCupFree_iff.mp hfree) ⟨C', hC'⟩

/-- Every weak `n`-gon free configuration (`2 ≤ n`) is `n`-cap free. -/
lemma Configuration.IsWeakNGonFree.isCapFree {S : Configuration V} {n : ℕ} (hn : 2 ≤ n)
    (h : S.IsWeakNGonFree n) : S.IsCapFree n := by
  rw [isCapFree_iff]; exact fun ⟨_, hC⟩ ↦ (isWeakNGonFree_iff.mp h) (hC.hasWeakNGon hn)

/-- Every weak `n`-gon free configuration (`2 ≤ n`) is `n`-cup free. -/
lemma Configuration.IsWeakNGonFree.isCupFree {S : Configuration V} {n : ℕ} (hn : 2 ≤ n)
    (h : S.IsWeakNGonFree n) : S.IsCupFree n := by
  rw [isCupFree_iff]; exact fun ⟨_, hC⟩ ↦ (isWeakNGonFree_iff.mp h) (hC.hasWeakNGon hn)

end Preliminaries

/-! ### Slope labelings, canonical existence, restriction, and mirror reflection -/

section SlopeLabeling

/-- A slope labeling of a configuration `S` with parameter `a` assigns to each edge `x < y` of `S`
a label in `{1, ..., a - 2}` (normalized to `0` outside edges) such that `s x y ≤ s y z` on any
three vertices `x < y < z` of `S` forces `{x, y, z}` to be an ordered 3-cup. -/
structure SlopeLabeling {V : Type*} [LinearOrder V] (S : Configuration V) (a : ℕ) where
  /-- Underlying edge-label function, normalized to `0` outside edges of `S`. -/
  toFun : V → V → ℕ
  /-- Non-edges carry the normalized value `0`. -/
  eq_zero_of_not_isEdge : ∀ ⦃x y : V⦄, ¬ S.IsEdge x y → toFun x y = 0
  /-- Every edge `x < y` of `S` receives a label in `{1, ..., a - 2}`. -/
  mem_Icc : ∀ ⦃x y : V⦄, S.IsEdge x y → toFun x y ∈ Finset.Icc 1 (a - 2)
  /-- Non-decreasing labels on `x < y < z` in `S` force `{x, y, z}` to form an ordered 3-cup. -/
  isOrderedCup3_of_le : ∀ ⦃x y z : V⦄, x ∈ S.verts → y ∈ S.verts → z ∈ S.verts →
    x < y → y < z → toFun x y ≤ toFun y z → S.IsOrderedCup3 x y z

/-- Dot-notation alias `S.SlopeLabeling a` for `SlopeLabeling S a`. -/
abbrev Configuration.SlopeLabeling {V : Type*} [LinearOrder V] (S : Configuration V) (a : ℕ) :=
  Papers.arxiv_2206_04260.SlopeLabeling S a

variable {V : Type*} [LinearOrder V]

instance instCoeFunSlopeLabeling {S : Configuration V} {a : ℕ} :
    CoeFun (S.SlopeLabeling a) (fun _ ↦ V → V → ℕ) :=
  ⟨SlopeLabeling.toFun⟩

@[ext] lemma SlopeLabeling.ext {S : Configuration V} {a : ℕ} {s₁ s₂ : S.SlopeLabeling a}
    (h : ∀ ⦃x y : V⦄, S.IsEdge x y → s₁ x y = s₂ x y) : s₁ = s₂ := by
  have hfun : s₁.toFun = s₂.toFun := funext fun x ↦ funext fun y ↦ by
    by_cases he : S.IsEdge x y
    · exact h he
    · exact (s₁.eq_zero_of_not_isEdge he).trans (s₂.eq_zero_of_not_isEdge he).symm
  cases s₁; cases s₂; congr

lemma SlopeLabeling.one_le {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a) {x y : V}
    (he : S.IsEdge x y) : 1 ≤ s x y := by exact (Finset.mem_Icc.mp (s.mem_Icc he)).1
lemma SlopeLabeling.le_sub_two {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a) {x y : V}
    (he : S.IsEdge x y) : s x y ≤ a - 2 := by exact (Finset.mem_Icc.mp (s.mem_Icc he)).2
lemma SlopeLabeling.three_le_of_isEdge {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a)
    {x y : V} (he : S.IsEdge x y) : 3 ≤ a := by
  have := s.one_le he; have := s.le_sub_two he; omega

/-- Maximum size of a cap in `S` starting with the edge `(x, y)`. -/
noncomputable def Configuration.maxCapLenStartingWithEdge (S : Configuration V) (x y : V) : ℕ :=
  sSup { k : ℕ | ∃ C : Finset V, S.IsACap k C ∧ StartsWithEdge x y C }

lemma Configuration.maxCapLenStartingWithEdge_def (S : Configuration V) (x y : V) :
    S.maxCapLenStartingWithEdge x y =
      sSup { k : ℕ | ∃ C : Finset V, S.IsACap k C ∧ StartsWithEdge x y C } := by rfl

private lemma bddAbove_capLenStartingWithEdge (S : Configuration V) (x y : V) :
    BddAbove { k : ℕ | ∃ C : Finset V, S.IsACap k C ∧ StartsWithEdge x y C } :=
  ⟨S.verts.card, fun _ ⟨_, hC, _⟩ ↦ hC.card_eq ▸ Finset.card_le_card hC.subset⟩
private lemma nonempty_capLenStartingWithEdge_of_isEdge {S : Configuration V} {x y : V}
    (he : S.IsEdge x y) :
    ({ k : ℕ | ∃ C : Finset V, S.IsACap k C ∧ StartsWithEdge x y C }).Nonempty := by
  rw [Configuration.isEdge_iff] at he
  exact ⟨2, {x, y}, S.isACap_two_pair he.1 he.2.1 he.2.2, startsWithEdge_pair he.2.2⟩

/-- Any cap of size `k` starting with `(x, y)` has `k ≤ S.maxCapLenStartingWithEdge x y`. -/
lemma Configuration.le_maxCapLenStartingWithEdge {S : Configuration V} {x y : V} {k : ℕ}
    {C : Finset V} (hC : S.IsACap k C) (hstart : StartsWithEdge x y C) :
    k ≤ S.maxCapLenStartingWithEdge x y := by
  exact le_csSup (bddAbove_capLenStartingWithEdge S x y) ⟨C, hC, hstart⟩

/-- For every edge `x < y` of `S`, the maximum cap length starting with `(x, y)` is at least `2`. -/
lemma Configuration.two_le_maxCapLenStartingWithEdge {S : Configuration V} {x y : V}
    (he : S.IsEdge x y) : 2 ≤ S.maxCapLenStartingWithEdge x y := by
  rw [isEdge_iff] at he
  exact S.le_maxCapLenStartingWithEdge (S.isACap_two_pair he.1 he.2.1 he.2.2)
    (startsWithEdge_pair he.2.2)

/-- For every edge `x < y` of `S`, there exists a cap of size `S.maxCapLenStartingWithEdge x y`
starting with `(x, y)`. -/
lemma Configuration.exists_isACap_maxCapLenStartingWithEdge {S : Configuration V} {x y : V}
    (he : S.IsEdge x y) :
    ∃ C : Finset V, S.IsACap (S.maxCapLenStartingWithEdge x y) C ∧ StartsWithEdge x y C := by
  exact Nat.sSup_mem (nonempty_capLenStartingWithEdge_of_isEdge he)
    (bddAbove_capLenStartingWithEdge S x y)

/-- In an `a`-cap free configuration (`1 ≤ a`), every edge `x < y` satisfies `3 ≤ a` and
`S.maxCapLenStartingWithEdge x y ≤ a - 1`. -/
lemma Configuration.maxCapLenStartingWithEdge_le_sub_one {S : Configuration V} {a : ℕ} {x y : V}
    (ha : 1 ≤ a) (hcap : S.IsCapFree a) (he : S.IsEdge x y) :
    3 ≤ a ∧ S.maxCapLenStartingWithEdge x y ≤ a - 1 := by
  obtain ⟨C, hC, _⟩ := S.exists_isACap_maxCapLenStartingWithEdge he
  have := hC.lt_of_isCapFree ha hcap; have := S.two_le_maxCapLenStartingWithEdge he
  exact ⟨by omega, by omega⟩

/-- The canonical slope labeling of an `a`-cap free configuration (`1 ≤ a`), assigning to each edge
`x < y` the value `S.maxCapLenStartingWithEdge x y - 1` (and `0` outside edges). -/
noncomputable def Configuration.canonicalSlopeLabeling (S : Configuration V) {a : ℕ}
    (ha : 1 ≤ a) (hcap : S.IsCapFree a) : S.SlopeLabeling a where
  toFun x y := by classical exact if S.IsEdge x y then S.maxCapLenStartingWithEdge x y - 1 else 0
  eq_zero_of_not_isEdge _ _ _ := by classical split_ifs; rfl
  mem_Icc x y he := by
    classical split_ifs
    have := S.two_le_maxCapLenStartingWithEdge he
    obtain ⟨_, _⟩ := S.maxCapLenStartingWithEdge_le_sub_one ha hcap he
    rw [Finset.mem_Icc]; omega
  isOrderedCup3_of_le x y z hx hy hz hxy hyz hle := by
    classical
    have he_xy : S.IsEdge x y := isEdge_iff.mpr ⟨hx, hy, hxy⟩
    have he_yz : S.IsEdge y z := isEdge_iff.mpr ⟨hy, hz, hyz⟩
    have hle' : S.maxCapLenStartingWithEdge x y - 1 ≤ S.maxCapLenStartingWithEdge y z - 1 := by
      simpa [he_xy, he_yz] using hle
    by_contra hnotcup
    have hcap3 := (S.isOrderedCap3_iff_not_isOrderedCup3 hx hy hz hxy hyz).mpr hnotcup
    obtain ⟨C, hC, hstart⟩ := S.exists_isACap_maxCapLenStartingWithEdge he_yz
    have hne := hC.nonempty
    have hmin : C.min' hne = y := hstart.min'_eq hne
    have hcap_ins : S.IsCap (insert x C) :=
      hC.isCap.insert_left hx hne (hmin ▸ hxy) fun q r hs ↦ by
        obtain ⟨h1, h2⟩ := hs.unique hstart; subst q; subst r; exact hcap3
    have hcard_ins : (insert x C).card = S.maxCapLenStartingWithEdge y z + 1 := by
      rw [card_insert_of_lt_min' hne (hmin ▸ hxy), hC.card_eq]
    have hstart_ins : StartsWithEdge x y (insert x C) :=
      hmin ▸ startsWithEdge_insert_left hne (hmin ▸ hxy)
    have hext_le :=
      S.le_maxCapLenStartingWithEdge (isACap_iff.mpr ⟨hcap_ins, hcard_ins⟩) hstart_ins
    have h2_yz := S.two_le_maxCapLenStartingWithEdge he_yz
    omega

@[simp] lemma Configuration.canonicalSlopeLabeling_apply_of_isEdge {S : Configuration V} {a : ℕ}
    (ha : 1 ≤ a) (hcap : S.IsCapFree a) {x y : V} (he : S.IsEdge x y) :
    S.canonicalSlopeLabeling ha hcap x y = S.maxCapLenStartingWithEdge x y - 1 := by
  dsimp [canonicalSlopeLabeling]; split_ifs; rfl

/-- Every `a`-cap free configuration (`1 ≤ a`) admits at least one slope labeling. -/
theorem Configuration.exists_slopeLabeling {S : Configuration V} {a : ℕ}
    (ha : 1 ≤ a) (hcap : S.IsCapFree a) : Nonempty (S.SlopeLabeling a) := by
  exact ⟨S.canonicalSlopeLabeling ha hcap⟩

/-- Canonical slope labeling of a 4-cap free configuration. -/
noncomputable def Configuration.canonicalSlopeLabelingFour {S : Configuration V}
    (hcap : S.IsCapFree 4) : S.SlopeLabeling 4 :=
  S.canonicalSlopeLabeling (by decide) hcap

/-- Every 4-cap free configuration admits a slope labeling with labels in `{1, 2}`. -/
theorem Configuration.exists_slopeLabeling_four {S : Configuration V}
    (hcap : S.IsCapFree 4) : Nonempty (S.SlopeLabeling 4) := by
  exact ⟨S.canonicalSlopeLabelingFour hcap⟩

/-- Restricting a slope labeling of `S` to an induced subconfiguration `S.restrict S'` yields a
slope labeling of `S.restrict S'`. -/
noncomputable def SlopeLabeling.restrict {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (S' : Finset V) : (S.restrict S').SlopeLabeling a where
  toFun x y := by classical exact if (S.restrict S').IsEdge x y then s x y else 0
  eq_zero_of_not_isEdge _ _ _ := by classical split_ifs; rfl
  mem_Icc x y he := by classical split_ifs; exact s.mem_Icc (S.restrict_isEdge_iff.mp he).2.2
  isOrderedCup3_of_le x y z hx hy hz hxy hyz hle := by
    classical
    have he_xy : (S.restrict S').IsEdge x y := Configuration.isEdge_iff.mpr ⟨hx, hy, hxy⟩
    have he_yz : (S.restrict S').IsEdge y z := Configuration.isEdge_iff.mpr ⟨hy, hz, hyz⟩
    have hle' : s x y ≤ s y z := by simpa [he_xy, he_yz] using hle
    rw [Configuration.restrict_verts, Finset.mem_inter] at hx hy hz
    exact Configuration.restrict_isOrderedCup3_iff.mpr
      ⟨hx.2, hy.2, hz.2, s.isOrderedCup3_of_le hx.1 hy.1 hz.1 hxy hyz hle'⟩

@[simp, grind =] lemma SlopeLabeling.restrict_apply_of_isEdge {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (S' : Finset V) {x y : V} (he : (S.restrict S').IsEdge x y) :
    s.restrict S' x y = s x y := by dsimp [restrict]; split_ifs; rfl

/-- Mirror reflection `s.op` of a slope labeling `s` of `S`, assigning `a - 1 - s x y` to the
reflected edge `(toDual y, toDual x)` of `S.op`. -/
noncomputable def SlopeLabeling.op {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) : S.op.SlopeLabeling a where
  toFun u v := by
    classical
    exact if S.op.IsEdge u v then a - 1 - s (OrderDual.ofDual v) (OrderDual.ofDual u) else 0
  eq_zero_of_not_isEdge _ _ _ := by classical split_ifs; rfl
  mem_Icc u v he := by
    classical split_ifs; have he' := S.op_isEdge_iff.mp he
    have := s.one_le he'; have := s.le_sub_two he'; rw [Finset.mem_Icc]; omega
  isOrderedCup3_of_le u v w hu hv hw huv hvw hle := by
    classical
    have he_uv : S.op.IsEdge u v := Configuration.isEdge_iff.mpr ⟨hu, hv, huv⟩
    have he_vw : S.op.IsEdge v w := Configuration.isEdge_iff.mpr ⟨hv, hw, hvw⟩
    let z := OrderDual.ofDual u; let y := OrderDual.ofDual v; let x := OrderDual.ofDual w
    have he_yz : S.IsEdge y z := S.op_isEdge_iff.mp he_uv
    have he_xy : S.IsEdge x y := S.op_isEdge_iff.mp he_vw
    have hle' : a - 1 - s y z ≤ a - 1 - s x y := by simpa [he_uv, he_vw, x, y, z] using hle
    have := s.one_le he_yz; have := s.le_sub_two he_yz
    have := s.one_le he_xy; have := s.le_sub_two he_xy
    have hs_le : s x y ≤ s y z := by omega
    rw [Configuration.isEdge_iff] at he_xy he_yz
    have hcup3 := s.isOrderedCup3_of_le he_xy.1 he_xy.2.1 he_yz.2.1 he_xy.2.2 he_yz.2.2 hs_le
    simpa [x, y, z] using (S.isOrderedCup3_op_iff x y z).mpr hcup3

@[simp, grind =] lemma SlopeLabeling.op_apply_of_isEdge {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) {x y : V} (he : S.IsEdge x y) :
    s.op (OrderDual.toDual y) (OrderDual.toDual x) = a - 1 - s x y := by
  have hop := S.op_isEdge_toDual_iff.mpr he; dsimp [op]; split_ifs; rfl

@[simp] lemma SlopeLabeling.op_op_apply {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (x y : V) : s.op.op x y = s x y := by
  by_cases he : S.IsEdge x y
  · have := s.one_le he; have := s.le_sub_two he
    have hval := s.op.op_apply_of_isEdge (S.op_isEdge_toDual_iff.mpr he)
    rw [s.op_apply_of_isEdge he] at hval
    change s.op.op x y = a - 1 - (a - 1 - s x y) at hval; omega
  · have hne_op2 : ¬ S.op.op.IsEdge x y := by rw [S.op_op]; exact he
    rw [s.op.op.eq_zero_of_not_isEdge hne_op2, s.eq_zero_of_not_isEdge he]

private lemma cast_slopeLabeling_apply {S₁ S₂ : Configuration V} {a : ℕ} (hS : S₁ = S₂)
    (t : S₁.SlopeLabeling a) (x y : V) : (hS ▸ t : S₂.SlopeLabeling a) x y = t x y := by
  subst hS; rfl

/-- Reflecting a slope labeling twice recovers the original slope labeling along `S.op_op`. -/
lemma SlopeLabeling.op_op {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a) :
    S.op_op ▸ s.op.op = s := by
  ext x y _
  exact (cast_slopeLabeling_apply (S₁ := S.op.op) (S₂ := S) S.op_op s.op.op x y).trans
    (s.op_op_apply x y)

end SlopeLabeling

/-! ### The $\alpha$-statistic, grid simplex $T_{a, b}$, injectivity, and cups-caps upper bound -/

section AlphaStatisticAndGridSimplex

variable {V : Type*} [LinearOrder V]

/-- The $i$-th $\alpha$-coordinate $\alpha_i(p)$ of a point `p` with respect to a slope labeling
`s`: the maximum size of a cup ending at `p` whose final edge has label at most `i`, or `1` when no
such cup exists. -/
noncomputable def SlopeLabeling.alphaCoord {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (i : ℕ) (p : V) : ℕ :=
  max 1 (sSup { k : ℕ | ∃ C : Finset V,
    S.IsACup k C ∧ S.IsCupEndingAt p C ∧ ∃ q : V, EndsWithEdge q p C ∧ s q p ≤ i })

lemma SlopeLabeling.alphaCoord_def {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (i : ℕ) (p : V) :
    s.alphaCoord i p = max 1 (sSup { k : ℕ | ∃ C : Finset V,
      S.IsACup k C ∧ S.IsCupEndingAt p C ∧ ∃ q : V, EndsWithEdge q p C ∧ s q p ≤ i }) := by rfl

private lemma bddAbove_alphaCupSet {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a)
    (i : ℕ) (p : V) :
    BddAbove { k : ℕ | ∃ C : Finset V,
      S.IsACup k C ∧ S.IsCupEndingAt p C ∧ ∃ q : V, EndsWithEdge q p C ∧ s q p ≤ i } :=
  ⟨S.verts.card, fun _ ⟨_, hC, _, _⟩ ↦ hC.card_eq ▸ Finset.card_le_card hC.subset⟩

/-- Every $\alpha$-coordinate is at least `1`. -/
lemma SlopeLabeling.one_le_alphaCoord {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a)
    (i : ℕ) (p : V) : 1 ≤ s.alphaCoord i p := by exact le_max_left _ _

/-- Every cup `C` ending at `p` with final edge `(q, p)` of label `s q p ≤ i` has cardinality at
most `s.alphaCoord i p`. -/
lemma SlopeLabeling.card_le_alphaCoord_of_endsWithEdge {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) {i : ℕ} {p q : V} {C : Finset V}
    (hcup : S.IsCupEndingAt p C) (hend : EndsWithEdge q p C) (hle : s q p ≤ i) :
    C.card ≤ s.alphaCoord i p := by
  have hmem : C.card ∈ { k : ℕ | ∃ C' : Finset V,
      S.IsACup k C' ∧ S.IsCupEndingAt p C' ∧ ∃ q' : V, EndsWithEdge q' p C' ∧ s q' p ≤ i } :=
    ⟨C, Configuration.isACup_iff.mpr ⟨(Configuration.isCupEndingAt_iff.mp hcup).1, rfl⟩,
      hcup, q, hend, hle⟩
  exact (le_csSup (bddAbove_alphaCupSet s i p) hmem).trans (le_max_right _ _)

/-- Whenever `2 ≤ s.alphaCoord i p`, there exists a cup `C` of size `s.alphaCoord i p` ending at `p`
with final edge `(q, p)` satisfying `s q p ≤ i`. -/
lemma SlopeLabeling.exists_isACup_of_two_le_alphaCoord {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) {i : ℕ} {p : V} (h2 : 2 ≤ s.alphaCoord i p) :
    ∃ C : Finset V, ∃ q : V,
      S.IsACup (s.alphaCoord i p) C ∧ S.IsCupEndingAt p C ∧ EndsWithEdge q p C ∧ s q p ≤ i := by
  let A := { k : ℕ | ∃ C : Finset V,
    S.IsACup k C ∧ S.IsCupEndingAt p C ∧ ∃ q : V, EndsWithEdge q p C ∧ s q p ≤ i }
  have h2' : 2 ≤ max 1 (sSup A) := h2
  have hsup_eq : s.alphaCoord i p = sSup A := by
    change max 1 (sSup A) = sSup A
    rcases le_total 1 (sSup A) with hle | hle
    · exact max_eq_right hle
    · rw [max_eq_left hle] at h2'; omega
  have hne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, csSup_empty, Nat.bot_eq_zero] at hsup_eq; omega
  obtain ⟨C, hC, hend_p, q, hend_qp, hle⟩ := Nat.sSup_mem hne (bddAbove_alphaCupSet s i p)
  exact ⟨C, q, hsup_eq ▸ hC, hend_p, hend_qp, hle⟩

/-- In a `b`-cup free configuration (`2 ≤ b`), every $\alpha$-coordinate is at most `b - 1`. -/
lemma SlopeLabeling.alphaCoord_le_sub_one {S : Configuration V} {a b : ℕ} (s : S.SlopeLabeling a)
    (hb : 2 ≤ b) (hcup : S.IsCupFree b) (i : ℕ) (p : V) : s.alphaCoord i p ≤ b - 1 := by
  let A := { k : ℕ | ∃ C : Finset V,
    S.IsACup k C ∧ S.IsCupEndingAt p C ∧ ∃ q : V, EndsWithEdge q p C ∧ s q p ≤ i }
  change max 1 (sSup A) ≤ b - 1; rw [max_le_iff]; refine ⟨by omega, ?_⟩
  by_cases hne : A.Nonempty
  · refine csSup_le hne fun k ⟨_, hC, _, _⟩ ↦ ?_
    have := hC.lt_of_isCupFree (by omega) hcup; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]; omega

/-- Monotonicity of $\alpha_i(p)$ in the label threshold `i`. -/
lemma SlopeLabeling.alphaCoord_mono {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (p : V) : s.alphaCoord i₁ p ≤ s.alphaCoord i₂ p := by
  rcases lt_or_ge (s.alphaCoord i₁ p) 2 with h1 | h2
  · have := s.one_le_alphaCoord i₁ p; have := s.one_le_alphaCoord i₂ p; omega
  · obtain ⟨C, q, hC, hend_p, hend_qp, hle⟩ := s.exists_isACup_of_two_le_alphaCoord h2
    rw [← hC.card_eq]; exact s.card_le_alphaCoord_of_endsWithEdge hend_p hend_qp (hle.trans hi)

/-- Restriction monotonicity: restricting `S` to `S'` can only decrease $\alpha_i(p)$. -/
lemma SlopeLabeling.alphaCoord_restrict_le {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a)
    (S' : Finset V) (i : ℕ) (p : V) : (s.restrict S').alphaCoord i p ≤ s.alphaCoord i p := by
  rcases lt_or_ge ((s.restrict S').alphaCoord i p) 2 with h1 | h2
  · have := (s.restrict S').one_le_alphaCoord i p; have := s.one_le_alphaCoord i p; omega
  · obtain ⟨C, q, hC, hend_p, hend_qp, hle⟩ :=
      (s.restrict S').exists_isACup_of_two_le_alphaCoord h2
    obtain ⟨hCS', hC_S⟩ := S.restrict_isACup_iff.mp hC
    obtain ⟨_, hend_S⟩ := S.restrict_isCupEndingAt_iff.mp hend_p
    rw [endsWithEdge_iff] at hend_qp
    have he_res : (S.restrict S').IsEdge q p := S.restrict_isEdge_iff.mpr
      ⟨hCS' hend_qp.1, hCS' hend_qp.2.1,
       Configuration.isEdge_iff.mpr ⟨hC_S.subset hend_qp.1, hC_S.subset hend_qp.2.1, hend_qp.2.2.1⟩⟩
    have hle_S : s q p ≤ i := (s.restrict_apply_of_isEdge S' he_res) ▸ hle
    rw [← hC_S.card_eq]
    exact s.card_le_alphaCoord_of_endsWithEdge hend_S (endsWithEdge_iff.mpr hend_qp) hle_S

/-- Leftmost-point property: at the minimum vertex `S.verts.min' h`, every $\alpha$-coordinate
equals `1`. -/
@[simp] lemma SlopeLabeling.alphaCoord_min_eq_one {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (i : ℕ) (h : S.verts.Nonempty) :
    s.alphaCoord i (S.verts.min' h) = 1 := by
  by_contra hne; have := s.one_le_alphaCoord i (S.verts.min' h)
  obtain ⟨C, q, hC, _, hend_qp, _⟩ :=
    s.exists_isACup_of_two_le_alphaCoord (i := i) (p := S.verts.min' h) (by omega)
  rw [endsWithEdge_iff] at hend_qp
  exact lt_irrefl (S.verts.min' h)
    ((S.verts.min'_le q (hC.subset hend_qp.1)).trans_lt hend_qp.2.2.1)

/-- Concrete counterexample to the unedited line-605 remark on a 2-vertex 4-cap, 3-cup free
configuration: at the *rightmost* vertex `S.verts.max' h`, the coordinate $\alpha_1$ equals `2`. -/
theorem exists_alphaCoord_max_ne_one :
    ∃ (S : Configuration (Fin 2)) (h : S.verts.Nonempty) (s : S.SlopeLabeling 4),
      S.IsCapFree 4 ∧ S.IsCupFree 3 ∧ s.alphaCoord 1 (S.verts.max' h) = 2 := by
  let S : Configuration (Fin 2) := ⟨Finset.univ, fun _ ↦ False, fun _ hf ↦ hf.elim⟩
  have hne : S.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have h01 : (0 : Fin 2) < 1 := by decide
  have hcap : S.IsCapFree 4 := by
    rw [Configuration.isCapFree_iff]; rintro ⟨C, hC⟩
    have hc := Finset.card_le_univ C; rw [Fintype.card_fin, hC.card_eq] at hc; omega
  have hcup : S.IsCupFree 3 := by
    rw [Configuration.isCupFree_iff]; rintro ⟨C, hC⟩
    have hc := Finset.card_le_univ C; rw [Fintype.card_fin, hC.card_eq] at hc; omega
  let s : S.SlopeLabeling 4 := S.canonicalSlopeLabeling (by decide) hcap
  refine ⟨S, hne, s, hcap, hcup, ?_⟩
  have hmax : S.verts.max' hne = 1 :=
    (Finset.max'_eq_iff _ hne 1).mpr ⟨Finset.mem_univ 1, fun w _ ↦ Fin.le_last w⟩
  rw [hmax]
  have he01 : S.IsEdge 0 1 :=
    Configuration.isEdge_iff.mpr ⟨Finset.mem_univ 0, Finset.mem_univ 1, h01⟩
  have hs01 : s 0 1 = 1 := by
    have h1 : 1 ≤ s 0 1 := s.one_le he01
    obtain ⟨C, hC, _⟩ := S.exists_isACap_maxCapLenStartingWithEdge he01
    have hc := Finset.card_le_univ C; rw [Fintype.card_fin, hC.card_eq] at hc
    have happ : s 0 1 = S.maxCapLenStartingWithEdge 0 1 - 1 :=
      S.canonicalSlopeLabeling_apply_of_isEdge (by decide) hcap he01
    omega
  have hne_pair : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
  have hpair_end : S.IsCupEndingAt 1 ({0, 1} : Finset (Fin 2)) :=
    Configuration.isCupEndingAt_iff.mpr
      ⟨S.isCup_pair (Finset.mem_univ 0) (Finset.mem_univ 1) h01,
       hne_pair, (endsWithEdge_pair h01).max'_eq hne_pair⟩
  have hge2 := s.card_le_alphaCoord_of_endsWithEdge hpair_end (endsWithEdge_pair h01) hs01.le
  rw [Finset.card_pair (by decide)] at hge2
  have := s.alphaCoord_le_sub_one (by decide) hcup 1 1; omega

/-- Strict increase of $\alpha_i$ along an edge `x < y` of label `i = s x y`. -/
theorem SlopeLabeling.alphaCoord_lt_of_isEdge {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) {x y : V} (he : S.IsEdge x y) :
    s.alphaCoord (s x y) x < s.alphaCoord (s x y) y := by
  classical
  obtain ⟨hx, hy, hxy⟩ := Configuration.isEdge_iff.mp he
  rcases lt_or_ge (s.alphaCoord (s x y) x) 2 with h1 | h2
  · have := s.one_le_alphaCoord (s x y) x
    have hend_pair : S.IsCupEndingAt y {x, y} := Configuration.isCupEndingAt_iff.mpr
      ⟨S.isCup_pair hx hy hxy, ⟨x, by simp⟩, (endsWithEdge_pair hxy).max'_eq ⟨x, by simp⟩⟩
    have hge2 := s.card_le_alphaCoord_of_endsWithEdge hend_pair (endsWithEdge_pair hxy) le_rfl
    rw [Finset.card_pair hxy.ne] at hge2; omega
  · obtain ⟨C, q, hC, hend_x, hend_qx, hsqx⟩ := s.exists_isACup_of_two_le_alphaCoord h2
    obtain ⟨hcupC, hneC, hmaxC⟩ := Configuration.isCupEndingAt_iff.mp hend_x
    have hcup_ins : S.IsCup (insert y C) :=
      hcupC.insert_right hy hneC (hmaxC ▸ hxy) fun u v huv ↦ by
        obtain ⟨hu, hv⟩ := huv.unique hend_qx; subst u; subst v; rw [endsWithEdge_iff] at hend_qx
        exact s.isOrderedCup3_of_le (hC.subset hend_qx.1) hx hy hend_qx.2.2.1 hxy hsqx
    have hne_ins : (insert y C).Nonempty := Finset.insert_nonempty y C
    have hend_ins : S.IsCupEndingAt y (insert y C) := Configuration.isCupEndingAt_iff.mpr
      ⟨hcup_ins, hne_ins, max'_insert_of_max'_lt hneC (hmaxC ▸ hxy) hne_ins⟩
    have hend_edge_ins : EndsWithEdge x y (insert y C) :=
      hmaxC ▸ endsWithEdge_insert_right hneC (hmaxC ▸ hxy)
    have hge := s.card_le_alphaCoord_of_endsWithEdge hend_ins hend_edge_ins le_rfl
    rw [card_insert_of_max'_lt hneC (hmaxC ▸ hxy), hC.card_eq] at hge; omega

/-- The $\alpha$-statistic tuple $\alpha(p) = (\alpha_1(p), \dots, \alpha_{a - 2}(p))$ indexed by
`Fin (a - 2)`. -/
noncomputable def SlopeLabeling.alphaStat {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (p : V) : Fin (a - 2) → ℕ :=
  fun j ↦ s.alphaCoord ((j : ℕ) + 1) p

lemma SlopeLabeling.alphaStat_def {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (p : V) :
    s.alphaStat p = fun (j : Fin (a - 2)) ↦ s.alphaCoord ((j : ℕ) + 1) p := by rfl
@[simp, grind =] lemma SlopeLabeling.alphaStat_apply {S : Configuration V} {a : ℕ}
    (s : S.SlopeLabeling a) (p : V) (j : Fin (a - 2)) :
    s.alphaStat p j = s.alphaCoord ((j : ℕ) + 1) p := by rfl

/-- The grid simplex
$T_{a, b} = \{ x \in \mathbb{N}^{a - 2} : 1 \le x_1 \le \dots \le x_{a - 2} \le b - 1 \}$. -/
def GridSimplex (a b : ℕ) : Finset (Fin (a - 2) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (a - 2) ↦ Finset.Icc 1 (b - 1)).filter Monotone

lemma gridSimplex_def (a b : ℕ) :
    GridSimplex a b =
      (Fintype.piFinset fun _ : Fin (a - 2) ↦ Finset.Icc 1 (b - 1)).filter Monotone := by rfl
@[simp, grind =] lemma mem_gridSimplex {a b : ℕ} {x : Fin (a - 2) → ℕ} :
    x ∈ GridSimplex a b ↔ (∀ j : Fin (a - 2), 1 ≤ x j ∧ x j ≤ b - 1) ∧ Monotone x := by
  simp only [GridSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma strictMono_add_sub_le {k : ℕ} {e : Fin k → ℕ} (he : StrictMono e) {i j : Fin k}
    (hij : i ≤ j) : e i + ((j : ℕ) - (i : ℕ)) ≤ e j := by
  obtain ⟨jv, hj⟩ := j
  induction jv with
  | zero =>
    have h_eq : i = ⟨0, hj⟩ := Fin.ext (Nat.eq_zero_of_le_zero hij); subst i; simp
  | succ m ih =>
    have hij' : (i : ℕ) ≤ m + 1 := hij
    rcases eq_or_lt_of_le hij' with heq | hlt
    · have h_eq : i = ⟨m + 1, hj⟩ := Fin.ext heq; subst i; simp
    · let j' : Fin k := ⟨m, by omega⟩
      have h1 := ih (by omega) (by change (i : ℕ) ≤ m; omega)
      have h2 : e j' < e ⟨m + 1, hj⟩ := he (by change m < m + 1; omega)
      change e i + (m - (i : ℕ)) ≤ e j' at h1
      change e i + (m + 1 - (i : ℕ)) ≤ e ⟨m + 1, hj⟩; omega

/-- Cardinality of the grid simplex: $|T_{a, b}| = \binom{a + b - 4}{a - 2}$ for $a, b \ge 2$. -/
theorem card_gridSimplex {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (GridSimplex a b).card = (a + b - 4).choose (a - 2) := by
  have htarget :
      ((Finset.Icc 1 (a + b - 4)).powersetCard (a - 2)).card = (a + b - 4).choose (a - 2) := by
    rw [Finset.card_powersetCard, Nat.card_Icc]; simp
  rw [← htarget]
  refine Finset.card_bij (fun x _ ↦ Finset.univ.image fun j : Fin (a - 2) ↦ x j + (j : ℕ))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨hbnd, hmono⟩ := mem_gridSimplex.mp hx
    have hstrict : StrictMono (fun j : Fin (a - 2) ↦ x j + (j : ℕ)) := fun j₁ j₂ hlt ↦ by
      have hle := hmono hlt.le; change (j₁ : ℕ) < (j₂ : ℕ) at hlt; dsimp only; omega
    rw [Finset.mem_powersetCard]
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      obtain ⟨_, _⟩ := hbnd j; have := j.isLt; rw [Finset.mem_Icc]; omega
    · rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_univ, Fintype.card_fin]
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, hmono₁⟩ := mem_gridSimplex.mp hx₁
    obtain ⟨_, hmono₂⟩ := mem_gridSimplex.mp hx₂
    let g₁ : Fin (a - 2) → ℕ := fun j ↦ x₁ j + (j : ℕ)
    let g₂ : Fin (a - 2) → ℕ := fun j ↦ x₂ j + (j : ℕ)
    have hs₁ : StrictMono g₁ := fun j₁ j₂ hlt ↦ by
      have := hmono₁ hlt.le; change (j₁ : ℕ) < (j₂ : ℕ) at hlt; dsimp [g₁]; omega
    have hs₂ : StrictMono g₂ := fun j₁ j₂ hlt ↦ by
      have := hmono₂ hlt.le; change (j₁ : ℕ) < (j₂ : ℕ) at hlt; dsimp [g₂]; omega
    let A := Finset.univ.image g₁
    have hA_card : A.card = a - 2 := by
      rw [Finset.card_image_of_injective _ hs₁.injective, Finset.card_univ, Fintype.card_fin]
    have hg₁ : g₁ = A.orderEmbOfFin hA_card :=
      Finset.orderEmbOfFin_unique hA_card
        (fun j ↦ Finset.mem_image_of_mem g₁ (Finset.mem_univ j)) hs₁
    have hg₂ : g₂ = A.orderEmbOfFin hA_card :=
      Finset.orderEmbOfFin_unique hA_card (fun j ↦ by
        change g₂ j ∈ Finset.univ.image g₁
        rw [heq]; exact Finset.mem_image_of_mem g₂ (Finset.mem_univ j)) hs₂
    have hg12 : g₁ = g₂ := hg₁.trans hg₂.symm
    ext j; have hj := congrFun hg12 j; dsimp [g₁, g₂] at hj; omega
  · intro A hA
    obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
    let e := A.orderEmbOfFin hA_card
    let x : Fin (a - 2) → ℕ := fun j ↦ e j - (j : ℕ)
    have he_bnd : ∀ j : Fin (a - 2), 1 ≤ e j ∧ e j ≤ a + b - 4 := fun j ↦
      Finset.mem_Icc.mp (hA_sub (Finset.orderEmbOfFin_mem A hA_card j))
    have hj_lt_e : ∀ j : Fin (a - 2), (j : ℕ) + 1 ≤ e j := fun j ↦ by
      have hj := j.isLt
      let i0 : Fin (a - 2) := ⟨0, by omega⟩
      have h0 := (he_bnd i0).1
      have hstep := strictMono_add_sub_le e.strictMono (show i0 ≤ j from Nat.zero_le _)
      change e i0 + ((j : ℕ) - 0) ≤ e j at hstep; omega
    refine ⟨x, mem_gridSimplex.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · have := hj_lt_e j; have hj_lt := j.isLt
      let ilast : Fin (a - 2) := ⟨a - 3, by omega⟩
      have := (he_bnd ilast).2
      have hstep := strictMono_add_sub_le e.strictMono (show j ≤ ilast by
        change (j : ℕ) ≤ a - 3; omega)
      change e j + (a - 3 - (j : ℕ)) ≤ e ilast at hstep; dsimp [x]; omega
    · have := hj_lt_e i; have hstep := strictMono_add_sub_le e.strictMono hij
      change (i : ℕ) ≤ (j : ℕ) at hij; dsimp [x]; omega
    · ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; have := hj_lt_e j
        have heq_j : x j + (j : ℕ) = e j := by dsimp [x]; omega
        rw [heq_j]; exact Finset.orderEmbOfFin_mem A hA_card j
      · intro hv
        have hv' : v ∈ Set.range e := by simpa [e] using hv
        rcases hv' with ⟨j, rfl⟩; have := hj_lt_e j; exact ⟨j, by dsimp [x]; omega⟩

/-- In a `b`-cup free configuration (`2 ≤ b`), the $\alpha$-statistic maps every point into the grid
simplex $T_{a, b}$. -/
theorem SlopeLabeling.alphaStat_mem_gridSimplex {S : Configuration V} {a b : ℕ}
    (s : S.SlopeLabeling a) (hb : 2 ≤ b) (hcup : S.IsCupFree b) (p : V) :
    s.alphaStat p ∈ GridSimplex a b := by
  exact mem_gridSimplex.mpr
    ⟨fun j ↦ ⟨s.one_le_alphaCoord ((j : ℕ) + 1) p, s.alphaCoord_le_sub_one hb hcup ((j : ℕ) + 1) p⟩,
     fun _ _ hij ↦ s.alphaCoord_mono (Nat.add_le_add_right hij 1) p⟩

/-- Injectivity of the $\alpha$-statistic on `S.verts` for any slope labeling `s` of `S`. -/
theorem SlopeLabeling.injOn_alphaStat {S : Configuration V} {a : ℕ} (s : S.SlopeLabeling a) :
    Set.InjOn s.alphaStat (S.verts : Set V) := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have he : S.IsEdge x y := Configuration.isEdge_iff.mpr ⟨hx, hy, hxy⟩
    have := s.one_le he; have := s.le_sub_two he
    let j : Fin (a - 2) := ⟨s x y - 1, by omega⟩
    have hj_eq : (j : ℕ) + 1 = s x y := by change s x y - 1 + 1 = s x y; omega
    have hlt := s.alphaCoord_lt_of_isEdge he
    have heval := congrFun heq j; simp only [alphaStat_apply, hj_eq] at heval; omega
  · rfl
  · have he : S.IsEdge y x := Configuration.isEdge_iff.mpr ⟨hy, hx, hyx⟩
    have := s.one_le he; have := s.le_sub_two he
    let j : Fin (a - 2) := ⟨s y x - 1, by omega⟩
    have hj_eq : (j : ℕ) + 1 = s y x := by change s y x - 1 + 1 = s y x; omega
    have hlt := s.alphaCoord_lt_of_isEdge he
    have heval := congrFun heq j; simp only [alphaStat_apply, hj_eq] at heval; omega

/-- Set-theoretic cups-caps upper bound: every `a`-cap, `b`-cup free configuration (`a, b ≥ 2`) has
at most $\binom{a + b - 4}{a - 2}$ vertices. -/
theorem Configuration.card_le_choose_of_isCapFree_isCupFree {S : Configuration V} {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcap : S.IsCapFree a) (hcup : S.IsCupFree b) :
    S.card ≤ (a + b - 4).choose (a - 2) := by
  let s := S.canonicalSlopeLabeling (by omega) hcap
  rw [card_def, ← card_gridSimplex ha hb]
  exact Finset.card_le_card_of_injOn s.alphaStat
    (fun p _ ↦ s.alphaStat_mem_gridSimplex hb hcup p) s.injOn_alphaStat

/-- Set-theoretic Erdős–Szekeres cups-caps theorem (contrapositive): any configuration with strictly
more than $\binom{a + b - 4}{a - 2}$ vertices (`a, b ≥ 2`) contains either an `a`-cap or a
`b`-cup. -/
theorem Configuration.exists_isACap_or_isACup_of_choose_lt_card {S : Configuration V} {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcard : (a + b - 4).choose (a - 2) < S.card) :
    (∃ C, S.IsACap a C) ∨ (∃ C, S.IsACup b C) := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  have := S.card_le_choose_of_isCapFree_isCupFree ha hb
    (isCapFree_iff.mpr h1) (isCupFree_iff.mpr h2)
  omega

/-- Every weak `n`-gon free configuration (`2 ≤ n`) has size at most $\binom{2n - 4}{n - 2}$. -/
theorem Configuration.card_le_choose_of_isWeakNGonFree {S : Configuration V} {n : ℕ}
    (hn : 2 ≤ n) (h : S.IsWeakNGonFree n) :
    S.card ≤ (2 * n - 4).choose (n - 2) := by
  have heq : n + n - 4 = 2 * n - 4 := by omega
  rw [← heq]
  exact S.card_le_choose_of_isCapFree_isCupFree hn hn (h.isCapFree hn) (h.isCupFree hn)

end AlphaStatisticAndGridSimplex

/-! ### Universe-polymorphic `Fin S.card` transport and extremal size bounds -/

section ExtremalBounds

variable {V : Type*} [LinearOrder V]

private noncomputable def finConfig (S : Configuration V) : Configuration (Fin S.card) where
  verts := Finset.univ
  isThreeCap T := S.isThreeCap (T.map (S.verts.orderEmbOfFin S.card_verts).toEmbedding)
  isThreeCap_subset_card T hcap := by
    have hcard := S.isThreeCap_card hcap; rw [Finset.card_map] at hcard
    exact ⟨Finset.subset_univ T, hcard⟩

private noncomputable def preimageFin (S : Configuration V) (C : Finset V) : Finset (Fin S.card) :=
  Finset.univ.filter fun i ↦ S.verts.orderEmbOfFin S.card_verts i ∈ C

private lemma preimageFin_map {S : Configuration V} {C : Finset V} (hCS : C ⊆ S.verts) :
    (preimageFin S C).map (S.verts.orderEmbOfFin S.card_verts).toEmbedding = C := by
  ext w; simp only [preimageFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ hi, fun hw ↦ ?_⟩
  have hw' : w ∈ Set.range (S.verts.orderEmbOfFin S.card_verts) := by simpa using hCS hw
  rcases hw' with ⟨i, rfl⟩; exact ⟨i, hw, rfl⟩

private lemma map_orderEmb_triple {k : ℕ} (f : Fin k ↪o V) (x y z : Fin k) :
    ({x, y, z} : Finset (Fin k)).map f.toEmbedding = {f x, f y, f z} := by ext w; simp

private lemma isConsecutiveTriple_orderEmb_iff {k : ℕ} (f : Fin k ↪o V)
    {T : Finset (Fin k)} {x y z : Fin k} :
    IsConsecutiveTriple (T.map f.toEmbedding) (f x) (f y) (f z) ↔ IsConsecutiveTriple T x y z := by
  have hm : ∀ i : Fin k, f i ∈ T.map f.toEmbedding ↔ i ∈ T := fun _ ↦ Finset.mem_map' f.toEmbedding
  simp only [isConsecutiveTriple_iff, hm, f.lt_iff_lt]
  refine ⟨fun ⟨hx, hy, hz, hxy, hyz, h1, h2⟩ ↦ ⟨hx, hy, hz, hxy, hyz,
      fun w hw ⟨a, b⟩ ↦ h1 (f w) ((hm w).mpr hw) ⟨f.lt_iff_lt.mpr a, f.lt_iff_lt.mpr b⟩,
      fun w hw ⟨a, b⟩ ↦ h2 (f w) ((hm w).mpr hw) ⟨f.lt_iff_lt.mpr a, f.lt_iff_lt.mpr b⟩⟩,
    fun ⟨hx, hy, hz, hxy, hyz, h1, h2⟩ ↦ ⟨hx, hy, hz, hxy, hyz,
      fun w hw ⟨a, b⟩ ↦ ?_, fun w hw ⟨a, b⟩ ↦ ?_⟩⟩
  · rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact h1 u hu ⟨f.lt_iff_lt.mp a, f.lt_iff_lt.mp b⟩
  · rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact h2 u hu ⟨f.lt_iff_lt.mp a, f.lt_iff_lt.mp b⟩

private lemma finConfig_isCap_iff {S : Configuration V} {T : Finset (Fin S.card)} :
    (finConfig S).IsCap T ↔ S.IsCap (T.map (S.verts.orderEmbOfFin S.card_verts).toEmbedding) := by
  let f := S.verts.orderEmbOfFin S.card_verts
  rw [Configuration.isCap_iff, Configuration.isCap_iff, Finset.map_nonempty]
  have hsub₂ : T.map f.toEmbedding ⊆ S.verts := fun w hw ↦ by
    rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨hsub₂, fun a b c ht ↦ ?_⟩,
    fun h ↦ ⟨Finset.subset_univ T, fun x y z ht ↦ ?_⟩⟩
  · obtain ⟨ha_m, hb_m, hc_m, _⟩ := isConsecutiveTriple_iff.mp ht
    rcases Finset.mem_map.mp ha_m with ⟨ix, _, rfl⟩
    rcases Finset.mem_map.mp hb_m with ⟨iy, _, rfl⟩
    rcases Finset.mem_map.mp hc_m with ⟨iz, _, rfl⟩
    have hcap := h.2 ((isConsecutiveTriple_orderEmb_iff f).mp ht)
    dsimp [finConfig] at hcap; rwa [map_orderEmb_triple f] at hcap
  · dsimp [finConfig]; rw [map_orderEmb_triple f]
    exact h.2 ((isConsecutiveTriple_orderEmb_iff f).mpr ht)

private lemma finConfig_isCup_iff {S : Configuration V} {T : Finset (Fin S.card)} :
    (finConfig S).IsCup T ↔ S.IsCup (T.map (S.verts.orderEmbOfFin S.card_verts).toEmbedding) := by
  let f := S.verts.orderEmbOfFin S.card_verts
  rw [Configuration.isCup_iff, Configuration.isCup_iff, Finset.map_nonempty]
  have hsub₂ : T.map f.toEmbedding ⊆ S.verts := fun w hw ↦ by
    rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨hsub₂, fun a b c ht ↦ ?_⟩,
    fun h ↦ ⟨Finset.subset_univ T, fun x y z ht ↦ ?_⟩⟩
  · obtain ⟨ha_m, hb_m, hc_m, _⟩ := isConsecutiveTriple_iff.mp ht
    rcases Finset.mem_map.mp ha_m with ⟨ix, _, rfl⟩
    rcases Finset.mem_map.mp hb_m with ⟨iy, _, rfl⟩
    rcases Finset.mem_map.mp hc_m with ⟨iz, _, rfl⟩
    obtain ⟨_, hcard, hn⟩ :=
      Configuration.isThreeCup_iff.mp (h.2 ((isConsecutiveTriple_orderEmb_iff f).mp ht))
    rw [Configuration.isThreeCup_iff]
    have hm := congrArg Finset.card (map_orderEmb_triple f ix iy iz)
    rw [Finset.card_map, hcard] at hm
    refine ⟨subset_triple (hsub₂ ha_m) (hsub₂ hb_m) (hsub₂ hc_m), hm.symm, fun hcap ↦ hn ?_⟩
    dsimp [finConfig]; rwa [map_orderEmb_triple f]
  · obtain ⟨_, hcard, hn⟩ :=
      Configuration.isThreeCup_iff.mp (h.2 ((isConsecutiveTriple_orderEmb_iff f).mpr ht))
    rw [Configuration.isThreeCup_iff]
    have hm := congrArg Finset.card (map_orderEmb_triple f x y z)
    rw [Finset.card_map, hcard] at hm
    refine ⟨Finset.subset_univ _, hm, fun hcap ↦ hn ?_⟩
    dsimp [finConfig] at hcap; rwa [map_orderEmb_triple f] at hcap

private lemma min'_map_orderEmb {k : ℕ} (f : Fin k ↪o V) {T : Finset (Fin k)} (h : T.Nonempty) :
    (T.map f.toEmbedding).min' (Finset.map_nonempty.mpr h) = f (T.min' h) := by
  refine (Finset.min'_eq_iff _ _ _).mpr ⟨Finset.mem_map_of_mem _ (T.min'_mem h), fun w hw ↦ ?_⟩
  rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩; exact f.le_iff_le.mpr (T.min'_le u hu)

private lemma max'_map_orderEmb {k : ℕ} (f : Fin k ↪o V) {T : Finset (Fin k)} (h : T.Nonempty) :
    (T.map f.toEmbedding).max' (Finset.map_nonempty.mpr h) = f (T.max' h) := by
  refine (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_map_of_mem _ (T.max'_mem h), fun w hw ↦ ?_⟩
  rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩; exact f.le_iff_le.mpr (T.le_max' u hu)

private lemma finConfig_isCapFromTo_iff {S : Configuration V} {a : ℕ} {x y : Fin S.card}
    {T : Finset (Fin S.card)} :
    (finConfig S).IsCapFromTo a x y T ↔
      S.IsCapFromTo a (S.verts.orderEmbOfFin S.card_verts x)
        (S.verts.orderEmbOfFin S.card_verts y)
        (T.map (S.verts.orderEmbOfFin S.card_verts).toEmbedding) := by
  let f := S.verts.orderEmbOfFin S.card_verts
  rw [Configuration.isCapFromTo_iff, Configuration.isCapFromTo_iff,
    Configuration.isACap_iff, Configuration.isACap_iff, finConfig_isCap_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hmin, hmax⟩ ↦ ?_, fun ⟨hne, hmin, hmax⟩ ↦ ?_⟩
  · exact ⟨Finset.map_nonempty.mpr hne, by rw [min'_map_orderEmb f hne, hmin],
      by rw [max'_map_orderEmb f hne, hmax]⟩
  · have hne' := Finset.map_nonempty.mp hne
    rw [min'_map_orderEmb f hne', f.eq_iff_eq] at hmin
    rw [max'_map_orderEmb f hne', f.eq_iff_eq] at hmax; exact ⟨hne', hmin, hmax⟩

private lemma finConfig_isCupFromTo_iff {S : Configuration V} {a : ℕ} {x y : Fin S.card}
    {T : Finset (Fin S.card)} :
    (finConfig S).IsCupFromTo a x y T ↔
      S.IsCupFromTo a (S.verts.orderEmbOfFin S.card_verts x)
        (S.verts.orderEmbOfFin S.card_verts y)
        (T.map (S.verts.orderEmbOfFin S.card_verts).toEmbedding) := by
  let f := S.verts.orderEmbOfFin S.card_verts
  rw [Configuration.isCupFromTo_iff, Configuration.isCupFromTo_iff,
    Configuration.isACup_iff, Configuration.isACup_iff, finConfig_isCup_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hmin, hmax⟩ ↦ ?_, fun ⟨hne, hmin, hmax⟩ ↦ ?_⟩
  · exact ⟨Finset.map_nonempty.mpr hne, by rw [min'_map_orderEmb f hne, hmin],
      by rw [max'_map_orderEmb f hne, hmax]⟩
  · have hne' := Finset.map_nonempty.mp hne
    rw [min'_map_orderEmb f hne', f.eq_iff_eq] at hmin
    rw [max'_map_orderEmb f hne', f.eq_iff_eq] at hmax; exact ⟨hne', hmin, hmax⟩

/-- Canonical normalization of any configuration `S : Configuration V` to a full-vertex
configuration on `Fin S.card` preserving cap-freeness, cup-freeness, and weak $n$-gon freeness. -/
theorem Configuration.exists_fin_eq_univ (S : Configuration V) :
    ∃ S' : Configuration (Fin S.card),
      S'.verts = Finset.univ ∧
      (∀ a, S'.IsCapFree a ↔ S.IsCapFree a) ∧
      (∀ b, S'.IsCupFree b ↔ S.IsCupFree b) ∧
      (∀ n, S'.HasWeakNGon n ↔ S.HasWeakNGon n) ∧
      (∀ n, S'.IsWeakNGonFree n ↔ S.IsWeakNGonFree n) := by
  have hcap : ∀ a, (finConfig S).IsCapFree a ↔ S.IsCapFree a := fun a ↦ by
    simp only [isCapFree_iff, isACap_iff, finConfig_isCap_iff]
    refine not_congr ⟨fun ⟨_, hc1, hc2⟩ ↦ ⟨_, hc1, by rwa [Finset.card_map]⟩,
      fun ⟨C, hc1, hc2⟩ ↦ ⟨preimageFin S C, by rwa [preimageFin_map hc1.subset], ?_⟩⟩
    have hm := congrArg Finset.card (preimageFin_map hc1.subset)
    rw [Finset.card_map] at hm; exact hm.trans hc2
  have hcup : ∀ b, (finConfig S).IsCupFree b ↔ S.IsCupFree b := fun b ↦ by
    simp only [isCupFree_iff, isACup_iff, finConfig_isCup_iff]
    refine not_congr ⟨fun ⟨_, hc1, hc2⟩ ↦ ⟨_, hc1, by rwa [Finset.card_map]⟩,
      fun ⟨C, hc1, hc2⟩ ↦ ⟨preimageFin S C, by rwa [preimageFin_map hc1.subset], ?_⟩⟩
    have hm := congrArg Finset.card (preimageFin_map hc1.subset)
    rw [Finset.card_map] at hm; exact hm.trans hc2
  have hgon : ∀ n, (finConfig S).HasWeakNGon n ↔ S.HasWeakNGon n := fun n ↦ by
    simp only [hasWeakNGon_iff, isWeakNGon_iff, isWeakABGon_iff,
      finConfig_isCapFromTo_iff, finConfig_isCupFromTo_iff]
    refine ⟨fun ⟨_, _, a, b, hab, _, _, h₁, h₂⟩ ↦ ⟨_, _, a, b, hab, _, _, h₁, h₂⟩, ?_⟩
    rintro ⟨C₁, C₂, a, b, hab, x, y, h₁, h₂⟩
    have hx : x ∈ Set.range (S.verts.orderEmbOfFin S.card_verts) := by
      simpa using h₁.isACap.subset h₁.left_mem
    have hy : y ∈ Set.range (S.verts.orderEmbOfFin S.card_verts) := by
      simpa using h₁.isACap.subset h₁.right_mem
    rcases hx with ⟨ix, rfl⟩; rcases hy with ⟨iy, rfl⟩
    exact ⟨preimageFin S C₁, preimageFin S C₂, a, b, hab, ix, iy,
      by rwa [preimageFin_map h₁.isACap.subset], by rwa [preimageFin_map h₂.isACup.subset]⟩
  refine ⟨finConfig S, rfl, hcap, hcup, hgon, fun n ↦ ?_⟩
  rw [isWeakNGonFree_iff, isWeakNGonFree_iff]; exact not_congr (hgon n)

private lemma zero_mem_weakNGonFreeSizes (n : ℕ) :
    0 ∈ { k : ℕ | ∃ S : Configuration (Fin k), S.verts = Finset.univ ∧ S.IsWeakNGonFree n } := by
  refine ⟨⟨Finset.univ, fun _ ↦ False, fun _ hf ↦ hf.elim⟩, rfl, ?_⟩
  rw [Configuration.isWeakNGonFree_iff, Configuration.hasWeakNGon_iff]; rintro ⟨_, _, hwn⟩
  obtain ⟨_, _, _, hgon⟩ := Configuration.isWeakNGon_iff.mp hwn
  obtain ⟨x, _, _, _⟩ := Configuration.isWeakABGon_iff.mp hgon; exact Fin.elim0 x

private lemma zero_mem_etvFreeSizes (n a b : ℕ) :
    0 ∈ { k : ℕ | ∃ S : Configuration (Fin k),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b } := by
  refine ⟨⟨Finset.univ, fun _ ↦ False, fun _ hf ↦ hf.elim⟩, rfl, ?_, ?_, ?_⟩
  · rw [Configuration.isWeakNGonFree_iff, Configuration.hasWeakNGon_iff]; rintro ⟨_, _, hwn⟩
    obtain ⟨_, _, _, hgon⟩ := Configuration.isWeakNGon_iff.mp hwn
    obtain ⟨x, _, _, _⟩ := Configuration.isWeakABGon_iff.mp hgon; exact Fin.elim0 x
  · rw [Configuration.isCapFree_iff]; rintro ⟨_, hC⟩
    obtain ⟨x, _⟩ := hC.nonempty; exact Fin.elim0 x
  · rw [Configuration.isCupFree_iff]; rintro ⟨_, hC⟩
    obtain ⟨x, _⟩ := hC.nonempty; exact Fin.elim0 x

/-- Boundedness of the set of weak `n`-gon free configuration sizes (`2 ≤ n`). -/
theorem bddAbove_weakNGonFreeSizes {n : ℕ} (hn : 2 ≤ n) :
    BddAbove { k : ℕ | ∃ S : Configuration (Fin k),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n } := by
  refine ⟨(2 * n - 4).choose (n - 2), fun k ⟨S, hverts, hfree⟩ ↦ ?_⟩
  have hk : S.card = k := by rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  exact hk ▸ S.card_le_choose_of_isWeakNGonFree hn hfree

/-- Upper bound $\binom{2n - 4}{n - 2}$ on the supremum of weak `n`-gon free configuration sizes
(`2 ≤ n`). -/
theorem sSup_weakNGonFreeSizes_le_choose {n : ℕ} (hn : 2 ≤ n) :
    sSup { k : ℕ | ∃ S : Configuration (Fin k), S.verts = Finset.univ ∧ S.IsWeakNGonFree n } ≤
      (2 * n - 4).choose (n - 2) := by
  refine csSup_le ⟨0, zero_mem_weakNGonFreeSizes n⟩ fun k ⟨S, hverts, hfree⟩ ↦ ?_
  have hk : S.card = k := by rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  exact hk ▸ S.card_le_choose_of_isWeakNGonFree hn hfree

/-- Universe-polymorphic bound comparing any weak `n`-gon free configuration `S : Configuration V`
(`2 ≤ n`) against the extremal supremum on `Fin`. -/
theorem Configuration.card_le_sSup_weakNGonFreeSizes {S : Configuration V} {n : ℕ} (hn : 2 ≤ n)
    (hfree : S.IsWeakNGonFree n) :
    S.card ≤ sSup { k : ℕ | ∃ S' : Configuration (Fin k),
      S'.verts = Finset.univ ∧ S'.IsWeakNGonFree n } := by
  obtain ⟨S', hverts, _, _, _, hgon⟩ := S.exists_fin_eq_univ
  exact le_csSup (bddAbove_weakNGonFreeSizes hn) ⟨S', hverts, (hgon n).mpr hfree⟩

/-- Boundedness of the set of weak `n`-gon, `a`-cap, `b`-cup free configuration sizes
(`a, b ≥ 2`). -/
theorem bddAbove_etvFreeSizes {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    BddAbove { k : ℕ | ∃ S : Configuration (Fin k),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b } := by
  refine ⟨(a + b - 4).choose (a - 2), fun k ⟨S, hverts, _, hcap, hcup⟩ ↦ ?_⟩
  have hk : S.card = k := by rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  exact hk ▸ S.card_le_choose_of_isCapFree_isCupFree ha hb hcap hcup

/-- Upper bound $\binom{a + b - 4}{a - 2}$ on the supremum of weak `n`-gon, `a`-cap, `b`-cup free
configuration sizes (`a, b ≥ 2`). -/
theorem sSup_etvFreeSizes_le_choose {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    sSup { k : ℕ | ∃ S : Configuration (Fin k),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b } ≤
      (a + b - 4).choose (a - 2) := by
  refine csSup_le ⟨0, zero_mem_etvFreeSizes n a b⟩ fun k ⟨S, hverts, _, hcap, hcup⟩ ↦ ?_
  have hk : S.card = k := by rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  exact hk ▸ S.card_le_choose_of_isCapFree_isCupFree ha hb hcap hcup

/-- Universe-polymorphic bound comparing any weak `n`-gon, `a`-cap, `b`-cup free configuration
`S : Configuration V` (`a, b ≥ 2`) against the extremal supremum on `Fin`. -/
theorem Configuration.card_le_sSup_etvFreeSizes {S : Configuration V} {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hfree : S.IsWeakNGonFree n)
    (hcap : S.IsCapFree a) (hcup : S.IsCupFree b) :
    S.card ≤ sSup { k : ℕ | ∃ S' : Configuration (Fin k),
      S'.verts = Finset.univ ∧ S'.IsWeakNGonFree n ∧ S'.IsCapFree a ∧ S'.IsCupFree b } := by
  obtain ⟨S', hverts, hc1, hc2, _, hgon⟩ := S.exists_fin_eq_univ
  exact le_csSup (bddAbove_etvFreeSizes ha hb)
    ⟨S', hverts, (hgon n).mpr hfree, (hc1 a).mpr hcap, (hc2 b).mpr hcup⟩

end ExtremalBounds

/-! ### The $(\alpha, \beta)$-plane for 4-cap free configurations -/

section AlphaBetaPlane

variable {V : Type*} [LinearOrder V]

/-- In a 4-cap free slope labeling `s : S.SlopeLabeling 4`, every edge has label `1` or `2`. -/
lemma SlopeLabeling.label_eq_one_or_two {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (he : S.IsEdge p q) : s p q = 1 ∨ s p q = 2 := by
  have := s.one_le he; have := s.le_sub_two he; omega

/-- Mirror reflection swaps labels `1` and `2` in a 4-cap free slope labeling (`1 ↦ 2`). -/
lemma SlopeLabeling.op_apply_eq_two_iff {S : Configuration V} (s : S.SlopeLabeling 4)
    {x y : V} (he : S.IsEdge x y) :
    s.op (OrderDual.toDual y) (OrderDual.toDual x) = 2 ↔ s x y = 1 := by
  rw [s.op_apply_of_isEdge he]; have := s.one_le he; have := s.le_sub_two he; omega

/-- Mirror reflection swaps labels `1` and `2` in a 4-cap free slope labeling (`2 ↦ 1`). -/
lemma SlopeLabeling.op_apply_eq_one_iff {S : Configuration V} (s : S.SlopeLabeling 4)
    {x y : V} (he : S.IsEdge x y) :
    s.op (OrderDual.toDual y) (OrderDual.toDual x) = 1 ↔ s x y = 2 := by
  rw [s.op_apply_of_isEdge he]; have := s.one_le he; have := s.le_sub_two he; omega

/-- In a 4-cap free configuration with slope labeling `s`, any edge `p < q` of label `1` extends
any cup `C` starting at `q` to a cup `insert p C` on the left. -/
lemma SlopeLabeling.insert_left_isCup_of_eq_one {S : Configuration V}
    (s : S.SlopeLabeling 4) {p q : V} {C : Finset V}
    (he : S.IsEdge p q) (hs : s p q = 1) (hC : S.IsCupStartingAt q C) :
    S.IsCup (insert p C) := by
  obtain ⟨hp, hq, hpq⟩ := Configuration.isEdge_iff.mp he
  obtain ⟨hcup, hne, hmin⟩ := Configuration.isCupStartingAt_iff.mp hC
  refine hcup.insert_left hp hne (hmin ▸ hpq) fun q' r hstart ↦ ?_
  have hq' : q' = q := (hstart.min'_eq hne).symm.trans hmin; subst q'
  rw [startsWithEdge_iff] at hstart; have hr : r ∈ S.verts := hcup.subset hstart.2.1
  have := s.one_le (Configuration.isEdge_iff.mpr ⟨hq, hr, hstart.2.2.1⟩)
  exact s.isOrderedCup3_of_le hp hq hr hpq hstart.2.2.1 (by omega)

/-- Left cup extension along a label-1 edge `p < q` preserves the right endpoint and increments the
cup size by `1`. -/
lemma SlopeLabeling.insert_left_isCupFromTo_of_eq_one {S : Configuration V}
    (s : S.SlopeLabeling 4) {k : ℕ} {p q r : V} {C : Finset V}
    (he : S.IsEdge p q) (hs : s p q = 1) (hC : S.IsCupFromTo k q r C) :
    S.IsCupFromTo (k + 1) p r (insert p C) := by
  obtain ⟨_, _, hpq⟩ := Configuration.isEdge_iff.mp he
  obtain ⟨hacup, hne, hmin, hmax⟩ := Configuration.isCupFromTo_iff.mp hC
  have hne_ins : (insert p C).Nonempty := Finset.insert_nonempty p C
  refine Configuration.isCupFromTo_iff.mpr
    ⟨Configuration.isACup_iff.mpr ⟨s.insert_left_isCup_of_eq_one he hs hC.isCupStartingAt,
      by rw [card_insert_of_lt_min' hne (hmin ▸ hpq), hacup.card_eq]⟩,
     hne_ins, min'_insert_of_lt_min' hne (hmin ▸ hpq) hne_ins,
     (max'_insert_of_lt_min' hne (hmin ▸ hpq) hne_ins).trans hmax⟩

/-- Left cup extension along a label-1 edge `p < q` produces a cup starting at `p` of size
`C.card + 1`. -/
lemma SlopeLabeling.insert_left_isCupStartingAt_of_eq_one {S : Configuration V}
    (s : S.SlopeLabeling 4) {p q : V} {C : Finset V}
    (he : S.IsEdge p q) (hs : s p q = 1) (hC : S.IsCupStartingAt q C) :
    S.IsCupStartingAt p (insert p C) ∧ (insert p C).card = C.card + 1 := by
  obtain ⟨_, _, hpq⟩ := Configuration.isEdge_iff.mp he
  obtain ⟨_, hne, hmin⟩ := Configuration.isCupStartingAt_iff.mp hC
  have hne_ins : (insert p C).Nonempty := Finset.insert_nonempty p C
  exact ⟨Configuration.isCupStartingAt_iff.mpr ⟨s.insert_left_isCup_of_eq_one he hs hC, hne_ins,
    min'_insert_of_lt_min' hne (hmin ▸ hpq) hne_ins⟩, card_insert_of_lt_min' hne (hmin ▸ hpq)⟩

/-- In a 4-cap free configuration with slope labeling `s`, any edge `p < q` of label `2` extends
any cup `C` ending at `p` to a cup `insert q C` on the right. -/
lemma SlopeLabeling.insert_right_isCup_of_eq_two {S : Configuration V}
    (s : S.SlopeLabeling 4) {p q : V} {C : Finset V}
    (he : S.IsEdge p q) (hs : s p q = 2) (hC : S.IsCupEndingAt p C) :
    S.IsCup (insert q C) := by
  obtain ⟨hp, hq, hpq⟩ := Configuration.isEdge_iff.mp he
  obtain ⟨hcup, hne, hmax⟩ := Configuration.isCupEndingAt_iff.mp hC
  refine hcup.insert_right hq hne (hmax ▸ hpq) fun u p' hend ↦ ?_
  have hp' : p' = p := (hend.max'_eq hne).symm.trans hmax; subst p'
  rw [endsWithEdge_iff] at hend; have hu : u ∈ S.verts := hcup.subset hend.1
  have := s.le_sub_two (Configuration.isEdge_iff.mpr ⟨hu, hp, hend.2.2.1⟩)
  exact s.isOrderedCup3_of_le hu hp hq hend.2.2.1 hpq (by omega)

/-- Right cup extension along a label-2 edge `p < q` preserves the left endpoint and increments the
cup size by `1`. -/
lemma SlopeLabeling.insert_right_isCupFromTo_of_eq_two {S : Configuration V}
    (s : S.SlopeLabeling 4) {k : ℕ} {r p q : V} {C : Finset V}
    (he : S.IsEdge p q) (hs : s p q = 2) (hC : S.IsCupFromTo k r p C) :
    S.IsCupFromTo (k + 1) r q (insert q C) := by
  obtain ⟨_, _, hpq⟩ := Configuration.isEdge_iff.mp he
  obtain ⟨hacup, hne, hmin, hmax⟩ := Configuration.isCupFromTo_iff.mp hC
  have hne_ins : (insert q C).Nonempty := Finset.insert_nonempty q C
  refine Configuration.isCupFromTo_iff.mpr
    ⟨Configuration.isACup_iff.mpr ⟨s.insert_right_isCup_of_eq_two he hs hC.isCupEndingAt,
      by rw [card_insert_of_max'_lt hne (hmax ▸ hpq), hacup.card_eq]⟩,
     hne_ins, (min'_insert_of_max'_lt hne (hmax ▸ hpq) hne_ins).trans hmin,
     max'_insert_of_max'_lt hne (hmax ▸ hpq) hne_ins⟩

/-- Right cup extension along a label-2 edge `p < q` produces a cup ending at `q` of size
`C.card + 1`. -/
lemma SlopeLabeling.insert_right_isCupEndingAt_of_eq_two {S : Configuration V}
    (s : S.SlopeLabeling 4) {p q : V} {C : Finset V}
    (he : S.IsEdge p q) (hs : s p q = 2) (hC : S.IsCupEndingAt p C) :
    S.IsCupEndingAt q (insert q C) ∧ (insert q C).card = C.card + 1 := by
  obtain ⟨_, _, hpq⟩ := Configuration.isEdge_iff.mp he
  obtain ⟨_, hne, hmax⟩ := Configuration.isCupEndingAt_iff.mp hC
  have hne_ins : (insert q C).Nonempty := Finset.insert_nonempty q C
  exact ⟨Configuration.isCupEndingAt_iff.mpr ⟨s.insert_right_isCup_of_eq_two he hs hC, hne_ins,
    max'_insert_of_max'_lt hne (hmax ▸ hpq) hne_ins⟩, card_insert_of_max'_lt hne (hmax ▸ hpq)⟩

/-- Gluing a cup `C₁` ending at `q` with a label-1 final edge `(p, q)` and any cup `C₂` starting at
`q` produces a cup `C₁ ∪ C₂`. -/
lemma SlopeLabeling.union_isCup_of_endsWithEdge_eq_one {S : Configuration V}
    (s : S.SlopeLabeling 4) {p q : V} {C₁ C₂ : Finset V}
    (h₁ : S.IsCupEndingAt q C₁) (hend : EndsWithEdge p q C₁) (hs : s p q = 1)
    (h₂ : S.IsCupStartingAt q C₂) : S.IsCup (C₁ ∪ C₂) := by
  obtain ⟨hcup₁, _, _⟩ := Configuration.isCupEndingAt_iff.mp h₁
  obtain ⟨hcup₂, _, _⟩ := Configuration.isCupStartingAt_iff.mp h₂
  refine Configuration.IsCup.union_of_shared_endpoint h₁ h₂ fun p' r hend' hstart ↦ ?_
  obtain ⟨hp', _⟩ := hend'.unique hend; subst p'
  rw [endsWithEdge_iff] at hend; rw [startsWithEdge_iff] at hstart
  have := s.one_le (Configuration.isEdge_iff.mpr ⟨hcup₁.subset hend.2.1, hcup₂.subset hstart.2.1,
    hstart.2.2.1⟩)
  exact s.isOrderedCup3_of_le (hcup₁.subset hend.1) (hcup₁.subset hend.2.1)
    (hcup₂.subset hstart.2.1) hend.2.2.1 hstart.2.2.1 (by omega)

/-- First $(\alpha, \beta)$-plane coordinate $\alpha(p) = \alpha_1(p)$ for
`s : S.SlopeLabeling 4`. -/
noncomputable def SlopeLabeling.alpha {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) : ℕ :=
  s.alphaCoord 1 p

/-- Second $(\alpha, \beta)$-plane coordinate $\beta(p) = \alpha_2(p)$ for
`s : S.SlopeLabeling 4`. -/
noncomputable def SlopeLabeling.beta {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) : ℕ :=
  s.alphaCoord 2 p

lemma SlopeLabeling.alpha_def {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) :
    s.alpha p = s.alphaCoord 1 p := by rfl
lemma SlopeLabeling.beta_def {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) :
    s.beta p = s.alphaCoord 2 p := by rfl
lemma SlopeLabeling.alphaStat_zero {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) :
    s.alphaStat p 0 = s.alpha p := by rfl
lemma SlopeLabeling.alphaStat_one {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) :
    s.alphaStat p 1 = s.beta p := by rfl
lemma SlopeLabeling.one_le_alpha {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) :
    1 ≤ s.alpha p := by exact s.one_le_alphaCoord 1 p
lemma SlopeLabeling.alpha_le_beta {S : Configuration V} (s : S.SlopeLabeling 4) (p : V) :
    s.alpha p ≤ s.beta p := by exact s.alphaCoord_mono (by decide) p
lemma SlopeLabeling.beta_le_sub_one {S : Configuration V} {n : ℕ} (s : S.SlopeLabeling 4)
    (hn : 2 ≤ n) (hcup : S.IsCupFree n) (p : V) :
    s.beta p ≤ n - 1 := by exact s.alphaCoord_le_sub_one hn hcup 2 p
lemma SlopeLabeling.alpha_restrict_le {S : Configuration V} (s : S.SlopeLabeling 4)
    (S' : Finset V) (p : V) : (s.restrict S').alpha p ≤ s.alpha p := by
  exact s.alphaCoord_restrict_le S' 1 p
lemma SlopeLabeling.beta_restrict_le {S : Configuration V} (s : S.SlopeLabeling 4)
    (S' : Finset V) (p : V) : (s.restrict S').beta p ≤ s.beta p := by
  exact s.alphaCoord_restrict_le S' 2 p

/-- Injectivity of the $(\alpha, \beta)$-coordinate pair on `S.verts`. -/
theorem SlopeLabeling.injOn_alpha_prod_beta {S : Configuration V} (s : S.SlopeLabeling 4) :
    Set.InjOn (fun p ↦ (s.alpha p, s.beta p)) (S.verts : Set V) := by
  intro x hx y hy heq; injection heq with hα hβ
  refine s.injOn_alphaStat hx hy (funext fun ⟨j, hj⟩ ↦ ?_)
  match j with
  | 0 => exact hα
  | 1 => exact hβ
  | k + 2 => omega

/-- Whenever `2 ≤ s.alpha p`, there exists a cup of size `s.alpha p` ending at `p` whose final edge
`(q, p)` has label `1`. -/
lemma SlopeLabeling.exists_isACup_alpha_label_one {S : Configuration V} (s : S.SlopeLabeling 4)
    {p : V} (h2 : 2 ≤ s.alpha p) :
    ∃ C : Finset V, ∃ q : V,
      S.IsACup (s.alpha p) C ∧ S.IsCupEndingAt p C ∧ EndsWithEdge q p C ∧ s q p = 1 := by
  obtain ⟨C, q, hC, hend_p, hend_qp, hle⟩ := s.exists_isACup_of_two_le_alphaCoord h2
  rw [endsWithEdge_iff] at hend_qp
  have := s.one_le
    (Configuration.isEdge_iff.mpr ⟨hC.subset hend_qp.1, hC.subset hend_qp.2.1, hend_qp.2.2.1⟩)
  exact ⟨C, q, hC, hend_p, endsWithEdge_iff.mpr hend_qp, by omega⟩

/-- Whenever `2 ≤ s.alpha p`, `p` is the right endpoint of some edge `(q, p)` of label `1`. -/
lemma SlopeLabeling.exists_isEdge_label_one_of_two_le_alpha {S : Configuration V}
    (s : S.SlopeLabeling 4) {p : V} (h2 : 2 ≤ s.alpha p) :
    ∃ q : V, S.IsEdge q p ∧ s q p = 1 := by
  obtain ⟨C, q, hC, _, hend_qp, hs⟩ := s.exists_isACup_alpha_label_one h2
  rw [endsWithEdge_iff] at hend_qp
  exact ⟨q, Configuration.isEdge_iff.mpr ⟨hC.subset hend_qp.1, hC.subset hend_qp.2.1,
    hend_qp.2.2.1⟩, hs⟩

/-- Labeling-independent maximum size of a cup in `S` ending at `p`. -/
noncomputable def Configuration.maxCupLenEndingAt (S : Configuration V) (p : V) : ℕ :=
  sSup { k : ℕ | ∃ C : Finset V, S.IsACup k C ∧ S.IsCupEndingAt p C }

lemma Configuration.maxCupLenEndingAt_def (S : Configuration V) (p : V) :
    S.maxCupLenEndingAt p =
      sSup { k : ℕ | ∃ C : Finset V, S.IsACup k C ∧ S.IsCupEndingAt p C } := by rfl

private lemma bddAbove_cupLenEndingAt (S : Configuration V) (p : V) :
    BddAbove { k : ℕ | ∃ C : Finset V, S.IsACup k C ∧ S.IsCupEndingAt p C } :=
  ⟨S.verts.card, fun _ ⟨_, hC, _⟩ ↦ hC.card_eq ▸ Finset.card_le_card hC.subset⟩

private lemma nonempty_cupLenEndingAt_of_mem {S : Configuration V} {p : V} (hp : p ∈ S.verts) :
    ({ k : ℕ | ∃ C : Finset V, S.IsACup k C ∧ S.IsCupEndingAt p C }).Nonempty :=
  ⟨1, {p}, S.isACup_one_singleton hp, Configuration.isCupEndingAt_iff.mpr
    ⟨S.isCup_singleton hp, Finset.singleton_nonempty p, Finset.max'_singleton p⟩⟩

/-- Every cup `C` ending at `p` satisfies `C.card ≤ S.maxCupLenEndingAt p`. -/
lemma Configuration.card_le_maxCupLenEndingAt {S : Configuration V} {p : V} {C : Finset V}
    (hC : S.IsCupEndingAt p C) : C.card ≤ S.maxCupLenEndingAt p := by
  exact le_csSup (bddAbove_cupLenEndingAt S p)
    ⟨C, isACup_iff.mpr ⟨(isCupEndingAt_iff.mp hC).1, rfl⟩, hC⟩

/-- For every `p ∈ S.verts`, there exists a cup of size `S.maxCupLenEndingAt p` ending at `p`. -/
lemma Configuration.exists_isACup_maxCupLenEndingAt {S : Configuration V} {p : V}
    (hp : p ∈ S.verts) :
    ∃ C : Finset V, S.IsACup (S.maxCupLenEndingAt p) C ∧ S.IsCupEndingAt p C := by
  exact Nat.sSup_mem (nonempty_cupLenEndingAt_of_mem hp) (bddAbove_cupLenEndingAt S p)

/-- For every `p ∈ S.verts` and any 4-cap free slope labeling `s : S.SlopeLabeling 4`, `s.beta p`
equals `S.maxCupLenEndingAt p` (and is therefore independent of the choice of `s`). -/
theorem SlopeLabeling.beta_eq_maxCupLenEndingAt {S : Configuration V} (s : S.SlopeLabeling 4)
    {p : V} (hp : p ∈ S.verts) : s.beta p = S.maxCupLenEndingAt p := by
  apply le_antisymm
  · rcases lt_or_ge (s.beta p) 2 with h1 | h2
    · have hge1 := S.card_le_maxCupLenEndingAt (Configuration.isCupEndingAt_iff.mpr
        ⟨S.isCup_singleton hp, Finset.singleton_nonempty p, Finset.max'_singleton p⟩)
      rw [Finset.card_singleton] at hge1; omega
    · obtain ⟨C, _, hC, hend_p, _, _⟩ := s.exists_isACup_of_two_le_alphaCoord h2
      rw [beta_def, ← hC.card_eq]; exact S.card_le_maxCupLenEndingAt hend_p
  · refine csSup_le (nonempty_cupLenEndingAt_of_mem hp) fun k ⟨C, hC, hend_p⟩ ↦ ?_
    rcases lt_or_ge k 2 with hk1 | hk2
    · have := s.one_le_alphaCoord 2 p; rw [beta_def]; omega
    · have h2C : 2 ≤ C.card := hC.card_eq ▸ hk2
      obtain ⟨_, _, hmax⟩ := Configuration.isCupEndingAt_iff.mp hend_p
      have hend_qp : EndsWithEdge (penultPt C h2C) p C := by
        have h := endsWithEdge_penultPt_max' h2C; rwa [hmax] at h
      have he : S.IsEdge (penultPt C h2C) p := Configuration.isEdge_iff.mpr
        ⟨hC.subset (endsWithEdge_iff.mp hend_qp).1, hp, (endsWithEdge_iff.mp hend_qp).2.2.1⟩
      rw [← hC.card_eq, beta_def]
      exact s.card_le_alphaCoord_of_endsWithEdge hend_p hend_qp (s.le_sub_two he)

/-- Every cup `C` ending at `p` has cardinality at most `s.beta p`. -/
lemma SlopeLabeling.card_le_beta_of_isCupEndingAt {S : Configuration V} (s : S.SlopeLabeling 4)
    {p : V} {C : Finset V} (hC : S.IsCupEndingAt p C) : C.card ≤ s.beta p := by
  obtain ⟨hcup, hne, hmax⟩ := Configuration.isCupEndingAt_iff.mp hC
  rw [s.beta_eq_maxCupLenEndingAt (hcup.subset (hmax ▸ C.max'_mem hne))]
  exact S.card_le_maxCupLenEndingAt hC

/-- For every `p ∈ S.verts`, there exists a cup of size `s.beta p` ending at `p`. -/
lemma SlopeLabeling.exists_isACup_beta_endingAt {S : Configuration V} (s : S.SlopeLabeling 4)
    {p : V} (hp : p ∈ S.verts) : ∃ C : Finset V, S.IsACup (s.beta p) C ∧ S.IsCupEndingAt p C := by
  rw [s.beta_eq_maxCupLenEndingAt hp]; exact S.exists_isACup_maxCupLenEndingAt hp

/-- Horizontal edge rule in the $(\alpha, \beta)$-plane: if `p < q` in `S` satisfy
`s.beta p = s.beta q`, then the edge `(p, q)` has label `1`. -/
theorem SlopeLabeling.label_eq_one_of_beta_eq {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (hp : p ∈ S.verts) (hq : q ∈ S.verts) (hpq : p < q) (hbeta : s.beta p = s.beta q) :
    s p q = 1 := by
  have he : S.IsEdge p q := Configuration.isEdge_iff.mpr ⟨hp, hq, hpq⟩
  rcases s.label_eq_one_or_two he with h1 | h2
  · exact h1
  · have hlt := s.alphaCoord_lt_of_isEdge he; rw [h2, ← beta_def, ← beta_def] at hlt; omega

/-- Horizontal ordering in the $(\alpha, \beta)$-plane: for vertices `p, q ∈ S.verts` in the same
row (`s.beta p = s.beta q`), `p < q` if and only if `s.alpha p < s.alpha q`. -/
theorem SlopeLabeling.lt_iff_alpha_lt_of_beta_eq {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (hp : p ∈ S.verts) (hq : q ∈ S.verts) (hbeta : s.beta p = s.beta q) :
    p < q ↔ s.alpha p < s.alpha q := by
  refine ⟨fun hpq ↦ ?_, fun hα ↦ ?_⟩
  · have hlt := s.alphaCoord_lt_of_isEdge (Configuration.isEdge_iff.mpr ⟨hp, hq, hpq⟩)
    rwa [s.label_eq_one_of_beta_eq hp hq hpq hbeta] at hlt
  · rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hpq
    · exact (lt_irrefl _ hα).elim
    · have hlt := s.alphaCoord_lt_of_isEdge (Configuration.isEdge_iff.mpr ⟨hq, hp, hqp⟩)
      rw [s.label_eq_one_of_beta_eq hq hp hqp hbeta.symm, ← alpha_def, ← alpha_def] at hlt
      exact (lt_asymm hα hlt).elim

/-- Non-strict horizontal ordering in the $(\alpha, \beta)$-plane: when `s.beta p = s.beta q`,
`p ≤ q ↔ s.alpha p ≤ s.alpha q`. -/
lemma SlopeLabeling.le_iff_alpha_le_of_beta_eq {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (hp : p ∈ S.verts) (hq : q ∈ S.verts) (hbeta : s.beta p = s.beta q) :
    p ≤ q ↔ s.alpha p ≤ s.alpha q := by
  rw [← not_lt, s.lt_iff_alpha_lt_of_beta_eq hq hp hbeta.symm, not_lt]

/-- Vertical edge rule in the $(\alpha, \beta)$-plane: if `p < q` in `S` satisfy
`s.alpha p = s.alpha q`, then the edge `(p, q)` has label `2`. -/
theorem SlopeLabeling.label_eq_two_of_alpha_eq {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (hp : p ∈ S.verts) (hq : q ∈ S.verts) (hpq : p < q)
    (halpha : s.alpha p = s.alpha q) : s p q = 2 := by
  have he : S.IsEdge p q := Configuration.isEdge_iff.mpr ⟨hp, hq, hpq⟩
  rcases s.label_eq_one_or_two he with h1 | h2
  · have hlt := s.alphaCoord_lt_of_isEdge he; rw [h1, ← alpha_def, ← alpha_def] at hlt; omega
  · exact h2

/-- Vertical ordering in the $(\alpha, \beta)$-plane: for vertices `p, q ∈ S.verts` in the same
column (`s.alpha p = s.alpha q`), `p < q` if and only if `s.beta p < s.beta q`. -/
theorem SlopeLabeling.lt_iff_beta_lt_of_alpha_eq {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (hp : p ∈ S.verts) (hq : q ∈ S.verts) (halpha : s.alpha p = s.alpha q) :
    p < q ↔ s.beta p < s.beta q := by
  refine ⟨fun hpq ↦ ?_, fun hβ ↦ ?_⟩
  · have hlt := s.alphaCoord_lt_of_isEdge (Configuration.isEdge_iff.mpr ⟨hp, hq, hpq⟩)
    rwa [s.label_eq_two_of_alpha_eq hp hq hpq halpha] at hlt
  · rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hpq
    · exact (lt_irrefl _ hβ).elim
    · have hlt := s.alphaCoord_lt_of_isEdge (Configuration.isEdge_iff.mpr ⟨hq, hp, hqp⟩)
      rw [s.label_eq_two_of_alpha_eq hq hp hqp halpha.symm, ← beta_def, ← beta_def] at hlt
      exact (lt_asymm hβ hlt).elim

/-- Non-strict vertical ordering in the $(\alpha, \beta)$-plane: when `s.alpha p = s.alpha q`,
`p ≤ q ↔ s.beta p ≤ s.beta q`. -/
lemma SlopeLabeling.le_iff_beta_le_of_alpha_eq {S : Configuration V} (s : S.SlopeLabeling 4)
    {p q : V} (hp : p ∈ S.verts) (hq : q ∈ S.verts) (halpha : s.alpha p = s.alpha q) :
    p ≤ q ↔ s.beta p ≤ s.beta q := by
  rw [← not_lt, s.lt_iff_beta_lt_of_alpha_eq hq hp halpha.symm, not_lt]

end AlphaBetaPlane

/-! ### Interweaved cups, laced cups, truncation characterization, and mirror symmetry -/

section InterweavedAndLaced

variable {V : Type*} [LinearOrder V]

/-- Two cups `C₁` (from `p` to `r`) and `C₂` (from `q` to `t`) in `S` are interweaved when
`p < q ≤ r < t`. -/
def Configuration.AreInterweaved (S : Configuration V) (C₁ C₂ : Finset V) : Prop :=
  S.IsCup C₁ ∧ S.IsCup C₂ ∧ ∃ (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty),
    C₁.min' h₁ < C₂.min' h₂ ∧ C₂.min' h₂ ≤ C₁.max' h₁ ∧ C₁.max' h₁ < C₂.max' h₂

lemma Configuration.areInterweaved_def (S : Configuration V) (C₁ C₂ : Finset V) :
    S.AreInterweaved C₁ C₂ ↔ S.IsCup C₁ ∧ S.IsCup C₂ ∧ ∃ (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty),
      C₁.min' h₁ < C₂.min' h₂ ∧ C₂.min' h₂ ≤ C₁.max' h₁ ∧ C₁.max' h₁ < C₂.max' h₂ := by rfl
@[grind =]
lemma Configuration.areInterweaved_iff {S : Configuration V} {C₁ C₂ : Finset V} :
    S.AreInterweaved C₁ C₂ ↔ S.IsCup C₁ ∧ S.IsCup C₂ ∧ ∃ (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty),
      C₁.min' h₁ < C₂.min' h₂ ∧ C₂.min' h₂ ≤ C₁.max' h₁ ∧ C₁.max' h₁ < C₂.max' h₂ := by rfl

/-- Endpoint characterization of `AreInterweaved` for cups `C₁` from `p` to `r` and `C₂` from `q`
to `t`. -/
lemma Configuration.areInterweaved_iff_fromTo {S : Configuration V} {m₁ m₂ : ℕ} {p r q t : V}
    {C₁ C₂ : Finset V} (h₁ : S.IsCupFromTo m₁ p r C₁) (h₂ : S.IsCupFromTo m₂ q t C₂) :
    S.AreInterweaved C₁ C₂ ↔ p < q ∧ q ≤ r ∧ r < t := by
  obtain ⟨hc₁, hne₁, hmin₁, hmax₁⟩ := isCupFromTo_iff.mp h₁
  obtain ⟨hc₂, hne₂, hmin₂, hmax₂⟩ := isCupFromTo_iff.mp h₂
  rw [areInterweaved_iff]
  exact ⟨fun ⟨_, _, _, _, hlt₁, hle, hlt₂⟩ ↦
      ⟨hmin₁ ▸ hmin₂ ▸ hlt₁, hmin₂ ▸ hmax₁ ▸ hle, hmax₁ ▸ hmax₂ ▸ hlt₂⟩,
    fun ⟨hpq, hqr, hrt⟩ ↦ ⟨hc₁.isCup, hc₂.isCup, hne₁, hne₂,
      by rwa [hmin₁, hmin₂], by rwa [hmin₂, hmax₁], by rwa [hmax₁, hmax₂]⟩⟩

@[simp] lemma Configuration.restrict_areInterweaved_iff {S : Configuration V}
    {S' C₁ C₂ : Finset V} :
    (S.restrict S').AreInterweaved C₁ C₂ ↔ C₁ ⊆ S' ∧ C₂ ⊆ S' ∧ S.AreInterweaved C₁ C₂ := by
  rw [areInterweaved_iff, areInterweaved_iff, restrict_isCup_iff, restrict_isCup_iff]; tauto

/-- An `(n - 1)`-cup `C` in `S` (running from `p` to `q`) is laced when there exist a cup `Cp`
ending at `p` and a cup `Cq` starting at `q` such that `Cp.card + Cq.card = n - 1`. -/
def Configuration.IsLaced (S : Configuration V) (n : ℕ) (C : Finset V) : Prop :=
  S.IsACup (n - 1) C ∧ ∃ (hC : C.Nonempty) (Cp Cq : Finset V),
    S.IsCupEndingAt (C.min' hC) Cp ∧ S.IsCupStartingAt (C.max' hC) Cq ∧ Cp.card + Cq.card = n - 1

lemma Configuration.isLaced_def (S : Configuration V) (n : ℕ) (C : Finset V) :
    S.IsLaced n C ↔ S.IsACup (n - 1) C ∧ ∃ (hC : C.Nonempty) (Cp Cq : Finset V),
      S.IsCupEndingAt (C.min' hC) Cp ∧ S.IsCupStartingAt (C.max' hC) Cq ∧
      Cp.card + Cq.card = n - 1 := by rfl
@[grind =]
lemma Configuration.isLaced_iff {S : Configuration V} {n : ℕ} {C : Finset V} :
    S.IsLaced n C ↔ S.IsACup (n - 1) C ∧ ∃ (hC : C.Nonempty) (Cp Cq : Finset V),
      S.IsCupEndingAt (C.min' hC) Cp ∧ S.IsCupStartingAt (C.max' hC) Cq ∧
      Cp.card + Cq.card = n - 1 := by rfl
lemma Configuration.IsLaced.isACup {S : Configuration V} {n : ℕ} {C : Finset V}
    (h : S.IsLaced n C) : S.IsACup (n - 1) C := by exact h.1

/-- Endpoint characterization of `IsLaced` for an `(n - 1)`-cup `C` from `p` to `q`. -/
lemma Configuration.isLaced_iff_fromTo {S : Configuration V} {n : ℕ} {p q : V} {C : Finset V}
    (hC : S.IsCupFromTo (n - 1) p q C) :
    S.IsLaced n C ↔ ∃ Cp Cq : Finset V,
      S.IsCupEndingAt p Cp ∧ S.IsCupStartingAt q Cq ∧ Cp.card + Cq.card = n - 1 := by
  obtain ⟨hacup, hne, hmin, hmax⟩ := isCupFromTo_iff.mp hC; rw [isLaced_iff]
  exact ⟨fun ⟨_, _, Cp, Cq, hp, hq, hsum⟩ ↦ ⟨Cp, Cq, hmin ▸ hp, hmax ▸ hq, hsum⟩,
    fun ⟨Cp, Cq, hp, hq, hsum⟩ ↦ ⟨hacup, hne, Cp, Cq, hmin.symm ▸ hp, hmax.symm ▸ hq, hsum⟩⟩

/-- Lifting a laced cup from an induced subconfiguration `S.restrict S'` to `S`. -/
lemma Configuration.IsLaced.of_restrict {S : Configuration V} {S' C : Finset V} {n : ℕ}
    (h : (S.restrict S').IsLaced n C) : S.IsLaced n C := by
  obtain ⟨hacup, hne, Cp, Cq, hp, hq, hsum⟩ := isLaced_iff.mp h
  exact isLaced_iff.mpr ⟨(S.restrict_isACup_iff.mp hacup).2, hne, Cp, Cq,
    (S.restrict_isCupEndingAt_iff.mp hp).2, (S.restrict_isCupStartingAt_iff.mp hq).2, hsum⟩

/-- Truncation characterization of laced `(n - 1)`-cups (`3 ≤ n`): an `(n - 1)`-cup `C` is laced if
and only if there exist a cup `Cp` ending at `C.min'` and a cup `Cq` starting at `C.max'` with
`n - 1 ≤ Cp.card + Cq.card`. -/
theorem Configuration.isLaced_iff_exists_ge {S : Configuration V} {n : ℕ} {C : Finset V}
    (hn : 3 ≤ n) (hC : S.IsACup (n - 1) C) :
    S.IsLaced n C ↔ ∃ (hC_ne : C.Nonempty) (Cp Cq : Finset V),
      S.IsCupEndingAt (C.min' hC_ne) Cp ∧ S.IsCupStartingAt (C.max' hC_ne) Cq ∧
      n - 1 ≤ Cp.card + Cq.card := by
  rw [isLaced_iff]
  refine ⟨fun ⟨_, hne, Cp, Cq, hp, hq, hsum⟩ ↦ ⟨hne, Cp, Cq, hp, hq, hsum.symm.le⟩, ?_⟩
  rintro ⟨hne, Cp, Cq, hp, hq, hge⟩
  have hp_pos : 1 ≤ Cp.card := Finset.card_pos.mpr (isCupEndingAt_iff.mp hp).1.nonempty
  have hq_pos : 1 ≤ Cq.card := Finset.card_pos.mpr (isCupStartingAt_iff.mp hq).1.nonempty
  let k₁ := min Cp.card (n - 2)
  let k₂ := n - 1 - k₁
  obtain ⟨Cp', _, hCp'_acup, hCp'_end, _⟩ :=
    Configuration.IsCup.exists_suffix_of_le (k := k₁) hp (by omega) (Nat.min_le_left _ _)
  obtain ⟨Cq', _, hCq'_acup, hCq'_start, _⟩ :=
    Configuration.IsCup.exists_prefix_of_le (k := k₂) hq (by omega) (by omega)
  refine ⟨hC, hne, Cp', Cq', hCp'_end, hCq'_start, ?_⟩
  rw [hCp'_acup.card_eq, hCq'_acup.card_eq]; omega

/-- Endpoint version of `isLaced_iff_exists_ge` for an `(n - 1)`-cup `C` from `p` to `q` (`3 ≤ n`).
-/
lemma Configuration.isLaced_iff_exists_ge_fromTo {S : Configuration V} {n : ℕ} {p q : V}
    {C : Finset V} (hn : 3 ≤ n) (hC : S.IsCupFromTo (n - 1) p q C) :
    S.IsLaced n C ↔ ∃ Cp Cq : Finset V,
      S.IsCupEndingAt p Cp ∧ S.IsCupStartingAt q Cq ∧ n - 1 ≤ Cp.card + Cq.card := by
  rw [S.isLaced_iff_exists_ge hn hC.isACup]
  obtain ⟨_, hne, hmin, hmax⟩ := isCupFromTo_iff.mp hC
  exact ⟨fun ⟨_, Cp, Cq, hp, hq, hge⟩ ↦ ⟨Cp, Cq, hmin ▸ hp, hmax ▸ hq, hge⟩,
    fun ⟨Cp, Cq, hp, hq, hge⟩ ↦ ⟨hne, Cp, Cq, hmin.symm ▸ hp, hmax.symm ▸ hq, hge⟩⟩

/-- Mirror-reflection symmetry of interweaved cups: `C₂^\mathrm{op}` and `C₁^\mathrm{op}` are
interweaved in `S.op` if and only if `C₁` and `C₂` are interweaved in `S`. -/
@[simp] theorem Configuration.areInterweaved_op_iff {S : Configuration V} {C₁ C₂ : Finset V} :
    S.op.AreInterweaved (finsetOp C₂) (finsetOp C₁) ↔ S.AreInterweaved C₁ C₂ := by
  rw [areInterweaved_iff, areInterweaved_iff, op_isCup_finsetOp_iff, op_isCup_finsetOp_iff]
  constructor
  · rintro ⟨hc₂, hc₁, hne₂, hne₁, hlt₁, hle, hlt₂⟩
    rw [min'_finsetOp, min'_finsetOp, OrderDual.toDual_lt_toDual] at hlt₁
    rw [min'_finsetOp, max'_finsetOp, OrderDual.toDual_le_toDual] at hle
    rw [max'_finsetOp, max'_finsetOp, OrderDual.toDual_lt_toDual] at hlt₂
    exact ⟨hc₁, hc₂, nonempty_finsetOp.mp hne₁, nonempty_finsetOp.mp hne₂, hlt₂, hle, hlt₁⟩
  · rintro ⟨hc₁, hc₂, hne₁, hne₂, hlt₁, hle, hlt₂⟩
    refine ⟨hc₂, hc₁, nonempty_finsetOp.mpr hne₂, nonempty_finsetOp.mpr hne₁, ?_, ?_, ?_⟩
    · rw [min'_finsetOp, min'_finsetOp, OrderDual.toDual_lt_toDual]; exact hlt₂
    · rw [min'_finsetOp, max'_finsetOp, OrderDual.toDual_le_toDual]; exact hle
    · rw [max'_finsetOp, max'_finsetOp, OrderDual.toDual_lt_toDual]; exact hlt₁

/-- Mirror-reflection symmetry of laced cups: `C^\mathrm{op}` is laced in `S.op` if and only if `C`
is laced in `S`. -/
@[simp] theorem Configuration.isLaced_op_iff {S : Configuration V} {n : ℕ} {C : Finset V} :
    S.op.IsLaced n (finsetOp C) ↔ S.IsLaced n C := by
  rw [isLaced_iff, isLaced_iff, op_isACup_finsetOp_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hne_op, Dp, Dq, hp_op, hq_op, hsum⟩
    let Cq := Dp.map OrderDual.ofDual.toEmbedding
    let Cp := Dq.map OrderDual.ofDual.toEmbedding
    have hDp : finsetOp Cq = Dp := finsetOp_map_ofDual Dp
    have hDq : finsetOp Cp = Dq := finsetOp_map_ofDual Dq
    rw [min'_finsetOp, ← hDp, op_isCupEndingAt_finsetOp_iff] at hp_op
    rw [max'_finsetOp, ← hDq, op_isCupStartingAt_finsetOp_iff] at hq_op
    have hcard_p : Cp.card = Dq.card := Finset.card_map _
    have hcard_q : Cq.card = Dp.card := Finset.card_map _
    exact ⟨nonempty_finsetOp.mp hne_op, Cp, Cq, hq_op, hp_op, by omega⟩
  · rintro ⟨hne, Cp, Cq, hp, hq, hsum⟩
    refine ⟨nonempty_finsetOp.mpr hne, finsetOp Cq, finsetOp Cp, ?_, ?_, ?_⟩
    · rw [min'_finsetOp, op_isCupEndingAt_finsetOp_iff]; exact hq
    · rw [max'_finsetOp, op_isCupStartingAt_finsetOp_iff]; exact hp
    · rw [card_finsetOp, card_finsetOp]; omega

/-- Every configuration with at least `3` vertices contains a pair of interweaved laced `2`-cups
(`n = 3`), formed by the edges `{x, y}` and `{y, z}` on any three ordered vertices `x < y < z`. -/
theorem Configuration.exists_interweaved_laced_three {S : Configuration V} (hcard : 3 ≤ S.card) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced 3 C₁ ∧ S.IsLaced 3 C₂ := by
  classical
  let e := S.verts.orderEmbOfFin S.card_verts
  let x := e ⟨0, by omega⟩; let y := e ⟨1, by omega⟩; let z := e ⟨2, by omega⟩
  have hm : ∀ i : Fin S.card, e i ∈ S.verts := Finset.orderEmbOfFin_mem _ _
  have hxy : x < y := e.strictMono (by change 0 < 1; omega)
  have hyz : y < z := e.strictMono (by change 1 < 2; omega)
  have hend : ∀ w ∈ S.verts, S.IsCupEndingAt w {w} := fun w hw ↦ isCupEndingAt_iff.mpr
    ⟨S.isCup_singleton hw, Finset.singleton_nonempty w, Finset.max'_singleton w⟩
  have hst : ∀ w ∈ S.verts, S.IsCupStartingAt w {w} := fun w hw ↦ isCupStartingAt_iff.mpr
    ⟨S.isCup_singleton hw, Finset.singleton_nonempty w, Finset.min'_singleton w⟩
  have h₁ : S.IsCupFromTo 2 x y {x, y} := isCupFromTo_iff.mpr ⟨S.isACup_two_pair (hm _) (hm _) hxy,
    ⟨x, by simp⟩, (startsWithEdge_pair hxy).min'_eq _, (endsWithEdge_pair hxy).max'_eq _⟩
  have h₂ : S.IsCupFromTo 2 y z {y, z} := isCupFromTo_iff.mpr ⟨S.isACup_two_pair (hm _) (hm _) hyz,
    ⟨y, by simp⟩, (startsWithEdge_pair hyz).min'_eq _, (endsWithEdge_pair hyz).max'_eq _⟩
  exact ⟨{x, y}, {y, z}, (S.areInterweaved_iff_fromTo h₁ h₂).mpr ⟨hxy, le_rfl, hyz⟩,
    (S.isLaced_iff_fromTo h₁).mpr ⟨{x}, {y}, hend x (hm _), hst y (hm _), by simp⟩,
    (S.isLaced_iff_fromTo h₂).mpr ⟨{y}, {z}, hend y (hm _), hst z (hm _), by simp⟩⟩

end InterweavedAndLaced

end Papers.arxiv_2206_04260
