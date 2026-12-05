module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.NoncrossingPartition.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras
public import TauCeti.Probability.FreeProbability.Cumulant.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Product
public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import TauCeti.Combinatorics.NoncrossingPartition.Interval
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# ETH Diagrams, Cactus Graphs, and Noncrossing Partitions

This module formalizes the diagrammatic correspondence between Eigenstate Thermalization
Hypothesis (ETH) contractions on a directed $q$-cycle and noncrossing partitions:

1. **Pinched-cycle ETH diagrams and cactus characterization**: identifying indices in a cyclic
   trace $A_{i_1 i_2} \cdots A_{i_q i_1}$ according to a partition $P$ of $\mathrm{Fin}\,q$
   produces a directed multigraph whose vertices are the parts of $P$ and whose $q$ directed edges
   connect $[r]$ to $[r + 1]$. Such a diagram is a cactus graph (no distinct vertices admit two
   edge-disjoint directed walks in each direction) if and only if $P$ is noncrossing.
2. **Kreweras dual correspondence**: connecting a noncrossing partition $\pi \in NC(q)$ with its
   Kreweras dual $\pi^{\mathrm{dual}}$ yields the planar Euler identity
   $|\pi| + |\pi^{\mathrm{dual}}| = q + 1$.
3. **Exact $q = 4$ enumeration and moment–cumulant polynomials**: explicit counts $|NC(q)| = C_q$
   for $q \le 4$, uniqueness of the crossing partition $\{\{0, 2\}, \{1, 3\}\}$ on
   $\mathrm{Fin}\,4$, and identical-variable moment–cumulant expansions up to fourth order.
4. **Consistency of ETH under multiplication**: specializing free cumulants of fiber products to
   pairwise operator products $B_0 = A_0 A_1$, $B_1 = A_2 A_3$ splits $NC(4)$ into sublattices of
   sizes $4$ and $10$ ($4 + 10 = 14$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset

namespace Papers.arxiv_2204_11679

/-! ## 1. Pinched-Cycle ETH Diagrams and Cactus Characterization -/

section EthDiagram

variable {q : ℕ}

/-- The equivalence relation on `Fin q` identifying positions belonging to the same block of `P`. -/
def partRel (P : Finpartition (univ : Finset (Fin q))) (a b : Fin q) : Prop :=
  P.part a = P.part b

theorem partRel_def (P : Finpartition (univ : Finset (Fin q))) (a b : Fin q) :
    partRel P a b ↔ P.part a = P.part b :=
  Iff.rfl

@[simp]
theorem partRel_iff (P : Finpartition (univ : Finset (Fin q))) (a b : Fin q) :
    partRel P a b ↔ P.part a = P.part b :=
  Iff.rfl

/-- `partRel P` is an equivalence relation on `Fin q`. -/
theorem partRel_equivalence (P : Finpartition (univ : Finset (Fin q))) :
    Equivalence (partRel P) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The setoid on `Fin q` induced by the blocks of `P`. -/
@[expose]
def partSetoid (P : Finpartition (univ : Finset (Fin q))) : Setoid (Fin q) where
  r := partRel P
  iseqv := partRel_equivalence P

theorem partSetoid_def (P : Finpartition (univ : Finset (Fin q))) :
    partSetoid P = ⟨partRel P, partRel_equivalence P⟩ :=
  rfl

/-- Vertices of the pinched $q$-cycle ETH diagram determined by `P`: equivalence classes of cycle
positions modulo `P`. -/
@[expose]
def DiagramVertex (P : Finpartition (univ : Finset (Fin q))) : Type :=
  Quotient (partSetoid P)

/-- Projection of a cycle position `r : Fin q` to its vertex in `DiagramVertex P`. -/
@[expose]
def toVertex (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) : DiagramVertex P :=
  Quotient.mk (partSetoid P) r

theorem toVertex_def (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    toVertex P r = Quotient.mk (partSetoid P) r :=
  rfl

@[simp]
theorem toVertex_eq_iff (P : Finpartition (univ : Finset (Fin q))) (a b : Fin q) :
    toVertex P a = toVertex P b ↔ P.part a = P.part b :=
  Quotient.eq

theorem toVertex_surjective (P : Finpartition (univ : Finset (Fin q))) :
    Function.Surjective (toVertex P) :=
  Quotient.mk_surjective

/-- Source vertex of the `r`-th directed edge of the pinched $q$-cycle. -/
@[expose]
def edgeSrc (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) : DiagramVertex P :=
  toVertex P r

theorem edgeSrc_def (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    edgeSrc P r = toVertex P r :=
  rfl

@[simp]
theorem edgeSrc_apply (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    edgeSrc P r = toVertex P r :=
  rfl

variable [NeZero q]

/-- Target vertex of the `r`-th directed edge of the pinched $q$-cycle. -/
@[expose]
def edgeDst (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) : DiagramVertex P :=
  toVertex P (r + 1)

theorem edgeDst_def (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    edgeDst P r = toVertex P (r + 1) :=
  rfl

@[simp]
theorem edgeDst_apply (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    edgeDst P r = toVertex P (r + 1) :=
  rfl

/-- A list of edge indices `w : List (Fin q)` forms a directed walk from `u` to `v` in the pinched
$q$-cycle `ethDiagram P`. -/
def IsDirectedWalk (P : Finpartition (univ : Finset (Fin q))) :
    DiagramVertex P → DiagramVertex P → List (Fin q) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => edgeSrc P e = u ∧ IsDirectedWalk P (edgeDst P e) v es

@[simp]
theorem isDirectedWalk_nil (P : Finpartition (univ : Finset (Fin q)))
    (u v : DiagramVertex P) :
    IsDirectedWalk P u v [] ↔ u = v :=
  Iff.rfl

@[simp]
theorem isDirectedWalk_cons (P : Finpartition (univ : Finset (Fin q)))
    (u v : DiagramVertex P) (e : Fin q) (es : List (Fin q)) :
    IsDirectedWalk P u v (e :: es) ↔ edgeSrc P e = u ∧ IsDirectedWalk P (edgeDst P e) v es :=
  Iff.rfl

theorem isDirectedWalk_append (P : Finpartition (univ : Finset (Fin q)))
    {u v w : DiagramVertex P} {p₁ p₂ : List (Fin q)}
    (h₁ : IsDirectedWalk P u v p₁) (h₂ : IsDirectedWalk P v w p₂) :
    IsDirectedWalk P u w (p₁ ++ p₂) := by
  induction p₁ generalizing u with
  | nil =>
    rw [isDirectedWalk_nil] at h₁
    subst h₁
    exact h₂
  | cons e es ih =>
    rw [List.cons_append, isDirectedWalk_cons] at *
    exact ⟨h₁.1, ih h₁.2⟩

/-- A pinched $q$-cycle ETH diagram is a *cactus diagram* if no two distinct vertices `u ≠ v`
admit two edge-disjoint directed walks from `u` to `v` together with two edge-disjoint directed
walks from `v` to `u`. -/
def IsCactusDiagram (P : Finpartition (univ : Finset (Fin q))) : Prop :=
  ∀ u v : DiagramVertex P, u ≠ v →
    ∀ w₁ w₂ : List (Fin q),
      IsDirectedWalk P u v w₁ → IsDirectedWalk P u v w₂ → List.Disjoint w₁ w₂ →
    ∀ w₃ w₄ : List (Fin q),
      IsDirectedWalk P v u w₃ → IsDirectedWalk P v u w₄ → List.Disjoint w₃ w₄ →
      False

theorem isCactusDiagram_def (P : Finpartition (univ : Finset (Fin q))) :
    IsCactusDiagram P ↔
      ∀ u v : DiagramVertex P, u ≠ v →
        ∀ w₁ w₂ : List (Fin q),
          IsDirectedWalk P u v w₁ → IsDirectedWalk P u v w₂ → List.Disjoint w₁ w₂ →
        ∀ w₃ w₄ : List (Fin q),
          IsDirectedWalk P v u w₃ → IsDirectedWalk P v u w₄ → List.Disjoint w₃ w₄ →
          False :=
  Iff.rfl

omit [NeZero q] in
private theorem subsingleton_diagramVertex_of_le_one
    (P : Finpartition (univ : Finset (Fin q))) (hq : q ≤ 1) :
    Subsingleton (DiagramVertex P) where
  allEq u v := by
    obtain ⟨a, rfl⟩ := toVertex_surjective P u
    obtain ⟨b, rfl⟩ := toVertex_surjective P v
    have hab : a = b := Fin.ext (by omega)
    rw [hab]

private theorem isCactusDiagram_of_subsingleton
    {P : Finpartition (univ : Finset (Fin q))} (hsub : Subsingleton (DiagramVertex P)) :
    IsCactusDiagram P :=
  fun u v huv => absurd (hsub.allEq u v) huv

/-- Forward arc of `k` consecutive edges starting at `s` around `Fin q`. -/
private def cycleArc (s : Fin q) : ℕ → List (Fin q)
  | 0 => []
  | k + 1 => s :: cycleArc (s + 1) k

private theorem fin_ofNat_succ (k : ℕ) :
    Fin.ofNat q (k + 1) = 1 + Fin.ofNat q k := by
  ext
  simp [Fin.val_add, Nat.add_comm]

private theorem isDirectedWalk_cycleArc (P : Finpartition (univ : Finset (Fin q)))
    (s : Fin q) (k : ℕ) :
    IsDirectedWalk P (toVertex P s) (toVertex P (s + Fin.ofNat q k)) (cycleArc s k) := by
  induction k generalizing s with
  | zero => simp [cycleArc]
  | succ k ih =>
    simp only [cycleArc, isDirectedWalk_cons, edgeSrc_apply, edgeDst_apply, true_and]
    rw [fin_ofNat_succ, ← add_assoc]
    exact ih (s + 1)

private theorem mem_cycleArc_iff {s e : Fin q} {k : ℕ} (hk : k ≤ q) :
    e ∈ cycleArc s k ↔ ∃ j < k, e = s + Fin.ofNat q j := by
  induction k generalizing s with
  | zero => simp [cycleArc]
  | succ k ih =>
    simp only [cycleArc, List.mem_cons, ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ k, by simp⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by rw [fin_ofNat_succ, ← add_assoc]⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j =>
        right
        exact ⟨j, Nat.lt_of_succ_lt_succ hj, by rw [fin_ofNat_succ, ← add_assoc]⟩

private theorem val_fin_add_natCast {s : Fin q} {j : ℕ} (hsj : s.1 + j < q) :
    (s + Fin.ofNat q j).1 = s.1 + j := by
  have hj : j < q := Nat.lt_of_le_of_lt (Nat.le_add_left j s.1) hsj
  rw [Fin.val_add, show (Fin.ofNat q j).1 = j % q from rfl,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hsj]

private theorem val_fin_add_natCast_wrap {s : Fin q} {j : ℕ} (hge : q ≤ s.1 + j)
    (hj : j < q) (hlt : s.1 + j < 2 * q) :
    (s + Fin.ofNat q j).1 = s.1 + j - q := by
  rw [Fin.val_add, show (Fin.ofNat q j).1 = j % q from rfl,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

/-- Necessity: any crossing `a < b < c < d` in `Fin q` produces four pairwise disjoint cyclic
intervals `[a, b)`, `[b, c)`, `[c, d)`, `[d, a)` yielding two edge-disjoint directed walks in each
direction between `[a]` and `[b]`. -/
theorem isNoncrossing_of_isCactusDiagram
    {P : Finpartition (univ : Finset (Fin q))} (hc : IsCactusDiagram P) :
    P.IsNoncrossing := by
  rw [Finpartition.isNoncrossing_iff_part]
  intro a _ b _ c hca d hdb hab hbc hcd
  by_contra hne
  have hac : P.part a = P.part c :=
    (P.part_eq_of_mem ((P.part_mem (a := a)).2 (mem_univ a)) hca).symm
  have hbd : P.part b = P.part d :=
    (P.part_eq_of_mem ((P.part_mem (a := b)).2 (mem_univ b)) hdb).symm
  have huv : toVertex P a ≠ toVertex P b := fun h => hne ((toVertex_eq_iff P a b).1 h)
  have hvc : toVertex P c = toVertex P a := (toVertex_eq_iff P c a).2 hac.symm
  have hvd : toVertex P d = toVertex P b := (toVertex_eq_iff P d b).2 hbd.symm
  have ha_lt : a.1 < b.1 := hab
  have hb_lt : b.1 < c.1 := hbc
  have hc_lt : c.1 < d.1 := hcd
  have hd_lt : d.1 < q := d.2
  let w₁ := cycleArc a (b.1 - a.1)
  let w₃ := cycleArc b (c.1 - b.1)
  let w₂ := cycleArc c (d.1 - c.1)
  let w₄ := cycleArc d (q - d.1 + a.1)
  have hw₁_end : a + Fin.ofNat q (b.1 - a.1) = b := by
    ext; rw [val_fin_add_natCast (by omega)]; omega
  have hw₃_end : b + Fin.ofNat q (c.1 - b.1) = c := by
    ext; rw [val_fin_add_natCast (by omega)]; omega
  have hw₂_end : c + Fin.ofNat q (d.1 - c.1) = d := by
    ext; rw [val_fin_add_natCast (by omega)]; omega
  have hw₄_end : d + Fin.ofNat q (q - d.1 + a.1) = a := by
    ext; rw [val_fin_add_natCast_wrap (by omega) (by omega) (by omega)]; omega
  have hw₁ : IsDirectedWalk P (toVertex P a) (toVertex P b) w₁ := by
    have h := isDirectedWalk_cycleArc P a (b.1 - a.1)
    rwa [hw₁_end] at h
  have hw₃ : IsDirectedWalk P (toVertex P b) (toVertex P a) w₃ := by
    have h := isDirectedWalk_cycleArc P b (c.1 - b.1)
    rwa [hw₃_end, hvc] at h
  have hw₂ : IsDirectedWalk P (toVertex P a) (toVertex P b) w₂ := by
    have h := isDirectedWalk_cycleArc P c (d.1 - c.1)
    rwa [hw₂_end, hvc, hvd] at h
  have hw₄ : IsDirectedWalk P (toVertex P b) (toVertex P a) w₄ := by
    have h := isDirectedWalk_cycleArc P d (q - d.1 + a.1)
    rwa [hw₄_end, hvd] at h
  have hdisj₁₂ : List.Disjoint w₁ w₂ := by
    intro e he₁ he₂
    obtain ⟨j₁, hj₁, rfl⟩ := (mem_cycleArc_iff (by omega)).1 he₁
    obtain ⟨j₂, hj₂, heq⟩ := (mem_cycleArc_iff (by omega)).1 he₂
    have hval := congrArg Fin.val heq
    rw [val_fin_add_natCast (by omega), val_fin_add_natCast (by omega)] at hval
    omega
  have hdisj₃₄ : List.Disjoint w₃ w₄ := by
    intro e he₃ he₄
    obtain ⟨j₃, hj₃, rfl⟩ := (mem_cycleArc_iff (by omega)).1 he₃
    obtain ⟨j₄, hj₄, heq⟩ := (mem_cycleArc_iff (by omega)).1 he₄
    have hval := congrArg Fin.val heq
    rw [val_fin_add_natCast (by omega)] at hval
    by_cases hwrap : d.1 + j₄ < q
    · rw [val_fin_add_natCast hwrap] at hval; omega
    · rw [val_fin_add_natCast_wrap (by omega) (by omega) (by omega)] at hval; omega
  exact hc _ _ huv w₁ w₂ hw₁ hw₂ hdisj₁₂ w₃ w₄ hw₃ hw₄ hdisj₃₄

/-- Restricting a partition of `Fin (m + 1)` along `Fin.succAbove y : Fin m ↪o Fin (m + 1)`. -/
private def restrictSuccAbove {m : ℕ}
    (P : Finpartition (univ : Finset (Fin (m + 1)))) (y : Fin (m + 1)) :
    Finpartition (univ : Finset (Fin m)) :=
  (P.restrict (subset_univ _)).comap (Fin.succAbove y)

private theorem restrictSuccAbove_part_eq_iff {m : ℕ}
    (P : Finpartition (univ : Finset (Fin (m + 1)))) (y : Fin (m + 1)) (i j : Fin m) :
    (restrictSuccAbove P y).part i = (restrictSuccAbove P y).part j ↔
      P.part (Fin.succAbove y i) = P.part (Fin.succAbove y j) := by
  have hmem : j ∈ (restrictSuccAbove P y).part i ↔
      P.part (Fin.succAbove y i) = P.part (Fin.succAbove y j) := by
    rw [restrictSuccAbove, Finpartition.mem_part_comap (mem_univ i),
      Finpartition.part_restrict _ _ (mem_image_of_mem _ (mem_univ i)),
      mem_inter]
    simp only [mem_image, mem_univ, true_and, Fin.succAbove_right_injective.eq_iff,
      exists_eq, and_true]
    rw [P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _), eq_comm]
  rw [← hmem]
  exact (((restrictSuccAbove P y).mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).trans
    eq_comm).symm

private theorem restrictSuccAbove_isNoncrossing {m : ℕ}
    {P : Finpartition (univ : Finset (Fin (m + 1)))} (hP : P.IsNoncrossing)
    (y : Fin (m + 1)) :
    (restrictSuccAbove P y).IsNoncrossing := by
  rw [Finpartition.isNoncrossing_iff_part]
  intro i _ j _ k hk l hl hij hjk hkl
  have hki : (restrictSuccAbove P y).part i = (restrictSuccAbove P y).part k :=
    ((restrictSuccAbove P y).part_eq_of_mem
      (((restrictSuccAbove P y).part_mem (a := i)).2 (mem_univ i)) hk).symm
  have hlj : (restrictSuccAbove P y).part j = (restrictSuccAbove P y).part l :=
    ((restrictSuccAbove P y).part_eq_of_mem
      (((restrictSuccAbove P y).part_mem (a := j)).2 (mem_univ j)) hl).symm
  rw [restrictSuccAbove_part_eq_iff] at hki hlj ⊢
  exact hP.part_eq_part (mem_univ _) (mem_univ _) hki hlj
    ((Fin.succAboveOrderEmb y).strictMono hij)
    ((Fin.succAboveOrderEmb y).strictMono hjk)
    ((Fin.succAboveOrderEmb y).strictMono hkl)

private def liftVertex {m : ℕ}
    (P : Finpartition (univ : Finset (Fin (m + 1)))) (y : Fin (m + 1)) :
    DiagramVertex (restrictSuccAbove P y) → DiagramVertex P :=
  Quotient.lift (fun i => toVertex P (Fin.succAbove y i)) fun i j hij =>
    (toVertex_eq_iff P _ _).2 ((restrictSuccAbove_part_eq_iff P y i j).1 hij)

private theorem liftVertex_toVertex {m : ℕ}
    (P : Finpartition (univ : Finset (Fin (m + 1)))) (y : Fin (m + 1)) (i : Fin m) :
    liftVertex P y (toVertex (restrictSuccAbove P y) i) = toVertex P (Fin.succAbove y i) :=
  rfl

private theorem liftVertex_injective {m : ℕ}
    (P : Finpartition (univ : Finset (Fin (m + 1)))) (y : Fin (m + 1)) :
    Function.Injective (liftVertex P y) := by
  intro u v huv
  obtain ⟨i, rfl⟩ := toVertex_surjective (restrictSuccAbove P y) u
  obtain ⟨j, rfl⟩ := toVertex_surjective (restrictSuccAbove P y) v
  rw [liftVertex_toVertex, liftVertex_toVertex, toVertex_eq_iff] at huv
  exact (toVertex_eq_iff _ i j).2 ((restrictSuccAbove_part_eq_iff P y i j).2 huv)

/-- Inverse to `Fin.succAbove y` on `{r : Fin (m + 1) | r ≠ y}`. -/
private def predOfNe {m : ℕ} (y r : Fin (m + 1)) (hr : r ≠ y) : Fin m :=
  ⟨if r.1 < y.1 then r.1 else r.1 - 1, by
    have hne : r.1 ≠ y.1 := Fin.val_ne_of_ne hr
    split_ifs <;> omega⟩

private theorem val_succAbove {m : ℕ} (y : Fin (m + 1)) (i : Fin m) :
    (Fin.succAbove y i).1 = if i.1 < y.1 then i.1 else i.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

private theorem succAbove_predOfNe {m : ℕ} (y r : Fin (m + 1)) (hr : r ≠ y) :
    Fin.succAbove y (predOfNe y r hr) = r := by
  have hne : r.1 ≠ y.1 := Fin.val_ne_of_ne hr
  ext
  rw [val_succAbove]
  dsimp only [predOfNe]
  split_ifs <;> omega

private theorem val_fin_add_one_of_lt {n : ℕ} [NeZero n] (r : Fin n) (hr : r.1 + 1 < n) :
    (r + 1).1 = r.1 + 1 := by
  have hn : 1 < n := by omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hr]

private theorem add_one_eq_zero_of_eq {n : ℕ} [NeZero n] (r : Fin n) (hr : r.1 + 1 = n) :
    r + 1 = 0 := by
  ext
  by_cases hn : n = 1
  · subst hn; omega
  · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), hr, Nat.mod_self,
      Fin.val_zero]

private theorem add_one_ne_self_of_one_lt {n : ℕ} [NeZero n] (hn : 1 < n) (r : Fin n) :
    r + 1 ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn] at hv
  by_cases hr : r.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hr] at hv; omega
  · have : r.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- Contracting an adjacent pair `x < y` in the same block reduces `q = m + 1` to `m`. -/
private theorem isCactusDiagram_of_adjacent_eq {m : ℕ} [NeZero m]
    {P : Finpartition (univ : Finset (Fin (m + 1)))}
    {x y : Fin (m + 1)} (hxy_lt : x < y) (hadj : ∀ z : Fin (m + 1), z ≤ x ∨ y ≤ z)
    (hpart : P.part x = P.part y)
    (ih : IsCactusDiagram (restrictSuccAbove P y)) :
    IsCactusDiagram P := by
  have hy_val : y.1 = x.1 + 1 := by
    by_contra hne
    have hlt : x.1 + 1 < y.1 := by omega
    rcases hadj ⟨x.1 + 1, by omega⟩ with h₁ | h₂
    · exact absurd h₁ (not_le.2 (Fin.mk_lt_mk.2 (Nat.lt_succ_self x.1)))
    · exact absurd h₂ (not_le.2 (Fin.mk_lt_mk.2 hlt))
  have hy_eq : x + 1 = y := by
    ext; rw [val_fin_add_one_of_lt x (by omega), hy_val]
  have hx_ne_y : x ≠ y := hxy_lt.ne
  have hsurj : Function.Surjective (liftVertex P y) := by
    intro u
    obtain ⟨r, rfl⟩ := toVertex_surjective P u
    by_cases hry : r = y
    · refine ⟨toVertex (restrictSuccAbove P y) (predOfNe y x hx_ne_y), ?_⟩
      rw [hry, liftVertex_toVertex, succAbove_predOfNe, toVertex_eq_iff]
      exact hpart
    · refine ⟨toVertex (restrictSuccAbove P y) (predOfNe y r hry), ?_⟩
      rw [liftVertex_toVertex, succAbove_predOfNe]
  have hstep_x :
      liftVertex P y (toVertex (restrictSuccAbove P y) (predOfNe y x hx_ne_y + 1)) =
        toVertex P (y + 1) := by
    rw [liftVertex_toVertex, toVertex_eq_iff]
    set i := predOfNe y x hx_ne_y
    have hi_val : i.1 = x.1 := by
      have hxy_val : x.1 < y.1 := hxy_lt
      dsimp only [i, predOfNe]
      exact ite_eq_left_iff.mpr (by omega)
    have hsucc_eq : Fin.succAbove y (i + 1) = y + 1 := by
      by_cases hxm : x.1 + 1 < m
      · have hi1 : (i + 1).1 = x.1 + 1 := by rw [val_fin_add_one_of_lt i (by omega), hi_val]
        ext
        rw [val_succAbove, val_fin_add_one_of_lt y (by omega), hi1, hy_val]
        split_ifs <;> omega
      · rw [add_one_eq_zero_of_eq i (by omega), add_one_eq_zero_of_eq y (by omega)]
        ext
        simp only [val_succAbove, Fin.val_zero]
        have hy_pos : 0 < y.1 := by omega
        exact ite_eq_left_iff.mpr (by omega)
    rw [hsucc_eq]
  have hstep_other : ∀ i : Fin m, Fin.succAbove y i ≠ x →
      liftVertex P y (toVertex (restrictSuccAbove P y) (i + 1)) =
        toVertex P (Fin.succAbove y i + 1) := by
    intro i hrx
    rw [liftVertex_toVertex, toVertex_eq_iff]
    set r := Fin.succAbove y i
    have hry : r ≠ y := Fin.succAbove_ne y i
    have hr1_ne_y : r + 1 ≠ y := by
      intro h
      apply hrx
      calc r = r + 1 - 1 := (add_sub_cancel_right r 1).symm
        _ = y - 1 := by rw [h]
        _ = x := by rw [← hy_eq, add_sub_cancel_right]
    have hsucc_eq : Fin.succAbove y (i + 1) = r + 1 := by
      by_cases hlt : i.1 < y.1
      · have hr_val : r.1 = i.1 := by rw [val_succAbove]; exact ite_eq_left_iff.mpr (by omega)
        have hi1_ne_y : i.1 + 1 ≠ y.1 := by
          intro heq; apply hrx; ext; omega
        have hi1_lt_m : i.1 + 1 < m := by omega
        ext
        rw [val_succAbove, val_fin_add_one_of_lt i hi1_lt_m,
          val_fin_add_one_of_lt r (by omega)]
        split_ifs <;> omega
      · have hr_val : r.1 = i.1 + 1 := by rw [val_succAbove]; exact ite_eq_right_iff.mpr (by omega)
        by_cases him : i.1 + 1 < m
        · have hr1_val_ne : (r + 1).1 ≠ y.1 := Fin.val_ne_of_ne hr1_ne_y
          rw [val_fin_add_one_of_lt r (by omega), hr_val] at hr1_val_ne
          ext
          rw [val_succAbove, val_fin_add_one_of_lt i him, val_fin_add_one_of_lt r (by omega)]
          split_ifs <;> omega
        · have hy_pos : 0 < y.1 := by omega
          rw [add_one_eq_zero_of_eq i (by omega), add_one_eq_zero_of_eq r (by omega)]
          ext
          simp only [val_succAbove, Fin.val_zero]
          exact ite_eq_left_iff.mpr (by omega)
    rw [hsucc_eq]
  let compress : List (Fin (m + 1)) → List (Fin m) :=
    List.filterMap fun r =>
      if hrx : r = x then none
      else if hry : r = y then some (predOfNe y x hx_ne_y)
      else some (predOfNe y r hry)
  have hwalk : ∀ {a b : DiagramVertex (restrictSuccAbove P y)} {w : List (Fin (m + 1))},
      IsDirectedWalk P (liftVertex P y a) (liftVertex P y b) w →
      IsDirectedWalk (restrictSuccAbove P y) a b (compress w) := by
    intro a b w
    induction w generalizing a with
    | nil =>
      intro h
      dsimp only [compress, List.filterMap_nil]
      rw [isDirectedWalk_nil] at h ⊢
      exact liftVertex_injective P y h
    | cons r rs ih =>
      rw [isDirectedWalk_cons]
      rintro ⟨hsrc, hrest⟩
      dsimp only [compress, List.filterMap_cons]
      split_ifs with hrx hry
      · have hloop : edgeDst P r = edgeSrc P r := by
          simp only [edgeDst_apply, edgeSrc_apply, hrx, hy_eq, toVertex_eq_iff]
          exact hpart.symm
        rw [hloop, hsrc] at hrest
        exact ih hrest
      · rw [isDirectedWalk_cons]
        have hloop : edgeSrc P r = liftVertex P y (toVertex _ (predOfNe y x hx_ne_y)) := by
          rw [edgeSrc_apply, hry, liftVertex_toVertex, succAbove_predOfNe, toVertex_eq_iff]
          exact hpart.symm
        have ha_eq : a = toVertex (restrictSuccAbove P y) (predOfNe y x hx_ne_y) :=
          liftVertex_injective P y (hsrc.symm.trans hloop)
        have hdst : edgeDst P r =
            liftVertex P y (toVertex (restrictSuccAbove P y) (predOfNe y x hx_ne_y + 1)) := by
          rw [edgeDst_apply, hry, hstep_x]
        rw [hdst] at hrest
        exact ⟨by simp [ha_eq], ih hrest⟩
      · rw [isDirectedWalk_cons]
        have ha_eq : a = toVertex (restrictSuccAbove P y) (predOfNe y r hry) := by
          apply liftVertex_injective P y
          rw [← hsrc, edgeSrc_apply, liftVertex_toVertex, succAbove_predOfNe]
        have hdst : edgeDst P r =
            liftVertex P y (toVertex (restrictSuccAbove P y) (predOfNe y r hry + 1)) := by
          rw [edgeDst_apply, hstep_other _ (by rw [succAbove_predOfNe]; exact hrx),
            succAbove_predOfNe]
        rw [hdst] at hrest
        exact ⟨by simp [ha_eq], ih hrest⟩
  have hdisj_compress : ∀ {w₁ w₂ : List (Fin (m + 1))},
      List.Disjoint w₁ w₂ → List.Disjoint (compress w₁) (compress w₂) := by
    intro w₁ w₂ hd i hi₁ hi₂
    rw [List.mem_filterMap] at hi₁ hi₂
    obtain ⟨r₁, hr₁, h₁⟩ := hi₁
    obtain ⟨r₂, hr₂, h₂⟩ := hi₂
    split_ifs at h₁ with hrx₁ hry₁ <;> split_ifs at h₂ with hrx₂ hry₂ <;>
      injection h₁ with h₁' <;> injection h₂ with h₂'
    · exact hd hr₁ (hry₁ ▸ hry₂ ▸ hr₂)
    · have : x = r₂ := by
        calc x = Fin.succAbove y (predOfNe y x hx_ne_y) := (succAbove_predOfNe y x hx_ne_y).symm
          _ = Fin.succAbove y (predOfNe y r₂ hry₂) := by rw [h₁', ← h₂']
          _ = r₂ := succAbove_predOfNe y r₂ hry₂
      exact hrx₂ this.symm
    · have : r₁ = x := by
        calc r₁ = Fin.succAbove y (predOfNe y r₁ hry₁) := (succAbove_predOfNe y r₁ hry₁).symm
          _ = Fin.succAbove y (predOfNe y x hx_ne_y) := by rw [h₁', ← h₂']
          _ = x := succAbove_predOfNe y x hx_ne_y
      exact hrx₁ this
    · have : r₁ = r₂ := by
        calc r₁ = Fin.succAbove y (predOfNe y r₁ hry₁) := (succAbove_predOfNe y r₁ hry₁).symm
          _ = Fin.succAbove y (predOfNe y r₂ hry₂) := by rw [h₁', ← h₂']
          _ = r₂ := succAbove_predOfNe y r₂ hry₂
      exact hd hr₁ (this ▸ hr₂)
  intro u v huv w₁ w₂ hw₁ hw₂ hd₁₂ w₃ w₄ hw₃ hw₄ hd₃₄
  obtain ⟨u', rfl⟩ := hsurj u
  obtain ⟨v', rfl⟩ := hsurj v
  have huv' : u' ≠ v' := fun h => huv (congrArg (liftVertex P y) h)
  exact ih u' v' huv' (compress w₁) (compress w₂) (hwalk hw₁) (hwalk hw₂) (hdisj_compress hd₁₂)
    (compress w₃) (compress w₄) (hwalk hw₃) (hwalk hw₄) (hdisj_compress hd₃₄)

/-- Contracting a singleton vertex `{y}` of in-degree 1 and out-degree 1 reduces `q = m + 1` to
`m`. -/
private theorem isCactusDiagram_of_singleton_mem {m : ℕ} [NeZero m]
    {P : Finpartition (univ : Finset (Fin (m + 1)))}
    {y : Fin (m + 1)} (hy_sing : {y} ∈ P.parts)
    (ih : IsCactusDiagram (restrictSuccAbove P y)) :
    IsCactusDiagram P := by
  have hm_lt : 1 < m + 1 := Nat.succ_lt_succ (NeZero.pos m)
  have hy_part : P.part y = {y} :=
    P.part_eq_of_mem hy_sing (mem_singleton_self y)
  have hy_eq_iff : ∀ r : Fin (m + 1), toVertex P r = toVertex P y ↔ r = y := by
    intro r
    rw [toVertex_eq_iff, hy_part]
    constructor
    · intro h
      exact mem_singleton.1 (h ▸ P.mem_part_self.2 (mem_univ r))
    · intro h; rw [h, hy_part]
  have hlift_of_ne : ∀ u : DiagramVertex P, u ≠ toVertex P y →
      ∃ u' : DiagramVertex (restrictSuccAbove P y), liftVertex P y u' = u := by
    intro u hu
    obtain ⟨r, rfl⟩ := toVertex_surjective P u
    have hry : r ≠ y := fun h => hu ((hy_eq_iff r).2 h)
    exact ⟨toVertex (restrictSuccAbove P y) (predOfNe y r hry),
      by rw [liftVertex_toVertex, succAbove_predOfNe]⟩
  have hne_y_of_two_walks : ∀ {u v : DiagramVertex P} {w₁ w₂ : List (Fin (m + 1))},
      u ≠ v → IsDirectedWalk P u v w₁ → IsDirectedWalk P u v w₂ → List.Disjoint w₁ w₂ →
      u ≠ toVertex P y := by
    intro u v w₁ w₂ huv hw₁ hw₂ hd hu
    subst hu
    cases w₁ with
    | nil => exact huv ((isDirectedWalk_nil P _ _).1 hw₁)
    | cons e₁ es₁ =>
      cases w₂ with
      | nil => exact huv ((isDirectedWalk_nil P _ _).1 hw₂)
      | cons e₂ es₂ =>
        rw [isDirectedWalk_cons, edgeSrc_apply, hy_eq_iff] at hw₁ hw₂
        exact hd List.mem_cons_self (hw₁.1 ▸ hw₂.1 ▸ List.mem_cons_self)
  have hstep_pred : ∀ i : Fin m, Fin.succAbove y i = y - 1 →
      Fin.succAbove y (i + 1) = y + 1 := by
    intro i hi
    by_cases hy0 : y = 0
    · have hym : ((0 : Fin (m + 1)) - 1).1 = m := by
        simp only [Fin.sub_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hm_lt, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have him : i.1 = m - 1 := by
        have := congrArg Fin.val hi
        rw [val_succAbove, hy0, Fin.val_zero, hym] at this
        split_ifs at this <;> omega
      rw [add_one_eq_zero_of_eq i (by omega), hy0]
      ext
      simp only [val_succAbove, Fin.val_zero, zero_add, Fin.val_one', Nat.mod_eq_of_lt hm_lt]
      split_ifs <;> omega
    · have hy_pos : 0 < y.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
      have hy_lt : y.1 < m + 1 := y.2
      have hy1_val : (y - 1).1 = y.1 - 1 := by
        simp only [Fin.sub_def, Fin.val_one', Nat.mod_eq_of_lt hm_lt]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hi_val : i.1 = y.1 - 1 := by
        have := congrArg Fin.val hi
        rw [val_succAbove, hy1_val] at this
        split_ifs at this <;> omega
      by_cases hym : y.1 + 1 < m + 1
      · have hi1 : (i + 1).1 = y.1 := by
          rw [val_fin_add_one_of_lt i (by omega), hi_val]; omega
        ext
        rw [val_succAbove, val_fin_add_one_of_lt y hym]
        split_ifs <;> omega
      · rw [add_one_eq_zero_of_eq i (by omega), add_one_eq_zero_of_eq y (by omega)]
        ext
        simp only [val_succAbove, Fin.val_zero]
        exact ite_eq_left_iff.mpr (by omega)
  have hstep_other : ∀ i : Fin m, Fin.succAbove y i ≠ y - 1 →
      Fin.succAbove y (i + 1) = Fin.succAbove y i + 1 := by
    intro i hi
    set r := Fin.succAbove y i
    have hr1_ne_y : r + 1 ≠ y := by
      intro h; apply hi
      calc r = r + 1 - 1 := (add_sub_cancel_right r 1).symm
        _ = y - 1 := by rw [h]
    by_cases hlt : i.1 < y.1
    · have hr_val : r.1 = i.1 := by rw [val_succAbove]; exact ite_eq_left_iff.mpr (by omega)
      have hi1_ne_y : i.1 + 1 ≠ y.1 := by
        intro heq; apply hr1_ne_y; ext
        rw [val_fin_add_one_of_lt r (by omega), hr_val, heq]
      have hi1_lt_m : i.1 + 1 < m := by omega
      ext
      rw [val_succAbove, val_fin_add_one_of_lt i hi1_lt_m, val_fin_add_one_of_lt r (by omega)]
      split_ifs <;> omega
    · have hr_val : r.1 = i.1 + 1 := by rw [val_succAbove]; exact ite_eq_right_iff.mpr (by omega)
      by_cases him : i.1 + 1 < m
      · have hr1_val_ne : (r + 1).1 ≠ y.1 := Fin.val_ne_of_ne hr1_ne_y
        rw [val_fin_add_one_of_lt r (by omega), hr_val] at hr1_val_ne
        ext
        rw [val_succAbove, val_fin_add_one_of_lt i him, val_fin_add_one_of_lt r (by omega)]
        split_ifs <;> omega
      · have hy0 : y ≠ 0 := by
          intro h; apply hi
          have hr_val' : r.1 = m := by omega
          have hy1_val : (y - 1).1 = m := by
            subst h
            simp only [Fin.sub_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hm_lt,
              Nat.add_zero]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          exact Fin.ext (hr_val'.trans hy1_val.symm)
        have hy_pos : 0 < y.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
        rw [add_one_eq_zero_of_eq i (by omega), add_one_eq_zero_of_eq r (by omega)]
        ext
        simp only [val_succAbove, Fin.val_zero]
        exact ite_eq_left_iff.mpr (by omega)
  let compress : List (Fin (m + 1)) → List (Fin m) :=
    List.filterMap fun r => if hry : r = y then none else some (predOfNe y r hry)
  have hwalk : ∀ (w : List (Fin (m + 1))) {a b : DiagramVertex (restrictSuccAbove P y)},
      IsDirectedWalk P (liftVertex P y a) (liftVertex P y b) w →
      IsDirectedWalk (restrictSuccAbove P y) a b (compress w) := by
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
    intro a b hw
    cases w with
    | nil =>
      dsimp only [compress, List.filterMap_nil]
      rw [isDirectedWalk_nil] at hw ⊢
      exact liftVertex_injective P y hw
    | cons r rs =>
      rw [isDirectedWalk_cons] at hw
      obtain ⟨hsrc, hrest⟩ := hw
      have ha_ne_y : liftVertex P y a ≠ toVertex P y := by
        obtain ⟨i, rfl⟩ := toVertex_surjective (restrictSuccAbove P y) a
        rw [liftVertex_toVertex, ne_eq, hy_eq_iff]
        exact Fin.succAbove_ne y i
      have hry : r ≠ y := fun h => ha_ne_y (by rw [← hsrc, edgeSrc_apply, h])
      have ha_eq : a = toVertex (restrictSuccAbove P y) (predOfNe y r hry) := by
        apply liftVertex_injective P y
        rw [← hsrc, edgeSrc_apply, liftVertex_toVertex, succAbove_predOfNe]
      by_cases hr_pred : r = y - 1
      · have hdst_y : edgeDst P r = toVertex P y := by
          simp [edgeDst_apply, hr_pred, sub_add_cancel]
        rw [hdst_y] at hrest
        cases rs with
        | nil =>
          rw [isDirectedWalk_nil] at hrest
          obtain ⟨j, rfl⟩ := toVertex_surjective (restrictSuccAbove P y) b
          rw [liftVertex_toVertex, eq_comm, hy_eq_iff] at hrest
          exact absurd hrest (Fin.succAbove_ne y j)
        | cons r₂ rs₂ =>
          rw [isDirectedWalk_cons, edgeSrc_apply, hy_eq_iff] at hrest
          obtain ⟨hr₂_eq, hrest₂⟩ := hrest
          have hcomp : compress (r :: r₂ :: rs₂) = predOfNe y r hry :: compress rs₂ := by
            simp [compress, hry, hr₂_eq]
          rw [hcomp, isDirectedWalk_cons]
          have hdst₂ : edgeDst P r₂ =
              liftVertex P y (toVertex (restrictSuccAbove P y) (predOfNe y r hry + 1)) := by
            rw [edgeDst_apply, hr₂_eq, liftVertex_toVertex,
              hstep_pred _ (by rw [succAbove_predOfNe]; exact hr_pred)]
          rw [hdst₂] at hrest₂
          refine ⟨by simp [ha_eq], ?_⟩
          exact ih rs₂.length (by rw [← hn]; simp) rs₂ rfl hrest₂
      · have hcomp : compress (r :: rs) = predOfNe y r hry :: compress rs := by
          simp [compress, hry]
        rw [hcomp, isDirectedWalk_cons]
        have hdst : edgeDst P r =
            liftVertex P y (toVertex (restrictSuccAbove P y) (predOfNe y r hry + 1)) := by
          rw [edgeDst_apply, liftVertex_toVertex,
            hstep_other _ (by rw [succAbove_predOfNe]; exact hr_pred), succAbove_predOfNe]
        rw [hdst] at hrest
        refine ⟨by simp [ha_eq], ?_⟩
        exact ih rs.length (by rw [← hn]; simp) rs rfl hrest
  have hdisj_compress : ∀ {w₁ w₂ : List (Fin (m + 1))},
      List.Disjoint w₁ w₂ → List.Disjoint (compress w₁) (compress w₂) := by
    intro w₁ w₂ hd i hi₁ hi₂
    rw [List.mem_filterMap] at hi₁ hi₂
    obtain ⟨r₁, hr₁, h₁⟩ := hi₁
    obtain ⟨r₂, hr₂, h₂⟩ := hi₂
    split_ifs at h₁ with hry₁
    split_ifs at h₂ with hry₂
    injection h₁ with h₁'
    injection h₂ with h₂'
    have hr_eq : r₁ = r₂ := by
      calc r₁ = Fin.succAbove y (predOfNe y r₁ hry₁) := (succAbove_predOfNe y r₁ hry₁).symm
        _ = Fin.succAbove y (predOfNe y r₂ hry₂) := by rw [h₁', ← h₂']
        _ = r₂ := succAbove_predOfNe y r₂ hry₂
    exact hd hr₁ (hr_eq ▸ hr₂)
  intro u v huv w₁ w₂ hw₁ hw₂ hd₁₂ w₃ w₄ hw₃ hw₄ hd₃₄
  have hu_ne_y := hne_y_of_two_walks huv hw₁ hw₂ hd₁₂
  have hv_ne_y := hne_y_of_two_walks huv.symm hw₃ hw₄ hd₃₄
  obtain ⟨u', rfl⟩ := hlift_of_ne u hu_ne_y
  obtain ⟨v', rfl⟩ := hlift_of_ne v hv_ne_y
  have huv' : u' ≠ v' := fun h => huv (congrArg (liftVertex P y) h)
  exact ih u' v' huv' (compress w₁) (compress w₂) (hwalk w₁ hw₁) (hwalk w₂ hw₂)
    (hdisj_compress hd₁₂) (compress w₃) (compress w₄) (hwalk w₃ hw₃) (hwalk w₄ hw₄)
    (hdisj_compress hd₃₄)

/-- Sufficiency: every noncrossing partition `P` of `Fin q` defines a cactus diagram. -/
theorem isCactusDiagram_of_isNoncrossing :
    ∀ {q : ℕ} [NeZero q] {P : Finpartition (univ : Finset (Fin q))},
      P.IsNoncrossing → IsCactusDiagram P
  | 0, _, _, _ => absurd rfl (NeZero.ne (0 : ℕ))
  | 1, _, P, _ => isCactusDiagram_of_subsingleton (subsingleton_diagramVertex_of_le_one P le_rfl)
  | m + 2, _, P, hP => by
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    obtain ⟨B, hB, hcase⟩ := hP.exists_mem_parts_card_eq_one_or_adjacent univ_nonempty
    rcases hcase with hcard1 | ⟨x, hxB, y, hyB, hxy_lt, hadj⟩
    · obtain ⟨y, rfl⟩ := card_eq_one.1 hcard1
      exact isCactusDiagram_of_singleton_mem hB
        (isCactusDiagram_of_isNoncrossing (restrictSuccAbove_isNoncrossing hP y))
    · have hpart : P.part x = P.part y := by
        rw [P.part_eq_of_mem hB hxB, P.part_eq_of_mem hB hyB]
      exact isCactusDiagram_of_adjacent_eq hxy_lt (fun z => hadj z (mem_univ z)) hpart
        (isCactusDiagram_of_isNoncrossing (restrictSuccAbove_isNoncrossing hP y))

/-- **Main Structural Theorem**: a pinched $q$-cycle ETH diagram is a cactus diagram if and only
if the underlying index partition `P` is noncrossing. -/
theorem isCactusDiagram_iff_isNoncrossing
    (P : Finpartition (univ : Finset (Fin q))) :
    IsCactusDiagram P ↔ P.IsNoncrossing :=
  ⟨isNoncrossing_of_isCactusDiagram, isCactusDiagram_of_isNoncrossing⟩

end EthDiagram

/-! ## 2. Kreweras Dual Correspondence and Planar Euler Relation -/

section KrewerasDual

variable {q : ℕ}

/-- The Kreweras dual partition `π^{\mathrm{dual}}` on `Fin q` (representing faces / independent
cumulant blocks dual to the pinched-cycle vertices of `π`). -/
@[expose]
noncomputable def ethDualPartition
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    TauCeti.NoncrossingPartition (univ : Finset (Fin q)) :=
  TauCeti.NoncrossingPartition.kreweras π

theorem ethDualPartition_def
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    ethDualPartition π = TauCeti.NoncrossingPartition.kreweras π :=
  rfl

@[simp]
theorem ethDualPartition_apply
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    ethDualPartition π = TauCeti.NoncrossingPartition.kreweras π :=
  rfl

/-- Bijection between the vertices of `ethDiagram P` and the blocks `P.parts`. -/
noncomputable def diagramVertexEquivParts
    (P : Finpartition (univ : Finset (Fin q))) :
    DiagramVertex P ≃ P.parts where
  toFun := Quotient.lift (fun r => ⟨P.part r, (P.part_mem (a := r)).2 (mem_univ r)⟩)
    fun _ _ h => Subtype.ext h
  invFun B := toVertex P (P.nonempty_of_mem_parts B.2).choose
  left_inv u := by
    obtain ⟨r, rfl⟩ := toVertex_surjective P u
    simp only [toVertex_def, Quotient.lift_mk]
    exact Quotient.sound (P.part_eq_of_mem ((P.part_mem (a := r)).2 (mem_univ r))
      (P.nonempty_of_mem_parts ((P.part_mem (a := r)).2 (mem_univ r))).choose_spec)
  right_inv B := by
    apply Subtype.ext
    simp only [toVertex_def, Quotient.lift_mk]
    exact P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec

/-- The number of pinched-cycle vertices equals the number of blocks of `P`. -/
theorem card_diagramVertex_eq_card_parts
    (P : Finpartition (univ : Finset (Fin q))) :
    Nat.card (DiagramVertex P) = #P.parts := by
  rw [Nat.card_congr (diagramVertexEquivParts P), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Planar Euler relation for ETH diagrams**: the number of blocks of a noncrossing partition
`π ∈ NC(q)` plus the number of blocks of its Kreweras dual equals `q + 1`. -/
theorem card_vertices_add_card_dual_parts [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    #π.1.parts + #(ethDualPartition π).1.parts = q + 1 := by
  simpa [ethDualPartition] using
    TauCeti.NoncrossingPartition.card_parts_add_card_parts_kreweras π univ_nonempty

/-- In terms of diagram vertices,
`Nat.card (DiagramVertex π.1) + #(ethDualPartition π).1.parts = q + 1`. -/
theorem card_diagramVertex_add_card_dual_parts [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    Nat.card (DiagramVertex π.1) + #(ethDualPartition π).1.parts = q + 1 := by
  rw [card_diagramVertex_eq_card_parts, card_vertices_add_card_dual_parts]

/-- The single-loop diagram (`⊥` on `Fin 4`, four distinct indices `(a1)`) is Kreweras dual to the
single-block cumulant $k_4$ (`⊤`). -/
theorem ethDual_bot_eq_top :
    ethDualPartition (⊥ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) = ⊤ :=
  TauCeti.NoncrossingPartition.kreweras_bot

/-- The four-petal diagram (`⊤` on `Fin 4`, all four indices identified `(a6)`) is Kreweras dual
to the four-singleton cumulant product $k_1^4$ (`⊥`). -/
theorem ethDual_top_eq_bot :
    ethDualPartition (⊤ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) = ⊥ :=
  TauCeti.NoncrossingPartition.kreweras_top

end KrewerasDual

/-! ## 3. Exact Enumeration for `q ≤ 4` and Identical-Variable Moment–Cumulant Formulas -/

section EnumerationAndMoments

/-- `|NC(1)| = C_1 = 1`. -/
theorem card_noncrossingPartition_fin1 :
    Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 1))) = 1 := by
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, catalan_one]

/-- `|NC(2)| = C_2 = 2`. -/
theorem card_noncrossingPartition_fin2 :
    Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 2))) = 2 := by
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, catalan_two]

/-- `|NC(3)| = C_3 = 5`. -/
theorem card_noncrossingPartition_fin3 :
    Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 3))) = 5 := by
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, catalan_three]

/-- `|NC(4)| = C_4 = 14`. -/
theorem card_noncrossingPartition_fin4 :
    Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) = 14 := by
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, catalan_succ,
    show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp [catalan_zero, catalan_one, catalan_two, catalan_three]

/-- The unique crossing partition `{{0, 2}, {1, 3}}` on `Fin 4` (diagram `(a7)`). -/
@[expose]
def crossingPartitionFin4 : Finpartition (univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1, 3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

theorem parts_crossingPartitionFin4_def :
    crossingPartitionFin4.parts = {{0, 2}, {1, 3}} :=
  rfl

@[simp]
theorem parts_crossingPartitionFin4 :
    crossingPartitionFin4.parts = {{0, 2}, {1, 3}} :=
  rfl

/-- `crossingPartitionFin4` is not noncrossing. -/
theorem not_isNoncrossing_crossingPartitionFin4 :
    ¬ crossingPartitionFin4.IsNoncrossing := by
  decide

/-- The ETH diagram `(a7)` associated to `{{0, 2}, {1, 3}}` is not a cactus diagram. -/
theorem not_isCactusDiagram_crossingPartitionFin4 :
    ¬ IsCactusDiagram crossingPartitionFin4 := by
  rw [isCactusDiagram_iff_isNoncrossing]
  exact not_isNoncrossing_crossingPartitionFin4

/-- Uniqueness of `(a7)`: `crossingPartitionFin4` is the unique non-noncrossing partition of
`Fin 4`. -/
theorem eq_crossingPartitionFin4_of_not_isNoncrossing
    {P : Finpartition (univ : Finset (Fin 4))} (hP : ¬ P.IsNoncrossing) :
    P = crossingPartitionFin4 := by
  rw [Finpartition.isNoncrossing_iff_part] at hP
  push Not at hP
  obtain ⟨a, _, b, _, c, hc, d, hd, hab, hbc, hcd, hne⟩ := hP
  have ha : a = 0 := Fin.ext (by omega)
  have hb : b = 1 := Fin.ext (by omega)
  have hc' : c = 2 := Fin.ext (by omega)
  have hd' : d = 3 := Fin.ext (by omega)
  subst ha hb hc' hd'
  have hdisj : Disjoint (P.part 0) (P.part 1) :=
    P.disjoint ((P.part_mem (a := 0)).2 (mem_univ 0))
      ((P.part_mem (a := 1)).2 (mem_univ 1)) hne
  have h00 : (0 : Fin 4) ∈ P.part 0 := P.mem_part_self.2 (mem_univ 0)
  have h11 : (1 : Fin 4) ∈ P.part 1 := P.mem_part_self.2 (mem_univ 1)
  have hpart0 : P.part 0 = {0, 2} := by
    ext x
    fin_cases x
    · simp [h00]
    · simp [disjoint_right.1 hdisj h11]
    · simp [hc]
    · simp [disjoint_right.1 hdisj hd]
  have hpart1 : P.part 1 = {1, 3} := by
    ext x
    fin_cases x
    · simp [disjoint_left.1 hdisj h00]
    · simp [h11]
    · simp [disjoint_left.1 hdisj hc]
    · simp [hd]
  have hpart2 : P.part 2 = {0, 2} :=
    (P.part_eq_of_mem ((P.part_mem (a := 0)).2 (mem_univ 0)) hc).trans hpart0
  have hpart3 : P.part 3 = {1, 3} :=
    (P.part_eq_of_mem ((P.part_mem (a := 1)).2 (mem_univ 1)) hd).trans hpart1
  refine Finpartition.ext_of_part fun x _ => ?_
  fin_cases x
  · exact hpart0
  · exact hpart1
  · exact hpart2
  · exact hpart3

private theorem freeCumulant_const_fin_eq {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) {q : ℕ} (B : Finset (Fin q)) :
    TauCeti.freeCumulant φ (fun _ : Fin q => x) B =
      TauCeti.freeCumulant φ (fun _ : Fin #B => x) univ := by
  simpa [Function.comp_def] using
    TauCeti.freeCumulant_eq_freeCumulant_comp_orderEmbOfFin φ (fun _ : Fin q => x) B

private noncomputable def ncWeightSum {α R : Type*} [LinearOrder α] [CommRing R]
    (c : ℕ → R) (s : Finset α) : R :=
  ∑ π : TauCeti.NoncrossingPartition s, ∏ B ∈ π.1.parts, c #B

private theorem ncWeightSum_empty {α R : Type*} [LinearOrder α] [CommRing R] (c : ℕ → R) :
    ncWeightSum c (∅ : Finset α) = 1 := by
  rw [ncWeightSum, Finset.univ_unique, sum_singleton]
  change ∏ B ∈ (⊥ : Finpartition (∅ : Finset α)).parts, c #B = 1
  simp [Finpartition.parts_bot]

private theorem ncWeightSum_singleton {α R : Type*} [LinearOrder α] [CommRing R]
    (c : ℕ → R) (a : α) :
    ncWeightSum c ({a} : Finset α) = c 1 := by
  rw [ncWeightSum, Finset.univ_unique, sum_singleton]
  change ∏ B ∈ (⊤ : Finpartition ({a} : Finset α)).parts, c #B = c 1
  simp [Finpartition.parts_top]

private theorem ncWeightSum_pair {α R : Type*} [LinearOrder α] [CommRing R]
    (c : ℕ → R) {a b : α} (hab : a < b) :
    ncWeightSum c ({a, b} : Finset α) = c 2 + c 1 ^ 2 := by
  classical
  have hne : a ≠ b := hab.ne
  rw [ncWeightSum, TauCeti.NoncrossingPartition.univ_eq_bot_top_of_pair,
    sum_pair (TauCeti.NoncrossingPartition.bot_ne_top_of_one_lt_card
      (by rw [card_pair hne]; decide)),
    TauCeti.NoncrossingPartition.coe_bot, TauCeti.NoncrossingPartition.coe_top,
    Finpartition.parts_bot, Finpartition.parts_top (insert_ne_empty a {b}),
    prod_singleton, card_pair hne]
  have hp : (∏ x ∈ ({a, b} : Finset α).map ⟨singleton, singleton_injective⟩, c #x) =
      c 1 * c 1 := by
    rw [prod_map, prod_pair hne]
    simp
  rw [hp]
  ring

private noncomputable def ncLeftSum {α R : Type*} [LinearOrder α] [CommRing R]
    (a : α) (G F : Finset α → R) (s : Finset α) : R :=
  ∑ L : TauCeti.NoncrossingPartition s, G (L.1.part a) * ∏ B ∈ L.1.parts with a ∉ B, F B

private theorem ncLeftSum_pair {α R : Type*} [LinearOrder α] [CommRing R]
    {a b : α} (hab : a < b) (G F : Finset α → R) :
    ncLeftSum a G F ({a, b} : Finset α) = G {a} * F {b} + G {a, b} := by
  classical
  have hne : a ≠ b := hab.ne
  rw [ncLeftSum, TauCeti.NoncrossingPartition.univ_eq_bot_top_of_pair,
    sum_pair (TauCeti.NoncrossingPartition.bot_ne_top_of_one_lt_card
      (by rw [card_pair hne]; decide))]
  have hbot_p : (⊥ : TauCeti.NoncrossingPartition ({a, b} : Finset α)).1.part a = {a} :=
    Finpartition.part_bot (mem_insert_self a {b})
  have htop_p : (⊤ : TauCeti.NoncrossingPartition ({a, b} : Finset α)).1.part a = {a, b} :=
    Finpartition.part_top (mem_insert_self a {b})
  have hbot_f :
      (Finset.filter (fun B => a ∉ B)
        (⊥ : TauCeti.NoncrossingPartition ({a, b} : Finset α)).1.parts) = {{b}} := by
    ext B
    simp only [mem_filter, TauCeti.NoncrossingPartition.coe_bot, Finpartition.parts_bot,
      mem_map, Function.Embedding.coeFn_mk, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨z, rfl | rfl, rfl⟩, haB⟩
      · exact absurd (mem_singleton_self _) haB
      · rfl
    · rintro rfl
      exact ⟨⟨b, Or.inr rfl, rfl⟩, by simp [hne]⟩
  have htop_f :
      (Finset.filter (fun B => a ∉ B)
        (⊤ : TauCeti.NoncrossingPartition ({a, b} : Finset α)).1.parts) = ∅ := by
    simp [TauCeti.NoncrossingPartition.coe_top, Finpartition.parts_top]
  rw [hbot_p, htop_p, hbot_f, htop_f, prod_singleton, prod_empty, mul_one]

private theorem ncLeftSum_singleton {α R : Type*} [LinearOrder α] [CommRing R]
    (a : α) (G F : Finset α → R) :
    ncLeftSum a G F ({a} : Finset α) = G {a} := by
  rw [ncLeftSum, Finset.univ_unique, sum_singleton]
  have hp : ((default : TauCeti.NoncrossingPartition ({a} : Finset α)).1.part a) = {a} := by
    change (⊤ : Finpartition ({a} : Finset α)).part a = {a}
    exact Finpartition.part_top (mem_singleton_self a)
  have hf :
      (Finset.filter (fun B => a ∉ B)
        (default : TauCeti.NoncrossingPartition ({a} : Finset α)).1.parts) = ∅ := by
    change Finset.filter (fun B => a ∉ B) (⊤ : Finpartition ({a} : Finset α)).parts = ∅
    simp [Finpartition.parts_top]
  rw [hp, hf, prod_empty, mul_one]

private theorem ncLeftSum_empty {α R : Type*} [LinearOrder α] [CommRing R]
    (a : α) (G F : Finset α → R) :
    ncLeftSum a G F (∅ : Finset α) = G ∅ := by
  rw [ncLeftSum, Finset.univ_unique, sum_singleton]
  have hp : ((default : TauCeti.NoncrossingPartition (∅ : Finset α)).1.part a) = ∅ :=
    (Finpartition.part_eq_empty _).2 (notMem_empty a)
  have hf :
      (Finset.filter (fun B => a ∉ B)
        (default : TauCeti.NoncrossingPartition (∅ : Finset α)).1.parts) = ∅ := by
    change Finset.filter (fun B => a ∉ B) (⊥ : Finpartition (∅ : Finset α)).parts = ∅
    simp [Finpartition.parts_bot]
  rw [hp, hf, prod_empty, mul_one]

private theorem ncWeightSum_recurrence {α R : Type*} [LinearOrder α] [CommRing R]
    (c : ℕ → R) {s : Finset α} (hs : s.Nonempty) :
    ncWeightSum c s =
      ∑ x ∈ s,
        ncLeftSum (s.min' hs) (fun B => c #(insert x B)) (fun B => c #B) {y ∈ s | y < x} *
          ncWeightSum c {y ∈ s | x < y} := by
  have hrew : ncWeightSum c s =
      ncLeftSum (s.min' hs) (fun B => c #B) (fun B => c #B) s := by
    rw [ncWeightSum, ncLeftSum]
    exact sum_congr rfl fun P _ =>
      P.1.prod_parts_eq_mul_prod_filter_notMem (s.min'_mem hs) (fun B => c #B)
  rw [hrew, ncLeftSum]
  exact TauCeti.NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum hs (fun B => c #B) (fun B => c #B)

private theorem ncLeftSum_recurrence {α R : Type*} [LinearOrder α] [CommRing R]
    (c : ℕ → R) (G : Finset α → R) {s : Finset α} (hs : s.Nonempty) :
    ncLeftSum (s.min' hs) G (fun B => c #B) s =
      ∑ x ∈ s,
        ncLeftSum (s.min' hs) (fun B => G (insert x B)) (fun B => c #B) {y ∈ s | y < x} *
          ncWeightSum c {y ∈ s | x < y} :=
  TauCeti.NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum hs G (fun B => c #B)

private theorem ncWeightSum_triple {α R : Type*} [LinearOrder α] [CommRing R]
    (c : ℕ → R) {a b d : α} (hab : a < b) (hbd : b < d) :
    ncWeightSum c ({a, b, d} : Finset α) = c 3 + 3 * c 1 * c 2 + c 1 ^ 3 := by
  classical
  have had : a < d := hab.trans hbd
  have hs : ({a, b, d} : Finset α).Nonempty := ⟨a, by simp⟩
  have hmin : ({a, b, d} : Finset α).min' hs = a := by
    refine le_antisymm (min'_le _ _ (by simp)) (le_min' _ _ a fun y hy => ?_)
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [le_rfl, hab.le, had.le]
  rw [ncWeightSum_recurrence c hs, hmin,
    sum_insert (by simp [hab.ne, had.ne]), sum_pair hbd.ne]
  have hlt_a : {y ∈ ({a, b, d} : Finset α) | y < a} = ∅ := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]; grind
  have hgt_a : {y ∈ ({a, b, d} : Finset α) | a < y} = {b, d} := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]; grind
  have hlt_b : {y ∈ ({a, b, d} : Finset α) | y < b} = {a} := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]; grind
  have hgt_b : {y ∈ ({a, b, d} : Finset α) | b < y} = {d} := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]; grind
  have hlt_d : {y ∈ ({a, b, d} : Finset α) | y < d} = {a, b} := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]; grind
  have hgt_d : {y ∈ ({a, b, d} : Finset α) | d < y} = ∅ := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]; grind
  rw [hlt_a, hgt_a, hlt_b, hgt_b, hlt_d, hgt_d,
    ncLeftSum_empty, ncLeftSum_singleton, ncLeftSum_pair hab,
    ncWeightSum_pair c hbd, ncWeightSum_singleton, ncWeightSum_empty]
  have hc1 : #{a} = 1 := card_singleton a
  have hc2 : #(insert b {a}) = 2 := card_pair hab.ne.symm
  have hc3 : #(insert d {a}) = 2 := card_pair had.ne.symm
  have hc4 : #{b} = 1 := card_singleton b
  have hc5 : #(insert d {a, b}) = 3 := by
    rw [card_insert_of_notMem (by simp [had.ne.symm, hbd.ne.symm]), card_pair hab.ne]
  rw [insert_empty_eq, hc1, hc2, hc3, hc4, hc5]
  ring

private theorem ncWeightSum_fin4 {R : Type*} [CommRing R] (c : ℕ → R) :
    ncWeightSum c (univ : Finset (Fin 4)) =
      c 4 + 2 * c 2 ^ 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 ^ 2 + c 1 ^ 4 := by
  classical
  have hs : (univ : Finset (Fin 4)).Nonempty := univ_nonempty
  have hmin : (univ : Finset (Fin 4)).min' hs = 0 :=
    le_antisymm (min'_le _ _ (mem_univ 0)) (le_min' _ _ 0 fun y _ => Fin.zero_le y)
  have huniv : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext x; fin_cases x <;> simp
  rw [ncWeightSum_recurrence c hs, hmin, huniv,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  have hlt0 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | y < 0} = ∅ := by decide
  have hgt0 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | 0 < y} = {1, 2, 3} := by decide
  have hlt1 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | y < 1} = {0} := by decide
  have hgt1 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | 1 < y} = {2, 3} := by decide
  have hlt2 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | y < 2} = {0, 1} := by decide
  have hgt2 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | 2 < y} = {3} := by decide
  have hlt3 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | y < 3} = {0, 1, 2} := by decide
  have hgt3 : {y ∈ ({0, 1, 2, 3} : Finset (Fin 4)) | 3 < y} = ∅ := by decide
  have ht3 :
      ncLeftSum (0 : Fin 4) (fun B => c #(insert 3 B)) (fun B => c #B) {0, 1, 2} =
        c 4 + 2 * c 3 * c 1 + c 2 ^ 2 + c 2 * c 1 ^ 2 := by
    have hs3 : ({0, 1, 2} : Finset (Fin 4)).Nonempty := ⟨0, by decide⟩
    have hm3 : ({0, 1, 2} : Finset (Fin 4)).min' hs3 = 0 :=
      le_antisymm (min'_le _ _ (by decide)) (le_min' _ _ 0 fun y _ => Fin.zero_le y)
    have hrec3 := ncLeftSum_recurrence c (fun B => c #(insert 3 B)) hs3
    rw [hm3] at hrec3
    rw [hrec3, sum_insert (by decide), sum_pair (by decide)]
    have ha0 : {y ∈ ({0, 1, 2} : Finset (Fin 4)) | y < 0} = ∅ := by decide
    have hb0 : {y ∈ ({0, 1, 2} : Finset (Fin 4)) | 0 < y} = {1, 2} := by decide
    have ha1 : {y ∈ ({0, 1, 2} : Finset (Fin 4)) | y < 1} = {0} := by decide
    have hb1 : {y ∈ ({0, 1, 2} : Finset (Fin 4)) | 1 < y} = {2} := by decide
    have ha2 : {y ∈ ({0, 1, 2} : Finset (Fin 4)) | y < 2} = {0, 1} := by decide
    have hb2 : {y ∈ ({0, 1, 2} : Finset (Fin 4)) | 2 < y} = ∅ := by decide
    rw [ha0, hb0, ha1, hb1, ha2, hb2,
      ncLeftSum_empty, ncLeftSum_singleton, ncLeftSum_pair (by decide : (0 : Fin 4) < 1),
      ncWeightSum_pair c (by decide : (1 : Fin 4) < 2), ncWeightSum_singleton, ncWeightSum_empty,
      insert_empty_eq]
    simp only [card_singleton]
    norm_num [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
    ring
  rw [hlt0, hgt0, hlt1, hgt1, hlt2, hgt2, hlt3, hgt3,
    ncLeftSum_empty, ncLeftSum_singleton, ncLeftSum_pair (by decide : (0 : Fin 4) < 1), ht3,
    ncWeightSum_triple c (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    ncWeightSum_pair c (by decide : (2 : Fin 4) < 3),
    ncWeightSum_singleton, ncWeightSum_empty, insert_empty_eq]
  simp only [card_singleton]
  norm_num [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide]
  ring

private theorem apply_pow_eq_ncWeightSum {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) (q : ℕ) [NeZero q] :
    φ (x ^ q) = ncWeightSum (fun k => TauCeti.freeCumulant φ (fun _ : Fin k => x) univ)
      (univ : Finset (Fin q)) := by
  simpa [ncWeightSum, freeCumulant_const_fin_eq] using
    TauCeti.apply_pow_card_eq_sum_prod_freeCumulant φ x (univ_nonempty (α := Fin q))

/-- First-order identical-variable moment: `φ(A) = k₁`. -/
theorem moment_pow_one_eq_freeCumulant {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) :
    φ x = TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ := by
  have h := apply_pow_eq_ncWeightSum φ x 1
  have hu : (univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
  rw [pow_one, hu, ncWeightSum_singleton] at h
  exact h

/-- First-order identical-variable free cumulant: `k₁ = φ(A)`. -/
theorem freeCumulant_one_eq_moment {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) :
    TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ = φ x :=
  (moment_pow_one_eq_freeCumulant φ x).symm

/-- Second-order identical-variable moment–cumulant relation: `φ(A^2) = k₂ + k₁^2`. -/
theorem moment_pow_two_eq_freeCumulant {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) :
    φ (x ^ 2) =
      TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ +
        TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ ^ 2 := by
  have h := apply_pow_eq_ncWeightSum φ x 2
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [hu, ncWeightSum_pair _ (by decide : (0 : Fin 2) < 1)] at h
  exact h

/-- Second-order identical-variable free cumulant: `k₂ = φ(A^2) - φ(A)^2`. -/
theorem freeCumulant_two_eq_moment {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) :
    TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ = φ (x ^ 2) - φ x ^ 2 := by
  rw [moment_pow_two_eq_freeCumulant φ x, moment_pow_one_eq_freeCumulant φ x]
  ring

/-- Third-order identical-variable moment–cumulant relation: `φ(A^3) = k₃ + 3 k₁ k₂ + k₁^3`. -/
theorem moment_pow_three_eq_freeCumulant {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) :
    φ (x ^ 3) =
      TauCeti.freeCumulant φ (fun _ : Fin 3 => x) univ +
        3 * TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ *
          TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ +
        TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ ^ 3 := by
  have h := apply_pow_eq_ncWeightSum φ x 3
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext i; fin_cases i <;> simp
  rw [hu, ncWeightSum_triple _ (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)] at h
  exact h

/-- Fourth-order identical-variable moment–cumulant relation:
`φ(A^4) = k₄ + 2 k₂^2 + 4 k₃ k₁ + 6 k₂ k₁^2 + k₁^4`. -/
theorem moment_pow_four_eq_freeCumulant {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (x : A) :
    φ (x ^ 4) =
      TauCeti.freeCumulant φ (fun _ : Fin 4 => x) univ +
        2 * TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ ^ 2 +
        4 * TauCeti.freeCumulant φ (fun _ : Fin 3 => x) univ *
          TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ +
        6 * TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ *
          TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ ^ 2 +
        TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ ^ 4 := by
  have h := apply_pow_eq_ncWeightSum φ x 4
  rw [ncWeightSum_fin4] at h
  exact h

end EnumerationAndMoments

/-! ## 4. Consistency of ETH under Multiplication -/

section MultiplicationConsistency

/-- The monotone map grouping four consecutive operators `(0, 1, 2, 3)` into two consecutive
pairs `(0, 1) ↦ 0` and `(2, 3) ↦ 1`. -/
@[expose]
def pairCollapse (i : Fin 4) : Fin 2 :=
  ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩

theorem pairCollapse_def (i : Fin 4) :
    pairCollapse i = ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ :=
  rfl

@[simp]
theorem pairCollapse_apply (i : Fin 4) :
    pairCollapse i = ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ :=
  rfl

theorem monotone_pairCollapse : Monotone pairCollapse := by
  intro i j hij
  exact Nat.div_le_div_right hij

theorem monotoneOn_pairCollapse : MonotoneOn pairCollapse (univ : Finset (Fin 4)) :=
  monotone_pairCollapse.monotoneOn _

@[simp]
theorem image_univ_pairCollapse :
    (univ : Finset (Fin 4)).image pairCollapse = univ := by
  decide

/-- Grouping `a : Fin 4 → A` along fiber `0` of `pairCollapse` yields `a 0 * a 1`. -/
@[simp]
theorem fiberProd_pairCollapse_zero {A : Type*} [Monoid A] (a : Fin 4 → A) :
    TauCeti.fiberProd a univ pairCollapse 0 = a 0 * a 1 := by
  rw [TauCeti.fiberProd_def]
  have hf : ({x ∈ (univ : Finset (Fin 4)) | pairCollapse x = 0}) = {0, 1} := by
    ext x; fin_cases x <;> decide
  have hs : ({0, 1} : Finset (Fin 4)).sort = [0, 1] :=
    Finset.sort_pair _ (by decide) (by decide)
  rw [hf, hs]
  simp

/-- Grouping `a : Fin 4 → A` along fiber `1` of `pairCollapse` yields `a 2 * a 3`. -/
@[simp]
theorem fiberProd_pairCollapse_one {A : Type*} [Monoid A] (a : Fin 4 → A) :
    TauCeti.fiberProd a univ pairCollapse 1 = a 2 * a 3 := by
  rw [TauCeti.fiberProd_def]
  have hf : ({x ∈ (univ : Finset (Fin 4)) | pairCollapse x = 1}) = {2, 3} := by
    ext x; fin_cases x <;> decide
  have hs : ({2, 3} : Finset (Fin 4)).sort = [2, 3] :=
    Finset.sort_pair _ (by decide) (by decide)
  rw [hf, hs]
  simp

/-- The fiber partition `σ₂ = {{0, 1}, {2, 3}}` in `NC(4)` induced by `pairCollapse`. -/
@[expose]
def pairFiberPartition : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  TauCeti.NoncrossingPartition.comap monotoneOn_pairCollapse ⊥

theorem pairFiberPartition_def :
    pairFiberPartition = TauCeti.NoncrossingPartition.comap monotoneOn_pairCollapse ⊥ :=
  rfl

/-- **Second-order product cumulant**: `k₂(A₀ A₁, A₂ A₃)` equals the sum of block cumulants over
the 10 partitions `π ∈ NC(4)` satisfying `π ⊔ σ₂ = ⊤`. -/
theorem freeCumulant_pairProd_two {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (a : Fin 4 → A) :
    TauCeti.freeCumulant φ (TauCeti.fiberProd a univ pairCollapse) univ =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) with
        π ⊔ pairFiberPartition = ⊤, ∏ B ∈ π.1.parts, TauCeti.freeCumulant φ a B := by
  have h := TauCeti.freeCumulant_fiberProd_eq_sum_prod φ a monotoneOn_pairCollapse
  rw [pairFiberPartition_def, ← image_univ_pairCollapse]
  exact h

/-- **Factorized first-order product cumulant**: `k₁(A₀ A₁) * k₁(A₂ A₃)` equals the sum of
block cumulants over the 4 partitions `π ∈ NC(4)` satisfying `π ⊔ σ₂ = σ₂`. -/
theorem freeCumulant_pairProd_one_one {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (a : Fin 4 → A) :
    TauCeti.freeCumulant φ (fun _ : Fin 1 => a 0 * a 1) univ *
        TauCeti.freeCumulant φ (fun _ : Fin 1 => a 2 * a 3) univ =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) with
        π ⊔ pairFiberPartition = pairFiberPartition,
        ∏ B ∈ π.1.parts, TauCeti.freeCumulant φ a B := by
  have h := TauCeti.partitionCumulant_fiberProd φ a monotoneOn_pairCollapse
    (⊥ : TauCeti.NoncrossingPartition ((univ : Finset (Fin 4)).image pairCollapse))
  simp_rw [TauCeti.partitionCumulant_eq_prod_freeCumulant] at h
  have h_lhs :
      (∏ B ∈ (⊥ : TauCeti.NoncrossingPartition
          ((univ : Finset (Fin 4)).image pairCollapse)).1.parts,
        TauCeti.freeCumulant φ (TauCeti.fiberProd a univ pairCollapse) B) =
      TauCeti.freeCumulant φ (fun _ : Fin 1 => a 0 * a 1) univ *
        TauCeti.freeCumulant φ (fun _ : Fin 1 => a 2 * a 3) univ := by
    rw [image_univ_pairCollapse, TauCeti.NoncrossingPartition.coe_bot,
      Finpartition.parts_bot, prod_map,
      show (univ : Finset (Fin 2)) = {0, 1} by decide, prod_pair (by decide)]
    simp
  rw [← h_lhs, h, pairFiberPartition_def]

private theorem pairFiberPartition_parts :
    pairFiberPartition.1.parts = {{0, 1}, {2, 3}} := by
  rw [pairFiberPartition, TauCeti.NoncrossingPartition.coe_comap,
    TauCeti.NoncrossingPartition.coe_bot, Finpartition.parts_comap, image_univ_pairCollapse,
    Finpartition.parts_bot]
  decide

private theorem pairFiberPartition_ne_top :
    pairFiberPartition ≠ ⊤ := by
  intro h
  have hp := congrArg (fun π => π.1.parts) h
  rw [pairFiberPartition_parts, TauCeti.NoncrossingPartition.coe_top,
    Finpartition.parts_top (univ_nonempty (α := Fin 4)).ne_empty] at hp
  have hcard := congrArg Finset.card hp
  have hc1 : #({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) = 2 := by decide
  rw [hc1, card_singleton] at hcard
  omega

/-- Every partition `π ∈ NC(4)` satisfies either `π ⊔ σ₂ = σ₂` or `π ⊔ σ₂ = ⊤`. -/
theorem sup_pairFiberPartition_eq_self_or_top
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) :
    π ⊔ pairFiberPartition = pairFiberPartition ∨ π ⊔ pairFiberPartition = ⊤ := by
  obtain ⟨ρ, hρ⟩ :=
    (TauCeti.NoncrossingPartition.exists_comap_eq_iff
      (hf := monotoneOn_pairCollapse)).2 (le_sup_right (a := π))
  have haux : ∀ (s : Finset (Fin 2)), s = {0, 1} →
      ∀ ρ : TauCeti.NoncrossingPartition s, ρ = ⊥ ∨ ρ = ⊤ := by
    rintro s rfl ρ
    exact TauCeti.NoncrossingPartition.eq_bot_or_eq_top_of_pair ρ
  have hρ_cases : ρ = ⊥ ∨ ρ = ⊤ := haux _ (by decide) ρ
  rcases hρ_cases with rfl | rfl
  · left; rw [pairFiberPartition_def]; exact hρ.symm
  · right; rw [pairFiberPartition_def, ← hρ, TauCeti.NoncrossingPartition.comap_top]

/-- **Sublattice cardinality split (`4 + 10 = 14`)**: `NC(4)` partitions into 4 partitions
refining `σ₂` (`π ⊔ σ₂ = σ₂`) and 10 partitions joining with `σ₂` to `⊤`. -/
theorem card_nc4_sublattice_split :
    #{π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) |
        π ⊔ pairFiberPartition = pairFiberPartition} = 4 ∧
      #{π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) |
        π ⊔ pairFiberPartition = ⊤} = 10 ∧
      ∀ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)),
        π ⊔ pairFiberPartition = pairFiberPartition ∨ π ⊔ pairFiberPartition = ⊤ := by
  classical
  have hcard_le :
      #{π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) |
          π ⊔ pairFiberPartition = pairFiberPartition} = 4 := by
    have heq_set :
        (univ.filter fun π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) =>
          π ⊔ pairFiberPartition = pairFiberPartition) =
          (Set.Iic pairFiberPartition).toFinset := by
      ext π
      simp [sup_eq_right]
    have hb0 : ({0, 1} : Finset (Fin 4)) ∈ pairFiberPartition.1.parts := by
      rw [pairFiberPartition_parts]; simp
    have hb1 : ({2, 3} : Finset (Fin 4)) ∈ pairFiberPartition.1.parts := by
      rw [pairFiberPartition_parts]; simp
    let b₀ : pairFiberPartition.1.parts := ⟨{0, 1}, hb0⟩
    let b₁ : pairFiberPartition.1.parts := ⟨{2, 3}, hb1⟩
    have hb_cases : ∀ B : pairFiberPartition.1.parts, B = b₀ ∨ B = b₁ := by
      intro B
      have hB : B.1 ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := pairFiberPartition_parts ▸ B.2
      rw [mem_insert, mem_singleton] at hB
      rcases hB with hB | hB
      · left; exact Subtype.ext hB
      · right; exact Subtype.ext hB
    have hb_ne : b₀ ≠ b₁ := by
      intro h
      have h01 : ({0, 1} : Finset (Fin 4)) = {2, 3} := congrArg Subtype.val h
      have h0 : (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := h01 ▸ (by decide)
      exact absurd h0 (by decide)
    have hequiv :
        Set.Iic pairFiberPartition ≃
          TauCeti.NoncrossingPartition ({0, 1} : Finset (Fin 4)) ×
            TauCeti.NoncrossingPartition ({2, 3} : Finset (Fin 4)) :=
      (TauCeti.NoncrossingPartition.iicOrderIso pairFiberPartition).toEquiv.trans
        { toFun := fun f => (f b₀, f b₁)
          invFun := fun p B =>
            if hB : B = b₀ then hB ▸ p.1
            else ((hb_cases B).resolve_left hB) ▸ p.2
          left_inv := fun f => by
            funext B
            rcases hb_cases B with rfl | rfl
            · simp
            · simp [hb_ne.symm]
          right_inv := fun p => by
            ext <;> simp [hb_ne.symm] }
    rw [heq_set, Set.toFinset_card, Fintype.card_congr hequiv, Fintype.card_prod,
      TauCeti.NoncrossingPartition.card_eq_catalan,
      TauCeti.NoncrossingPartition.card_eq_catalan,
      card_pair (by decide), card_pair (by decide), catalan_two]
  have hdisj : Disjoint
      (univ.filter fun π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) =>
        π ⊔ pairFiberPartition = pairFiberPartition)
      (univ.filter fun π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) =>
        π ⊔ pairFiberPartition = ⊤) := by
    refine disjoint_left.2 fun π h₁ h₂ => ?_
    rw [mem_filter] at h₁ h₂
    exact pairFiberPartition_ne_top (h₁.2.symm.trans h₂.2)
  have hunion :
      (univ.filter fun π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) =>
        π ⊔ pairFiberPartition = pairFiberPartition) ∪
      (univ.filter fun π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) =>
        π ⊔ pairFiberPartition = ⊤) = univ := by
    ext π
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact sup_pairFiberPartition_eq_self_or_top π
  have hsum := card_union_of_disjoint hdisj
  rw [hunion, card_univ, card_noncrossingPartition_fin4, hcard_le] at hsum
  exact ⟨hcard_le, by omega, sup_pairFiberPartition_eq_self_or_top⟩

end MultiplicationConsistency

end Papers.arxiv_2204_11679
