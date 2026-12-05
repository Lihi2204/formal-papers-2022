module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semigraph Edges, Ordered Enumerations, Internal Distance, and Path Skeletons

This module formalizes unoriented semigraph edges (`SemigraphEdge`) and 1D path distance sums
from Pralhad M. Shinde, *Adjacency Spectra of Semigraphs* (`arXiv:2205.00715`).

An edge `SemigraphEdge V` on a vertex type `V` is an equivalence class of duplicate-free vertex
lists of length at least `2` modulo list reversal (`RawEdge.setoid V`). We develop:

- **1D path distance sums**: closed forms `sum_abs_sub_fin` and `sum_sq_abs_sub_fin` for
  pairwise distances along `Fin r`.
- **Unoriented semigraph edges (`SemigraphEdge`)**: constructors `mkEdge`, `pairEdge`, `tripleEdge`,
  vertex membership (`Mem`, `vertSet`, `verts`), lengths, end vertices (`IsEndVertex`), middle
  vertices (`IsMiddleVertex`), and ordered enumerations (`HasOrder`).
- **Internal distance, skeleton, and functorial map**: edge distance `dist`, its equivalence with
  graph distance in the edge skeleton `skeleton_dist_eq_dist`, the path graph isomorphism
  `skeleton_induce_iso_pathGraph`, and embedding pushforward `SemigraphEdge.map`.

## Main declarations

- `Papers.arxiv_2205_00715.sum_abs_sub_fin`, `Papers.arxiv_2205_00715.sum_sq_abs_sub_fin`:
  closed-form 1D path distance sums.
- `Papers.arxiv_2205_00715.RawEdge`, `Papers.arxiv_2205_00715.SemigraphEdge`: unoriented
  duplicate-free vertex tuples of length at least `2`.
- `Papers.arxiv_2205_00715.SemigraphEdge.HasOrder`: ordered vertex enumerations `Fin r ↪ V`.
- `Papers.arxiv_2205_00715.SemigraphEdge.dist`: internal edge distance `d_e(u, v)`.
- `Papers.arxiv_2205_00715.SemigraphEdge.skeleton_induce_iso_pathGraph`: isomorphism between the
  induced skeleton of `e` and `SimpleGraph.pathGraph e.length`.

## Source correspondence

- `\label{def:1}` and Preliminaries (pp. 2–3, lines 71–100): `RawEdge`, `SemigraphEdge`,
  `SemigraphEdge.IsEndVertex`, `SemigraphEdge.IsMiddleVertex`.
- `\label{def:3}` (pp. 3–4, lines 148–215): `SemigraphEdge.skeleton`,
  `SemigraphEdge.skeleton_induce_iso_pathGraph`, `SemigraphEdge.skeleton_dist_eq_dist`.
- Section 3 & Section 4 edge distance sums (pp. 10, 12, lines 514–525, 655–658):
  `sum_abs_sub_fin`, `sum_sq_abs_sub_fin`.

## Formalization Notes

None in the definitions covered by this module.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2205_00715

/-! ### 1. Closed-Form 1D Path Distance Sums -/

private lemma sum_val_fin (m : ℕ) : (∑ i : Fin m, (i.1 : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma sum_val_sq_fin (m : ℕ) :
    (∑ i : Fin m, (i.1 : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Closed-form sum of pairwise index distances `|i - j|` over `Fin r`:
`∑ i : Fin r, ∑ j : Fin r, |i - j| = r (r² - 1) / 3`. -/
theorem sum_abs_sub_fin (r : ℕ) :
    (∑ i : Fin r, ∑ j : Fin r, (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)) =
      (r : ℝ) * ((r : ℝ) ^ 2 - 1) / 3 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc]
    have h1 :
        (∑ i : Fin n, ((∑ j : Fin n, (Int.natAbs ((i.castSucc : ℤ) - (j.castSucc : ℤ)) : ℝ)) +
            (Int.natAbs ((i.castSucc : ℤ) - (Fin.last n : ℤ)) : ℝ))) =
          (∑ i : Fin n, ∑ j : Fin n, (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)) +
            ∑ i : Fin n, ((n : ℝ) - (i.1 : ℝ)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : i.1 ≤ n := i.2.le
      have habs : Int.natAbs ((i.1 : ℤ) - (n : ℤ)) = n - i.1 := by omega
      simp [Fin.val_last, habs, Nat.cast_sub hle]
    have h2 :
        (∑ j : Fin n, (Int.natAbs ((Fin.last n : ℤ) - (j.castSucc : ℤ)) : ℝ)) =
          ∑ j : Fin n, ((n : ℝ) - (j.1 : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : j.1 ≤ n := j.2.le
      have habs : Int.natAbs ((n : ℤ) - (j.1 : ℤ)) = n - j.1 := by omega
      simp [Fin.val_last, habs, Nat.cast_sub hle]
    have hsub : (∑ i : Fin n, ((n : ℝ) - (i.1 : ℝ))) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_val_fin n]
      ring
    rw [h1, h2, ih, hsub]
    simp only [Fin.val_last, sub_self, Int.natAbs_zero, Nat.cast_zero, add_zero, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Closed-form sum of squared pairwise index distances `|i - j|²` over `Fin r`:
`∑ i : Fin r, ∑ j : Fin r, |i - j|² = r² (r² - 1) / 6`. -/
theorem sum_sq_abs_sub_fin (r : ℕ) :
    (∑ i : Fin r, ∑ j : Fin r, ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)) ^ 2) =
      (r : ℝ) ^ 2 * ((r : ℝ) ^ 2 - 1) / 6 := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hsq : (∑ i : Fin n, ((n : ℝ) - (i.1 : ℝ)) ^ 2) =
        (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
      have hexp : (∑ i : Fin n, ((n : ℝ) - (i.1 : ℝ)) ^ 2) =
          (∑ _i : Fin n, (n : ℝ) ^ 2) - (2 * (n : ℝ)) * (∑ i : Fin n, (i.1 : ℝ)) +
            (∑ i : Fin n, (i.1 : ℝ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_val_fin n, sum_val_sq_fin n]
      ring
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc]
    have h1 :
        (∑ i : Fin n,
            ((∑ j : Fin n, ((Int.natAbs ((i.castSucc : ℤ) - (j.castSucc : ℤ)) : ℝ)) ^ 2) +
              ((Int.natAbs ((i.castSucc : ℤ) - (Fin.last n : ℤ)) : ℝ)) ^ 2)) =
          (∑ i : Fin n, ∑ j : Fin n, ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)) ^ 2) +
            ∑ i : Fin n, ((n : ℝ) - (i.1 : ℝ)) ^ 2 := by
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : i.1 ≤ n := i.2.le
      have habs : Int.natAbs ((i.1 : ℤ) - (n : ℤ)) = n - i.1 := by omega
      simp [Fin.val_last, habs, Nat.cast_sub hle]
    have h2 :
        (∑ j : Fin n, ((Int.natAbs ((Fin.last n : ℤ) - (j.castSucc : ℤ)) : ℝ)) ^ 2) =
          ∑ j : Fin n, ((n : ℝ) - (j.1 : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : j.1 ≤ n := j.2.le
      have habs : Int.natAbs ((n : ℤ) - (j.1 : ℤ)) = n - j.1 := by omega
      simp [Fin.val_last, habs, Nat.cast_sub hle]
    rw [h1, h2, ih, hsq]
    simp only [Fin.val_last, sub_self, Int.natAbs_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Nat.cast_add, Nat.cast_one]
    ring

/-! ### 2. Unoriented Semigraph Edges (`RawEdge` and `SemigraphEdge`) -/

/-- Oriented representative of a semigraph edge: a duplicate-free list of at least `2` vertices. -/
abbrev RawEdge (V : Type*) : Type _ :=
  { l : List V // l.Nodup ∧ 2 ≤ l.length }

/-- Definitional unfolding of `RawEdge`. -/
theorem RawEdge_def (V : Type*) :
    RawEdge V = { l : List V // l.Nodup ∧ 2 ≤ l.length } := by
  rfl

namespace RawEdge

variable {V : Type*}

/-- Two oriented edge lists represent the same semigraph edge when they are equal or reverses of
each other. -/
def Rel (e₁ e₂ : RawEdge V) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.1.reverse

/-- Definitional unfolding of `RawEdge.Rel`. -/
theorem Rel_def (e₁ e₂ : RawEdge V) :
    Rel e₁ e₂ = (e₁.1 = e₂.1 ∨ e₁.1 = e₂.1.reverse) := by
  rfl

/-- Characterization of `RawEdge.Rel`. -/
@[simp, grind =]
theorem rel_iff {e₁ e₂ : RawEdge V} :
    Rel e₁ e₂ ↔ e₁.1 = e₂.1 ∨ e₁.1 = e₂.1.reverse := by
  rfl

theorem rel_refl (e : RawEdge V) : Rel e e :=
  Or.inl rfl

theorem rel_symm {e₁ e₂ : RawEdge V} (h : Rel e₁ e₂) : Rel e₂ e₁ := by
  rw [rel_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [h, List.reverse_reverse]

theorem rel_trans {e₁ e₂ e₃ : RawEdge V} (h₁₂ : Rel e₁ e₂) (h₂₃ : Rel e₂ e₃) : Rel e₁ e₃ := by
  rw [rel_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with h₁₂ | h₁₂ <;> rcases h₂₃ with h₂₃ | h₂₃
  · exact Or.inl (h₁₂.trans h₂₃)
  · exact Or.inr (h₁₂.trans h₂₃)
  · exact Or.inr (h₁₂.trans (congrArg List.reverse h₂₃))
  · left
    rw [h₁₂, h₂₃, List.reverse_reverse]

/-- Reversal equivalence setoid on `RawEdge V`. -/
@[expose] def setoid (V : Type*) : Setoid (RawEdge V) where
  r := Rel
  iseqv := by exact ⟨rel_refl, rel_symm, rel_trans⟩

/-- Definitional unfolding of `RawEdge.setoid`. -/
theorem setoid_def (V : Type*) :
    (setoid V).r = Rel := by
  rfl

@[simp, grind =]
theorem setoid_r_iff {e₁ e₂ : RawEdge V} :
    (setoid V).r e₁ e₂ ↔ e₁.1 = e₂.1 ∨ e₁.1 = e₂.1.reverse := by
  exact rel_iff

instance instFinite [Finite V] : Finite (RawEdge V) := by
  obtain ⟨n, ⟨equiv⟩⟩ := Finite.exists_equiv_fin V
  let f : RawEdge V → (Fin n → Option V) := fun e i ↦ e.1[i.1]?
  refine Finite.of_injective f ?_
  rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ h
  apply Subtype.ext
  have hle1 : l₁.length ≤ n := by
    simpa [List.length_map, Fintype.card_fin] using (h₁.1.map equiv.injective).length_le_card
  have hle2 : l₂.length ≤ n := by
    simpa [List.length_map, Fintype.card_fin] using (h₂.1.map equiv.injective).length_le_card
  have hlen : l₁.length = l₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi := congrFun h ⟨l₁.length, lt_of_lt_of_le hlt hle2⟩
      simp [f, List.getElem?_eq_getElem hlt] at hi
    · have hi := congrFun h ⟨l₂.length, lt_of_lt_of_le hgt hle1⟩
      simp [f, List.getElem?_eq_getElem hgt] at hi
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hi := congrFun h ⟨i, lt_of_lt_of_le hi₁ hle1⟩
  simpa [f, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hi

end RawEdge

/-- An unoriented semigraph edge on `V`: a duplicate-free vertex list of length at least `2`
modulo list reversal. -/
@[expose] def SemigraphEdge (V : Type*) : Type _ :=
  Quotient (RawEdge.setoid V)

/-- Definitional unfolding of `SemigraphEdge`. -/
theorem SemigraphEdge_def (V : Type*) :
    SemigraphEdge V = Quotient (RawEdge.setoid V) := by
  rfl

instance instFiniteSemigraphEdge {V : Type*} [Finite V] : Finite (SemigraphEdge V) :=
  Quotient.finite (RawEdge.setoid V)

noncomputable instance instFintypeSemigraphEdge {V : Type*} [Fintype V] :
    Fintype (SemigraphEdge V) :=
  Fintype.ofFinite (SemigraphEdge V)

namespace SemigraphEdge

variable {V W : Type*}

/-- Construct an unoriented semigraph edge from a duplicate-free vertex list of length `≥ 2`. -/
def mkEdge (l : List V) (hnodup : l.Nodup) (hlen : 2 ≤ l.length) : SemigraphEdge V :=
  Quotient.mk (RawEdge.setoid V) ⟨l, hnodup, hlen⟩

/-- Definitional unfolding of `SemigraphEdge.mkEdge`. -/
theorem mkEdge_def (l : List V) (hnodup : l.Nodup) (hlen : 2 ≤ l.length) :
    mkEdge l hnodup hlen = Quotient.mk (RawEdge.setoid V) ⟨l, hnodup, hlen⟩ := by
  rfl

/-- Reversing the vertex list preserves the semigraph edge. -/
theorem mkEdge_reverse (l : List V) (hnodup : l.Nodup) (hlen : 2 ≤ l.length) :
    mkEdge l.reverse (List.nodup_reverse.mpr hnodup) (by simpa using hlen) =
      mkEdge l hnodup hlen := by
  apply Quotient.sound
  change RawEdge.Rel _ _
  rw [RawEdge.rel_iff]
  exact Or.inr rfl

/-- Two list representatives yield the same semigraph edge iff they are equal or reverses. -/
@[simp, grind =]
theorem mkEdge_eq_iff {l₁ l₂ : List V} {hn₁ : l₁.Nodup} {hl₁ : 2 ≤ l₁.length}
    {hn₂ : l₂.Nodup} {hl₂ : 2 ≤ l₂.length} :
    mkEdge l₁ hn₁ hl₁ = mkEdge l₂ hn₂ hl₂ ↔ l₁ = l₂ ∨ l₁ = l₂.reverse := by
  exact Quotient.eq.trans RawEdge.rel_iff

/-- Every semigraph edge admits an oriented list representative. -/
theorem exists_rep (e : SemigraphEdge V) :
    ∃ (l : List V) (hnodup : l.Nodup) (hlen : 2 ≤ l.length), e = mkEdge l hnodup hlen :=
  Quotient.inductionOn e fun ⟨l, hn, hl⟩ ↦ ⟨l, hn, hl, rfl⟩

/-- Two-vertex semigraph edge `(u, v)`. -/
def pairEdge (u v : V) (huv : u ≠ v) : SemigraphEdge V :=
  mkEdge [u, v] (by simp [huv]) (by simp)

/-- Definitional unfolding of `SemigraphEdge.pairEdge`. -/
theorem pairEdge_def (u v : V) (huv : u ≠ v) :
    pairEdge u v huv = mkEdge [u, v] (by simp [huv]) (by simp) := by
  rfl

/-- Symmetry of two-vertex semigraph edges: `(u, v) = (v, u)`. -/
theorem pairEdge_symm (u v : V) (huv : u ≠ v) :
    pairEdge u v huv = pairEdge v u huv.symm := by
  simp [pairEdge_def]

@[simp, grind =]
theorem pairEdge_eq_iff {u₁ v₁ u₂ v₂ : V} {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} :
    pairEdge u₁ v₁ h₁ = pairEdge u₂ v₂ h₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  simp [pairEdge_def]

/-- Three-vertex semigraph edge `(u, v, w)`. -/
def tripleEdge (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) : SemigraphEdge V :=
  mkEdge [u, v, w] (by simp [huv, hvw, huw]) (by simp)

/-- Definitional unfolding of `SemigraphEdge.tripleEdge`. -/
theorem tripleEdge_def (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    tripleEdge u v w huv hvw huw = mkEdge [u, v, w] (by simp [huv, hvw, huw]) (by simp) := by
  rfl

/-- Reversal symmetry of three-vertex semigraph edges: `(u, v, w) = (w, v, u)`. -/
theorem tripleEdge_rev (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    tripleEdge u v w huv hvw huw = tripleEdge w v u hvw.symm huv.symm huw.symm := by
  simp [tripleEdge_def]

@[simp, grind =]
theorem tripleEdge_eq_iff {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    {huv₁ : u₁ ≠ v₁} {hvw₁ : v₁ ≠ w₁} {huw₁ : u₁ ≠ w₁}
    {huv₂ : u₂ ≠ v₂} {hvw₂ : v₂ ≠ w₂} {huw₂ : u₂ ≠ w₂} :
    tripleEdge u₁ v₁ w₁ huv₁ hvw₁ huw₁ = tripleEdge u₂ v₂ w₂ huv₂ hvw₂ huw₂ ↔
      v₁ = v₂ ∧ ((u₁ = u₂ ∧ w₁ = w₂) ∨ (u₁ = w₂ ∧ w₁ = u₂)) := by
  simp only [tripleEdge_def, mkEdge_eq_iff, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq, and_true]
  tauto

/-- Vertex membership in a semigraph edge. -/
def Mem (e : SemigraphEdge V) (v : V) : Prop :=
  Quotient.liftOn e (fun r ↦ v ∈ r.1) fun a b hab ↦
    propext (by
      have hr : RawEdge.Rel a b := hab
      rw [RawEdge.rel_iff] at hr
      rcases hr with h | h <;> simp [h])

instance instMembership : Membership V (SemigraphEdge V) where
  mem := Mem

/-- Definitional unfolding of vertex membership on `SemigraphEdge`. -/
theorem Mem_def (e : SemigraphEdge V) (v : V) :
    (v ∈ e) = Mem e v := by
  rfl

@[simp, grind =]
theorem mem_mkEdge {l : List V} {hn : l.Nodup} {hl : 2 ≤ l.length} {v : V} :
    v ∈ mkEdge l hn hl ↔ v ∈ l := by
  rfl

/-- Set of vertices belonging to a semigraph edge. -/
def vertSet (e : SemigraphEdge V) : Set V :=
  {v : V | v ∈ e}

/-- Definitional unfolding of `SemigraphEdge.vertSet`. -/
theorem vertSet_def (e : SemigraphEdge V) :
    e.vertSet = {v : V | v ∈ e} := by
  rfl

@[simp, grind =]
theorem mem_vertSet {e : SemigraphEdge V} {v : V} :
    v ∈ e.vertSet ↔ v ∈ e := by
  rfl

/-- Finite set of vertices belonging to a semigraph edge when `V` has decidable equality. -/
def verts [DecidableEq V] (e : SemigraphEdge V) : Finset V :=
  Quotient.liftOn e (fun r ↦ r.1.toFinset) fun a b hab ↦ by
    have hr : RawEdge.Rel a b := hab
    rw [RawEdge.rel_iff] at hr
    ext x
    rcases hr with h | h <;> simp [h]

/-- Characterization of `SemigraphEdge.verts` on `mkEdge`. -/
@[simp, grind =]
theorem verts_mkEdge [DecidableEq V] (l : List V) (hn : l.Nodup) (hl : 2 ≤ l.length) :
    (mkEdge l hn hl).verts = l.toFinset := by
  rfl

/-- Definitional unfolding of `SemigraphEdge.verts`. -/
theorem verts_def [DecidableEq V] (e : SemigraphEdge V) :
    e.verts = Quotient.liftOn e (fun r ↦ r.1.toFinset) (fun a b hab ↦ by
      have hr : RawEdge.Rel a b := hab
      rw [RawEdge.rel_iff] at hr
      ext x
      rcases hr with h | h <;> simp [h]) := by
  rfl

@[simp, grind =]
theorem mem_verts [DecidableEq V] {e : SemigraphEdge V} {v : V} :
    v ∈ e.verts ↔ v ∈ e := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  simp

@[simp, grind =]
theorem coe_verts [DecidableEq V] (e : SemigraphEdge V) :
    (e.verts : Set V) = e.vertSet := by
  ext v
  simp

theorem finite_vertSet (e : SemigraphEdge V) : e.vertSet.Finite := by
  classical
  rw [← e.coe_verts]
  exact e.verts.finite_toSet

/-- Number of vertices (size/arity) of a semigraph edge. -/
def length (e : SemigraphEdge V) : ℕ :=
  Quotient.liftOn e (fun r ↦ r.1.length) fun a b hab ↦ by
    have hr : RawEdge.Rel a b := hab
    rw [RawEdge.rel_iff] at hr
    rcases hr with h | h <;> simp [h]

/-- Definitional unfolding of `SemigraphEdge.length`. -/
theorem length_def (e : SemigraphEdge V) :
    e.length = Quotient.liftOn e (fun r ↦ r.1.length) (fun a b hab ↦ by
      have hr : RawEdge.Rel a b := hab
      rw [RawEdge.rel_iff] at hr
      rcases hr with h | h <;> simp [h]) := by
  rfl

@[simp, grind =]
theorem length_mkEdge (l : List V) (hn : l.Nodup) (hl : 2 ≤ l.length) :
    (mkEdge l hn hl).length = l.length := by
  rfl

theorem two_le_length (e : SemigraphEdge V) : 2 ≤ e.length := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  exact hl

@[simp, grind =]
theorem card_verts_eq_length [DecidableEq V] (e : SemigraphEdge V) :
    e.verts.card = e.length := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  exact List.toFinset_card_of_nodup hn

@[simp, grind =]
theorem ncard_vertSet_eq_length (e : SemigraphEdge V) :
    e.vertSet.ncard = e.length := by
  classical
  rw [← e.coe_verts, Set.ncard_coe_finset, e.card_verts_eq_length]

/-- A vertex `v` is an end vertex of `e` if it is the first or last entry of an oriented list
representative of `e`. -/
def IsEndVertex (e : SemigraphEdge V) (v : V) : Prop :=
  Quotient.liftOn e
    (fun r ↦ v = r.1[0]'(by have := r.2.2; omega) ∨
      v = r.1[r.1.length - 1]'(by have := r.2.2; omega))
    fun a b hab ↦ by
      apply propext
      have hr : RawEdge.Rel a b := hab
      rw [RawEdge.rel_iff] at hr
      rcases a with ⟨l₁, hn₁, hl₁⟩
      rcases b with ⟨l₂, hn₂, hl₂⟩
      rcases hr with h | h
      · dsimp at h
        subst h
        rfl
      · dsimp at h ⊢
        subst h
        have h0 : (l₂.reverse)[0]'(by simp; omega) = l₂[l₂.length - 1]'(by omega) := by
          rw [List.getElem_reverse]
          congr 1
        have hlast : (l₂.reverse)[l₂.reverse.length - 1]'(by simp; omega) =
            l₂[0]'(by omega) := by
          rw [List.getElem_reverse]
          congr 1
          simp only [List.length_reverse]
          omega
        rw [h0, hlast, or_comm]

/-- Definitional unfolding of `SemigraphEdge.IsEndVertex`. -/
theorem IsEndVertex_def (e : SemigraphEdge V) (v : V) :
    e.IsEndVertex v =
      (∃ (l : List V) (hn : l.Nodup) (hl : 2 ≤ l.length),
        e = mkEdge l hn hl ∧ (v = l[0]'(by omega) ∨ v = l[l.length - 1]'(by omega))) := by
  apply propext
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  constructor
  · intro h
    exact ⟨l, hn, hl, rfl, h⟩
  · rintro ⟨l', hn', hl', heq, hv⟩
    rw [heq]
    exact hv

/-- Characterization of `SemigraphEdge.IsEndVertex` on `mkEdge`. -/
@[simp, grind =]
theorem isEndVertex_mkEdge {l : List V} {hn : l.Nodup} {hl : 2 ≤ l.length} {v : V} :
    (mkEdge l hn hl).IsEndVertex v ↔
      v = l[0]'(by omega) ∨ v = l[l.length - 1]'(by omega) := by
  rfl

/-- A vertex `v` is a middle vertex of `e` if `v ∈ e` and `v` is not an end vertex of `e`. -/
def IsMiddleVertex (e : SemigraphEdge V) (v : V) : Prop :=
  v ∈ e ∧ ¬ e.IsEndVertex v

/-- Definitional unfolding of `SemigraphEdge.IsMiddleVertex`. -/
theorem IsMiddleVertex_def (e : SemigraphEdge V) (v : V) :
    e.IsMiddleVertex v = (v ∈ e ∧ ¬ e.IsEndVertex v) := by
  rfl

@[grind =]
theorem isMiddleVertex_iff {e : SemigraphEdge V} {v : V} :
    e.IsMiddleVertex v ↔ v ∈ e ∧ ¬ e.IsEndVertex v := by
  rfl

theorem IsEndVertex.mem {e : SemigraphEdge V} {v : V} (h : e.IsEndVertex v) : v ∈ e := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [isEndVertex_mkEdge] at h
  rcases h with rfl | rfl <;> exact List.getElem_mem _

theorem IsMiddleVertex.mem {e : SemigraphEdge V} {v : V} (h : e.IsMiddleVertex v) : v ∈ e :=
  h.1

theorem IsMiddleVertex.not_isEndVertex {e : SemigraphEdge V} {v : V}
    (h : e.IsMiddleVertex v) : ¬ e.IsEndVertex v :=
  h.2

theorem IsEndVertex.not_isMiddleVertex {e : SemigraphEdge V} {v : V}
    (h : e.IsEndVertex v) : ¬ e.IsMiddleVertex v :=
  fun hm ↦ hm.2 h

theorem not_isEndVertex_and_isMiddleVertex (e : SemigraphEdge V) (v : V) :
    ¬ (e.IsEndVertex v ∧ e.IsMiddleVertex v) :=
  fun ⟨he, hm⟩ ↦ hm.2 he

theorem isEndVertex_or_isMiddleVertex_of_mem {e : SemigraphEdge V} {v : V} (h : v ∈ e) :
    e.IsEndVertex v ∨ e.IsMiddleVertex v := by
  by_cases he : e.IsEndVertex v
  · exact Or.inl he
  · exact Or.inr ⟨h, he⟩

/-- Every semigraph edge has two distinct end vertices characterizing `IsEndVertex`. -/
theorem exists_two_endVertices (e : SemigraphEdge V) :
    ∃ u v : V, u ≠ v ∧ ∀ w : V, e.IsEndVertex w ↔ w = u ∨ w = v := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  refine ⟨l[0]'(by omega), l[l.length - 1]'(by omega), ?_, fun w ↦ isEndVertex_mkEdge⟩
  intro heq
  have hidx : (0 : ℕ) = l.length - 1 := (hn.getElem_inj_iff).mp heq
  omega

/-- Every semigraph edge has `ncard = 2` end vertices. -/
@[simp, grind =]
theorem ncard_endVertices_eq_two (e : SemigraphEdge V) :
    {v : V | e.IsEndVertex v}.ncard = 2 := by
  obtain ⟨u, v, huv, hiff⟩ := e.exists_two_endVertices
  have hset : {w : V | e.IsEndVertex w} = ({u, v} : Set V) := by
    ext w
    simp [hiff]
  rw [hset, Set.ncard_pair huv]

theorem isMiddleVertex_iff_false_of_length_eq_two {e : SemigraphEdge V} (h : e.length = 2)
    (v : V) : e.IsMiddleVertex v ↔ False := by
  simp only [iff_false]
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [length_mkEdge] at h
  rw [isMiddleVertex_iff, mem_mkEdge, isEndVertex_mkEdge]
  rintro ⟨hmem, hend⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hi01 : i = 0 ∨ i = l.length - 1 := by omega
  rcases hi01 with rfl | rfl
  · exact hend (Or.inl rfl)
  · exact hend (Or.inr rfl)

theorem not_isMiddleVertex_of_length_eq_two {e : SemigraphEdge V} (h : e.length = 2) (v : V) :
    ¬ e.IsMiddleVertex v :=
  (isMiddleVertex_iff_false_of_length_eq_two h v).mp

theorem three_le_length_of_isMiddleVertex {e : SemigraphEdge V} {v : V}
    (h : e.IsMiddleVertex v) : 3 ≤ e.length := by
  have h2 := e.two_le_length
  by_contra hlt
  have heq : e.length = 2 := by omega
  exact not_isMiddleVertex_of_length_eq_two heq v h

theorem exists_isMiddleVertex_of_three_le_length {e : SemigraphEdge V} (h : 3 ≤ e.length) :
    ∃ v : V, e.IsMiddleVertex v := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [length_mkEdge] at h
  refine ⟨l[1]'(by omega), ?_⟩
  rw [isMiddleVertex_iff, mem_mkEdge, isEndVertex_mkEdge]
  refine ⟨List.getElem_mem _, ?_⟩
  rintro (h0 | hlast)
  · have := (hn.getElem_inj_iff).mp h0
    omega
  · have := (hn.getElem_inj_iff).mp hlast
    omega

@[simp, grind =]
theorem mem_pairEdge {u v w : V} (huv : u ≠ v) :
    w ∈ pairEdge u v huv ↔ w = u ∨ w = v := by
  simp [pairEdge_def]

@[simp, grind =]
theorem length_pairEdge (u v : V) (huv : u ≠ v) :
    (pairEdge u v huv).length = 2 := by
  simp [pairEdge_def]

@[simp, grind =]
theorem isEndVertex_pairEdge {u v w : V} (huv : u ≠ v) :
    (pairEdge u v huv).IsEndVertex w ↔ w = u ∨ w = v := by
  simp [pairEdge_def]

@[simp]
theorem not_isMiddleVertex_pairEdge {u v w : V} (huv : u ≠ v) :
    ¬ (pairEdge u v huv).IsMiddleVertex w :=
  not_isMiddleVertex_of_length_eq_two (length_pairEdge u v huv) w

@[simp, grind =]
theorem mem_tripleEdge {u v w x : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    x ∈ tripleEdge u v w huv hvw huw ↔ x = u ∨ x = v ∨ x = w := by
  simp [tripleEdge_def]

@[simp, grind =]
theorem length_tripleEdge (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).length = 3 := by
  simp [tripleEdge_def]

@[simp, grind =]
theorem isEndVertex_tripleEdge {u v w x : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).IsEndVertex x ↔ x = u ∨ x = w := by
  simp [tripleEdge_def]

@[simp, grind =]
theorem isMiddleVertex_tripleEdge {u v w x : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).IsMiddleVertex x ↔ x = v := by
  rw [isMiddleVertex_iff, mem_tripleEdge, isEndVertex_tripleEdge]
  constructor
  · rintro ⟨rfl | rfl | rfl, hn⟩
    · exact False.elim (hn (Or.inl rfl))
    · rfl
    · exact False.elim (hn (Or.inr rfl))
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), by rintro (h | h); exacts [huv h.symm, hvw h]⟩

/-! ### 3. Ordered Enumerations (`HasOrder`), Internal Distance, Skeleton, and Functorial Map -/

/-- An embedding `u : Fin r ↪ V` is an ordered enumeration of `e` if `2 ≤ r` and `e` is
represented by `List.ofFn u`. -/
def HasOrder (e : SemigraphEdge V) {r : ℕ} (u : Fin r ↪ V) : Prop :=
  ∃ hlen : 2 ≤ r,
    e = mkEdge (List.ofFn u) (List.nodup_ofFn.mpr u.injective) (by simpa using hlen)

/-- Definitional unfolding of `SemigraphEdge.HasOrder`. -/
theorem HasOrder_def (e : SemigraphEdge V) {r : ℕ} (u : Fin r ↪ V) :
    e.HasOrder u =
      (∃ hlen : 2 ≤ r,
        e = mkEdge (List.ofFn u) (List.nodup_ofFn.mpr u.injective) (by simpa using hlen)) := by
  rfl

@[grind =]
theorem hasOrder_iff {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V} :
    e.HasOrder u ↔
      ∃ hlen : 2 ≤ r,
        e = mkEdge (List.ofFn u) (List.nodup_ofFn.mpr u.injective) (by simpa using hlen) := by
  rfl

/-- Every semigraph edge `e` admits an ordered enumeration `Fin e.length ↪ V`. -/
theorem exists_hasOrder (e : SemigraphEdge V) :
    ∃ u : Fin e.length ↪ V, e.HasOrder u := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  refine ⟨⟨fun i ↦ l[i.1], fun i j hij ↦ Fin.ext ((hn.getElem_inj_iff).mp hij)⟩, hl, ?_⟩
  congr 1
  exact List.ofFn_getElem.symm

theorem HasOrder.two_le {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V} (hu : e.HasOrder u) :
    2 ≤ r :=
  hu.1

theorem HasOrder.length_eq {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V} (hu : e.HasOrder u) :
    e.length = r := by
  obtain ⟨hlen, rfl⟩ := hu
  simp

theorem HasOrder.mem_iff {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V} (hu : e.HasOrder u)
    {v : V} : v ∈ e ↔ ∃ i : Fin r, u i = v := by
  obtain ⟨hlen, rfl⟩ := hu
  simp [List.mem_ofFn]

theorem HasOrder.isEndVertex_iff {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V}
    (hu : e.HasOrder u) (i : Fin r) :
    e.IsEndVertex (u i) ↔ i.1 = 0 ∨ i.1 = r - 1 := by
  obtain ⟨hlen, rfl⟩ := hu
  rw [isEndVertex_mkEdge]
  simp only [List.length_ofFn, List.getElem_ofFn, u.injective.eq_iff, Fin.ext_iff]

theorem HasOrder.isMiddleVertex_iff {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V}
    (hu : e.HasOrder u) (i : Fin r) :
    e.IsMiddleVertex (u i) ↔ 0 < i.1 ∧ i.1 < r - 1 := by
  rw [SemigraphEdge.isMiddleVertex_iff, hu.mem_iff, hu.isEndVertex_iff]
  have hi : i.1 < r := i.2
  refine ⟨fun ⟨_, hne⟩ ↦ by omega, fun h ↦ ⟨⟨i, rfl⟩, by omega⟩⟩

theorem HasOrder.rev {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V} (hu : e.HasOrder u) :
    e.HasOrder (Fin.revPerm.toEmbedding.trans u) := by
  obtain ⟨hlen, rfl⟩ := hu
  refine ⟨hlen, ?_⟩
  rw [mkEdge_eq_iff]
  right
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < r := by simpa using hi₁
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- Internal path distance `d_e(u, v)` between vertices along a semigraph edge `e` (equal to `0`
if `u ∉ e` or `v ∉ e`). -/
noncomputable def dist (e : SemigraphEdge V) (u v : V) : ℕ :=
  Quotient.liftOn e
    (fun r ↦ by
      classical
      exact
        if h : (∃ i : Fin r.1.length, r.1[i.1] = u) ∧ (∃ j : Fin r.1.length, r.1[j.1] = v) then
          Int.natAbs ((h.1.choose.1 : ℤ) - (h.2.choose.1 : ℤ))
        else 0)
    fun a b hab ↦ by
      classical
      have hr : RawEdge.Rel a b := hab
      rw [RawEdge.rel_iff] at hr
      rcases a with ⟨l₁, hn₁, hl₁⟩
      rcases b with ⟨l₂, hn₂, hl₂⟩
      rcases hr with h | h
      · dsimp at h
        subst h
        rfl
      · dsimp at h ⊢
        subst h
        split_ifs with h1 h2 h2
        · obtain ⟨i₁, hi₁⟩ := h1.1
          obtain ⟨j₁, hj₁⟩ := h1.2
          obtain ⟨i₂, hi₂⟩ := h2.1
          obtain ⟨j₂, hj₂⟩ := h2.2
          have hc1 : h1.1.choose.1 = i₁.1 :=
            ((List.nodup_reverse.mpr hn₂).getElem_inj_iff).mp (h1.1.choose_spec.trans hi₁.symm)
          have hc2 : h1.2.choose.1 = j₁.1 :=
            ((List.nodup_reverse.mpr hn₂).getElem_inj_iff).mp (h1.2.choose_spec.trans hj₁.symm)
          have hd1 : h2.1.choose.1 = i₂.1 :=
            (hn₂.getElem_inj_iff).mp (h2.1.choose_spec.trans hi₂.symm)
          have hd2 : h2.2.choose.1 = j₂.1 :=
            (hn₂.getElem_inj_iff).mp (h2.2.choose_spec.trans hj₂.symm)
          rw [List.getElem_reverse] at hi₁ hj₁
          have eqi : l₂.length - 1 - i₁.1 = i₂.1 := (hn₂.getElem_inj_iff).mp (hi₁.trans hi₂.symm)
          have eqj : l₂.length - 1 - j₁.1 = j₂.1 := (hn₂.getElem_inj_iff).mp (hj₁.trans hj₂.symm)
          have hli : i₁.1 < l₂.length := by simpa using i₁.2
          have hlj : j₁.1 < l₂.length := by simpa using j₁.2
          rw [hc1, hc2, hd1, hd2, ← eqi, ← eqj]
          omega
        · exfalso
          apply h2
          rcases h1 with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
          have hu : (l₂.reverse)[i.1] ∈ l₂ := List.mem_reverse.mp (List.getElem_mem _)
          have hv : (l₂.reverse)[j.1] ∈ l₂ := List.mem_reverse.mp (List.getElem_mem _)
          obtain ⟨i', hi', hi_eq⟩ := List.getElem_of_mem hu
          obtain ⟨j', hj', hj_eq⟩ := List.getElem_of_mem hv
          exact ⟨⟨⟨i', hi'⟩, hi_eq⟩, ⟨⟨j', hj'⟩, hj_eq⟩⟩
        · exfalso
          apply h1
          rcases h2 with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
          have hu : l₂[i.1] ∈ l₂.reverse := List.mem_reverse.mpr (List.getElem_mem _)
          have hv : l₂[j.1] ∈ l₂.reverse := List.mem_reverse.mpr (List.getElem_mem _)
          obtain ⟨i', hi', hi_eq⟩ := List.getElem_of_mem hu
          obtain ⟨j', hj', hj_eq⟩ := List.getElem_of_mem hv
          exact ⟨⟨⟨i', hi'⟩, hi_eq⟩, ⟨⟨j', hj'⟩, hj_eq⟩⟩
        · rfl

/-- Evaluation of `SemigraphEdge.dist` on an ordered enumeration `f : Fin r ↪ V`. -/
theorem HasOrder.dist_eq {e : SemigraphEdge V} {r : ℕ} {f : Fin r ↪ V} (hf : e.HasOrder f)
    (i j : Fin r) :
    e.dist (f i) (f j) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  classical
  obtain ⟨hlen, rfl⟩ := hf
  change
    (if h : (∃ i' : Fin (List.ofFn f).length, (List.ofFn f)[i'.1] = f i) ∧
        (∃ j' : Fin (List.ofFn f).length, (List.ofFn f)[j'.1] = f j) then
      Int.natAbs ((h.1.choose.1 : ℤ) - (h.2.choose.1 : ℤ))
    else 0) = Int.natAbs ((i : ℤ) - (j : ℤ))
  split_ifs with h
  · have hi : h.1.choose.1 = i.1 := by
      have hspec : f ⟨h.1.choose.1, by simpa using h.1.choose.2⟩ = f i := by
        simpa using h.1.choose_spec
      exact congrArg Fin.val (f.injective hspec)
    have hj : h.2.choose.1 = j.1 := by
      have hspec : f ⟨h.2.choose.1, by simpa using h.2.choose.2⟩ = f j := by
        simpa using h.2.choose_spec
      exact congrArg Fin.val (f.injective hspec)
    rw [hi, hj]
  · exfalso
    exact h ⟨⟨⟨i.1, by simp⟩, by simp⟩, ⟨⟨j.1, by simp⟩, by simp⟩⟩

theorem dist_eq_zero_of_not_mem_left {e : SemigraphEdge V} {u v : V} (hu : u ∉ e) :
    e.dist u v = 0 := by
  classical
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [mem_mkEdge] at hu
  change
    (if h : (∃ i : Fin l.length, l[i.1] = u) ∧ (∃ j : Fin l.length, l[j.1] = v) then
      Int.natAbs ((h.1.choose.1 : ℤ) - (h.2.choose.1 : ℤ))
    else 0) = 0
  split_ifs with h
  · exfalso
    obtain ⟨i, rfl⟩ := h.1
    exact hu (List.getElem_mem _)
  · rfl

theorem dist_eq_zero_of_not_mem_right {e : SemigraphEdge V} {u v : V} (hv : v ∉ e) :
    e.dist u v = 0 := by
  classical
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [mem_mkEdge] at hv
  change
    (if h : (∃ i : Fin l.length, l[i.1] = u) ∧ (∃ j : Fin l.length, l[j.1] = v) then
      Int.natAbs ((h.1.choose.1 : ℤ) - (h.2.choose.1 : ℤ))
    else 0) = 0
  split_ifs with h
  · exfalso
    obtain ⟨j, rfl⟩ := h.2
    exact hv (List.getElem_mem _)
  · rfl

/-- Characterization of `SemigraphEdge.dist` via ordered enumerations. -/
theorem dist_def (e : SemigraphEdge V) (u v : V) :
    e.dist u v =
      (by
        classical
        exact
          if h : u ∈ e ∧ v ∈ e then
            let hf := Classical.choose_spec e.exists_hasOrder
            Int.natAbs
              (((hf.mem_iff.mp h.1).choose : ℤ) - ((hf.mem_iff.mp h.2).choose : ℤ))
          else 0) := by
  classical
  split_ifs with h
  · let f := Classical.choose e.exists_hasOrder
    let hf : e.HasOrder f := Classical.choose_spec e.exists_hasOrder
    let i := (hf.mem_iff.mp h.1).choose
    let j := (hf.mem_iff.mp h.2).choose
    have hi : f i = u := (hf.mem_iff.mp h.1).choose_spec
    have hj : f j = v := (hf.mem_iff.mp h.2).choose_spec
    calc
      e.dist u v = e.dist (f i) (f j) := by rw [hi, hj]
      _ = Int.natAbs ((i : ℤ) - (j : ℤ)) := hf.dist_eq i j
  · rcases not_and_or.mp h with hu | hv
    · exact dist_eq_zero_of_not_mem_left hu
    · exact dist_eq_zero_of_not_mem_right hv

@[simp, grind =]
theorem dist_self (e : SemigraphEdge V) (u : V) : e.dist u u = 0 := by
  by_cases hu : u ∈ e
  · obtain ⟨f, hf⟩ := e.exists_hasOrder
    obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
    simp [hf.dist_eq]
  · exact dist_eq_zero_of_not_mem_left hu

theorem dist_comm (e : SemigraphEdge V) (u v : V) : e.dist u v = e.dist v u := by
  by_cases hu : u ∈ e
  · by_cases hv : v ∈ e
    · obtain ⟨f, hf⟩ := e.exists_hasOrder
      obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
      obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
      rw [hf.dist_eq, hf.dist_eq]
      omega
    · rw [dist_eq_zero_of_not_mem_right hv, dist_eq_zero_of_not_mem_left hv]
  · rw [dist_eq_zero_of_not_mem_left hu, dist_eq_zero_of_not_mem_right hu]

@[simp, grind =]
theorem dist_eq_zero_iff {e : SemigraphEdge V} {u v : V} :
    e.dist u v = 0 ↔ u = v ∨ u ∉ e ∨ v ∉ e := by
  constructor
  · intro h
    by_cases hu : u ∈ e
    · by_cases hv : v ∈ e
      · obtain ⟨f, hf⟩ := e.exists_hasOrder
        obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
        obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
        rw [hf.dist_eq] at h
        have hij : i = j := by
          ext
          omega
        exact Or.inl (congrArg f hij)
      · exact Or.inr (Or.inr hv)
    · exact Or.inr (Or.inl hu)
  · rintro (rfl | hu | hv)
    · exact e.dist_self u
    · exact dist_eq_zero_of_not_mem_left hu
    · exact dist_eq_zero_of_not_mem_right hv

@[simp, grind =]
theorem dist_pos_iff {e : SemigraphEdge V} {u v : V} :
    0 < e.dist u v ↔ u ∈ e ∧ v ∈ e ∧ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, dist_eq_zero_iff]
  tauto

theorem mem_left_of_dist_pos {e : SemigraphEdge V} {u v : V} (h : 0 < e.dist u v) : u ∈ e :=
  (dist_pos_iff.mp h).1

theorem mem_right_of_dist_pos {e : SemigraphEdge V} {u v : V} (h : 0 < e.dist u v) : v ∈ e :=
  (dist_pos_iff.mp h).2.1

theorem ne_of_dist_pos {e : SemigraphEdge V} {u v : V} (h : 0 < e.dist u v) : u ≠ v :=
  (dist_pos_iff.mp h).2.2

theorem dist_le_length_sub_one (e : SemigraphEdge V) (u v : V) :
    e.dist u v ≤ e.length - 1 := by
  by_cases huv : u ∈ e ∧ v ∈ e
  · obtain ⟨f, hf⟩ := e.exists_hasOrder
    obtain ⟨i, rfl⟩ := hf.mem_iff.mp huv.1
    obtain ⟨j, rfl⟩ := hf.mem_iff.mp huv.2
    rw [hf.dist_eq]
    have hi := i.2
    have hj := j.2
    omega
  · have h0 : e.dist u v = 0 := by
      rw [dist_eq_zero_iff]
      tauto
    omega

theorem dist_endVertices_eq_length_sub_one {e : SemigraphEdge V} {u v : V}
    (hu : e.IsEndVertex u) (hv : e.IsEndVertex v) (huv : u ≠ v) :
    e.dist u v = e.length - 1 := by
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu.mem
  obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv.mem
  have hi := (hf.isEndVertex_iff i).mp hu
  have hj := (hf.isEndVertex_iff j).mp hv
  have hij : i.1 ≠ j.1 := fun h ↦ huv (congrArg f (Fin.ext h))
  have h2 := e.two_le_length
  rw [hf.dist_eq]
  omega

theorem isEndVertex_of_dist_eq_length_sub_one {e : SemigraphEdge V} {u v : V}
    (hd : e.dist u v = e.length - 1) : e.IsEndVertex u ∧ e.IsEndVertex v := by
  have h2 := e.two_le_length
  have hpos : 0 < e.dist u v := by omega
  obtain ⟨hu, hv, _⟩ := dist_pos_iff.mp hpos
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
  obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
  rw [hf.dist_eq] at hd
  rw [hf.isEndVertex_iff, hf.isEndVertex_iff]
  have hi := i.2
  have hj := j.2
  omega

@[simp, grind =]
theorem dist_pairEdge_left_right (u v : V) (huv : u ≠ v) :
    (pairEdge u v huv).dist u v = 1 := by
  have hd :=
    dist_endVertices_eq_length_sub_one (e := pairEdge u v huv)
      (by simp) (by simp) huv
  simpa using hd

@[simp, grind =]
theorem dist_pairEdge_right_left (u v : V) (huv : u ≠ v) :
    (pairEdge u v huv).dist v u = 1 := by
  rw [dist_comm, dist_pairEdge_left_right]

theorem dist_pairEdge_eq_one_iff {u v x y : V} (huv : u ≠ v) :
    (pairEdge u v huv).dist x y = 1 ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro hd
    have hpos : 0 < (pairEdge u v huv).dist x y := by omega
    obtain ⟨hx, hy, hxy⟩ := dist_pos_iff.mp hpos
    rw [mem_pairEdge] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hxy rfl)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact dist_pairEdge_left_right x y huv
    · exact dist_pairEdge_right_left y x huv

private def tripleEmb (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) : Fin 3 ↪ V :=
  ⟨![u, v, w], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [huv.symm, hvw.symm, huw.symm]⟩

private lemma hasOrder_tripleEdge (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).HasOrder (tripleEmb u v w huv hvw huw) :=
  ⟨by omega, rfl⟩

@[simp, grind =]
theorem dist_tripleEdge_first_second (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).dist u v = 1 := by
  exact (hasOrder_tripleEdge u v w huv hvw huw).dist_eq 0 1

@[simp, grind =]
theorem dist_tripleEdge_second_first (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).dist v u = 1 := by
  rw [dist_comm, dist_tripleEdge_first_second]

@[simp, grind =]
theorem dist_tripleEdge_second_third (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).dist v w = 1 := by
  exact (hasOrder_tripleEdge u v w huv hvw huw).dist_eq 1 2

@[simp, grind =]
theorem dist_tripleEdge_third_second (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).dist w v = 1 := by
  rw [dist_comm, dist_tripleEdge_second_third]

@[simp, grind =]
theorem dist_tripleEdge_first_third (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).dist u w = 2 := by
  exact (hasOrder_tripleEdge u v w huv hvw huw).dist_eq 0 2

@[simp, grind =]
theorem dist_tripleEdge_third_first (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).dist w u = 2 := by
  rw [dist_comm, dist_tripleEdge_first_third]

/-- Graph skeleton of a single semigraph edge `e`: two vertices are adjacent iff `e.dist u v = 1`
(consecutive in `e`). -/
def skeleton (e : SemigraphEdge V) : SimpleGraph V where
  Adj u v := e.dist u v = 1
  symm := ⟨fun _ _ h ↦ by rwa [dist_comm]⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `SemigraphEdge.skeleton`. -/
theorem skeleton_def (e : SemigraphEdge V) :
    e.skeleton =
      { Adj := fun u v ↦ e.dist u v = 1
        symm := ⟨fun _ _ h ↦ by rwa [dist_comm]⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem skeleton_adj {e : SemigraphEdge V} {u v : V} :
    e.skeleton.Adj u v ↔ e.dist u v = 1 := by
  rfl

/-- An ordered enumeration `f : Fin r ↪ V` of `e` induces a graph isomorphism from
`SimpleGraph.pathGraph r` to the induced skeleton `e.skeleton.induce {v : V | v ∈ e}`. -/
noncomputable def HasOrder.pathGraphIsoSkeletonInduce {e : SemigraphEdge V} {r : ℕ}
    {f : Fin r ↪ V} (hf : e.HasOrder f) :
    SimpleGraph.pathGraph r ≃g e.skeleton.induce {v : V | v ∈ e} := by
  have hmem : ∀ i : Fin r, f i ∈ {v : V | v ∈ e} := fun i ↦ hf.mem_iff.mpr ⟨i, rfl⟩
  let eqv : Fin r ≃ {v : V | v ∈ e} :=
    Equiv.ofBijective (fun i ↦ ⟨f i, hmem i⟩)
      ⟨fun i j hij ↦ f.injective (Subtype.ext_iff.mp hij),
        fun ⟨v, hv⟩ ↦ by
          obtain ⟨i, rfl⟩ := hf.mem_iff.mp hv
          exact ⟨i, rfl⟩⟩
  refine
    { toEquiv := eqv
      map_rel_iff' := ?_ }
  intro i j
  have hval : ∀ k : Fin r, (eqv k : V) = f k := fun k ↦ rfl
  rw [SimpleGraph.induce_adj, hval, hval, skeleton_adj, hf.dist_eq, SimpleGraph.pathGraph_adj]
  omega

/-- The induced subgraph of `e.skeleton` on the vertices of `e` is isomorphic to the path graph
`SimpleGraph.pathGraph e.length`. -/
noncomputable def skeleton_induce_iso_pathGraph (e : SemigraphEdge V) :
    e.skeleton.induce {v : V | v ∈ e} ≃g SimpleGraph.pathGraph e.length :=
  (Classical.choose_spec e.exists_hasOrder).pathGraphIsoSkeletonInduce.symm

private lemma dist_le_skeleton_walk_length {e : SemigraphEdge V} :
    ∀ {u v : V} (p : e.skeleton.Walk u v), e.dist u v ≤ p.length
  | _, _, .nil => by simp
  | u, v, .cons (v := w) hadj q => by
    have hd1 : e.dist u w = 1 := skeleton_adj.mp hadj
    have hpos : 0 < e.dist u w := by rw [hd1]; exact Nat.one_pos
    have hu : u ∈ e := mem_left_of_dist_pos hpos
    have hw : w ∈ e := mem_right_of_dist_pos hpos
    have ih := dist_le_skeleton_walk_length q
    by_cases hv : v ∈ e
    · obtain ⟨f, hf⟩ := e.exists_hasOrder
      obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
      obtain ⟨j, rfl⟩ := hf.mem_iff.mp hw
      obtain ⟨k, rfl⟩ := hf.mem_iff.mp hv
      rw [hf.dist_eq] at hd1 ih ⊢
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · simp [dist_eq_zero_of_not_mem_right hv]

private lemma exists_skeleton_walk_of_hasOrder {e : SemigraphEdge V} {r : ℕ} {f : Fin r ↪ V}
    (hf : e.HasOrder f) :
    ∀ (d : ℕ) (i j : Fin r), Int.natAbs ((i : ℤ) - (j : ℤ)) = d →
      ∃ p : e.skeleton.Walk (f i) (f j), p.length = d
  | 0, i, j, hd => by
    have hij : i = j := by ext; omega
    subst hij
    exact ⟨.nil, rfl⟩
  | d + 1, i, j, hd => by
    by_cases hij : i.1 < j.1
    · let i' : Fin r := ⟨i.1 + 1, by have := j.2; omega⟩
      have hadj : e.skeleton.Adj (f i) (f i') := by
        rw [skeleton_adj, hf.dist_eq]
        change Int.natAbs ((i.1 : ℤ) - ((i.1 + 1 : ℕ) : ℤ)) = 1
        omega
      have hd' : Int.natAbs ((i' : ℤ) - (j : ℤ)) = d := by
        change Int.natAbs (((i.1 + 1 : ℕ) : ℤ) - (j : ℤ)) = d
        omega
      obtain ⟨q, hq⟩ := exists_skeleton_walk_of_hasOrder hf d i' j hd'
      exact ⟨.cons hadj q, by simp [hq]⟩
    · have hji : j.1 < i.1 := by omega
      let i' : Fin r := ⟨i.1 - 1, by have := i.2; omega⟩
      have hadj : e.skeleton.Adj (f i) (f i') := by
        rw [skeleton_adj, hf.dist_eq]
        change Int.natAbs ((i.1 : ℤ) - ((i.1 - 1 : ℕ) : ℤ)) = 1
        omega
      have hd' : Int.natAbs ((i' : ℤ) - (j : ℤ)) = d := by
        change Int.natAbs (((i.1 - 1 : ℕ) : ℤ) - (j : ℤ)) = d
        omega
      obtain ⟨q, hq⟩ := exists_skeleton_walk_of_hasOrder hf d i' j hd'
      exact ⟨.cons hadj q, by simp [hq]⟩

theorem reachable_skeleton_of_mem {e : SemigraphEdge V} {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    e.skeleton.Reachable u v := by
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
  obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
  obtain ⟨p, _⟩ := exists_skeleton_walk_of_hasOrder hf _ i j rfl
  exact ⟨p⟩

private lemma mem_of_skeleton_walk_ne {e : SemigraphEdge V} :
    ∀ {u v : V}, u ≠ v → e.skeleton.Walk u v → u ∈ e ∧ v ∈ e
  | _, _, huv, .nil => False.elim (huv rfl)
  | u, v, _, .cons (v := w) hadj q => by
    have hd1 : e.dist u w = 1 := skeleton_adj.mp hadj
    have hpos : 0 < e.dist u w := by rw [hd1]; exact Nat.one_pos
    have hu : u ∈ e := mem_left_of_dist_pos hpos
    have hw : w ∈ e := mem_right_of_dist_pos hpos
    by_cases hwv : w = v
    · subst hwv
      exact ⟨hu, hw⟩
    · exact ⟨hu, (mem_of_skeleton_walk_ne hwv q).2⟩

/-- Graph distance in `e.skeleton` coincides everywhere with internal edge distance `e.dist`. -/
theorem skeleton_dist_eq_dist (e : SemigraphEdge V) (u v : V) :
    e.skeleton.dist u v = e.dist u v := by
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hmem : u ∈ e ∧ v ∈ e
    · obtain ⟨f, hf⟩ := e.exists_hasOrder
      obtain ⟨i, rfl⟩ := hf.mem_iff.mp hmem.1
      obtain ⟨j, rfl⟩ := hf.mem_iff.mp hmem.2
      obtain ⟨p, hp⟩ := exists_skeleton_walk_of_hasOrder hf _ i j rfl
      have hle1 : e.skeleton.dist (f i) (f j) ≤ e.dist (f i) (f j) := by
        rw [hf.dist_eq, ← hp]
        exact SimpleGraph.dist_le p
      have hr : e.skeleton.Reachable (f i) (f j) := ⟨p⟩
      obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      have hle2 : e.dist (f i) (f j) ≤ e.skeleton.dist (f i) (f j) := by
        rw [← hq]
        exact dist_le_skeleton_walk_length q
      exact le_antisymm hle1 hle2
    · have hnotr : ¬ e.skeleton.Reachable u v := fun ⟨p⟩ ↦ hmem (mem_of_skeleton_walk_ne huv p)
      have hd0 : e.dist u v = 0 := by
        rw [dist_eq_zero_iff]
        tauto
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hnotr, hd0]

/-- Map a semigraph edge along an injective function `f : V ↪ W`. -/
def map (f : V ↪ W) (e : SemigraphEdge V) : SemigraphEdge W :=
  Quotient.liftOn e
    (fun r ↦ mkEdge (r.1.map f) (r.2.1.map f.injective) (by simpa using r.2.2))
    fun a b hab ↦ by
      have hr : RawEdge.Rel a b := hab
      rw [RawEdge.rel_iff] at hr
      rw [mkEdge_eq_iff]
      rcases hr with h | h
      · exact Or.inl (congrArg (List.map f) h)
      · right
        rw [h, List.map_reverse]

/-- Definitional unfolding of `SemigraphEdge.map`. -/
theorem map_def (f : V ↪ W) (e : SemigraphEdge V) :
    e.map f =
      Quotient.liftOn e
        (fun r ↦ mkEdge (r.1.map f) (r.2.1.map f.injective) (by simpa using r.2.2))
        (fun a b hab ↦ by
          have hr : RawEdge.Rel a b := hab
          rw [RawEdge.rel_iff] at hr
          rw [mkEdge_eq_iff]
          rcases hr with h | h
          · exact Or.inl (congrArg (List.map f) h)
          · right
            rw [h, List.map_reverse]) := by
  rfl

/-- Evaluation of `SemigraphEdge.map` on `mkEdge`. -/
@[simp, grind =]
theorem map_mkEdge (f : V ↪ W) (l : List V) (hn : l.Nodup) (hl : 2 ≤ l.length) :
    (mkEdge l hn hl).map f = mkEdge (l.map f) (hn.map f.injective) (by simpa using hl) := by
  rfl

@[simp, grind =]
theorem map_id (e : SemigraphEdge V) : e.map (Function.Embedding.refl V) = e := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [map_mkEdge]
  congr 1
  exact List.map_id l

theorem map_map {U : Type*} (f : V ↪ W) (g : W ↪ U) (e : SemigraphEdge V) :
    (e.map f).map g = e.map (f.trans g) := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [map_mkEdge, map_mkEdge, map_mkEdge]
  congr 1
  exact List.map_map

theorem map_injective (f : V ↪ W) : Function.Injective (map f) := by
  intro e₁ e₂ h
  obtain ⟨l₁, hn₁, hl₁, rfl⟩ := e₁.exists_rep
  obtain ⟨l₂, hn₂, hl₂, rfl⟩ := e₂.exists_rep
  simp only [map_mkEdge, mkEdge_eq_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl (List.map_injective_iff.mpr f.injective h)
  · right
    rw [← List.map_reverse] at h
    exact List.map_injective_iff.mpr f.injective h

@[simp, grind =]
theorem map_pairEdge (f : V ↪ W) (u v : V) (huv : u ≠ v) :
    (pairEdge u v huv).map f = pairEdge (f u) (f v) (f.injective.ne huv) := by
  rfl

@[simp, grind =]
theorem map_tripleEdge (f : V ↪ W) (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (tripleEdge u v w huv hvw huw).map f =
      tripleEdge (f u) (f v) (f w) (f.injective.ne huv) (f.injective.ne hvw)
        (f.injective.ne huw) := by
  rfl

@[simp, grind =]
theorem mem_map {f : V ↪ W} {e : SemigraphEdge V} {w : W} :
    w ∈ e.map f ↔ ∃ v ∈ e, f v = w := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  simp

@[grind =]
theorem mem_map_apply {f : V ↪ W} {e : SemigraphEdge V} {v : V} :
    f v ∈ e.map f ↔ v ∈ e := by
  simp [f.injective.eq_iff]

@[simp, grind =]
theorem length_map (f : V ↪ W) (e : SemigraphEdge V) :
    (e.map f).length = e.length := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  simp

@[simp, grind =]
theorem isEndVertex_map_apply (f : V ↪ W) (e : SemigraphEdge V) (v : V) :
    (e.map f).IsEndVertex (f v) ↔ e.IsEndVertex v := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  simp [f.injective.eq_iff]

@[simp, grind =]
theorem isMiddleVertex_map_apply (f : V ↪ W) (e : SemigraphEdge V) (v : V) :
    (e.map f).IsMiddleVertex (f v) ↔ e.IsMiddleVertex v := by
  simp [isMiddleVertex_iff]

theorem HasOrder.map {e : SemigraphEdge V} {r : ℕ} {u : Fin r ↪ V} (hu : e.HasOrder u)
    (f : V ↪ W) : (e.map f).HasOrder (u.trans f) := by
  obtain ⟨hlen, rfl⟩ := hu
  refine ⟨hlen, ?_⟩
  rw [map_mkEdge]
  congr 1
  simp [List.map_ofFn, Function.comp_def, Function.Embedding.trans]

@[simp, grind =]
theorem dist_map_apply (f : V ↪ W) (e : SemigraphEdge V) (u v : V) :
    (e.map f).dist (f u) (f v) = e.dist u v := by
  by_cases huv : u ∈ e ∧ v ∈ e
  · obtain ⟨g, hg⟩ := e.exists_hasOrder
    obtain ⟨i, rfl⟩ := hg.mem_iff.mp huv.1
    obtain ⟨j, rfl⟩ := hg.mem_iff.mp huv.2
    have hg' := hg.map f
    exact (hg'.dist_eq i j).trans (hg.dist_eq i j).symm
  · have h1 : e.dist u v = 0 := by rw [dist_eq_zero_iff]; tauto
    have h2 : (e.map f).dist (f u) (f v) = 0 := by
      rw [dist_eq_zero_iff, mem_map_apply, mem_map_apply]
      tauto
    rw [h1, h2]

end SemigraphEdge

end Papers.arxiv_2205_00715
