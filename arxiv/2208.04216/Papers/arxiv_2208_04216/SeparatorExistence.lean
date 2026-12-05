module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2208_04216.ParallelPrimitives
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separator Existence, Sampling Lemma, and Algorithm 3 (`filter-separator`)

This module formalizes the first half of Section 4.1 (`main.tex:666-768`) and Appendix D
(`main.tex:1198-1231`) of Afshar and Goodrich (`arXiv:2208.04216`).

## Main definitions

- `starPathTree`: Counterexample family `T_{d, k}` on `d * k + 1` vertices showing that literal
  `IsEvenSeparator` fails whenever `|V| ≡ 1 (mod d)`.
- `filterSeparatorAlg`: **Algorithm 3 (`alg:filter-separator`)** as a 2-round `ParQueryAlg`.

## Main results

- `not_exists_evenSeparator_starPathTree`, `counterexample_has_separator_k12`: Counterexamples to
  literal **Theorem `theorem:has-separator`** (`main.tex:670-676`) for all `d ≥ 2, k ≥ 1` (and
  minimal witness `K_{1,2}` at `d = 2, |V| = 3`).
- `exists_repairedEvenSeparator`, `exists_evenSeparator_of_mod_ne_one`: Sharp repair of
  **Theorem `theorem:has-separator`** (`IsRepairedEvenSeparator` unconditionally for `d ≥ 2,
  |V| ≥ 2`, and literal `IsEvenSeparator` whenever `|V| % d ≠ 1`).
- `lemma_exist_separator_of_exists`, `lemma_exist_separator_repaired`,
  `lemma_exist_separator_of_mod_ne_one`: **Lemma `lem:exist-separator`** (`main.tex:680-687`).
- `lemma_filter_separator`: **Lemma `lem:filter-separator`** (`main.tex:762-768, 1198-1231`).
-/

public section

namespace Papers.arxiv_2208_04216

/-! ## Theorem `theorem:has-separator`: Counterexample, Sharp Repair, and Literal Condition -/

section SeparatorExistence

variable {V : Type*}

/-- Rooted star-of-paths tree `T_{d, k}` on `d * k + 1` vertices (`none` as root, `d` disjoint
directed paths of length `k` hanging below `none`). Used as a Case-1 counterexample family to the
literal lower bound `|V| / d ≤ |D(v)|` of Theorem `theorem:has-separator` (`main.tex:670-676`). -/
@[expose] def starPathTree (d k : ℕ) : Digraph (Option (Fin d × Fin k)) where
  Adj u v :=
    match u, v with
    | none, some (_, t) => t.1 = 0
    | some (j₁, t₁), some (j₂, t₂) => j₁ = j₂ ∧ t₁.1 + 1 = t₂.1
    | _, none => False

private theorem starPathTree_reach_from_none {d k : ℕ} (v : Option (Fin d × Fin k)) :
    Relation.ReflTransGen (starPathTree d k).Adj none v := by
  cases v with
  | none => exact .refl
  | some p =>
    rcases p with ⟨j, ⟨t, ht⟩⟩
    induction t with
    | zero =>
      exact .single (show (starPathTree d k).Adj none (some (j, ⟨0, ht⟩)) from rfl)
    | succ t ih =>
      have hprev := ih (Nat.lt_of_succ_lt ht)
      have hadj : (starPathTree d k).Adj (some (j, ⟨t, Nat.lt_of_succ_lt ht⟩))
          (some (j, ⟨t + 1, ht⟩)) := ⟨rfl, rfl⟩
      exact hprev.tail hadj

private theorem starPathTree_reach_some {d k : ℕ} {j : Fin d} {t : Fin k}
    {v : Option (Fin d × Fin k)}
    (h : Relation.ReflTransGen (starPathTree d k).Adj (some (j, t)) v) :
    ∃ t' : Fin k, v = some (j, t') ∧ t.1 ≤ t'.1 := by
  induction h with
  | refl => exact ⟨t, rfl, le_rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t₁, rfl, hle⟩ := ih
    cases c with
    | none => simp [starPathTree] at hbc
    | some p =>
      rcases p with ⟨j₂, t₂⟩
      simp only [starPathTree] at hbc
      rcases hbc with ⟨rfl, ht₂⟩
      exact ⟨t₂, rfl, by omega⟩

theorem starPathTree_isArborescence (d k : ℕ) :
    IsArborescence (starPathTree d k) none := by
  refine isArborescence_iff_reverse_isInArborescence.mpr ⟨?_, ?_, ?_⟩
  · intro u hu
    cases u <;> simp [reverseDigraph_adj, starPathTree] at hu
  · intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some p =>
      rcases p with ⟨j, ⟨t, ht⟩⟩
      cases t with
      | zero =>
        refine ⟨none, rfl, fun u hu => ?_⟩
        cases u with
        | none => rfl
        | some q => simp [reverseDigraph_adj, starPathTree] at hu
      | succ t =>
        refine ⟨some (j, ⟨t, Nat.lt_of_succ_lt ht⟩), ⟨rfl, rfl⟩, fun u hu => ?_⟩
        cases u with
        | none => simp [reverseDigraph_adj, starPathTree] at hu
        | some q =>
          rcases q with ⟨j', ⟨t', ht'⟩⟩
          simp only [reverseDigraph_adj, starPathTree] at hu
          rcases hu with ⟨rfl, hEq⟩
          have : t' = t := by omega
          subst this
          rfl
  · intro v
    exact (Relation.reflTransGen_swap (r := (starPathTree d k).Adj)).mpr
      (starPathTree_reach_from_none v)

theorem starPathTree_maxDegreeLe {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    MaxDegreeLe (starPathTree d k) d := by
  classical
  intro v
  cases v with
  | none =>
    have hin : inDegree (starPathTree d k) none = 0 := by
      rw [← isRoot_iff_inDegree_eq_zero]
      exact ((starPathTree_isArborescence d k).root_unique none).mpr rfl
    have hout : outDegree (starPathTree d k) none ≤ d := by
      rw [outDegree_eq_card_children]
      have hsub : children (starPathTree d k) none ⊆
          (Finset.univ : Finset (Fin d)).image fun j => some (j, ⟨0, hk⟩) := by
        intro u hu
        rw [mem_children] at hu
        cases u with
        | none => simp [starPathTree] at hu
        | some p =>
          rcases p with ⟨j, ⟨t, ht⟩⟩
          simp only [starPathTree] at hu
          subst hu
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      calc (children (starPathTree d k) none).card
          ≤ ((Finset.univ : Finset (Fin d)).image fun j => some (j, ⟨0, hk⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
    omega
  | some p =>
    rcases p with ⟨j, ⟨t, ht⟩⟩
    have hin : inDegree (starPathTree d k) (some (j, ⟨t, ht⟩)) = 1 := by
      rw [inDegree_eq_card_parents]
      obtain ⟨u₀, hu₀, huniq⟩ :=
        (starPathTree_isArborescence d k).existsUnique_parent
          (v := some (j, ⟨t, ht⟩)) (by simp)
      have heq : parents (starPathTree d k) (some (j, ⟨t, ht⟩)) = {u₀} := by
        ext u
        simp only [mem_parents, Finset.mem_singleton]
        exact ⟨fun h => huniq u h, fun h => h ▸ hu₀⟩
      rw [heq, Finset.card_singleton]
    have hout : outDegree (starPathTree d k) (some (j, ⟨t, ht⟩)) ≤ 1 := by
      rw [outDegree_eq_card_children]
      by_cases hlt : t + 1 < k
      · have hsub : children (starPathTree d k) (some (j, ⟨t, ht⟩)) ⊆
            {some (j, ⟨t + 1, hlt⟩)} := by
          intro u hu
          rw [mem_children] at hu
          cases u with
          | none => simp [starPathTree] at hu
          | some q =>
            rcases q with ⟨j', ⟨t', ht'⟩⟩
            simp only [starPathTree] at hu
            rcases hu with ⟨rfl, hEq⟩
            simp [hEq]
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hemp : children (starPathTree d k) (some (j, ⟨t, ht⟩)) = ∅ := by
          ext u
          simp only [mem_children, Finset.notMem_empty, iff_false]
          cases u with
          | none => simp [starPathTree]
          | some q =>
            rcases q with ⟨j', ⟨t', ht'⟩⟩
            simp only [starPathTree]
            rintro ⟨-, hEq⟩
            omega
        rw [hemp, Finset.card_empty]
        omega
    omega

/-- **Case-1 counterexample to literal Theorem `theorem:has-separator` (`main.tex:670-676`)**:
for every `d ≥ 2` and `k ≥ 1`, `starPathTree d k` is a degree-`d` arborescence (hence rooted DAG)
on `d * k + 1` vertices that has **no** vertex satisfying literal `IsEvenSeparator`. -/
theorem not_exists_evenSeparator_starPathTree {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    IsArborescence (starPathTree d k) none ∧
      MaxDegreeLe (starPathTree d k) d ∧
      Fintype.card (Option (Fin d × Fin k)) = d * k + 1 ∧
      ¬∃ v : Option (Fin d × Fin k), IsEvenSeparator (starPathTree d k) d v := by
  classical
  have hcard : Fintype.card (Option (Fin d × Fin k)) = d * k + 1 := by
    simp [Fintype.card_option, Fintype.card_prod]
  refine ⟨starPathTree_isArborescence d k, starPathTree_maxDegreeLe hd hk, hcard, ?_⟩
  rintro ⟨v, hlo, hhi⟩
  rw [pathCount_univ, hcard] at hlo hhi
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  cases v with
  | none =>
    have hD : (descendants (starPathTree d k) none).card = d * k + 1 := by
      rw [(starPathTree_isArborescence d k).toIsRootedDAG.descendants_root,
        Finset.card_univ, hcard]
    rw [hD] at hhi
    rw [le_div_iff₀ hd_pos] at hhi
    have hpos : (0 : ℝ) < ((d * k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  | some p =>
    rcases p with ⟨j, t⟩
    have hD_le : (descendants (starPathTree d k) (some (j, t))).card ≤ k := by
      have hsub : descendants (starPathTree d k) (some (j, t)) ⊆
          (Finset.univ : Finset (Fin k)).image fun t' => some (j, t') := by
        intro x hx
        obtain ⟨t', rfl, -⟩ := starPathTree_reach_some (mem_descendants.mp hx)
        exact Finset.mem_image.mpr ⟨t', Finset.mem_univ t', rfl⟩
      calc (descendants (starPathTree d k) (some (j, t))).card
          ≤ ((Finset.univ : Finset (Fin k)).image fun t' => some (j, t')).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    rw [div_le_iff₀ hd_pos] at hlo
    have hD_R : ((descendants (starPathTree d k) (some (j, t))).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hD_le
    have hdk : ((d * k + 1 : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) + 1 := by push_cast; ring
    rw [hdk] at hlo
    nlinarith

/-- Minimal counterexample witness (`K_{1,2}`, `d = 2, |V| = 3`) to literal
**Theorem `theorem:has-separator`** (`main.tex:670-676`). -/
theorem counterexample_has_separator_k12 :
    IsArborescence (starPathTree 2 1) none ∧
      MaxDegreeLe (starPathTree 2 1) 2 ∧
      Fintype.card (Option (Fin 2 × Fin 1)) = 3 ∧
      ¬∃ v : Option (Fin 2 × Fin 1), IsEvenSeparator (starPathTree 2 1) 2 v :=
  not_exists_evenSeparator_starPathTree (by norm_num) (by norm_num)

/-- Every proper descendant of `x` is a descendant of some child of `x`. -/
private theorem descendants_erase_subset_biUnion_children [Fintype V] [DecidableEq V]
    {G : Digraph V} (hDAG : IsDAG G) (x : V) :
    (descendants G x).erase x ⊆ (children G x).biUnion (descendants G) := by
  intro z hz
  obtain ⟨hzx, hxz⟩ := Finset.mem_erase.mp hz
  have htr : Relation.TransGen G.Adj x z :=
    (hDAG.transGen_iff_reflTransGen_ne).mpr ⟨mem_descendants.mp hxz, Ne.symm hzx⟩
  obtain ⟨c, hxc, hcz⟩ := Relation.TransGen.head'_iff.mp htr
  exact Finset.mem_biUnion.mpr ⟨c, mem_children.mpr hxc, mem_descendants.mpr hcz⟩

/-- Cardinality pigeonhole: `|D(x)| - 1 ≤ outDegree G x * |D(c*)|` for a child `c*` of `x`
maximizing `|D(c)|`. -/
private theorem exists_child_card_descendants_ge [Fintype V] {G : Digraph V} (hDAG : IsDAG G)
    {x : V} (hx : 2 ≤ (descendants G x).card) :
    ∃ c : V, G.Adj x c ∧
      (descendants G x).card - 1 ≤ outDegree G x * (descendants G c).card := by
  classical
  have hsub := descendants_erase_subset_biUnion_children hDAG x
  have hsum : (descendants G x).card - 1 ≤ ∑ c ∈ children G x, (descendants G c).card := by
    have hx_mem : x ∈ descendants G x := mem_descendants.mpr .refl
    calc (descendants G x).card - 1
        = ((descendants G x).erase x).card := (Finset.card_erase_of_mem hx_mem).symm
      _ ≤ ((children G x).biUnion (descendants G)).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ children G x, (descendants G c).card := Finset.card_biUnion_le
  have hch_ne : (children G x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    omega
  obtain ⟨c, hc_mem, hc_max⟩ :=
    (children G x).exists_max_image (fun y => (descendants G y).card) hch_ne
  refine ⟨c, mem_children.mp hc_mem, ?_⟩
  calc (descendants G x).card - 1
      ≤ ∑ y ∈ children G x, (descendants G y).card := hsum
    _ ≤ ∑ _y ∈ children G x, (descendants G c).card := Finset.sum_le_sum fun y hy => hc_max y hy
    _ = outDegree G x * (descendants G c).card := by
        rw [Finset.sum_const, smul_eq_mul, outDegree_eq_card_children]

/-- **Sharp repair of Theorem `theorem:has-separator` (`main.tex:670-676`)**:
every finite degree-`d` rooted DAG `G = (V, E)` with `d ≥ 2` and `|V| ≥ 2` has a repaired
even-separator `v` satisfying `(|V| - 1) / d ≤ |D(v)| ≤ |V| (d - 1) / d`. -/
theorem exists_repairedEvenSeparator [Fintype V] {G : Digraph V} {r : V} {d : ℕ}
    (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d) (hd : 2 ≤ d) (hn : 2 ≤ Fintype.card V) :
    ∃ v : V, IsRepairedEvenSeparator G d v := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ (k : ℕ) (x : V), (descendants G x).card = k → x ≠ r →
      Fintype.card V - 1 ≤ d * (descendants G x).card →
      ∃ v : V, IsRepairedEvenSeparator G d v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hkx hxr hlo_nat
      by_cases hhi_nat : d * (descendants G x).card ≤ Fintype.card V * (d - 1)
      · refine ⟨x, ?_, ?_⟩
        · rw [pathCount_univ, div_le_iff₀ hd_pos]
          have hlo_R : ((Fintype.card V - 1 : ℕ) : ℝ) ≤
              ((d * (descendants G x).card : ℕ) : ℝ) := by exact_mod_cast hlo_nat
          rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one, Nat.cast_mul] at hlo_R
          linarith
        · rw [pathCount_univ, le_div_iff₀ hd_pos]
          have hhi_R : ((d * (descendants G x).card : ℕ) : ℝ) ≤
              ((Fintype.card V * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hhi_nat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hhi_R
          linarith
      · have hgt : Fintype.card V * (d - 1) < d * (descendants G x).card :=
          Nat.lt_of_not_ge hhi_nat
        have hcard_ge2 : 2 ≤ (descendants G x).card := by
          have hd2 : d ≤ 2 * (d - 1) := by omega
          have h1 : d ≤ Fintype.card V * (d - 1) :=
            hd2.trans (Nat.mul_le_mul_right (d - 1) hn)
          have h2 : d * 1 < d * (descendants G x).card := by omega
          exact Nat.lt_of_mul_lt_mul_left h2
        obtain ⟨y, hxy, hy_bound⟩ := exists_child_card_descendants_ge hG.isDAG hcard_ge2
        have hin_x : 1 ≤ inDegree G x := by
          obtain ⟨u, hux⟩ := hG.exists_parent_of_ne_root hxr
          exact Finset.one_le_card.mpr ⟨u, mem_parents.mpr hux⟩
        have hout_x : outDegree G x ≤ d - 1 := by
          have := hdeg x
          omega
        have hstep_nat : Fintype.card V - 1 ≤ d * (descendants G y).card := by
          have h1 : (Fintype.card V - 1) * (d - 1) ≤ d * ((descendants G x).card - 1) := by
            have hd1 : 1 ≤ d := by omega
            have hn1 : 1 ≤ Fintype.card V := by omega
            have hdx1 : 1 ≤ (descendants G x).card := by omega
            have hgt' : Fintype.card V * (d - 1) + 1 ≤ d * (descendants G x).card := hgt
            zify [hd1, hn1, hdx1] at hgt'
            zify [hd1, hn1, hdx1]
            linarith
          have h2 : d * ((descendants G x).card - 1) ≤ d * ((d - 1) * (descendants G y).card) :=
            Nat.mul_le_mul_left d (hy_bound.trans (Nat.mul_le_mul_right _ hout_x))
          have h3 : (d - 1) * (Fintype.card V - 1) ≤ (d - 1) * (d * (descendants G y).card) := by
            calc (d - 1) * (Fintype.card V - 1)
                = (Fintype.card V - 1) * (d - 1) := Nat.mul_comm _ _
              _ ≤ d * ((d - 1) * (descendants G y).card) := h1.trans h2
              _ = (d - 1) * (d * (descendants G y).card) := by ring
          exact Nat.le_of_mul_le_mul_left h3 (by omega)
        have hlt_card : (descendants G y).card < k := by
          rw [← hkx]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro z hz
            exact mem_descendants.mpr (Relation.ReflTransGen.head hxy (mem_descendants.mp hz))
          · intro hEq
            have hx_in : x ∈ descendants G y := hEq ▸ mem_descendants.mpr .refl
            exact hG.isDAG.irrefl x
              (Relation.TransGen.head'_iff.mpr ⟨y, hxy, mem_descendants.mp hx_in⟩)
        have hyr : y ≠ r := fun h => (hG.root_unique r).mpr rfl x (h ▸ hxy)
        exact ih (descendants G y).card hlt_card y rfl hyr hstep_nat
  have hr_card : (descendants G r).card = Fintype.card V := by
    rw [hG.descendants_root, Finset.card_univ]
  obtain ⟨c, hrc, hc_bound⟩ := exists_child_card_descendants_ge hG.isDAG (x := r) (by omega)
  have hout_r : outDegree G r ≤ d := by have := hdeg r; omega
  have hc_lo : Fintype.card V - 1 ≤ d * (descendants G c).card := by
    rw [hr_card] at hc_bound
    exact hc_bound.trans (Nat.mul_le_mul_right _ hout_r)
  have hcr : c ≠ r := fun h => (hG.root_unique r).mpr rfl r (h ▸ hrc)
  exact hstep (descendants G c).card c rfl hcr hc_lo

/-- **Literal Theorem `theorem:has-separator` (`main.tex:670-676`) whenever `|V| % d ≠ 1`**
(in particular whenever `d ∣ |V|`): every repaired even-separator is automatically a literal
even-separator because `d ∣ d * |D(v)|` rules out `d * |D(v)| = |V| - 1`. -/
theorem exists_evenSeparator_of_mod_ne_one [Fintype V] {G : Digraph V} {r : V} {d : ℕ}
    (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d) (hd : 2 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hmod : Fintype.card V % d ≠ 1) :
    ∃ v : V, IsEvenSeparator G d v := by
  obtain ⟨v, hlo, hhi⟩ := exists_repairedEvenSeparator hG hdeg hd hn
  refine ⟨v, ?_, hhi⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hd_pos] at hlo ⊢
  have hlo_nat : Fintype.card V - 1 ≤ pathCount G v Finset.univ * d := by
    have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ ((pathCount G v Finset.univ * d : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one, Nat.cast_mul]
      exact hlo
    exact_mod_cast h1
  have hne : pathCount G v Finset.univ * d ≠ Fintype.card V - 1 := by
    intro hEq
    have h1 : Fintype.card V = pathCount G v Finset.univ * d + 1 := by omega
    have h2 : Fintype.card V % d = 1 % d := by
      rw [h1, Nat.mul_add_mod_self_right]
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at h2
    exact hmod h2
  have hge_nat : Fintype.card V ≤ pathCount G v Finset.univ * d := by omega
  exact_mod_cast hge_nat

end SeparatorExistence

/-! ## Lemma `lem:exist-separator` (`main.tex:680-687`) -/

section ExistSeparator

variable {V : Type*}

/-- **Lemma `lem:exist-separator` (`main.tex:680-687`, literal version)**:
if `G` has a literal even-separator, then picking `v ∈ V` uniformly at random yields an
even-separator in `ancestors G v` with probability at least `1 / d`. -/
theorem lemma_exist_separator_of_exists [Fintype V] [Nonempty V] {G : Digraph V} {d : ℕ}
    (hd : 1 ≤ d) (hex : ∃ e : V, IsEvenSeparator G d e) :
    (1 : ℝ) / (d : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure
        {v : V | ∃ w ∈ ancestors G v, IsEvenSeparator G d w}).toReal := by
  classical
  obtain ⟨e, he⟩ := hex
  have hsub : descendants G e ⊆
      Finset.univ.filter (· ∈ {v : V | ∃ w ∈ ancestors G v, IsEvenSeparator G d w}) := by
    intro v hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, e, mem_ancestors.mpr (mem_descendants.mp hv), he⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcard_le : ((descendants G e).card : ℝ) ≤
      ((Finset.univ.filter (· ∈ {v : V | ∃ w ∈ ancestors G v, IsEvenSeparator G d w})).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hlo : (1 : ℝ) / (d : ℝ) ≤ ((descendants G e).card : ℝ) / (Fintype.card V : ℝ) := by
    have he1 := he.1
    rw [pathCount_univ] at he1
    rw [div_le_div_iff₀ hd_pos hn_pos]
    rw [div_le_iff₀ hd_pos] at he1
    linarith
  exact hlo.trans (div_le_div_of_nonneg_right hcard_le hn_pos.le)

/-- **Lemma `lem:exist-separator` (`main.tex:680-687`, unconditional repaired version)**:
for every finite degree-`d` rooted DAG `G` with `d ≥ 2, |V| ≥ 2`, choosing `v ∈ V` uniformly at
random puts a repaired even-separator in `ancestors G v` with probability at least
`(|V| - 1) / (d * |V|)`. -/
theorem lemma_exist_separator_repaired [Fintype V] [Nonempty V] {G : Digraph V} {r : V} {d : ℕ}
    (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d) (hd : 2 ≤ d) (hn : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure
        {v : V | ∃ w ∈ ancestors G v, IsRepairedEvenSeparator G d w}).toReal := by
  classical
  obtain ⟨e, he⟩ := exists_repairedEvenSeparator hG hdeg hd hn
  have hsub : descendants G e ⊆
      Finset.univ.filter (· ∈ {v : V | ∃ w ∈ ancestors G v, IsRepairedEvenSeparator G d w}) := by
    intro v hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, e, mem_ancestors.mpr (mem_descendants.mp hv), he⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcard_le : ((descendants G e).card : ℝ) ≤
      ((Finset.univ.filter
        (· ∈ {v : V | ∃ w ∈ ancestors G v, IsRepairedEvenSeparator G d w})).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hlo : ((Fintype.card V : ℝ) - 1) / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      ((descendants G e).card : ℝ) / (Fintype.card V : ℝ) := by
    have he1 := he.1
    rw [pathCount_univ] at he1
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    rw [div_le_iff₀ hd_pos] at he1
    nlinarith
  exact hlo.trans (div_le_div_of_nonneg_right hcard_le hn_pos.le)

/-- **Lemma `lem:exist-separator` (`main.tex:680-687`, literal bound when `|V| % d ≠ 1`)**. -/
theorem lemma_exist_separator_of_mod_ne_one [Fintype V] [Nonempty V] {G : Digraph V} {r : V} {d : ℕ}
    (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d) (hd : 2 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hmod : Fintype.card V % d ≠ 1) :
    (1 : ℝ) / (d : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure
        {v : V | ∃ w ∈ ancestors G v, IsEvenSeparator G d w}).toReal :=
  lemma_exist_separator_of_exists (by omega)
    (exists_evenSeparator_of_mod_ne_one hG hdeg hd hn hmod)

end ExistSeparator

/-! ## Algorithm 3 (`filter-separator`) and Lemma `lem:filter-separator` -/

section FilterSeparator

variable {V : Type}

/-- **Algorithm 3 (`alg:filter-separator`, `main.tex:722-757`)** in 2 parallel rounds:
1. Query all pairs in `S × S` (`|S|²` queries) to compute the minimal elements `L_min` of
   `{s ∈ S | isSmall s}` and the maximal elements `G_max` of `{s ∈ S | isLarge s}` (capped to
   length `c`; on any DAG where `S ⊆ Y` is covered by `≤ c` dipaths, antichains have size `≤ c`
   so the cap is inactive).
2. Query `path(u, g)` for `u ∈ Y, g ∈ G_cap` and `path(l, u)` for `l ∈ L_cap, u ∈ Y`
   (`≤ 2 c |Y|` queries), removing `⋃_{g ∈ G_cap} A(g) ∪ ⋃_{l ∈ L_cap} D(l)` from `Y`. -/
noncomputable def filterSeparatorAlg [DecidableEq V] (S : List V) (Y : Finset V) (c : ℕ)
    (isSmall isLarge : V → Bool) : ParQueryAlg (V × V) (Finset V) :=
  let pairs := S.flatMap fun a => S.map fun b => (a, b)
  (ParQueryAlg.queryBatch pairs).bind fun ans1 =>
    let hits1 := (pairs.zip ans1).filterMap fun p => if p.2 then some p.1 else none
    let Lmin := (S.dedup.filter fun l =>
      isSmall l && S.all fun b => decide (b = l ∨ !isSmall b ∨ (b, l) ∉ hits1)).take c
    let Gmax := (S.dedup.filter fun g =>
      isLarge g && S.all fun b => decide (b = g ∨ !isLarge b ∨ (g, b) ∉ hits1)).take c
    let Ylist := Y.toList
    let qG := Gmax.flatMap fun g => Ylist.map fun u => (u, g)
    let qL := Lmin.flatMap fun l => Ylist.map fun u => (l, u)
    (ParQueryAlg.queryBatch (qG ++ qL)).map fun ans2 =>
      let hits2 := ((qG ++ qL).zip ans2).filterMap fun p => if p.2 then some p.1 else none
      Y.filter fun u => Gmax.all (fun g => decide ((u, g) ∉ hits2)) &&
        Lmin.all (fun l => decide ((l, u) ∉ hits2))

theorem numQueries_filterSeparatorAlg_le [DecidableEq V] (oracle : V × V → Bool)
    (S : List V) (Y : Finset V) (c : ℕ) (isSmall isLarge : V → Bool) :
    ParQueryAlg.numQueries oracle (filterSeparatorAlg S Y c isSmall isLarge) ≤
      S.length * S.length + 2 * c * Y.card := by
  simp only [filterSeparatorAlg, ParQueryAlg.numQueries_bind, ParQueryAlg.numQueries_map,
    ParQueryAlg.numQueries_queryBatch, List.length_append, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]
  refine Nat.add_le_add_left ?_ _
  calc _ ≤ c * Y.card + c * Y.card :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (List.length_take_le _ _))
          (Nat.mul_le_mul_right _ (List.length_take_le _ _))
    _ = 2 * c * Y.card := by ring

theorem numRounds_filterSeparatorAlg [DecidableEq V] (oracle : V × V → Bool)
    (S : List V) (Y : Finset V) (c : ℕ) (isSmall isLarge : V → Bool) :
    ParQueryAlg.numRounds oracle (filterSeparatorAlg S Y c isSmall isLarge) = 2 := by
  simp [filterSeparatorAlg]

/-- Pigeonhole antichain bound: if `Y` is covered by `≤ c` `TransGen`-ordered lists `P`, then any
`Nodup` list `A` of elements in `Y` that are pairwise incomparable in `G` has length `≤ c`. -/
private theorem antichain_length_le_of_dipath_cover {G : Digraph V}
    {Y : Finset V} {P : Finset (List V)} {c : ℕ}
    (hPcard : P.card ≤ c)
    (hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y)
    (hPcov : ∀ x ∈ Y, ∃ p ∈ P, x ∈ p)
    {A : List V} (hAnodup : A.Nodup) (hAsub : ∀ x ∈ A, x ∈ Y)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Relation.ReflTransGen G.Adj x y) :
    A.length ≤ c := by
  classical
  have hcard : A.toFinset.card ≤ P.card := by
    have hmap : ∀ x ∈ A.toFinset, ∃ p ∈ P, x ∈ p := fun x hx =>
      hPcov x (hAsub x (List.mem_toFinset.mp hx))
    have hsub : A.toFinset ⊆ P.biUnion fun p => p.toFinset ∩ A.toFinset := by
      intro x hx
      obtain ⟨p, hpP, hxp⟩ := hmap x hx
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxp, hx⟩⟩
    have hle1 : ∀ p ∈ P, (p.toFinset ∩ A.toFinset).card ≤ 1 := by
      intro p hpP
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      by_contra hne
      obtain ⟨hxp, hxA⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyp, hyA⟩ := Finset.mem_inter.mp hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxp)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hyp)
      have hpw := (hPord p hpP).2.1
      rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact hanti _ (List.mem_toFinset.mp hxA) _ (List.mem_toFinset.mp hyA) hne
          (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).to_reflTransGen
      · exact hne rfl
      · exact hanti _ (List.mem_toFinset.mp hyA) _ (List.mem_toFinset.mp hxA) (Ne.symm hne)
          (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).to_reflTransGen
    calc A.toFinset.card
        ≤ (P.biUnion fun p => p.toFinset ∩ A.toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (p.toFinset ∩ A.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum hle1
      _ = P.card := by simp
  rw [List.toFinset_card_of_nodup hAnodup] at hcard
  exact hcard.trans hPcard

/-- Exact characterization of `eval (pairPathOracle G) (filterSeparatorAlg ...)` on a DAG whose
subset `Y` (containing `S`) is covered by `≤ c` directed paths. -/
theorem eval_filterSeparatorAlg_spec [Finite V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {Y : Finset V} {P : Finset (List V)} {c : ℕ}
    (hPcard : P.card ≤ c)
    (hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y)
    (hPcov : ∀ x ∈ Y, ∃ p ∈ P, x ∈ p)
    {S : List V} (hSY : ∀ x ∈ S, x ∈ Y)
    (isSmall isLarge : V → Bool) :
    let Y' := ParQueryAlg.eval (pairPathOracle G) (filterSeparatorAlg S Y c isSmall isLarge)
    Y' ⊆ Y ∧
    (∀ u ∈ Y',
      (∀ g ∈ S, isLarge g = true → ¬Relation.ReflTransGen G.Adj u g) ∧
      (∀ l ∈ S, isSmall l = true → ¬Relation.ReflTransGen G.Adj l u)) ∧
    (∀ u ∈ Y,
      (∀ g ∈ S, isLarge g = true → ¬Relation.ReflTransGen G.Adj u g) →
      (∀ l ∈ S, isSmall l = true → ¬Relation.ReflTransGen G.Adj l u) →
      u ∈ Y') := by
  classical
  simp only [filterSeparatorAlg, ParQueryAlg.eval_bind, ParQueryAlg.eval_map,
    ParQueryAlg.eval_queryBatch]
  set pairs := S.flatMap fun a => S.map fun b => (a, b)
  set hits1 := (pairs.zip (pairs.map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits1 : ∀ a b : V, (a, b) ∈ hits1 ↔ a ∈ S ∧ b ∈ S ∧ Relation.ReflTransGen G.Adj a b := by
    intro a b
    rw [mem_filterMap_zip_map_iff]
    simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, pairPathOracle_eq_pathQuery,
      pathQuery_eq_true]
    constructor
    · rintro ⟨⟨a', ha', b', hb', rfl, rfl⟩, hab⟩; exact ⟨ha', hb', hab⟩
    · rintro ⟨ha, hb, hab⟩; exact ⟨⟨a, ha, b, hb, rfl, rfl⟩, hab⟩
  set Lraw := S.dedup.filter fun l =>
    isSmall l && S.all fun b => decide (b = l ∨ !isSmall b ∨ (b, l) ∉ hits1)
  set Graw := S.dedup.filter fun g =>
    isLarge g && S.all fun b => decide (b = g ∨ !isLarge b ∨ (g, b) ∉ hits1)
  have hLraw_iff : ∀ l, l ∈ Lraw ↔ l ∈ S ∧ isSmall l = true ∧
      ∀ b ∈ S, b ≠ l → isSmall b = true → ¬Relation.ReflTransGen G.Adj b l := by
    intro l
    simp only [Lraw, List.mem_filter, List.mem_dedup, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', hhits1]
    constructor
    · rintro ⟨hlS, hsm, hall⟩
      refine ⟨hlS, hsm, fun b hbS hne hb_sm hbl => ?_⟩
      rcases hall b hbS with rfl | hb_false | hnot
      · exact hne rfl
      · rw [hb_false] at hb_sm; cases hb_sm
      · exact hnot ⟨hbS, hlS, hbl⟩
    · rintro ⟨hlS, hsm, hall⟩
      refine ⟨hlS, hsm, fun b hbS => ?_⟩
      by_cases hEq : b = l
      · exact Or.inl hEq
      · cases hb : isSmall b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr fun hc => hall b hbS hEq hb hc.2.2)
  have hGraw_iff : ∀ g, g ∈ Graw ↔ g ∈ S ∧ isLarge g = true ∧
      ∀ b ∈ S, b ≠ g → isLarge b = true → ¬Relation.ReflTransGen G.Adj g b := by
    intro g
    simp only [Graw, List.mem_filter, List.mem_dedup, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', hhits1]
    constructor
    · rintro ⟨hgS, hlg, hall⟩
      refine ⟨hgS, hlg, fun b hbS hne hb_lg hgb => ?_⟩
      rcases hall b hbS with rfl | hb_false | hnot
      · exact hne rfl
      · rw [hb_false] at hb_lg; cases hb_lg
      · exact hnot ⟨hgS, hbS, hgb⟩
    · rintro ⟨hgS, hlg, hall⟩
      refine ⟨hgS, hlg, fun b hbS => ?_⟩
      by_cases hEq : b = g
      · exact Or.inl hEq
      · cases hb : isLarge b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr fun hc => hall b hbS hEq hb hc.2.2)
  have hLlen : Lraw.length ≤ c :=
    antichain_length_le_of_dipath_cover hPcard hPord hPcov
      (List.Nodup.filter _ (List.nodup_dedup S))
      (fun x hx => hSY x (hLraw_iff x |>.mp hx).1)
      (fun x hx y hy hne => (hLraw_iff y |>.mp hy).2.2 x (hLraw_iff x |>.mp hx).1 hne
        (hLraw_iff x |>.mp hx).2.1)
  have hGlen : Graw.length ≤ c :=
    antichain_length_le_of_dipath_cover hPcard hPord hPcov
      (List.Nodup.filter _ (List.nodup_dedup S))
      (fun x hx => hSY x (hGraw_iff x |>.mp hx).1)
      (fun x hx y hy hne => (hGraw_iff x |>.mp hx).2.2 y (hGraw_iff y |>.mp hy).1 (Ne.symm hne)
        (hGraw_iff y |>.mp hy).2.1)
  have hLcap : Lraw.take c = Lraw := List.take_of_length_le hLlen
  have hGcap : Graw.take c = Graw := List.take_of_length_le hGlen
  set Lmin := Lraw.take c
  set Gmax := Graw.take c
  set Ylist := Y.toList
  set qG := Gmax.flatMap fun g => Ylist.map fun u => (u, g)
  set qL := Lmin.flatMap fun l => Ylist.map fun u => (l, u)
  set hits2 := ((qG ++ qL).zip ((qG ++ qL).map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits2_G : ∀ u ∈ Y, ∀ g ∈ Gmax, (u, g) ∈ hits2 ↔ Relation.ReflTransGen G.Adj u g := by
    intro u hu g hg
    rw [mem_filterMap_zip_map_iff]
    simp only [pairPathOracle_eq_pathQuery, pathQuery_eq_true, List.mem_append, qG,
      List.mem_flatMap, List.mem_map, Prod.mk.injEq, Ylist, Finset.mem_toList]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl ⟨g, hg, u, hu, rfl, rfl⟩, h⟩⟩
  have hhits2_L : ∀ u ∈ Y, ∀ l ∈ Lmin, (l, u) ∈ hits2 ↔ Relation.ReflTransGen G.Adj l u := by
    intro u hu l hl
    rw [mem_filterMap_zip_map_iff]
    simp only [pairPathOracle_eq_pathQuery, pathQuery_eq_true, List.mem_append, qL,
      List.mem_flatMap, List.mem_map, Prod.mk.injEq, Ylist, Finset.mem_toList]
    exact ⟨fun h => h.2, fun h => ⟨Or.inr ⟨l, hl, u, hu, rfl, rfl⟩, h⟩⟩
  refine ⟨Finset.filter_subset _ Y, ?_, ?_⟩
  · intro u hu'
    obtain ⟨huY, hcond⟩ := Finset.mem_filter.mp hu'
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hnoG, hnoL⟩
    constructor
    · intro g hgS hlg hug
      set Sg : Finset V := S.toFinset.filter fun b =>
        isLarge b = true ∧ Relation.ReflTransGen G.Adj g b
      have hSg_ne : Sg.Nonempty :=
        ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hgS, hlg, .refl⟩⟩
      obtain ⟨g', hg'_mem, hg'_max⟩ := hDAG.exists_maximal_in_finset hSg_ne
      obtain ⟨hg'S, hg'_lg, hgg'⟩ := Finset.mem_filter.mp hg'_mem
      have hg'_Gmax : g' ∈ Gmax := by
        rw [show Gmax = Graw from hGcap, hGraw_iff]
        refine ⟨List.mem_toFinset.mp hg'S, hg'_lg, fun b hbS hne hblg hg'b => ?_⟩
        exact hg'_max b (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hbS, hblg, hgg'.trans hg'b⟩) hne hg'b
      exact hnoG g' hg'_Gmax ((hhits2_G u huY g' hg'_Gmax).mpr (hug.trans hgg'))
    · intro l hlS hsm hlu
      set Sl : Finset V := S.toFinset.filter fun b =>
        isSmall b = true ∧ Relation.ReflTransGen G.Adj b l
      have hSl_ne : Sl.Nonempty :=
        ⟨l, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hlS, hsm, .refl⟩⟩
      obtain ⟨l', hl'_mem, hl'_min⟩ := hDAG.exists_minimal_in_finset hSl_ne
      obtain ⟨hl'S, hl'_sm, hl'l⟩ := Finset.mem_filter.mp hl'_mem
      have hl'_Lmin : l' ∈ Lmin := by
        rw [show Lmin = Lraw from hLcap, hLraw_iff]
        refine ⟨List.mem_toFinset.mp hl'S, hl'_sm, fun b hbS hne hbsm hbl' => ?_⟩
        exact hl'_min b (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hbS, hbsm, hbl'.trans hl'l⟩) hne hbl'
      exact hnoL l' hl'_Lmin ((hhits2_L u huY l' hl'_Lmin).mpr (hl'l.trans hlu))
  · intro u huY hnoG hnoL
    refine Finset.mem_filter.mpr ⟨huY, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun g hg => ?_, fun l hl => ?_⟩
    · rw [hhits2_G u huY g hg]
      have hg' : g ∈ Graw := hGcap ▸ hg
      exact hnoG g (hGraw_iff g |>.mp hg').1 (hGraw_iff g |>.mp hg').2.1
    · rw [hhits2_L u huY l hl]
      have hl' : l ∈ Lraw := hLcap ▸ hl
      exact hnoL l (hLraw_iff l |>.mp hl').1 (hLraw_iff l |>.mp hl').2.1

/-- Deterministic size bound for `filterSeparatorAlg` under `2 s`-scattering of `S` on every
covering path `p ∈ P` and dichotomy `∀ x ∈ S, isSmall x ∨ isLarge x`: `|Y'| ≤ c * (2 * s + 1)`. -/
theorem filterSeparator_card_le [Finite V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {Y : Finset V} {P : Finset (List V)} {c m s : ℕ}
    (hPcard : P.card ≤ c)
    (hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y)
    (hPcov : ∀ x ∈ Y, ∃ p ∈ P, x ∈ p)
    {S : List V} (hSY : ∀ x ∈ S, x ∈ Y)
    {S₀ : Fin m → V} (hS₀ : ∀ j : Fin m, S₀ j ∈ S)
    (hscat : ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S₀ j ≠ p[i]) →
      b - a < 2 * s)
    {isSmall isLarge : V → Bool}
    (hdich : ∀ x ∈ S, isSmall x = true ∨ isLarge x = true) :
    (ParQueryAlg.eval (pairPathOracle G) (filterSeparatorAlg S Y c isSmall isLarge)).card ≤
      c * (2 * s + 1) := by
  classical
  set Y' := ParQueryAlg.eval (pairPathOracle G) (filterSeparatorAlg S Y c isSmall isLarge)
  obtain ⟨hY'sub, hY'prop, -⟩ := eval_filterSeparatorAlg_spec hDAG hPcard hPord hPcov hSY
    isSmall isLarge
  have hsub : Y' ⊆ P.biUnion fun p => p.toFinset ∩ Y' := by
    intro x hx
    obtain ⟨p, hpP, hxp⟩ := hPcov x (hY'sub hx)
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxp, hx⟩⟩
  have hpath_le : ∀ p ∈ P, (p.toFinset ∩ Y').card ≤ 2 * s + 1 := by
    intro p hpP
    obtain ⟨-, hpw, -⟩ := hPord p hpP
    set I : Finset (Fin p.length) := Finset.univ.filter fun i : Fin p.length => p[i] ∈ Y'
    have himg : p.toFinset ∩ Y' ⊆ I.image fun i : Fin p.length => p[i] := by
      intro x hx
      obtain ⟨hxp, hxY'⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxp)
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY'⟩, rfl⟩
    have hcard_le : (p.toFinset ∩ Y').card ≤ I.card :=
      (Finset.card_le_card himg).trans Finset.card_image_le
    by_cases hI : I.Nonempty
    · let imin : Fin p.length := I.min' hI
      let imax : Fin p.length := I.max' hI
      have himin_Y' : p[imin] ∈ Y' := (Finset.mem_filter.mp (Finset.min'_mem I hI)).2
      have himax_Y' : p[imax] ∈ Y' := (Finset.mem_filter.mp (Finset.max'_mem I hI)).2
      have hle_mm : imin.1 ≤ imax.1 := Finset.min'_le I imax (Finset.max'_mem I hI)
      have hI_le : I.card ≤ imax.1 - imin.1 + 1 := by
        have hinj : I.card ≤ (Finset.range (imax.1 - imin.1 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin p.length => i.1 - imin.1) ?_ ?_
          · intro i hi
            have h1 : imin.1 ≤ i.1 := Finset.min'_le I i (Finset.mem_coe.mp hi)
            have h2 : i.1 ≤ imax.1 := Finset.le_max' I i (Finset.mem_coe.mp hi)
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
          · intro i₁ hi₁ i₂ hi₂ hEq
            have h1 : imin.1 ≤ i₁.1 := Finset.min'_le I i₁ (Finset.mem_coe.mp hi₁)
            have h2 : imin.1 ≤ i₂.1 := Finset.min'_le I i₂ (Finset.mem_coe.mp hi₂)
            have hEq' : i₁.1 - imin.1 = i₂.1 - imin.1 := hEq
            exact Fin.ext (by omega)
        simpa using hinj
      by_cases hgap : imin.1 + 1 ≤ imax.1
      · have hmiss : ∀ (i : ℕ) (hi : i < p.length), imin.1 + 1 ≤ i → i < imax.1 →
            ∀ j : Fin m, S₀ j ≠ p[i] := by
          intro i hi h1 h2 j hSj
          have hpi_S : p[i] ∈ S := hSj ▸ hS₀ j
          rcases hdich p[i] hpi_S with hsm | hlg
          · have htr : Relation.TransGen G.Adj p[i] p[imax] :=
              List.pairwise_iff_getElem.mp hpw i imax.1 hi imax.2 h2
            exact (hY'prop p[imax] himax_Y').2 p[i] hpi_S hsm htr.to_reflTransGen
          · have htr : Relation.TransGen G.Adj p[imin] p[i] :=
              List.pairwise_iff_getElem.mp hpw imin.1 i imin.2 hi (by omega)
            exact (hY'prop p[imin] himin_Y').1 p[i] hpi_S hlg htr.to_reflTransGen
        have hlt2s : imax.1 - (imin.1 + 1) < 2 * s :=
          hscat p hpP (imin.1 + 1) imax.1 hgap imax.2.le hmiss
        omega
      · omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty] at hcard_le
      omega
  calc Y'.card ≤ (P.biUnion fun p => p.toFinset ∩ Y').card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (p.toFinset ∩ Y').card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, (2 * s + 1) := Finset.sum_le_sum hpath_le
    _ = P.card * (2 * s + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ c * (2 * s + 1) := Nat.mul_le_mul_right _ hPcard

/-- Arithmetic bridge: for `d ≥ 1` and `|V| ≥ 2 (d + 1)`, every repaired even-separator `e`
satisfies the lower bound required by `eq1a_hoeffding`. -/
theorem repairedEvenSeparator_ge_eq1a [Fintype V] {G : Digraph V} {d : ℕ} {e : V}
    (hd : 1 ≤ d) (hn : 2 * (d + 1) ≤ Fintype.card V) (he : IsRepairedEvenSeparator G d e) :
    (Fintype.card V : ℝ) * (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
      (pathCount G e Finset.univ : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hn' : 2 * ((d : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have h1 : (Fintype.card V : ℝ) * (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
      ((Fintype.card V : ℝ) - 1) / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd_pos]
    nlinarith
  exact h1.trans he.1

/-- Monotonicity of `pathCount G · Finset.univ` along directed reachability: if `x` reaches `y`,
then `pathCount G y Finset.univ ≤ pathCount G x Finset.univ`. -/
theorem pathCount_univ_anti_of_reach [Fintype V] {G : Digraph V} {x y : V}
    (hxy : Relation.ReflTransGen G.Adj x y) :
    pathCount G y Finset.univ ≤ pathCount G x Finset.univ := by
  rw [pathCount_univ, pathCount_univ]
  refine Finset.card_le_card fun z hz => ?_
  exact mem_descendants.mpr (hxy.trans (mem_descendants.mp hz))

/-- Helper: integer threshold comparisons match the real thresholds `K / (d + 1)` and
`K d / (d + 1)` exactly. -/
theorem count_lt_div_iff {cnt K d : ℕ} :
    ((cnt : ℝ) < (K : ℝ) / ((d : ℝ) + 1)) ↔ cnt * (d + 1) < K := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hd1]
  exact_mod_cast Iff.rfl

theorem div_lt_count_iff {cnt K d : ℕ} :
    ((K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) < (cnt : ℝ)) ↔ K * d < cnt * (d + 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hd1]
  exact_mod_cast Iff.rfl

/-- **Lemma `lem:filter-separator` (`main.tex:762-768, 1198-1231`)**:
on a rooted DAG `G = (V, E)` with root `r`, vertex `v`, at most `c` paths from `r` to `v`,
`Y = ancestors G v`, random sample `S₀ ∼ sampleFinset Y hY m` (`S = (r :: v :: S₀).dedup`), and
independent degree estimates `X₁ : V → Fin K → V`, with probability at least
`1 - ((m + 2) + 1) / |V|²` (matching `1 - (|S| + 1) / |V|²`), the returned set `Y'` preserves
every repaired even-separator `e ∈ Y`, and whenever every `s ∈ S` lies outside
`[K / (d + 1), K d / (d + 1)]`, `|Y'| ≤ c * (2 * s + 1) = O(c |Y| log |V| / √|V|)`. -/
theorem lemma_filter_separator [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} {r v : V}
    (hG : IsRootedDAG G r) {c d m K : ℕ}
    (hd : 1 ≤ d) (hn : 2 * (d + 1) ≤ Fintype.card V) (hc : c ≤ Fintype.card V)
    (hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ))
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ))
    (hbp : HasBoundedRootPaths G v c)
    {e : V} (heY : e ∈ ancestors G v) (heSep : IsRepairedEvenSeparator G d e) :
    let Y := ancestors G v
    have hYne : Y.Nonempty := ⟨v, mem_ancestors.mpr .refl⟩
    let s := max 1 ⌈(Y.card : ℝ) * Real.log (Fintype.card V : ℝ) /
      Real.sqrt (Fintype.card V : ℝ)⌉₊
    let μ : PMF ((Fin m → V) × (V → Fin K → V)) :=
      (sampleFinset Y hYne m).bind fun S₀ =>
        (Cslib.Probability.PMF.pi fun _ : V =>
          sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).map fun X₁ => (S₀, X₁)
    1 - (((m + 2 : ℕ) : ℝ) + 1) / ((Fintype.card V : ℝ) ^ 2) ≤
      (μ.toOuterMeasure {ω : (Fin m → V) × (V → Fin K → V) |
        let S := (r :: v :: (List.finRange m).map ω.1).dedup
        let isSmall : V → Bool := fun x => decide (sampleCount G x (ω.2 x) * (d + 1) < K)
        let isLarge : V → Bool := fun x => decide (K * d < sampleCount G x (ω.2 x) * (d + 1))
        let Y' := ParQueryAlg.eval (pairPathOracle G) (filterSeparatorAlg S Y c isSmall isLarge)
        e ∈ Y' ∧ ((∀ x ∈ S, isSmall x = true ∨ isLarge x = true) →
          Y'.card ≤ c * (2 * s + 1))}).toReal := by
  classical
  intro Y hYne s μ
  have hn2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨P, hPcard, hP, hPcov⟩ := exists_dipath_cover_of_boundedRootPaths hG.isDAG hbp
  have hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y :=
    fun p hp => ⟨(hP p hp).1, pairwise_transGen_of_isChain (hP p hp).2.1, (hP p hp).2.2⟩
  let badS : Set (Fin m → V) :=
    {S₀ : Fin m → V | ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S₀ j ≠ p[i]) →
      b - a < 2 * s}ᶜ
  let goodEv : Set ((Fin m → V) × (V → Fin K → V)) :=
    {ω | let S := (r :: v :: (List.finRange m).map ω.1).dedup
      let isSmall : V → Bool := fun x => decide (sampleCount G x (ω.2 x) * (d + 1) < K)
      let isLarge : V → Bool := fun x => decide (K * d < sampleCount G x (ω.2 x) * (d + 1))
      let Y' := ParQueryAlg.eval (pairPathOracle G) (filterSeparatorAlg S Y c isSmall isLarge)
      e ∈ Y' ∧ ((∀ x ∈ S, isSmall x = true ∨ isLarge x = true) → Y'.card ≤ c * (2 * s + 1))}
  have hbadS_le : (sampleFinset Y hYne m).toOuterMeasure badS ≤
      ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2)) := by
    have hscat := lemma_elements_scattered hYne hn2 hPcard hc
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩) hm
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (sampleFinset Y hYne m) badSᶜ
    rw [compl_compl] at hadd
    have hfail : ((sampleFinset Y hYne m).toOuterMeasure badS).toReal ≤
        1 / ((Fintype.card V : ℝ) ^ 2) := by
      linarith
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hfail
  let μX : PMF (V → Fin K → V) :=
    Cslib.Probability.PMF.pi fun _ : V =>
      sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K
  have hstep : ∀ S₀ ∈ (sampleFinset Y hYne m).support, S₀ ∉ badS →
      (μX.map fun X₁ => (S₀, X₁)).toOuterMeasure goodEvᶜ ≤
        ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := by
    intro S₀ hS₀_supp hS₀_good
    have hS₀_Y : ∀ j : Fin m, S₀ j ∈ Y := (mem_support_sampleFinset_iff hYne S₀).mp hS₀_supp
    have hscat_S₀ : ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
        (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S₀ j ≠ p[i]) →
        b - a < 2 * s := by
      simpa [badS] using hS₀_good
    set S := (r :: v :: (List.finRange m).map S₀).dedup
    have hSY : ∀ x ∈ S, x ∈ Y := by
      intro x hx
      rw [List.mem_dedup, List.mem_cons, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨j, -, rfl⟩
      · exact mem_ancestors.mpr (hG.reachable_from_root v)
      · exact mem_ancestors.mpr .refl
      · exact hS₀_Y j
    have hS₀_in_S : ∀ j : Fin m, S₀ j ∈ S := fun j =>
      List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (List.mem_finRange j))))
    have hS_len : S.toFinset.card ≤ m + 2 := by
      calc S.toFinset.card ≤ S.length := List.toFinset_card_le S
        _ ≤ (r :: v :: (List.finRange m).map S₀).length :=
          List.Sublist.length_le (List.dedup_sublist _)
        _ = m + 2 := by simp
    let badX : V → Set (V → Fin K → V) := fun x =>
      {X₁ | (Relation.ReflTransGen G.Adj x e ∧ sampleCount G x (X₁ x) * (d + 1) < K) ∨
        (Relation.ReflTransGen G.Adj e x ∧ K * d < sampleCount G x (X₁ x) * (d + 1))}
    have hsub : ((fun X₁ => (S₀, X₁)) ⁻¹' goodEvᶜ) ⊆ ⋃ x ∈ S.toFinset, badX x := by
      intro X₁ hfail
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hfail
      simp only [goodEv, Set.mem_ofPred_eq]
      let isSmall : V → Bool := fun x => decide (sampleCount G x (X₁ x) * (d + 1) < K)
      let isLarge : V → Bool := fun x => decide (K * d < sampleCount G x (X₁ x) * (d + 1))
      refine ⟨?_, fun hdich => ?_⟩
      · obtain ⟨-, -, hmem⟩ := eval_filterSeparatorAlg_spec hG.isDAG hPcard hPord hPcov hSY
          isSmall isLarge
        refine hmem e heY (fun g hgS hlg heg => ?_) (fun l hlS hsm hle => ?_)
        · exact hnot g (List.mem_toFinset.mpr hgS) (Or.inr ⟨heg, of_decide_eq_true hlg⟩)
        · exact hnot l (List.mem_toFinset.mpr hlS) (Or.inl ⟨hle, of_decide_eq_true hsm⟩)
      · exact filterSeparator_card_le hG.isDAG hPcard hPord hPcov hSY hS₀_in_S hscat_S₀ hdich
    have hper_x : ∀ x ∈ S.toFinset, (μX.toOuterMeasure (badX x)).toReal ≤
        1 / ((Fintype.card V : ℝ) ^ 2) := by
      intro x _
      let E₁ : Set (V → Fin K → V) :=
        {X₁ | Relation.ReflTransGen G.Adj x e ∧ sampleCount G x (X₁ x) * (d + 1) < K}
      let E₂ : Set (V → Fin K → V) :=
        {X₁ | Relation.ReflTransGen G.Adj e x ∧ K * d < sampleCount G x (X₁ x) * (d + 1)}
      have hbad_eq : badX x = E₁ ∪ E₂ := rfl
      have hE₁ : (μX.toOuterMeasure E₁).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
        by_cases hxe : Relation.ReflTransGen G.Adj x e
        · have hpre : E₁ = (fun X₁ : V → Fin K → V => X₁ x) ⁻¹'
              {X : Fin K → V | (sampleCount G x X : ℝ) < (K : ℝ) / ((d : ℝ) + 1)} := by
            ext X₁
            simp only [E₁, Set.mem_ofPred_eq, Set.mem_preimage, hxe, true_and, count_lt_div_iff]
          rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
          have hxe_R : (pathCount G e Finset.univ : ℝ) ≤ (pathCount G x Finset.univ : ℝ) := by
            exact_mod_cast pathCount_univ_anti_of_reach hxe
          exact eq1a_hoeffding G x hd hn2 hK
            ((repairedEvenSeparator_ge_eq1a hd hn heSep).trans hxe_R)
        · have hemp : E₁ = ∅ := by ext X₁; simp [E₁, hxe]
          rw [hemp]
          simp
      have hE₂ : (μX.toOuterMeasure E₂).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
        by_cases hex : Relation.ReflTransGen G.Adj e x
        · have hpre : E₂ = (fun X₁ : V → Fin K → V => X₁ x) ⁻¹'
              {X : Fin K → V | (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) < (sampleCount G x X : ℝ)} := by
            ext X₁
            simp only [E₂, Set.mem_ofPred_eq, Set.mem_preimage, hex, true_and, div_lt_count_iff]
          rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
          have hex_R : (pathCount G x Finset.univ : ℝ) ≤ (pathCount G e Finset.univ : ℝ) := by
            exact_mod_cast pathCount_univ_anti_of_reach hex
          exact eq1b_hoeffding G x hd hn2 hK (hex_R.trans heSep.2)
        · have hemp : E₂ = ∅ := by ext X₁; simp [E₂, hex]
          rw [hemp]
          simp
      have hunion : (μX.toOuterMeasure (E₁ ∪ E₂)).toReal ≤
          (μX.toOuterMeasure E₁).toReal + (μX.toOuterMeasure E₂).toReal := by
        rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
            Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
          (MeasureTheory.measure_union_le E₁ E₂)
      have hhalf : 1 / (2 * (Fintype.card V : ℝ) ^ 2) + 1 / (2 * (Fintype.card V : ℝ) ^ 2) =
          1 / ((Fintype.card V : ℝ) ^ 2) := by ring
      rw [hbad_eq]
      linarith
    rw [PMF.toOuterMeasure_map_apply]
    have hfail_real : (μX.toOuterMeasure ((fun X₁ => (S₀, X₁)) ⁻¹' goodEvᶜ)).toReal ≤
        ((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2) := by
      have h1 : (μX.toOuterMeasure ((fun X₁ => (S₀, X₁)) ⁻¹' goodEvᶜ)).toReal ≤
          (μX.toOuterMeasure (⋃ x ∈ S.toFinset, badX x)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono (μ := μX.toOuterMeasure) hsub)
      have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μX S.toFinset badX
      have h3 : ∑ x ∈ S.toFinset, (μX.toOuterMeasure (badX x)).toReal ≤
          ∑ _x ∈ S.toFinset, (1 / ((Fintype.card V : ℝ) ^ 2)) := Finset.sum_le_sum hper_x
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      have h4 : (S.toFinset.card : ℝ) * (1 / ((Fintype.card V : ℝ) ^ 2)) ≤
          ((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hS_len) (by positivity)
      exact h1.trans (h2.trans (h3.trans h4))
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hfail_real
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (sampleFinset Y hYne m)
    (fun S₀ => μX.map fun X₁ => (S₀, X₁)) badS goodEvᶜ
    (ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2))) hstep
  have hcompl_enn : μ.toOuterMeasure goodEvᶜ ≤
      ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) / ((Fintype.card V : ℝ) ^ 2)) := by
    calc μ.toOuterMeasure goodEvᶜ
        ≤ (sampleFinset Y hYne m).toOuterMeasure badS +
            ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := hbind
      _ ≤ ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2)) +
            ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := by gcongr
      _ = ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2) +
            ((m + 2 : ℕ) : ℝ) / ((Fintype.card V : ℝ) ^ 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) / ((Fintype.card V : ℝ) ^ 2)) := by
          congr 1; ring
  have hcompl_real : (μ.toOuterMeasure goodEvᶜ).toReal ≤
      (((m + 2 : ℕ) : ℝ) + 1) / ((Fintype.card V : ℝ) ^ 2) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_enn).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ goodEv
  linarith

end FilterSeparator

end Papers.arxiv_2208_04216
