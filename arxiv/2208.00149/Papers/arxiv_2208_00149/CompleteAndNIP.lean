module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Albin Mathew, Germina K A,
   Thomas Zaslavsky, "Vector Valued Switching in Signed Graphs", arXiv:2208.00149,
   https://arxiv.org/abs/2208.00149. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_00149.Defs
public import Papers.arxiv_2208_00149.NIP
import Papers.arxiv_2208_00149.Bounds
import Papers.arxiv_2208_00149.Switching

/-!
# Complete Graphs, Antibalanced Signed Graphs, and NIP Sets

This module formalizes the results on unbalanced signed complete graphs, negation of signed
graphs, antibalanced signed complete graphs via negative inner product (NIP) sets, and
non-invariance of balancing dimension and cycle signs under higher-dimensional switching from
Section 3.2 of Shahul Hameed K, Albin Mathew, Germina K A, and Thomas Zaslavsky,
*Vector Valued Switching in Signed Graphs* (`arXiv:2208.00149`), under standard Lean axioms.

## Main declarations

* **Unbalanced complete signed graphs**: `exists_negTriangle_of_unbalanced_complete`,
  `bdim_ge_three_of_unbalanced_complete`, `completeOneNeg`, `ex_knone`.
* **All-negative complete graphs**: `ex_lem3`.
* **Negation of signed graphs**: `ex_neg_bipartite`, `P3Graph`, `ex_neg_tree_sbdim`,
  `ex_neg_odd_cycle`.
* **Antibalanced complete signed graphs via NIP sets**: `thm8`, `thm8_sbdim_allNeg`.
* **Higher-dimensional switching non-invariance**: `negK5`, `knswMu`, `knswZeta`, `ex_knsw`,
  `negC4`, `conclusion1_bdim_not_k_switching_invariant`, `ex_knsw_changes_cycle_sign`,
  `conclusion2_k_switching_changes_cycle_sign`.
-/

public section

namespace Papers.arxiv_2208_00149

open SimpleGraph
open SimpleGraph.SignedGraph

/-! ### 1. Unbalanced Signed Complete Graphs -/

section UnbalancedComplete

/-- Every unbalanced signed complete graph contains a negative triangle. -/
theorem exists_negTriangle_of_unbalanced_complete {V : Type*} (S : SignedGraph V)
    (hK : S.ground = ⊤) (hunb : ¬ IsBalanced S) :
    ∃ (a b c : V) (hab : S.ground.Adj a b) (hbc : S.ground.Adj b c)
      (hca : S.ground.Adj c a),
      S.edgeSign hab * S.edgeSign hbc * S.edgeSign hca = -1 := by
  classical
  have hne : Nonempty V := by
    by_contra hempty
    apply hunb
    rw [isBalanced_def]
    intro v _ _
    exact (hempty ⟨v⟩).elim
  obtain ⟨v₀⟩ := hne
  let η : V → ℤˣ := fun v ↦ if h : S.ground.Adj v₀ v then S.edgeSign h else 1
  have hη₀ : η v₀ = 1 := by
    simp [η]
  have hnotAllPos : ¬ IsAllPos (S.switchBy η) := by
    intro hall
    apply hunb
    exact (thm1_isBalanced_iff S).mpr ⟨η, (isAllPos_def _).mp hall⟩
  rw [isAllPos_iff] at hnotAllPos
  push Not at hnotAllPos
  obtain ⟨a, b, hab, hne1⟩ := hnotAllPos
  have hneg : (S.switchBy η).edgeSign hab = -1 := by
    rcases Int.units_eq_one_or ((S.switchBy η).edgeSign hab) with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  have hstar : ∀ {v : V} (hv : S.ground.Adj v₀ v), (S.switchBy η).edgeSign hv = 1 := by
    intro v hv
    rw [S.edgeSign_switchBy η hv, hη₀, one_mul]
    simp only [η, hv, ↓reduceDIte, Int.units_mul_self]
  have ha : a ≠ v₀ := by
    rintro rfl
    exact absurd (hstar hab) hne1
  have hb : b ≠ v₀ := by
    rintro rfl
    have h1 : (S.switchBy η).edgeSign hab = 1 := by
      rw [← SignedGraph.edgeSign_symm]
      exact hstar hab.symm
    exact absurd h1 hne1
  have hva : S.ground.Adj v₀ a := by
    rw [hK]
    exact ha.symm
  have hbv : S.ground.Adj b v₀ := by
    rw [hK]
    exact hb
  refine ⟨v₀, a, b, hva, hab, hbv, ?_⟩
  have hηa : η a = S.edgeSign hva := by
    simp [η, hva]
  have hηb : η b = S.edgeSign hbv := by
    have hvb : S.ground.Adj v₀ b := hbv.symm
    simp only [η, hvb, ↓reduceDIte]
    exact S.edgeSign_symm hbv
  calc
    S.edgeSign hva * S.edgeSign hab * S.edgeSign hbv
        = η a * S.edgeSign hab * η b := by rw [hηa, hηb]
    _ = (S.switchBy η).edgeSign hab := (S.edgeSign_switchBy η hab).symm
    _ = -1 := hneg

/-- Every finite unbalanced signed complete graph has balancing dimension at least `3`. -/
theorem bdim_ge_three_of_unbalanced_complete {V : Type*} [Finite V] (S : SignedGraph V)
    (hK : S.ground = ⊤) (hunb : ¬ IsBalanced S) :
    3 ≤ bdim S := by
  obtain ⟨_, _, _, hab, hbc, hca, hneg⟩ :=
    exists_negTriangle_of_unbalanced_complete S hK hunb
  exact negtriangle hab hbc hca hneg

end UnbalancedComplete

/-! ### 2. Complete Signed Graph with a Single Negative Edge -/

section CompleteOneNeg

/-- The signed complete graph on `n ≥ 3` vertices whose unique negative edge joins vertices `0`
and `n - 1`. -/
def completeOneNeg (n : ℕ) (hn : 3 ≤ n) : SignedGraph (Fin n) where
  ground := ⊤
  sign e := if e.1 = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) then -1 else 1

theorem completeOneNeg_def (n : ℕ) (hn : 3 ≤ n) :
    completeOneNeg n hn =
      ⟨⊤, fun e ↦ if e.1 = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) then -1 else 1⟩ := by
  rfl

@[simp]
theorem ground_completeOneNeg (n : ℕ) (hn : 3 ≤ n) :
    (completeOneNeg n hn).ground = ⊤ := by
  rfl

theorem edgeSign_completeOneNeg (n : ℕ) (hn : 3 ≤ n) {u v : Fin n}
    (h : (completeOneNeg n hn).ground.Adj u v) :
    (completeOneNeg n hn).edgeSign h =
      if s(u, v) = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) then -1 else 1 := by
  rfl

/-- The explicit `3`-positive switching function for `completeOneNeg n hn`: vertex `0` maps to
`(-1, 1, 1)`, vertex `n - 1` maps to `(1, 1, -1)`, and all other vertices map to `(1, 1, 1)`. -/
def knoneZeta (n : ℕ) : Fin n → Fin 3 → ℤ :=
  fun v ↦
    if v.val = 0 then ![-1, 1, 1]
    else if v.val = n - 1 then ![1, 1, -1]
    else ![1, 1, 1]

theorem knoneZeta_def (n : ℕ) :
    knoneZeta n = fun v ↦
      if v.val = 0 then ![-1, 1, 1]
      else if v.val = n - 1 then ![1, 1, -1]
      else ![1, 1, 1] := by
  rfl

@[simp]
theorem knoneZeta_apply (n : ℕ) (v : Fin n) :
    knoneZeta n v =
      if v.val = 0 then ![-1, 1, 1]
      else if v.val = n - 1 then ![1, 1, -1]
      else ![1, 1, 1] := by
  rfl

private theorem isOmegaVec_knoneZeta (n : ℕ) (v : Fin n) : IsOmegaVec (knoneZeta n v) := by
  rw [knoneZeta_apply]
  split_ifs <;>
    · rw [isOmegaVec_def]
      intro i
      fin_cases i <;> decide

private theorem dotProd_knone_vecs :
    dotProd ![-1, 1, 1] ![1, 1, -1] = -1 ∧
    dotProd ![1, 1, -1] ![-1, 1, 1] = -1 ∧
    dotProd ![-1, 1, 1] ![1, 1, 1] = 1 ∧
    dotProd ![1, 1, 1] ![-1, 1, 1] = 1 ∧
    dotProd ![1, 1, -1] ![1, 1, 1] = 1 ∧
    dotProd ![1, 1, 1] ![1, 1, -1] = 1 ∧
    dotProd ![1, 1, 1] ![1, 1, 1] = 3 := by
  simp only [dotProd_def, Fin.sum_univ_three]
  decide

private theorem isKPositive_knoneZeta (n : ℕ) (hn : 3 ≤ n) :
    IsKPositive (completeOneNeg n hn) 3 (knoneZeta n) := by
  rw [isKPositive_iff]
  refine ⟨isOmegaVec_knoneZeta n, fun u v huv ↦ ?_⟩
  have hne : u ≠ v := huv
  have hne_val : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  have hn1 : n - 1 ≠ 0 := by omega
  rw [edgeSign_completeOneNeg]
  have hvecs := dotProd_knone_vecs
  by_cases hu0 : u.val = 0
  · have hζu : knoneZeta n u = ![-1, 1, 1] := by
      simp [knoneZeta_apply, hu0]
    by_cases hvlast : v.val = n - 1
    · have hpair : s(u, v) = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
        have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hv : v = ⟨n - 1, by omega⟩ := Fin.ext hvlast
        simp [hu, hv]
      have hζv : knoneZeta n v = ![1, 1, -1] := by
        simp [knoneZeta_apply, hvlast, hn1]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpair h), hζu, hζv, hvecs.1]
      decide
    · have hpair : s(u, v) ≠ s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvlast (congrArg Fin.val h2)
        · have : u.val = n - 1 := congrArg Fin.val h1
          omega
      have hv0 : v.val ≠ 0 := by omega
      have hζv : knoneZeta n v = ![1, 1, 1] := by
        simp [knoneZeta_apply, hv0, hvlast]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpair), hζu, hζv, hvecs.2.2.1]
      decide
  · by_cases hulast : u.val = n - 1
    · have hζu : knoneZeta n u = ![1, 1, -1] := by
        simp [knoneZeta_apply, hulast, hn1]
      by_cases hv0 : v.val = 0
      · have hpair : s(u, v) = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
          rw [Sym2.eq_swap]
          congr 1
          · exact Fin.ext hv0
          · exact Fin.ext hulast
        have hζv : knoneZeta n v = ![-1, 1, 1] := by
          simp [knoneZeta_apply, hv0]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpair h), hζu, hζv, hvecs.2.1]
        decide
      · have hpair : s(u, v) ≠ s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu0 (congrArg Fin.val h1)
          · exact hv0 (congrArg Fin.val h2)
        have hvlast : v.val ≠ n - 1 := by omega
        have hζv : knoneZeta n v = ![1, 1, 1] := by
          simp [knoneZeta_apply, hv0, hvlast]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpair), hζu, hζv, hvecs.2.2.2.2.1]
        decide
    · have hζu : knoneZeta n u = ![1, 1, 1] := by
        simp [knoneZeta_apply, hu0, hulast]
      have hpair : s(u, v) ≠ s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu0 (congrArg Fin.val h1)
        · exact hulast (congrArg Fin.val h1)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpair), hζu]
      by_cases hv0 : v.val = 0
      · have hζv : knoneZeta n v = ![-1, 1, 1] := by
          simp [knoneZeta_apply, hv0]
        rw [hζv, hvecs.2.2.2.1]
        decide
      · by_cases hvlast : v.val = n - 1
        · have hζv : knoneZeta n v = ![1, 1, -1] := by
            simp [knoneZeta_apply, hvlast, hn1]
          rw [hζv, hvecs.2.2.2.2.2.1]
          decide
        · have hζv : knoneZeta n v = ![1, 1, 1] := by
            simp [knoneZeta_apply, hv0, hvlast]
          rw [hζv, hvecs.2.2.2.2.2.2]
          decide

/-- A signed complete graph on `n ≥ 3` vertices with exactly one negative edge is unbalanced and
achieves the lower bound `bdim = 3`. -/
theorem ex_knone (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsBalanced (completeOneNeg n hn) ∧ bdim (completeOneNeg n hn) = 3 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨n - 1, by omega⟩
  have hab : (completeOneNeg n hn).ground.Adj a b := by
    change a ≠ b
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  have hbc : (completeOneNeg n hn).ground.Adj b c := by
    change b ≠ c
    intro h
    have := congrArg Fin.val h
    simp only [b, c] at this
    omega
  have hca : (completeOneNeg n hn).ground.Adj c a := by
    change c ≠ a
    intro h
    have := congrArg Fin.val h
    simp only [c, a] at this
    omega
  have hsab : (completeOneNeg n hn).edgeSign hab = 1 := by
    rw [edgeSign_completeOneNeg]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h2
      simp only [b] at this
      omega
    · have := congrArg Fin.val h1
      simp only [a] at this
      omega
  have hsbc : (completeOneNeg n hn).edgeSign hbc = 1 := by
    rw [edgeSign_completeOneNeg]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := congrArg Fin.val h1
      simp [b] at this
    · have := congrArg Fin.val h2
      simp only [c] at this
      omega
  have hsca : (completeOneNeg n hn).edgeSign hca = -1 := by
    rw [edgeSign_completeOneNeg]
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    exact Sym2.eq_swap
  have hge3 : 3 ≤ bdim (completeOneNeg n hn) := by
    refine negtriangle hab hbc hca ?_
    rw [hsab, hsbc, hsca]
    simp
  have hle3 : bdim (completeOneNeg n hn) ≤ 3 :=
    bdim_le_of_hasKPositive (by omega)
      ((hasKPositive_def _ _).mpr ⟨knoneZeta n, isKPositive_knoneZeta n hn⟩)
  have hbdim : bdim (completeOneNeg n hn) = 3 := le_antisymm hle3 hge3
  have hunb : ¬ IsBalanced (completeOneNeg n hn) := by
    intro hbal
    have h1 : bdim (completeOneNeg n hn) = 1 := (thm4_bdim _).mpr hbal
    omega
  exact ⟨hunb, hbdim⟩

end CompleteOneNeg

/-! ### 3. All-Negative Complete Signed Graphs -/

section AllNegComplete

/-- Any `k`-positive switching function on an all-negative complete signed graph is injective. -/
theorem isKPositive_allNeg_top_injective {V : Type*} {k : ℕ} {ζ : V → Fin k → ℤ}
    (hζ : IsKPositive (⊤ : SimpleGraph V).toAllNeg k ζ) :
    Function.Injective ζ := by
  rw [isKPositive_iff] at hζ
  intro u v huv
  by_contra hne
  have hadj : (⊤ : SimpleGraph V).Adj u v := hne
  have hpos := hζ.2 hadj
  rw [edgeSign_toAllNeg (⊤ : SimpleGraph V) hadj, huv] at hpos
  have hnn := dotProd_self_nonneg (ζ v)
  simp only [Units.val_neg, Units.val_one] at hpos
  omega

/-- For every finite all-negative complete signed graph, the balancing dimension equals the strong
balancing dimension. -/
theorem ex_lem3 {V : Type*} [Finite V] :
    bdim (⊤ : SimpleGraph V).toAllNeg = sbdim (⊤ : SimpleGraph V).toAllNeg := by
  let S := (⊤ : SimpleGraph V).toAllNeg
  refine le_antisymm (bdim_le_sbdim S) ?_
  obtain ⟨ζ, hζ⟩ := (hasKPositive_def _ _).mp (hasKPositive_bdim S)
  exact sbdim_le_of_hasStrongKPositive (one_le_bdim S)
    ((hasStrongKPositive_def _ _).mpr ⟨ζ, (isStrongKPositive_def _ _ _).mpr
      ⟨hζ, isKPositive_allNeg_top_injective hζ⟩⟩)

end AllNegComplete

/-! ### 4. Relationship Between Balancing Dimensions of `Σ` and `-Σ` -/

section NegationExamples

/-- Every bipartite signed graph satisfies `bdim (-Σ) = bdim Σ`, since a proper `2`-coloring
defines a `1`-switching from `Σ` to `-Σ`. -/
theorem ex_neg_bipartite {V : Type*} (S : SignedGraph V)
    (c : S.ground.Coloring (Fin 2)) :
    bdim (-S) = bdim S := by
  let η : V → ℤˣ := fun v ↦ if c v = 0 then 1 else -1
  have hswitch : S.switchBy η = -S := by
    refine ext_edgeSign rfl fun u v h₁ h₂ ↦ ?_
    rw [S.edgeSign_switchBy η h₁, S.edgeSign_neg h₁]
    have hne : c u ≠ c v := c.valid h₁
    have hη : η u * η v = -1 := by
      dsimp only [η]
      revert hne
      generalize c u = x
      generalize c v = y
      fin_cases x <;> fin_cases y <;> decide
    calc
      η u * S.edgeSign h₁ * η v = (η u * η v) * S.edgeSign h₁ := by ac_rfl
      _ = (-1 : ℤˣ) * S.edgeSign h₁ := by rw [hη]
      _ = -S.edgeSign h₁ := by simp
  rw [← hswitch]
  exact thm5_bdim_switchBy S η

/-- The `3`-vertex path graph `P_3` with edges `{0, 1}` and `{1, 2}`. -/
def P3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

theorem P3Graph_def :
    P3Graph =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1),
       ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩,
       ⟨fun u h ↦ by fin_cases u <;> simp at h⟩⟩ := by
  rfl

@[simp]
theorem P3Graph_adj (u v : Fin 3) :
    P3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rfl

private def p3NegZeta : Fin 3 → Fin 2 → ℤ
  | 0 => ![1, 1]
  | 1 => ![-1, 0]
  | 2 => ![1, -1]

/-- Negation need not preserve strong balancing dimension on bipartite graphs (trees): for the
all-positive `3`-vertex path `P_3`, `sbdim(P_3^+) = 1` whereas `sbdim(-P_3^+) = 2`. -/
theorem ex_neg_tree_sbdim :
    sbdim P3Graph.toAllPos = 1 ∧ sbdim (-P3Graph.toAllPos) = 2 := by
  refine ⟨sbdim_of_isAllPos (isAllPos_toAllPos P3Graph), ?_⟩
  let S := -P3Graph.toAllPos
  have hS : S = P3Graph.toAllNeg := neg_toAllPos P3Graph
  have hnotPos : ¬ IsAllPos S := by
    intro hall
    have h01 : P3Graph.Adj 0 1 := by simp
    have h1 := (isAllPos_iff P3Graph.toAllNeg).mp (hS ▸ hall) h01
    rw [edgeSign_toAllNeg P3Graph h01] at h1
    exact absurd h1 (by decide)
  have hnot1 : ¬ HasStrongKPositive S 1 := by
    rw [hasStrongKPositive_def]
    rintro ⟨ζ, hstrong⟩
    obtain ⟨hpos, hinj⟩ := (isStrongKPositive_def _ _ _).mp hstrong
    rw [hS, isKPositive_iff] at hpos
    have h01 : P3Graph.Adj 0 1 := by simp
    have h12 : P3Graph.Adj 1 2 := by simp
    have hp01 := hpos.2 h01
    have hp12 := hpos.2 h12
    rw [edgeSign_toAllNeg P3Graph h01, dotProd_def, Fin.sum_univ_one] at hp01
    rw [edgeSign_toAllNeg P3Graph h12, dotProd_def, Fin.sum_univ_one] at hp12
    simp only [Units.val_neg, Units.val_one] at hp01 hp12
    have ho0 : IsOmegaCoord (ζ 0 0) := (isOmegaVec_def _).mp (hpos.1 0) 0
    have ho1 : IsOmegaCoord (ζ 1 0) := (isOmegaVec_def _).mp (hpos.1 1) 0
    have ho2 : IsOmegaCoord (ζ 2 0) := (isOmegaVec_def _).mp (hpos.1 2) 0
    rw [isOmegaCoord_def] at ho0 ho1 ho2
    have h02 : ζ 0 0 = ζ 2 0 := by
      rcases ho0 with h0 | h0 | h0 <;>
      rcases ho1 with h1 | h1 | h1 <;>
      rcases ho2 with h2 | h2 | h2 <;>
      simp [h0, h1, h2] at hp01 hp12 ⊢
    have hfun : ζ 0 = ζ 2 := by
      funext i
      fin_cases i
      exact h02
    exact absurd (hinj hfun) (by decide)
  have hge2 : 2 ≤ sbdim S := by
    have h1 := one_le_sbdim S
    have hstrong := hasStrongKPositive_sbdim_of_not_isAllPos hnotPos
    have hne1 : sbdim S ≠ 1 := fun h ↦ hnot1 (h ▸ hstrong)
    omega
  have hstrong2 : HasStrongKPositive S 2 := by
    rw [hasStrongKPositive_def]
    refine ⟨p3NegZeta, (isStrongKPositive_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [hS, isKPositive_iff]
      refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
      · fin_cases v <;>
          · rw [isOmegaVec_def]
            intro i
            fin_cases i <;> decide
      · change P3Graph.Adj u v at huv
        rw [edgeSign_toAllNeg P3Graph huv, dotProd_def, Fin.sum_univ_two]
        fin_cases u <;> fin_cases v <;> simp [P3Graph_adj, p3NegZeta] at huv ⊢
    · intro u v huv
      fin_cases u <;> fin_cases v
      · rfl
      · exact absurd (congrFun huv 0) (by decide)
      · exact absurd (congrFun huv 1) (by decide)
      · exact absurd (congrFun huv 0) (by decide)
      · rfl
      · exact absurd (congrFun huv 0) (by decide)
      · exact absurd (congrFun huv 1) (by decide)
      · exact absurd (congrFun huv 0) (by decide)
      · rfl
  have hle2 : sbdim S ≤ 2 := sbdim_le_of_hasStrongKPositive (by omega) hstrong2
  exact le_antisymm hle2 hge2

private theorem walk_penultimate_spec {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬ p.Nil) :
    p.penultimate ∈ p.support ∧ s(p.penultimate, v) ∈ p.edges := by
  induction p with
  | nil => exact (hp Walk.Nil.nil).elim
  | cons hadj q ih =>
    cases q with
    | nil =>
      simp
    | cons hadj2 r =>
      have hne : ¬ (Walk.cons hadj2 r).Nil := by simp
      obtain ⟨hmem, hedge⟩ := ih hne
      rw [Walk.penultimate_cons_cons]
      exact ⟨List.mem_cons_of_mem _ hmem, List.mem_cons_of_mem _ hedge⟩

private theorem cycleGraph_cycle_adj_mem {k : ℕ} {v u w : Fin (k + 3)}
    {c : (cycleGraph (k + 3)).Walk v v} (hc : c.IsCycle)
    (hu : u ∈ c.support) (hadj : (cycleGraph (k + 3)).Adj u w) :
    w ∈ c.support ∧ s(u, w) ∈ c.edges := by
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hu).mpr hc
  have hnotnil : ¬ c'.Nil := hc'.not_nil
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hadj1 : (cycleGraph (k + 3)).Adj u c'.snd := c'.adj_snd hnotnil
  have hadj2 : (cycleGraph (k + 3)).Adj u c'.penultimate := (c'.adj_penultimate hnotnil).symm
  have hsub : ({c'.snd, c'.penultimate} : Finset (Fin (k + 3))) ⊆
      (cycleGraph (k + 3)).neighborFinset u := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact hadj1
    · exact hadj2
  have hcard : ({c'.snd, c'.penultimate} : Finset (Fin (k + 3))).card =
      ((cycleGraph (k + 3)).neighborFinset u).card := by
    rw [Finset.card_pair hne, ← SimpleGraph.degree, cycleGraph_degree_three_le]
  have heq : ({c'.snd, c'.penultimate} : Finset (Fin (k + 3))) =
      (cycleGraph (k + 3)).neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hw_mem : w ∈ ({c'.snd, c'.penultimate} : Finset (Fin (k + 3))) := by
    rw [heq, mem_neighborFinset]
    exact hadj
  rw [Finset.mem_insert, Finset.mem_singleton] at hw_mem
  have hedge_iff : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦
    (Walk.rotate_edges c u hu).mem_iff
  have hsupp_iff : ∀ x, x ∈ c'.support ↔ x ∈ c.support := fun x ↦
    Walk.mem_support_rotate_iff c u hu
  rcases hw_mem with rfl | rfl
  · refine ⟨(hsupp_iff _).mp (List.mem_of_mem_tail (Walk.snd_mem_tail_support hnotnil)),
      (hedge_iff _).mp ?_⟩
    cases hc'_eq : c' with
    | nil => exact (hnotnil (hc'_eq ▸ Walk.Nil.nil)).elim
    | cons h p => simp
  · obtain ⟨hpen_mem, hpen_edge⟩ := walk_penultimate_spec c' hnotnil
    refine ⟨(hsupp_iff _).mp hpen_mem, (hedge_iff _).mp ?_⟩
    rwa [Sym2.eq_swap]

private theorem walkSign_eq_prod_edges {V : Type*} (S : SignedGraph V) {u v : V}
    (p : S.ground.Walk u v) :
    walkSign S p =
      (p.edges.map fun e ↦ by
        classical exact if h : e ∈ S.ground.edgeSet then S.sign ⟨e, h⟩ else 1).prod := by
  classical
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    simp only [walkSign_cons, Walk.edges_cons, List.map_cons, List.prod_cons, ih]
    have hmem : s(a, b) ∈ S.ground.edgeSet := S.ground.mem_edgeSet.mpr h
    simp [hmem, SignedGraph.edgeSign_def]

private theorem cycleGraph_cycle_props {k : ℕ} {v : Fin (k + 3)}
    {c : (cycleGraph (k + 3)).Walk v v} (hc : c.IsCycle) :
    c.length = k + 3 ∧
      ∀ e : Sym2 (Fin (k + 3)), e ∈ c.edges ↔ e ∈ (cycleGraph (k + 3)).edgeSet := by
  have hmem_all : ∀ x : Fin (k + 3), x ∈ c.support := by
    have hstep : ∀ {a b : Fin (k + 3)} (p : (cycleGraph (k + 3)).Walk a b),
        a ∈ c.support → b ∈ c.support := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (cycleGraph_cycle_adj_mem hc ha hab).1
    intro x
    obtain ⟨p⟩ := preconnected_cycleGraph v x
    exact hstep p c.start_mem_support
  have hlen : c.length = k + 3 := by
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have htail_mem : ∀ x : Fin (k + 3), x ∈ c.support.tail := by
      intro x
      have hx := hmem_all x
      by_cases hxv : x = v
      · rw [hxv]
        have hlast : c.support.getLast (Walk.support_ne_nil c) = v := c.getLast_support
        have hmem_last : c.support.getLast (Walk.support_ne_nil c) ∈ c.support.tail := by
          cases hc_eq : c with
          | nil => exact (hc.not_nil (hc_eq ▸ Walk.Nil.nil)).elim
          | cons _ p =>
            simp only [Walk.support_cons, List.tail_cons]
            rw [List.getLast_cons (Walk.support_ne_nil p)]
            exact List.getLast_mem (Walk.support_ne_nil p)
        rwa [hlast] at hmem_last
      · revert hx
        cases c with
        | nil => exact fun _ ↦ (hc.not_nil Walk.Nil.nil).elim
        | cons _ p =>
          intro hx
          simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hx ⊢
          exact hx.resolve_left hxv
    have hfinset : c.support.tail.toFinset = Finset.univ := by
      ext x
      simp [htail_mem x]
    have hcard : c.support.tail.length = Fintype.card (Fin (k + 3)) := by
      rw [← List.toFinset_card_of_nodup hnodup, hfinset, Finset.card_univ]
    have hlen_tail : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]
      omega
    simpa [hlen_tail] using hcard
  have hedges : ∀ e : Sym2 (Fin (k + 3)), e ∈ c.edges ↔ e ∈ (cycleGraph (k + 3)).edgeSet := by
    intro e
    constructor
    · intro he
      exact Walk.edges_subset_edgeSet c he
    · refine Sym2.inductionOn e fun a b hab ↦ ?_
      exact (cycleGraph_cycle_adj_mem hc (hmem_all a) hab).2
  exact ⟨hlen, hedges⟩

/-- If `Σ` is an unbalanced signed odd cycle, then `-Σ` is balanced and hence
`bdim (-Σ) = 1 < bdim Σ`. -/
theorem ex_neg_odd_cycle (m : ℕ) (S : SignedGraph (Fin (2 * m + 3)))
    (hC : S.ground = cycleGraph (2 * m + 3)) (hunb : ¬ IsBalanced S) :
    IsBalanced (-S) ∧ bdim (-S) = 1 ∧ bdim (-S) < bdim S := by
  classical
  have hcyc_sign : ∀ {u : Fin (2 * m + 3)} (c : S.ground.Walk u u), c.IsCycle →
      c.length = 2 * m + 3 ∧
      walkSign S c = ∏ e ∈ S.ground.edgeFinset,
        (if h : e ∈ S.ground.edgeSet then S.sign ⟨e, h⟩ else 1) := by
    intro u c hc
    let c' : (cycleGraph (2 * m + 3)).Walk u u := c.mapLe (le_of_eq hC)
    have hc' : c'.IsCycle := (Walk.isCycle_mapLe (le_of_eq hC)).mpr hc
    obtain ⟨hlen', hedges'⟩ := cycleGraph_cycle_props hc'
    have hlen : c.length = 2 * m + 3 := by
      simpa [c'] using hlen'
    have hnodup : c.edges.Nodup := hc.edges_nodup
    have htoFinset : c.edges.toFinset = S.ground.edgeFinset := by
      ext e
      simp only [List.mem_toFinset, mem_edgeFinset]
      have he : e ∈ c'.edges ↔ e ∈ c.edges := by simp [c']
      rw [← he, hedges', hC]
    have hsign : walkSign S c =
        ∏ e ∈ S.ground.edgeFinset,
          (if h : e ∈ S.ground.edgeSet then S.sign ⟨e, h⟩ else 1) := by
      rw [walkSign_eq_prod_edges, ← htoFinset, List.prod_toFinset _ hnodup]
    exact ⟨hlen, hsign⟩
  have hneg_all : ∏ e ∈ S.ground.edgeFinset,
      (if h : e ∈ S.ground.edgeSet then S.sign ⟨e, h⟩ else 1) = -1 := by
    rw [isBalanced_def] at hunb
    push Not at hunb
    obtain ⟨v₀, c₀, hc₀, hne1⟩ := hunb
    rw [(hcyc_sign c₀ hc₀).2] at hne1
    rcases Int.units_eq_one_or _ with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  have hbalNeg : IsBalanced (-S) := by
    rw [isBalanced_def]
    intro v c hc
    obtain ⟨hlen, hsign⟩ := hcyc_sign c hc
    rw [walkSign_neg, hlen, hsign, hneg_all]
    have hpow : (-1 : ℤˣ) ^ (2 * m + 3) = -1 := by
      rw [pow_add, pow_mul]
      simp only [even_two, Even.neg_pow, one_pow, one_mul]
      decide
    rw [hpow]
    simp
  have hbdimNeg : bdim (-S) = 1 := (thm4_bdim (-S)).mpr hbalNeg
  have hbdimGt : 1 < bdim S := by
    have h1 := one_le_bdim S
    have hne1 : bdim S ≠ 1 := fun h ↦ hunb ((thm4_bdim S).mp h)
    omega
  exact ⟨hbalNeg, hbdimNeg, hbdimNeg ▸ hbdimGt⟩

end NegationExamples

/-! ### 5. Antibalanced Signed Complete Graphs and NIP Sets -/

section AntibalancedComplete

/-- On an all-negative complete graph on `V` (`|V| ≥ 2`), admitting a `k`-positive switching is
equivalent to `|V| ≤ ν(k)`. -/
theorem hasKPositive_allNeg_top_iff_le_nu {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    {k : ℕ} :
    HasKPositive (⊤ : SimpleGraph V).toAllNeg k ↔ Fintype.card V ≤ nu k := by
  constructor
  · intro hhas
    obtain ⟨ζ, hζ⟩ := (hasKPositive_def _ _).mp hhas
    have hinj : Function.Injective ζ := isKPositive_allNeg_top_injective hζ
    rw [isKPositive_iff] at hζ
    classical
    let W : Finset (Fin k → ℤ) := Finset.univ.image ζ
    have hWne : W.Nonempty := by
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact Finset.univ_nonempty.image ζ
    have hW : IsNIPOmegaSet W := by
      rw [isNIPOmegaSet_def]
      refine ⟨hWne, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
        exact hζ.1 v
      · intro u v hu hv huv
        rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
        have hxy : (⊤ : SimpleGraph V).Adj x y := fun h ↦ huv (congrArg ζ h)
        have hpos := hζ.2 hxy
        rw [edgeSign_toAllNeg (⊤ : SimpleGraph V) hxy] at hpos
        simp only [Units.val_neg, Units.val_one] at hpos
        omega
    have hcard : W.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rw [← hcard]
    exact card_le_nu hW
  · intro hle
    obtain ⟨W, hW, hcard⟩ := exists_isNIPOmegaSet_of_le_nu (by omega : 1 ≤ Fintype.card V) hle
    have heq : Fintype.card V = Fintype.card W := by
      rw [Fintype.card_coe, hcard]
    let e : V ≃ W := Fintype.equivOfCardEq heq
    rw [hasKPositive_def]
    refine ⟨fun v ↦ (e v : Fin k → ℤ), ?_⟩
    rw [isKPositive_iff]
    refine ⟨fun v ↦ hW.isOmegaVec (e v).2, fun u v huv ↦ ?_⟩
    change (⊤ : SimpleGraph V).Adj u v at huv
    have hne : (e u : Fin k → ℤ) ≠ (e v : Fin k → ℤ) := by
      intro h
      exact huv (e.injective (Subtype.ext h))
    have hlt : dotProd (e u : Fin k → ℤ) (e v : Fin k → ℤ) < 0 :=
      hW.dotProd_neg (e u).2 (e v).2 hne
    rw [edgeSign_toAllNeg (⊤ : SimpleGraph V) huv]
    simp only [Units.val_neg, Units.val_one]
    omega

/-- Every antibalanced signed complete graph on `n ≥ 2` vertices has balancing dimension
`bdim(Σ) = ν̄(n) ≥ n - 1`. -/
theorem thm8 {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (S : SignedGraph V) (hK : S.ground = ⊤) (hant : IsAntibalanced S) :
    bdim S = nuBar (Fintype.card V) ∧ Fintype.card V - 1 ≤ bdim S := by
  obtain ⟨η, hη⟩ := (isAntibalanced_iff_exists_switchBy_toAllNeg S).mp hant
  have hS : bdim S = bdim (⊤ : SimpleGraph V).toAllNeg := by
    rw [← thm5_bdim_switchBy S η, hη, hK]
  rw [hS]
  have hbdim_eq : bdim (⊤ : SimpleGraph V).toAllNeg = nuBar (Fintype.card V) := by
    refine le_antisymm ?_ ?_
    · refine bdim_le_of_hasKPositive (one_le_nuBar (Fintype.card V)) ?_
      exact (hasKPositive_allNeg_top_iff_le_nu hV).mpr (le_nu_nuBar (Fintype.card V))
    · refine nuBar_le (one_le_bdim _) ?_
      exact (hasKPositive_allNeg_top_iff_le_nu hV).mp (hasKPositive_bdim _)
  exact ⟨hbdim_eq, hbdim_eq ▸ lem_NIPnu_lower (Fintype.card V)⟩

/-- Every all-negative complete signed graph on `n ≥ 2` vertices has strong balancing dimension
`sbdim(-K_n) = ν̄(n)`. -/
theorem thm8_sbdim_allNeg {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    sbdim (⊤ : SimpleGraph V).toAllNeg = nuBar (Fintype.card V) := by
  rw [← ex_lem3]
  have hant : IsAntibalanced (⊤ : SimpleGraph V).toAllNeg := by
    rw [isAntibalanced_def, neg_toAllNeg, isBalanced_def]
    intro v c _
    exact walkSign_toAllPos _ c
  exact (thm8 hV _ rfl hant).1

end AntibalancedComplete

/-! ### 6. Non-Invariance under Higher-Dimensional Switching -/

section KSwitchingNonInvariance

/-- The all-negative signed complete graph `-K_5` on `5` vertices. -/
def negK5 : SignedGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).toAllNeg

theorem negK5_def : negK5 = (⊤ : SimpleGraph (Fin 5)).toAllNeg := by rfl

@[simp]
theorem ground_negK5 : negK5.ground = ⊤ := by rfl

theorem edgeSign_negK5 {u v : Fin 5} (h : negK5.ground.Adj u v) :
    negK5.edgeSign h = -1 := by
  rfl

/-- A `3`-switching function `μ : Fin 5 → Ω^3` mapping `0, 1, 2` to `(1, 1, 1)`, `3` to
`(-1, 1, -1)`, and `4` to `(-1, -1, 1)`. -/
def knswMu : Fin 5 → Fin 3 → ℤ
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, 1]
  | 2 => ![1, 1, 1]
  | 3 => ![-1, 1, -1]
  | 4 => ![-1, -1, 1]

theorem knswMu_def :
    knswMu = fun v : Fin 5 ↦ match v with
      | 0 => ![1, 1, 1]
      | 1 => ![1, 1, 1]
      | 2 => ![1, 1, 1]
      | 3 => ![-1, 1, -1]
      | 4 => ![-1, -1, 1] := by
  funext v
  fin_cases v <;> rfl

/-- A `3`-positive switching function `ζ : Fin 5 → Ω^3` for `(-K_5)^μ`. -/
def knswZeta : Fin 5 → Fin 3 → ℤ
  | 0 => ![1, 1, -1]
  | 1 => ![-1, 1, 1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![1, 1, 1]

theorem knswZeta_def :
    knswZeta = fun v : Fin 5 ↦ match v with
      | 0 => ![1, 1, -1]
      | 1 => ![-1, 1, 1]
      | 2 => ![1, -1, 1]
      | 3 => ![1, 1, 1]
      | 4 => ![1, 1, 1] := by
  funext v
  fin_cases v <;> rfl

/-- For `-K_5`, we have `bdim(-K_5) ≥ 4`, `knswMu` is a `3`-switching of `-K_5`, `knswZeta` is a
`3`-positive switching of `(-K_5)^μ`, and `bdim((-K_5)^μ) = 3`. -/
theorem ex_knsw :
    4 ≤ bdim negK5 ∧
      IsKSwitching negK5 3 knswMu ∧
      IsKPositive (switchByVec negK5 knswMu) 3 knswZeta ∧
      bdim (switchByVec negK5 knswMu) = 3 := by
  have hant : IsAntibalanced negK5 := by
    rw [negK5_def, isAntibalanced_def, neg_toAllNeg, isBalanced_def]
    intro v c _
    exact walkSign_toAllPos _ c
  have hge4 : 4 ≤ bdim negK5 := by
    have h := (thm8 (by decide : 2 ≤ Fintype.card (Fin 5)) negK5 rfl hant).2
    simpa using h
  have hmu : IsKSwitching negK5 3 knswMu := by
    rw [isKSwitching_def]
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · fin_cases v <;>
        · rw [isOmegaVec_def]
          intro i
          fin_cases i <;> decide
    · rw [dotProd_def, Fin.sum_univ_three]
      fin_cases u <;> fin_cases v <;> simp [knswMu] at huv ⊢
  have hzeta : IsKPositive (switchByVec negK5 knswMu) 3 knswZeta := by
    rw [isKPositive_iff]
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · fin_cases v <;>
        · rw [isOmegaVec_def]
          intro i
          fin_cases i <;> decide
    · change negK5.ground.Adj u v at huv
      rw [edgeSign_switchByVec negK5 knswMu huv, edgeSign_negK5 huv, dotProd_def, dotProd_def,
        Fin.sum_univ_three, Fin.sum_univ_three, signUnit_def]
      fin_cases u <;> fin_cases v <;> simp [knswMu, knswZeta] at huv ⊢
  have hge3 : 3 ≤ bdim (switchByVec negK5 knswMu) := by
    have h01 : negK5.ground.Adj 0 1 := show (0 : Fin 5) ≠ 1 by decide
    have h12 : negK5.ground.Adj 1 2 := show (1 : Fin 5) ≠ 2 by decide
    have h20 : negK5.ground.Adj 2 0 := show (2 : Fin 5) ≠ 0 by decide
    refine negtriangle (S := switchByVec negK5 knswMu) h01 h12 h20 ?_
    rw [edgeSign_switchByVec negK5 knswMu h01, edgeSign_switchByVec negK5 knswMu h12,
      edgeSign_switchByVec negK5 knswMu h20, edgeSign_negK5 h01, edgeSign_negK5 h12,
      edgeSign_negK5 h20]
    simp only [dotProd_def, Fin.sum_univ_three, signUnit_def, knswMu]
    decide
  have hle3 : bdim (switchByVec negK5 knswMu) ≤ 3 :=
    bdim_le_of_hasKPositive (by omega)
      ((hasKPositive_def _ _).mpr ⟨knswZeta, hzeta⟩)
  exact ⟨hge4, hmu, hzeta, le_antisymm hle3 hge3⟩

/-- The unbalanced signed `4`-cycle `C_4^-` with a single negative edge `{0, 3}`. -/
def negC4 : SignedGraph (Fin 4) where
  ground := cycleGraph 4
  sign e := if e.1 = s((0 : Fin 4), (3 : Fin 4)) then -1 else 1

theorem negC4_def :
    negC4 = ⟨cycleGraph 4, fun e ↦ if e.1 = s((0 : Fin 4), (3 : Fin 4)) then -1 else 1⟩ := by
  rfl

@[simp]
theorem ground_negC4 : negC4.ground = cycleGraph 4 := by rfl

theorem edgeSign_negC4 {u v : Fin 4} (h : negC4.ground.Adj u v) :
    negC4.edgeSign h = if s(u, v) = s((0 : Fin 4), (3 : Fin 4)) then -1 else 1 := by
  rfl

private theorem negC4_adj_01 : negC4.ground.Adj 0 1 := show (cycleGraph 4).Adj 0 1 by decide
private theorem negC4_adj_12 : negC4.ground.Adj 1 2 := show (cycleGraph 4).Adj 1 2 by decide
private theorem negC4_adj_23 : negC4.ground.Adj 2 3 := show (cycleGraph 4).Adj 2 3 by decide
private theorem negC4_adj_30 : negC4.ground.Adj 3 0 := show (cycleGraph 4).Adj 3 0 by decide

private def c4Walk : negC4.ground.Walk 0 0 :=
  Walk.cons negC4_adj_01 <|
    Walk.cons negC4_adj_12 <|
      Walk.cons negC4_adj_23 <|
        Walk.cons negC4_adj_30 Walk.nil

private theorem c4Walk_isCycle : c4Walk.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [c4Walk]⟩
  rw [Walk.isPath_def]
  simp only [c4Walk, Walk.tail_cons]
  decide

private theorem walkSign_negC4_c4Walk : walkSign negC4 c4Walk = -1 := by
  simp only [c4Walk, walkSign_cons, walkSign_nil, edgeSign_negC4]
  decide

private theorem walkSign_of_isAllPos {V : Type*} {S : SignedGraph V} (h : IsAllPos S)
    {u v : V} (p : S.ground.Walk u v) : walkSign S p = 1 := by
  induction p with
  | nil => exact walkSign_nil S _
  | cons hadj _ ih =>
    rw [walkSign_cons, (isAllPos_iff S).mp h hadj, ih, one_mul]

private def negC4Zeta : Fin 4 → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![1, 1]
  | 2 => ![0, 1]
  | 3 => ![-1, 1]

/-- The unbalanced signed `4`-cycle `C_4^-` has balancing dimension `2`. -/
theorem bdim_negC4 : bdim negC4 = 2 := by
  have hunb : ¬ IsBalanced negC4 := by
    intro hbal
    have h1 := (isBalanced_def _).mp hbal c4Walk c4Walk_isCycle
    rw [walkSign_negC4_c4Walk] at h1
    exact absurd h1 (by decide)
  have hge2 : 2 ≤ bdim negC4 := by
    have h1 := one_le_bdim negC4
    have hne1 : bdim negC4 ≠ 1 := fun h ↦ hunb ((thm4_bdim negC4).mp h)
    omega
  have hpos2 : IsKPositive negC4 2 negC4Zeta := by
    rw [isKPositive_iff]
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · fin_cases v <;>
        · rw [isOmegaVec_def]
          intro i
          fin_cases i <;> decide
    · rw [edgeSign_negC4 huv, dotProd_def, Fin.sum_univ_two]
      change (cycleGraph 4).Adj u v at huv
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact absurd huv (by decide)
        | (simp only [negC4Zeta]; decide)
  have hle2 : bdim negC4 ≤ 2 :=
    bdim_le_of_hasKPositive (by omega)
      ((hasKPositive_def _ _).mpr ⟨negC4Zeta, hpos2⟩)
  exact le_antisymm hle2 hge2

/-- Unlike `1`-switching, `k`-switching for any `k ≥ 2` does not in general preserve the balancing
dimension. -/
theorem conclusion1_bdim_not_k_switching_invariant {k : ℕ} (hk : 2 ≤ k) :
    ∃ (S : SignedGraph (Fin 4)) (μ : Fin 4 → Fin k → ℤ),
      IsKSwitching S k μ ∧ bdim (switchByVec S μ) ≠ bdim S := by
  have hhas : HasKPositive negC4 k := lem_up negC4 (bdim_negC4.le.trans hk)
  obtain ⟨μ, hμ⟩ := (hasKPositive_def _ _).mp hhas
  have hsw : IsKSwitching negC4 k μ := (isKPositive_def _ _ _).mp hμ |>.1
  have hall : IsAllPos (switchByVec negC4 μ) := (isKPositive_def _ _ _).mp hμ |>.2
  have hbal : IsBalanced (switchByVec negC4 μ) := by
    rw [isBalanced_def]
    intro v c _
    exact walkSign_of_isAllPos hall c
  have hbdim1 : bdim (switchByVec negC4 μ) = 1 := (thm4_bdim _).mpr hbal
  refine ⟨negC4, μ, hsw, ?_⟩
  rw [hbdim1, bdim_negC4]
  decide

private theorem walkSign_switchByVec_nil {V : Type*} (S : SignedGraph V) {k : ℕ}
    (μ : V → Fin k → ℤ) (u : V) :
    walkSign (switchByVec S μ) (Walk.nil : S.ground.Walk u u) = 1 :=
  walkSign_nil (switchByVec S μ) u

private theorem walkSign_switchByVec_cons {V : Type*} (S : SignedGraph V) {k : ℕ}
    (μ : V → Fin k → ℤ) {u v w : V} (h : S.ground.Adj u v) (p : S.ground.Walk v w) :
    walkSign (switchByVec S μ) (Walk.cons (G := S.ground) h p) =
      S.edgeSign h * signUnit (dotProd (μ u) (μ v)) * walkSign (switchByVec S μ) p :=
  walkSign_cons (switchByVec S μ) h p

/-- The `3`-switching `knswMu` reverses the sign of the triangle `0 - 3 - 4 - 0` in `-K_5` from
`-1` to `+1`. -/
theorem ex_knsw_changes_cycle_sign :
    ∃ (v : Fin 5) (c : negK5.ground.Walk v v),
      c.IsCycle ∧ walkSign (switchByVec negK5 knswMu) c ≠ walkSign negK5 c := by
  have h03 : negK5.ground.Adj 0 3 := show (0 : Fin 5) ≠ 3 by decide
  have h34 : negK5.ground.Adj 3 4 := show (3 : Fin 5) ≠ 4 by decide
  have h40 : negK5.ground.Adj 4 0 := show (4 : Fin 5) ≠ 0 by decide
  let c : negK5.ground.Walk 0 0 := Walk.cons h03 (Walk.cons h34 (Walk.cons h40 Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [c]⟩
    rw [Walk.isPath_def]
    change ([3, 4, 0] : List (Fin 5)).Nodup
    decide
  refine ⟨0, c, hc, ?_⟩
  have horig : walkSign negK5 c = -1 := by
    simp only [c, walkSign_cons, walkSign_nil, edgeSign_negK5]
    decide
  have hsw : walkSign (switchByVec negK5 knswMu) c = 1 := by
    dsimp only [c]
    rw [walkSign_switchByVec_cons, walkSign_switchByVec_cons, walkSign_switchByVec_cons,
      walkSign_switchByVec_nil, edgeSign_negK5, edgeSign_negK5, edgeSign_negK5]
    simp only [dotProd_def, Fin.sum_univ_three, signUnit_def, knswMu]
    decide
  rw [horig, hsw]
  decide

private def sumInrHom {V W : Type*} (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    S₂.ground →g (S₁.sum S₂).ground where
  toFun := Sum.inr
  map_rel' h := h

private theorem walkSign_sum_inr {V W : Type*} (S₁ : SignedGraph V) (S₂ : SignedGraph W)
    {u v : W} (p : S₂.ground.Walk u v) :
    walkSign (S₁.sum S₂) (p.map (sumInrHom S₁ S₂)) = walkSign S₂ p := by
  induction p with
  | nil =>
    change walkSign (S₁.sum S₂) Walk.nil = walkSign S₂ Walk.nil
    rw [walkSign_nil, walkSign_nil]
  | cons h p ih =>
    simp only [Walk.map_cons, walkSign_cons, ih]
    rfl

private theorem walkSign_switchByVec_sum_inr {V W : Type*} {k : ℕ}
    (S₁ : SignedGraph V) (S₂ : SignedGraph W) (μ₁ : V → Fin k → ℤ) (μ₂ : W → Fin k → ℤ)
    {u v : W} (p : S₂.ground.Walk u v) :
    walkSign (switchByVec (S₁.sum S₂) (Sum.elim μ₁ μ₂))
      (p.map (sumInrHom S₁ S₂)) = walkSign (switchByVec S₂ μ₂) p := by
  induction p with
  | nil =>
    change walkSign (switchByVec (S₁.sum S₂) (Sum.elim μ₁ μ₂))
        (Walk.nil : (S₁.sum S₂).ground.Walk _ _) =
      walkSign (switchByVec S₂ μ₂) (Walk.nil : S₂.ground.Walk _ _)
    rw [walkSign_switchByVec_nil, walkSign_switchByVec_nil]
  | cons h p ih =>
    rw [Walk.map_cons, walkSign_switchByVec_cons, walkSign_switchByVec_cons, ih]
    rfl

/-- For every finite signed graph `S₀` with `bdim(S₀) ≥ 3` and every `k` with `2 ≤ k < bdim(S₀)`,
there exists a finite signed graph `S` with `bdim(S) = bdim(S₀)` and a non-balancing `k`-switching
`μ` of `S` that changes the sign of a cycle in `S`. -/
theorem conclusion2_k_switching_changes_cycle_sign {V : Type*} [Finite V]
    (S₀ : SignedGraph V) (hS₀ : 3 ≤ bdim S₀) {k : ℕ} (hk2 : 2 ≤ k) (hklt : k < bdim S₀) :
    ∃ (S : SignedGraph (V ⊕ Fin 4)) (μ : V ⊕ Fin 4 → Fin k → ℤ),
      bdim S = bdim S₀ ∧ IsKSwitching S k μ ∧ ¬ IsKPositive S k μ ∧
        ∃ (v : V ⊕ Fin 4) (c : S.ground.Walk v v),
          c.IsCycle ∧ walkSign (switchByVec S μ) c ≠ walkSign S c := by
  let S : SignedGraph (V ⊕ Fin 4) := S₀.sum negC4
  have hle_left : bdim S₀ ≤ bdim S := by
    let emb : SignedEmb S₀ S :=
      { toEmbedding := Function.Embedding.inl
        map_adj' := fun {_ _} h ↦ h
        map_edgeSign' := fun {_ _} _ ↦ rfl }
    exact thm6_bdim_le_of_emb emb
  have hle_right : bdim S ≤ bdim S₀ := by
    obtain ⟨ζ₁, hζ₁⟩ := (hasKPositive_def _ _).mp (hasKPositive_bdim S₀)
    obtain ⟨ζ₂, hζ₂⟩ := (hasKPositive_def _ _).mp
      (lem_up negC4 (by rw [bdim_negC4]; omega : bdim negC4 ≤ bdim S₀))
    refine bdim_le_of_hasKPositive (one_le_bdim S₀)
      ((hasKPositive_def _ _).mpr ⟨Sum.elim ζ₁ ζ₂, ?_⟩)
    rw [isKPositive_iff] at hζ₁ hζ₂ ⊢
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | inl v => exact hζ₁.1 v
      | inr w => exact hζ₂.1 w
    · cases x with
      | inl u =>
        cases y with
        | inl v => exact hζ₁.2 hxy
        | inr w => exact Bool.noConfusion hxy
      | inr u =>
        cases y with
        | inl v => exact Bool.noConfusion hxy
        | inr w => exact hζ₂.2 hxy
  have hbdim : bdim S = bdim S₀ := le_antisymm hle_right hle_left
  obtain ⟨μ₂, hμ₂⟩ := (hasKPositive_def _ _).mp (lem_up negC4 (bdim_negC4.le.trans hk2))
  let μ₁ : V → Fin k → ℤ := fun _ _ ↦ 1
  let μ : V ⊕ Fin 4 → Fin k → ℤ := Sum.elim μ₁ μ₂
  have hsw : IsKSwitching S k μ := by
    have hsw₂ : IsKSwitching negC4 k μ₂ := (isKPositive_def _ _ _).mp hμ₂ |>.1
    rw [isKSwitching_def] at hsw₂ ⊢
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | inl v =>
        rw [isOmegaVec_def]
        intro _
        exact isOmegaCoord_one
      | inr w => exact hsw₂.1 w
    · cases x with
      | inl u =>
        cases y with
        | inl v =>
          rw [dotProd_def]
          simp only [μ, Sum.elim_inl, μ₁, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          omega
        | inr w => exact Bool.noConfusion hxy
      | inr u =>
        cases y with
        | inl v => exact Bool.noConfusion hxy
        | inr w => exact hsw₂.2 hxy
  have hnotPos : ¬ IsKPositive S k μ := by
    intro hpos
    have hle : bdim S ≤ k :=
      bdim_le_of_hasKPositive (by omega) ((hasKPositive_def _ _).mpr ⟨μ, hpos⟩)
    omega
  let c : S.ground.Walk (Sum.inr 0) (Sum.inr 0) := c4Walk.map (sumInrHom S₀ negC4)
  have hc : c.IsCycle :=
    (Walk.isCycle_map_iff_of_injective Sum.inr_injective).mpr c4Walk_isCycle
  have hsignOrig : walkSign S c = -1 :=
    (walkSign_sum_inr S₀ negC4 c4Walk).trans walkSign_negC4_c4Walk
  have hsignSw : walkSign (switchByVec S μ) c = 1 := by
    have hall₂ : IsAllPos (switchByVec negC4 μ₂) := (isKPositive_def _ _ _).mp hμ₂ |>.2
    exact (walkSign_switchByVec_sum_inr S₀ negC4 μ₁ μ₂ c4Walk).trans
      (walkSign_of_isAllPos hall₂ c4Walk)
  refine ⟨S, μ, hbdim, hsw, hnotPos, Sum.inr 0, c, hc, ?_⟩
  rw [hsignOrig, hsignSw]
  decide

end KSwitchingNonInvariance

end Papers.arxiv_2208_00149
