module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2207_00832.Defs

import TauCeti.Data.Nat.Choose.Central

/-!
# Hypergraph Fractional LP Duality and Combinatorial Binomial Estimates

Formalizes the hypergraph linear-programming duality lemma and the
binomial ratio inequality from Section 3.1 (`main.tex:391-466`) of Wu and
Zhang (`arXiv:2207.00832v1`), together with the lower bound $2^n \le \sqrt{2n}\binom{n}{n/2}$.

## Main declarations

- `Papers.arxiv_2207_00832.matchingNumber`, `transversalNumber`,
  `fractionalMatchingNumber`, `fractionalTransversalNumber`, `fractional_duality`:
  hypergraph matching/transversal numbers, LP relaxations, and Lemma `fractional`
  (`main.tex:404-407`).
- `Papers.arxiv_2207_00832.estimate_sum_ineq`: combinatorial ratio inequality (Lemma `estimate`,
  `main.tex:459-466`).
- `Papers.arxiv_2207_00832.two_pow_le_sqrt_mul_choose_middle`: central binomial lower bound
  $2^n \le \sqrt{2n}\binom{n}{n/2}$ for even $n \ge 2$.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset Matrix
open scoped Hypergraph

/-! ### 1. Hypergraph matching, transversal, and fractional LP duality -/

section HypergraphDuality

/-- The finite set of hyperedges of a hypergraph `H` on a finite vertex type `V`. -/
noncomputable def hyperedgeFinset {V : Type*} [Fintype V] (H : Hypergraph V) : Finset (Set V) :=
  (Set.toFinite E(H)).toFinset

theorem mem_hyperedgeFinset_iff {V : Type*} [Fintype V] {H : Hypergraph V} {e : Set V} :
    e ∈ hyperedgeFinset H ↔ e ∈ E(H) := by
  simp [hyperedgeFinset]

/-- The matching number $\nu(\mathcal{H})$ of a finite hypergraph: maximum cardinality of a
pairwise disjoint subcollection of hyperedges. -/
noncomputable def matchingNumber {V : Type*} [Fintype V] (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Set V),
    M ⊆ hyperedgeFinset H ∧ (M : Set (Set V)).Pairwise Disjoint ∧ M.card = k}

private theorem bddAbove_matching_set {V : Type*} [Fintype V] (H : Hypergraph V) :
    BddAbove {k : ℕ | ∃ M : Finset (Set V),
      M ⊆ hyperedgeFinset H ∧ (M : Set (Set V)).Pairwise Disjoint ∧ M.card = k} := by
  refine ⟨(hyperedgeFinset H).card, ?_⟩
  rintro k ⟨M, hM, _, rfl⟩
  exact Finset.card_le_card hM

theorem card_le_matchingNumber {V : Type*} [Fintype V] {H : Hypergraph V} {M : Finset (Set V)}
    (hsub : M ⊆ hyperedgeFinset H) (hdisj : (M : Set (Set V)).Pairwise Disjoint) :
    M.card ≤ matchingNumber H :=
  le_csSup (bddAbove_matching_set H) ⟨M, hsub, hdisj, rfl⟩

theorem exists_matching_card_eq {V : Type*} [Fintype V] (H : Hypergraph V) :
    ∃ M : Finset (Set V),
      M ⊆ hyperedgeFinset H ∧ (M : Set (Set V)).Pairwise Disjoint ∧ M.card = matchingNumber H := by
  have hne : {k : ℕ | ∃ M : Finset (Set V),
      M ⊆ hyperedgeFinset H ∧ (M : Set (Set V)).Pairwise Disjoint ∧ M.card = k}.Nonempty :=
    ⟨0, ∅, empty_subset _, by simp, card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_matching_set H)

/-- A transversal of `H` is a finite subset `T : Finset V` intersecting every hyperedge. -/
def IsTransversal {V : Type*} (H : Hypergraph V) (T : Finset V) : Prop :=
  ∀ e ∈ E(H), ∃ v ∈ T, v ∈ e

/-- The transversal number $\tau(\mathcal{H})$ of a finite hypergraph: minimum cardinality of a
transversal of `H`. -/
noncomputable def transversalNumber {V : Type*} (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, IsTransversal H T ∧ T.card = k}

theorem exists_transversal_card_eq {V : Type*} [Finite V] {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) :
    ∃ T : Finset V, IsTransversal H T ∧ T.card = transversalNumber H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hnonempty : {k : ℕ | ∃ T : Finset V, IsTransversal H T ∧ T.card = k}.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, fun e he ↦ ?_, card_univ⟩
    obtain ⟨v, hv⟩ := hne e he
    exact ⟨v, mem_univ v, hv⟩
  exact Nat.sInf_mem hnonempty

/-- The edge-vertex incidence matrix `A` of `H` (`A e v = 1` if `v ∈ e`, else `0`). -/
noncomputable def incidenceMatrix {V : Type*} [Fintype V] (H : Hypergraph V) :
    Matrix (hyperedgeFinset H) V ℝ :=
  fun e v ↦ by
    classical
    exact if v ∈ (e : Set V) then 1 else 0

/-- The fractional transversal number $\tau^*(\mathcal{H})$ defined via the inequality-form LP
$\min \{\mathbf{1}^\top \mathbf{w} : A \mathbf{w} \ge \mathbf{1},\ \mathbf{w} \ge 0\}$. -/
noncomputable def fractionalTransversalNumber {V : Type*} [Fintype V] (H : Hypergraph V) : ℝ :=
  sInf ((fun w : V → ℝ ↦ (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ w) ''
    {w : V → ℝ | LinearProgramming.IsIneqPrimalFeasible (incidenceMatrix H) (fun _ ↦ 1) w})

/-- The fractional matching number $\nu^*(\mathcal{H})$ defined via the dual inequality-form LP
$\max \{\mathbf{1}^\top \mathbf{z} : A^\top \mathbf{z} \le \mathbf{1},\ \mathbf{z} \ge 0\}$. -/
noncomputable def fractionalMatchingNumber {V : Type*} [Fintype V] (H : Hypergraph V) : ℝ :=
  sSup ((fun z : hyperedgeFinset H → ℝ ↦ (fun _ : hyperedgeFinset H ↦ (1 : ℝ)) ⬝ᵥ z) ''
    {z : hyperedgeFinset H → ℝ |
      LinearProgramming.IsIneqDualFeasible (incidenceMatrix H) (fun _ ↦ 1) z})

theorem incidence_mulVec_eq {V : Type*} [Fintype V] (H : Hypergraph V) (w : V → ℝ)
    (e : hyperedgeFinset H) :
    (incidenceMatrix H *ᵥ w) e = ∑ v ∈ (Set.toFinite (e : Set V)).toFinset, w v := by
  classical
  simp only [mulVec, dotProduct, incidenceMatrix, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext v
  simp

private theorem incidence_transpose_mulVec_eq {V : Type*} [Fintype V] (H : Hypergraph V)
    (z : hyperedgeFinset H → ℝ) (v : V) :
    ((incidenceMatrix H)ᵀ *ᵥ z) v =
      ∑ e ∈ (Set.toFinite {e : hyperedgeFinset H | v ∈ (e : Set V)}).toFinset, z e := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, incidenceMatrix, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e
  simp

private theorem exists_primalFeasible_of_hasNonemptyEdges {V : Type*} [Fintype V]
    {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    ∃ w : V → ℝ, LinearProgramming.IsIneqPrimalFeasible (incidenceMatrix H) (fun _ ↦ 1) w := by
  refine ⟨fun _ ↦ 1, fun e ↦ ?_, fun _ ↦ zero_le_one⟩
  rw [incidence_mulVec_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have he : (e : Set V) ∈ E(H) := mem_hyperedgeFinset_iff.mp e.2
  have hcard : 1 ≤ ((Set.toFinite (e : Set V)).toFinset).card := by
    rw [Finset.one_le_card]
    obtain ⟨v, hv⟩ := hne (e : Set V) he
    exact ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩
  exact Nat.one_le_cast.mpr hcard

private theorem exists_dualFeasible {V : Type*} [Fintype V] (H : Hypergraph V) :
    ∃ z : hyperedgeFinset H → ℝ,
      LinearProgramming.IsIneqDualFeasible (incidenceMatrix H) (fun _ ↦ 1) z :=
  ⟨fun _ ↦ 0, fun v ↦ by simp [mulVec, dotProduct], fun _ ↦ le_rfl⟩

private theorem bddBelow_primalObj {V : Type*} [Fintype V] (H : Hypergraph V) :
    BddBelow ((fun w : V → ℝ ↦ (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ w) ''
      {w : V → ℝ | LinearProgramming.IsIneqPrimalFeasible (incidenceMatrix H) (fun _ ↦ 1) w}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  simp only [dotProduct, one_mul]
  exact Finset.sum_nonneg fun v _ ↦ hw.nonneg v

private theorem bddAbove_dualObj {V : Type*} [Fintype V] {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) :
    BddAbove ((fun z : hyperedgeFinset H → ℝ ↦ (fun _ : hyperedgeFinset H ↦ (1 : ℝ)) ⬝ᵥ z) ''
      {z : hyperedgeFinset H → ℝ |
        LinearProgramming.IsIneqDualFeasible (incidenceMatrix H) (fun _ ↦ 1) z}) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 : LinearProgramming.IsIneqPrimalFeasible (incidenceMatrix H) (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨fun e ↦ ?_, fun _ ↦ zero_le_one⟩
    rw [incidence_mulVec_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have he : (e : Set V) ∈ E(H) := mem_hyperedgeFinset_iff.mp e.2
    obtain ⟨v, hv⟩ := hne (e : Set V) he
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩)
  have hweak := LinearProgramming.ineq_weak_duality h1 hz
  exact le_trans hweak (by simp [dotProduct])

theorem fractionalTransversalNumber_le_of_feasible {V : Type*} [Fintype V]
    {H : Hypergraph V} {w : V → ℝ}
    (hw : LinearProgramming.IsIneqPrimalFeasible (incidenceMatrix H) (fun _ ↦ 1) w) :
    fractionalTransversalNumber H ≤ ∑ v : V, w v := by
  have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ w = ∑ v : V, w v := by simp [dotProduct]
  rw [← hdot]
  exact csInf_le (bddBelow_primalObj H) ⟨w, hw, rfl⟩

/-- **Lemma `fractional` (`main.tex:404-407`)**: For every finite hypergraph $\mathcal{H}$ with
nonempty hyperedges,
$\nu(\mathcal{H}) \le \nu^*(\mathcal{H}) = \tau^*(\mathcal{H}) \le \tau(\mathcal{H})$. -/
theorem fractional_duality {V : Type*} [Fintype V] {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    (matchingNumber H : ℝ) ≤ fractionalMatchingNumber H ∧
      fractionalMatchingNumber H = fractionalTransversalNumber H ∧
      fractionalTransversalNumber H ≤ (transversalNumber H : ℝ) := by
  classical
  have hstrong : fractionalMatchingNumber H = fractionalTransversalNumber H :=
    (LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible
      (exists_primalFeasible_of_hasNonemptyEdges hne) (exists_dualFeasible H)).symm
  refine ⟨?_, hstrong, ?_⟩
  · obtain ⟨M, hMsub, hMdisj, hMcard⟩ := exists_matching_card_eq H
    let z : hyperedgeFinset H → ℝ := fun e ↦ if (e : Set V) ∈ M then 1 else 0
    have hz : LinearProgramming.IsIneqDualFeasible (incidenceMatrix H) (fun _ ↦ 1) z := by
      refine ⟨fun v ↦ ?_, fun e ↦ by dsimp [z]; split_ifs <;> norm_num⟩
      rw [incidence_transpose_mulVec_eq]
      have hle1 : (Finset.univ.filter
          (fun e : hyperedgeFinset H ↦ v ∈ (e : Set V) ∧ (e : Set V) ∈ M)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        simp only [mem_filter, mem_univ, true_and] at he₁ he₂
        by_contra hne_e
        have hne_set : (e₁ : Set V) ≠ (e₂ : Set V) := Subtype.coe_ne_coe.mpr hne_e
        exact Set.disjoint_left.mp (hMdisj he₁.2 he₂.2 hne_set) he₁.1 he₂.1
      have hsum :
          (∑ e ∈ (Set.toFinite {e : hyperedgeFinset H | v ∈ (e : Set V)}).toFinset, z e) =
          ((Finset.univ.filter
            (fun e : hyperedgeFinset H ↦ v ∈ (e : Set V) ∧ (e : Set V) ∈ M)).card : ℝ) := by
        have hsum0 :
            (∑ e ∈ (Set.toFinite {e : hyperedgeFinset H | v ∈ (e : Set V)}).toFinset,
              (if (e : Set V) ∈ M then (1 : ℝ) else 0)) =
            (((Set.toFinite {e : hyperedgeFinset H | v ∈ (e : Set V)}).toFinset.filter
              fun e : hyperedgeFinset H ↦ (e : Set V) ∈ M).card : ℝ) := by
          rw [Finset.sum_boole]
        change (∑ e ∈ (Set.toFinite {e : hyperedgeFinset H | v ∈ (e : Set V)}).toFinset, z e) = _
        rw [hsum0]
        congr 2
        ext e
        simp
      rw [hsum]
      exact Nat.cast_le_one.mpr hle1
    have hobj : (fun _ : hyperedgeFinset H ↦ (1 : ℝ)) ⬝ᵥ z = (matchingNumber H : ℝ) := by
      simp only [dotProduct, one_mul, z, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun e : hyperedgeFinset H ↦ (e : Set V) ∈ M)).card =
          M.card := by
        refine Finset.card_bij (fun e _ ↦ (e : Set V)) ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_univ, true_and] at he; exact he
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro s hs; exact ⟨⟨s, hMsub hs⟩, by simp [hs], rfl⟩
      rw [hcard, hMcard]
    rw [← hobj]
    exact le_csSup (bddAbove_dualObj hne) ⟨z, hz, rfl⟩
  · obtain ⟨T, hT, hTcard⟩ := exists_transversal_card_eq hne
    let w : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
    have hw : LinearProgramming.IsIneqPrimalFeasible (incidenceMatrix H) (fun _ ↦ 1) w := by
      refine ⟨fun e ↦ ?_, fun v ↦ by dsimp [w]; split_ifs <;> norm_num⟩
      rw [incidence_mulVec_eq]
      have he : (e : Set V) ∈ E(H) := mem_hyperedgeFinset_iff.mp e.2
      obtain ⟨v₀, hv₀T, hv₀e⟩ := hT (e : Set V) he
      have hmem : v₀ ∈ (Set.toFinite (e : Set V)).toFinset ∩ T :=
        Finset.mem_inter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv₀e, hv₀T⟩
      have hsum : (∑ v ∈ (Set.toFinite (e : Set V)).toFinset, w v) =
          (((Set.toFinite (e : Set V)).toFinset ∩ T).card : ℝ) := by
        dsimp [w]
        rw [Finset.sum_ite_mem]
        simp
      rw [hsum]
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨v₀, hmem⟩)
    have hobj : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ w = (transversalNumber H : ℝ) := by
      simp only [dotProduct, one_mul, w, Finset.sum_ite_mem, univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one, hTcard]
    rw [← hobj]
    exact csInf_le (bddBelow_primalObj H) ⟨w, hw, rfl⟩

end HypergraphDuality

/-! ### 2. Combinatorial ratio inequality and central binomial bounds -/

private theorem choose_le_succ_of_two_mul_le (m j : ℕ) (h : 2 * j + 1 ≤ m) :
    m.choose j ≤ m.choose (j + 1) := by
  have hrec := Nat.choose_succ_right_eq m j
  have hle : j + 1 ≤ m - j := by omega
  nlinarith [Nat.zero_le (m.choose j)]

private theorem estimate_pair_ineq (k i : ℕ) (hk : 2 ≤ k) (hi1 : 2 ≤ i) (hi2 : i ≤ 2 * k - 2) :
    let a := fun j ↦ ((k - 1).choose ((j + 1) / 2 - 1) * (k - 1).choose (j / 2 - 1) : ℝ)
    a i * (((2 * k : ℝ) - (i : ℝ)) / (i : ℝ)) +
        a (2 * k - i) * ((i : ℝ) / ((2 * k : ℝ) - (i : ℝ))) ≤
      a i + a (2 * k - i) := by
  intro a
  have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjpos : (0 : ℝ) < (2 * k : ℝ) - (i : ℝ) := by
    have hlt : (i : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at hlt
    linarith
  rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2r : r + r = 2 * r := by omega
    rw [h2r] at hipos hjpos ⊢
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ k - 1 := by omega
    have h1 : (2 * r + 1) / 2 - 1 = r - 1 := by omega
    have h3 : (2 * k - 2 * r + 1) / 2 - 1 = (k - 1) - r := by omega
    have h4 : (2 * k - 2 * r) / 2 - 1 = (k - 1) - r := by omega
    have hai : a (2 * r) = ((k - 1).choose (r - 1) : ℝ) * ((k - 1).choose (r - 1) : ℝ) := by
      simp [a, h1]
    have haj : a (2 * k - 2 * r) = ((k - 1).choose r : ℝ) * ((k - 1).choose r : ℝ) := by
      simp only [a, h3, h4, Nat.choose_symm hr2]
    have hrec : ((k - 1).choose r : ℝ) * (r : ℝ) =
        ((k - 1).choose (r - 1) : ℝ) * ((k - r : ℕ) : ℝ) := by
      have hnat : (k - 1).choose r * r = (k - 1).choose (r - 1) * (k - r) := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have h := Nat.choose_succ_right_eq (k - 1) r'
        have hsub : k - 1 - r' = k - (r' + 1) := by omega
        rw [hsub] at h; exact h
      exact_mod_cast hnat
    rw [hai, haj]
    have hratio : ((2 * k : ℝ) - ((2 * r : ℕ) : ℝ)) / ((2 * r : ℕ) : ℝ) =
        ((k - r : ℕ) : ℝ) / (r : ℝ) := by
      push_cast [show r ≤ k by omega]
      have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hratio' : ((2 * r : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r : ℕ) : ℝ)) =
        (r : ℝ) / ((k - r : ℕ) : ℝ) := by
      push_cast [show r ≤ k by omega]
      have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkrpos : (k : ℝ) - (r : ℝ) ≠ 0 := by
        have : (r : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      field_simp
    rw [hratio, hratio']
    have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkrpos : ((k - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set c₁ : ℝ := ((k - 1).choose (r - 1) : ℝ)
    set c₂ : ℝ := ((k - 1).choose r : ℝ)
    have hterm1 : c₁ * c₁ * (((k - r : ℕ) : ℝ) / (r : ℝ)) = c₁ * c₂ := by
      calc c₁ * c₁ * (((k - r : ℕ) : ℝ) / (r : ℝ))
          = c₁ * (c₁ * ((k - r : ℕ) : ℝ)) / (r : ℝ) := by ring
        _ = c₁ * (c₂ * (r : ℝ)) / (r : ℝ) := by rw [← hrec]
        _ = c₁ * c₂ := by field_simp
    have hterm2 : c₂ * c₂ * ((r : ℝ) / ((k - r : ℕ) : ℝ)) = c₁ * c₂ := by
      calc c₂ * c₂ * ((r : ℝ) / ((k - r : ℕ) : ℝ))
          = c₂ * (c₂ * (r : ℝ)) / ((k - r : ℕ) : ℝ) := by ring
        _ = c₂ * (c₁ * ((k - r : ℕ) : ℝ)) / ((k - r : ℕ) : ℝ) := by rw [hrec]
        _ = c₁ * c₂ := by field_simp
    rw [hterm1, hterm2]
    nlinarith [sq_nonneg (c₁ - c₂)]
  · have hr1 : 1 ≤ r := by omega
    have hr2 : r + 1 ≤ k - 1 := by omega
    have h1 : (2 * r + 1 + 1) / 2 - 1 = r := by omega
    have h2 : (2 * r + 1) / 2 - 1 = r - 1 := by omega
    have h3 : (2 * k - (2 * r + 1) + 1) / 2 - 1 = (k - 1) - r := by omega
    have h4 : (2 * k - (2 * r + 1)) / 2 - 1 = (k - 1) - (r + 1) := by omega
    have hai : a (2 * r + 1) = ((k - 1).choose r : ℝ) * ((k - 1).choose (r - 1) : ℝ) := by
      simp [a, h1, h2]
    have haj : a (2 * k - (2 * r + 1)) =
        ((k - 1).choose r : ℝ) * ((k - 1).choose (r + 1) : ℝ) := by
      simp only [a, h3, h4, Nat.choose_symm (by omega : r ≤ k - 1), Nat.choose_symm hr2]
    rw [hai, haj]
    set m : ℝ := ((k - 1).choose r : ℝ)
    set c₁ : ℝ := ((k - 1).choose (r - 1) : ℝ)
    set c₂ : ℝ := ((k - 1).choose (r + 1) : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    by_cases hle : 2 * r + 1 ≤ k
    · have hc12 : c₁ ≤ c₂ := by
        have hnat : (k - 1).choose (r - 1) ≤ (k - 1).choose (r + 1) := by
          by_cases heq_k : 2 * r + 1 = k
          · rw [← Nat.choose_symm (by omega : r - 1 ≤ k - 1)]
            have hsym : k - 1 - (r - 1) = r + 1 := by omega
            rw [hsym]
          · have hsub1 : (r - 1) + 1 = r := by omega
            calc (k - 1).choose (r - 1) ≤ (k - 1).choose ((r - 1) + 1) :=
                  choose_le_succ_of_two_mul_le (k - 1) (r - 1) (by omega)
              _ = (k - 1).choose r := by rw [hsub1]
              _ ≤ (k - 1).choose (r + 1) :=
                  choose_le_succ_of_two_mul_le (k - 1) r (by omega)
        exact Nat.cast_le.mpr hnat
      have hcross : c₁ * ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) ≤
          c₂ * ((2 * r + 1 : ℕ) : ℝ) := by
        have hnat : (k - 1).choose (r - 1) * (2 * k - (2 * r + 1)) ≤
            (k - 1).choose (r + 1) * (2 * r + 1) := by
          have h1' : (k - 1).choose (r + 1) * (r * (r + 1)) =
              (k - 1).choose (r - 1) * ((k - r) * (k - r - 1)) := by
            have ha1 : (k - 1).choose r * r = (k - 1).choose (r - 1) * (k - r) := by
              obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              have h := Nat.choose_succ_right_eq (k - 1) r'
              have hsub : k - 1 - r' = k - (r' + 1) := by omega
              rw [hsub] at h; exact h
            have ha2 : (k - 1).choose (r + 1) * (r + 1) =
                (k - 1).choose r * (k - r - 1) := by
              have h := Nat.choose_succ_right_eq (k - 1) r
              have hsub : k - 1 - r = k - r - 1 := by omega
              rw [hsub] at h; exact h
            calc (k - 1).choose (r + 1) * (r * (r + 1))
                = ((k - 1).choose (r + 1) * (r + 1)) * r := by ring
              _ = ((k - 1).choose r * r) * (k - r - 1) := by rw [ha2]; ring
              _ = ((k - 1).choose (r - 1) * (k - r)) * (k - r - 1) := by rw [ha1]
              _ = (k - 1).choose (r - 1) * ((k - r) * (k - r - 1)) := by ring
          have hpoly : r * (r + 1) * (2 * k - (2 * r + 1)) ≤
              (k - r) * (k - r - 1) * (2 * r + 1) := by
            obtain ⟨d, hd⟩ : ∃ d, k = 2 * r + 1 + d := ⟨k - (2 * r + 1), by omega⟩
            subst hd
            have hs1 : 2 * (2 * r + 1 + d) - (2 * r + 1) = 2 * r + 1 + 2 * d := by omega
            have hs2 : 2 * r + 1 + d - r = r + 1 + d := by omega
            have hs3 : r + 1 + d - 1 = r + d := by omega
            rw [hs1, hs2, hs3]
            have hdiff_nat :
                r * (r + 1) * (2 * r + 1 + 2 * d) +
                  d * (2 * r ^ 2 + 2 * r + 1 + 2 * r * d + d) =
                (r + 1 + d) * (r + d) * (2 * r + 1) := by ring
            exact Nat.le.intro hdiff_nat
          have hrpos : 0 < r * (r + 1) := by positivity
          have hmul : (k - 1).choose (r - 1) * (2 * k - (2 * r + 1)) * (r * (r + 1)) ≤
              (k - 1).choose (r + 1) * (2 * r + 1) * (r * (r + 1)) := by
            calc (k - 1).choose (r - 1) * (2 * k - (2 * r + 1)) * (r * (r + 1))
                = (k - 1).choose (r - 1) * (r * (r + 1) * (2 * k - (2 * r + 1))) := by ring
              _ ≤ (k - 1).choose (r - 1) * ((k - r) * (k - r - 1) * (2 * r + 1)) :=
                  Nat.mul_le_mul_left _ hpoly
              _ = (k - 1).choose (r - 1) * ((k - r) * (k - r - 1)) * (2 * r + 1) := by ring
              _ = (k - 1).choose (r + 1) * (r * (r + 1)) * (2 * r + 1) := by rw [← h1']
              _ = (k - 1).choose (r + 1) * (2 * r + 1) * (r * (r + 1)) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hrpos
        have hreal : ((k - 1).choose (r - 1) : ℝ) * ((2 * k - (2 * r + 1) : ℕ) : ℝ) ≤
            ((k - 1).choose (r + 1) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two] at hreal
      have hdiff : 0 ≤ ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) - ((2 * r + 1 : ℕ) : ℝ) := by
        have : ((2 * r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * r + 1 ≤ k)
        linarith
      have hkey : c₁ * (((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) +
          c₂ * (((2 * r + 1 : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ))) ≤ c₁ + c₂ := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hipos.ne' hjpos.ne',
          div_le_iff₀ (mul_pos hipos hjpos)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc12) hdiff]
      calc m * c₁ * (((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) +
            m * c₂ * (((2 * r + 1 : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)))
          = m * (c₁ * (((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) +
              c₂ * (((2 * r + 1 : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)))) := by ring
        _ ≤ m * (c₁ + c₂) := mul_le_mul_of_nonneg_left hkey hm
        _ = m * c₁ + m * c₂ := by ring
    · set r' := k - 1 - r
      have hr'1 : 1 ≤ r' := by omega
      have hr'2 : 2 * r' + 1 ≤ k - 1 := by omega
      have hc21 : c₂ ≤ c₁ := by
        have hnat : (k - 1).choose (r + 1) ≤ (k - 1).choose (r - 1) := by
          rw [← Nat.choose_symm (by omega : r + 1 ≤ k - 1),
            ← Nat.choose_symm (by omega : r - 1 ≤ k - 1)]
          have hs1 : k - 1 - (r + 1) = r' - 1 := by omega
          have hs2 : k - 1 - (r - 1) = r' + 1 := by omega
          have hsub1 : (r' - 1) + 1 = r' := by omega
          rw [hs1, hs2]
          calc (k - 1).choose (r' - 1) ≤ (k - 1).choose ((r' - 1) + 1) :=
                choose_le_succ_of_two_mul_le (k - 1) (r' - 1) (by omega)
            _ = (k - 1).choose r' := by rw [hsub1]
            _ ≤ (k - 1).choose (r' + 1) :=
                choose_le_succ_of_two_mul_le (k - 1) r' hr'2
        exact Nat.cast_le.mpr hnat
      have hcross : c₂ * ((2 * r + 1 : ℕ) : ℝ) ≤
          c₁ * ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) := by
        have hnat : (k - 1).choose (r + 1) * (2 * r + 1) ≤
            (k - 1).choose (r - 1) * (2 * k - (2 * r + 1)) := by
          rw [← Nat.choose_symm (by omega : r + 1 ≤ k - 1),
            ← Nat.choose_symm (by omega : r - 1 ≤ k - 1)]
          have hs1 : k - 1 - (r + 1) = r' - 1 := by omega
          have hs2 : k - 1 - (r - 1) = r' + 1 := by omega
          have hs3 : 2 * r + 1 = 2 * k - (2 * r' + 1) := by omega
          have hs4 : 2 * k - (2 * r + 1) = 2 * r' + 1 := by omega
          rw [hs1, hs2]
          conv_lhs => rw [hs3]
          conv_rhs => rw [hs4]
          have h1' : (k - 1).choose (r' + 1) * (r' * (r' + 1)) =
              (k - 1).choose (r' - 1) * ((k - r') * (k - r' - 1)) := by
            have ha1 : (k - 1).choose r' * r' = (k - 1).choose (r' - 1) * (k - r') := by
              obtain ⟨s', hs'⟩ : ∃ s', r' = s' + 1 := ⟨r' - 1, by omega⟩
              rw [hs']
              have h := Nat.choose_succ_right_eq (k - 1) s'
              have hsub : k - 1 - s' = k - (s' + 1) := by omega
              rw [hsub] at h; exact h
            have ha2 : (k - 1).choose (r' + 1) * (r' + 1) =
                (k - 1).choose r' * (k - r' - 1) := by
              have h := Nat.choose_succ_right_eq (k - 1) r'
              have hsub : k - 1 - r' = k - r' - 1 := by omega
              rw [hsub] at h; exact h
            calc (k - 1).choose (r' + 1) * (r' * (r' + 1))
                = ((k - 1).choose (r' + 1) * (r' + 1)) * r' := by ring
              _ = ((k - 1).choose r' * r') * (k - r' - 1) := by rw [ha2]; ring
              _ = ((k - 1).choose (r' - 1) * (k - r')) * (k - r' - 1) := by rw [ha1]
              _ = (k - 1).choose (r' - 1) * ((k - r') * (k - r' - 1)) := by ring
          have hpoly : r' * (r' + 1) * (2 * k - (2 * r' + 1)) ≤
              (k - r') * (k - r' - 1) * (2 * r' + 1) := by
            set d := k - (2 * r' + 1)
            have he1 : 2 * k - (2 * r' + 1) = 2 * r' + 1 + 2 * d := by omega
            have he2 : k - r' = r' + 1 + d := by omega
            have he3 : r' + 1 + d - 1 = r' + d := by omega
            rw [he1, he2, he3]
            have hdiff_nat :
                r' * (r' + 1) * (2 * r' + 1 + 2 * d) +
                  d * (2 * r' ^ 2 + 2 * r' + 1 + 2 * r' * d + d) =
                (r' + 1 + d) * (r' + d) * (2 * r' + 1) := by ring
            exact Nat.le.intro hdiff_nat
          have hrpos : 0 < r' * (r' + 1) := by positivity
          have hmul : (k - 1).choose (r' - 1) * (2 * k - (2 * r' + 1)) * (r' * (r' + 1)) ≤
              (k - 1).choose (r' + 1) * (2 * r' + 1) * (r' * (r' + 1)) := by
            calc (k - 1).choose (r' - 1) * (2 * k - (2 * r' + 1)) * (r' * (r' + 1))
                = (k - 1).choose (r' - 1) * (r' * (r' + 1) * (2 * k - (2 * r' + 1))) := by ring
              _ ≤ (k - 1).choose (r' - 1) * ((k - r') * (k - r' - 1) * (2 * r' + 1)) :=
                  Nat.mul_le_mul_left _ hpoly
              _ = (k - 1).choose (r' - 1) * ((k - r') * (k - r' - 1)) * (2 * r' + 1) := by ring
              _ = (k - 1).choose (r' + 1) * (r' * (r' + 1)) * (2 * r' + 1) := by rw [← h1']
              _ = (k - 1).choose (r' + 1) * (2 * r' + 1) * (r' * (r' + 1)) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hrpos
        have hreal : ((k - 1).choose (r + 1) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤
            ((k - 1).choose (r - 1) : ℝ) * ((2 * k - (2 * r + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two] at hreal
      have hdiff : 0 ≤ ((2 * r + 1 : ℕ) : ℝ) - ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) := by
        have : (k : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * r + 1)
        linarith
      have hkey : c₁ * (((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) +
          c₂ * (((2 * r + 1 : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ))) ≤ c₁ + c₂ := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hipos.ne' hjpos.ne',
          div_le_iff₀ (mul_pos hipos hjpos)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc21) hdiff]
      calc m * c₁ * (((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) +
            m * c₂ * (((2 * r + 1 : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)))
          = m * (c₁ * (((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) +
              c₂ * (((2 * r + 1 : ℕ) : ℝ) / ((2 * k : ℝ) - ((2 * r + 1 : ℕ) : ℝ)))) := by ring
        _ ≤ m * (c₁ + c₂) := mul_le_mul_of_nonneg_left hkey hm
        _ = m * c₁ + m * c₂ := by ring

/-- **Lemma `estimate` (`main.tex:459-466`)**: For even $n \ge 4$,
$\sum_{i=2}^{n-1} \binom{n/2-1}{\lceil i/2\rceil-1}\binom{n/2-1}{\lfloor i/2\rfloor-1}\frac{n-i}{i}
\le \sum_{i=2}^{n-1} \binom{n/2-1}{\lceil i/2\rceil-1}\binom{n/2-1}{\lfloor i/2\rfloor-1}$. -/
theorem estimate_sum_ineq (n : ℕ) (heven : Even n) (hn : 4 ≤ n) :
    (∑ i ∈ Finset.Icc 2 (n - 1),
      (((n / 2 - 1).choose ((i + 1) / 2 - 1) * (n / 2 - 1).choose (i / 2 - 1) : ℕ) : ℝ) *
        (((n : ℝ) - (i : ℝ)) / (i : ℝ))) ≤
      ∑ i ∈ Finset.Icc 2 (n - 1),
        (((n / 2 - 1).choose ((i + 1) / 2 - 1) * (n / 2 - 1).choose (i / 2 - 1) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 2 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hdiv, h2k]
  set f : ℕ → ℝ := fun i ↦
    ((k - 1).choose ((i + 1) / 2 - 1) * (k - 1).choose (i / 2 - 1) : ℝ)
  have hsplit : Finset.Icc 2 (2 * k - 1) = insert (2 * k - 1) (Finset.Icc 2 (2 * k - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : 2 * k - 1 ∉ Finset.Icc 2 (2 * k - 2) := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
  have hlast : f (2 * k - 1) * (((2 * k : ℝ) - ((2 * k - 1 : ℕ) : ℝ)) / ((2 * k - 1 : ℕ) : ℝ)) ≤
      f (2 * k - 1) := by
    have hf : 0 ≤ f (2 * k - 1) := by dsimp [f]; positivity
    have hq : ((2 * k : ℝ) - ((2 * k - 1 : ℕ) : ℝ)) / ((2 * k - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      have hcast : ((2 * k - 1 : ℕ) : ℝ) = (2 * k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith
  have hsymm : ∀ g : ℕ → ℝ,
      2 * ∑ i ∈ Finset.Icc 2 (2 * k - 2), g i =
        ∑ i ∈ Finset.Icc 2 (2 * k - 2), (g i + g (2 * k - i)) := by
    intro g
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ 2 * k - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨2 * k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi; rw [show 2 * k - (2 * k - i) = i by omega]
  have hmid : ∑ i ∈ Finset.Icc 2 (2 * k - 2),
      f i * (((2 * k : ℝ) - (i : ℝ)) / (i : ℝ)) ≤
      ∑ i ∈ Finset.Icc 2 (2 * k - 2), f i := by
    suffices h2 : 2 * ∑ i ∈ Finset.Icc 2 (2 * k - 2),
        f i * (((2 * k : ℝ) - (i : ℝ)) / (i : ℝ)) ≤
        2 * ∑ i ∈ Finset.Icc 2 (2 * k - 2), f i by linarith
    rw [hsymm, hsymm]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hsub : ((2 * k - i : ℕ) : ℝ) = (2 * k : ℝ) - (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]
    have hp := estimate_pair_ineq k i hk hi.1 hi.2
    have hden_eq : (2 * (k : ℝ) - (2 * (k : ℝ) - (i : ℝ))) / (2 * (k : ℝ) - (i : ℝ)) =
        (i : ℝ) / (2 * (k : ℝ) - (i : ℝ)) := by ring
    simpa [f, hden_eq] using hp
  have hgoal :
      f (2 * k - 1) * (((2 * k : ℝ) - ((2 * k - 1 : ℕ) : ℝ)) / ((2 * k - 1 : ℕ) : ℝ)) +
        ∑ i ∈ Finset.Icc 2 (2 * k - 2), f i * (((2 * k : ℝ) - (i : ℝ)) / (i : ℝ)) ≤
      f (2 * k - 1) + ∑ i ∈ Finset.Icc 2 (2 * k - 2), f i := by linarith
  simpa [f] using hgoal

/-- Central binomial lower bound $2^n \le \sqrt{2n}\binom{n}{n/2}$ for even $n \ge 2$. -/
theorem two_pow_le_sqrt_mul_choose_middle {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (2 : ℝ) ^ n ≤ √(2 * (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hdiv, h2k, ← Nat.centralBinom_eq_two_mul_choose]
  clear hn hdiv h2k
  have hnat : 16 ^ k ≤ 4 * k * k.centralBinom ^ 2 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.centralBinom]
    | succ k hk ih =>
      have hrec := Nat.succ_mul_centralBinom_succ k
      have hsq : ((k + 1) * (k + 1).centralBinom) ^ 2 =
          (2 * (2 * k + 1) * k.centralBinom) ^ 2 := congrArg (· ^ 2) hrec
      have hpoly : 16 * k * (k + 1) ≤ 4 * (2 * k + 1) ^ 2 := by nlinarith
      have hmul : 16 ^ (k + 1) * (k + 1) ≤ 4 * (k + 1) ^ 2 * (k + 1).centralBinom ^ 2 := by
        calc 16 ^ (k + 1) * (k + 1) = 16 * (16 ^ k) * (k + 1) := by ring
          _ ≤ 16 * (4 * k * k.centralBinom ^ 2) * (k + 1) := by
              gcongr
          _ = (16 * k * (k + 1)) * 4 * k.centralBinom ^ 2 := by ring
          _ ≤ (4 * (2 * k + 1) ^ 2) * 4 * k.centralBinom ^ 2 := by
              gcongr
          _ = 4 * ((2 * (2 * k + 1) * k.centralBinom) ^ 2) := by ring
          _ = 4 * (((k + 1) * (k + 1).centralBinom) ^ 2) := by rw [← hsq]
          _ = 4 * (k + 1) ^ 2 * (k + 1).centralBinom ^ 2 := by ring
      have hk1 : 0 < k + 1 := by omega
      nlinarith
  have hreal : ((2 : ℝ) ^ (2 * k)) ^ 2 ≤ (√(2 * ((2 * k : ℕ) : ℝ)) * (k.centralBinom : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h16 : ((2 : ℝ) ^ (2 * k)) ^ 2 = ((16 ^ k : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul]
      calc (2 : ℝ) ^ (2 * k * 2) = ((2 : ℝ) ^ 4) ^ k := by rw [← pow_mul]; ring_nf
        _ = (16 : ℝ) ^ k := by norm_num
    rw [h16]
    have hnatR : ((16 ^ k : ℕ) : ℝ) ≤ ((4 * k * k.centralBinom ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hnatR ⊢
    linarith
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity,
    show (0 : ℝ) ≤ √(2 * ((2 * k : ℕ) : ℝ)) * (k.centralBinom : ℝ) by positivity]

end Papers.arxiv_2207_00832
