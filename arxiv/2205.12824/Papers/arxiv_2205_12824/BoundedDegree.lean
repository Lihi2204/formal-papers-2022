module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Lehner, "A note on classes of
   subgraphs of locally finite graphs", arXiv:2205.12824 (v1), https://arxiv.org/abs/2205.12824.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_12824.Defs

import Mathlib.Probability.ProductMeasure

/-!
# Unbounded Degrees for Graphs Containing $\mathcal{G}_4$

We prove that every countable simple graph containing all connected countable simple graphs of
maximum degree strictly less than $4$ has unbounded vertex degrees. The proof constructs a
probability space of graphs $G_s$ on $\mathbb{Z}$ indexed by infinite products of dyadic block
permutations, uses countable subadditivity of the product probability measure `Measure.infinitePi`
to obtain a vertex $v$ supporting embeddings of finite prefixes with positive probability, and
compares the resulting factorial lower bound on block-$i$ permutations against the exponential
upper bound coming from a uniform degree cap $\Delta$.

## Main declarations

* `not_contains_maxDegree_lt_four_of_bdd_degree`: any countable simple graph of bounded
  vertex degree fails to contain some connected simple graph on $\mathbb{Z}$ whose vertex degrees
  are all strictly less than $4$.
* `unbounded_degree_of_contains_maxDegree_lt_four`: any countable simple graph
  containing all connected simple graphs on $\mathbb{Z}$ with all vertex degrees strictly less than
  $4$ has unbounded vertex degrees.
* `not_containsClass_boundedDegreeClass_four_of_bdd_degree`: any countable simple graph
  of bounded vertex degree fails to contain $\mathcal{G}_4$.
* `unbounded_degree_of_containsClass_boundedDegreeClass_four`: any countable simple
  graph containing $\mathcal{G}_4$ has unbounded vertex degrees.
* `unbounded_degree_of_containsClass_boundedDegreeClass`: any countable simple graph
  containing $\mathcal{G}_d$ for $d \ge 4$ has unbounded vertex degrees.
* `not_exists_boundedDegreeClass_containsClass_of_four_le`: for $d \ge 4$ and any
  $D \in \mathbb{N}$, no graph $H \in \mathcal{G}_D$ contains $\mathcal{G}_d$.
* `not_exists_isUniversalFor_boundedDegreeClass_of_four_le`: for $d \ge 4$, the class
  $\mathcal{G}_d$ admits no universal element.

## Source correspondence

* `arXiv:2205.12824v1`, `\label{thm:unbounded}` (Section 1, lines 114–117, and
  Section 4, lines 332–365):
  `Papers.arxiv_2205_12824.unbounded_degree_of_containsClass_boundedDegreeClass_four`,
  `Papers.arxiv_2205_12824.not_containsClass_boundedDegreeClass_four_of_bdd_degree`,
  `Papers.arxiv_2205_12824.unbounded_degree_of_contains_maxDegree_lt_four`, and
  `Papers.arxiv_2205_12824.not_contains_maxDegree_lt_four_of_bdd_degree`.
* `arXiv:2205.12824v1`, Section 1 (line 112) and Section 4 (line 334):
  `Papers.arxiv_2205_12824.unbounded_degree_of_containsClass_boundedDegreeClass`,
  `Papers.arxiv_2205_12824.not_exists_boundedDegreeClass_containsClass_of_four_le`, and
  `Papers.arxiv_2205_12824.not_exists_isUniversalFor_boundedDegreeClass_of_four_le`.
-/

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2205_12824

open SimpleGraph

section BoundedDegreeProof

/-- Permutations of the $k$-th dyadic block of size $2^k$. -/
private abbrev BlockPerm (k : ℕ) := Equiv.Perm (Fin (2 ^ k))

/-- Product space of dyadic block permutations. -/
private abbrev PermSpace := ∀ k : ℕ, BlockPerm k

private local instance (k : ℕ) : MeasurableSpace (BlockPerm k) := ⊤

private local instance (k : ℕ) : DiscreteMeasurableSpace (BlockPerm k) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on the $k$-th dyadic permutation block. -/
private noncomputable def blockMeasure (k : ℕ) : Measure (BlockPerm k) :=
  (Fintype.card (BlockPerm k) : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_blockMeasure (k : ℕ) :
    IsProbabilityMeasure (blockMeasure k) := by
  constructor
  rw [blockMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  have hpos : (0 : ℝ≥0∞) < Fintype.card (BlockPerm k) := by
    exact_mod_cast Fintype.card_pos (α := BlockPerm k)
  exact ENNReal.inv_mul_cancel hpos.ne' (ENNReal.natCast_ne_top _)

private local instance (k : ℕ) : IsProbabilityMeasure (blockMeasure k) :=
  isProbabilityMeasure_blockMeasure k

/-- Product probability measure on `PermSpace` with uniform marginals on each dyadic block. -/
private noncomputable def permProb : Measure PermSpace :=
  Measure.infinitePi blockMeasure

private lemma isProbabilityMeasure_permProb : IsProbabilityMeasure permProb := by
  unfold permProb
  infer_instance

private lemma blockMeasure_singleton (k : ℕ) (σ : BlockPerm k) :
    blockMeasure k {σ} = ((2 ^ k).factorial : ℝ≥0∞)⁻¹ := by
  rw [blockMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    Fintype.card_perm, Fintype.card_fin]

private lemma permProb_coord_eq (k : ℕ) (σ : BlockPerm k) :
    permProb {s : PermSpace | s k = σ} = ((2 ^ k).factorial : ℝ≥0∞)⁻¹ := by
  classical
  let t : ∀ j : ℕ, Set (BlockPerm j) := fun j ↦ if h : j = k then {h ▸ σ} else Set.univ
  have hset : {s : PermSpace | s k = σ} = Set.pi ({k} : Finset ℕ) t := by
    ext s
    simp [t]
  rw [hset, permProb, Measure.infinitePi_pi _ (fun j _ ↦ MeasurableSet.of_discrete)]
  simp [t, blockMeasure_singleton]

private def permEvalAux (s : PermSpace) (k n : ℕ) (hlt : n - 2 ^ k < 2 ^ k) : ℕ :=
  2 ^ k + (s k ⟨n - 2 ^ k, hlt⟩).val

private lemma permEvalAux_congr {s : PermSpace} {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (h₁ : n - 2 ^ k₁ < 2 ^ k₁) (h₂ : n - 2 ^ k₂ < 2 ^ k₂) :
    permEvalAux s k₁ n h₁ = permEvalAux s k₂ n h₂ := by
  subst hk
  rfl

/-- Evaluation of the bijection $\tilde{s} : \mathbb{N}_+ \to \mathbb{N}_+$ induced by a dyadic
block-permutation sequence `s`, extended by `0 ↦ 0`. -/
private def permEval (s : PermSpace) (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else
    permEvalAux s (Nat.log 2 n) n <| by
      have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
      have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      rw [pow_succ, mul_two] at h2
      omega

private def permInv (s : PermSpace) : PermSpace := fun k ↦ (s k)⁻¹

private lemma permEval_eq_of_bounds (s : PermSpace) {n k : ℕ}
    (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    permEval s n =
      2 ^ k + (s k ⟨n - 2 ^ k, by rw [pow_succ, mul_two] at hhi; omega⟩).val := by
  have hne : n ≠ 0 := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hlog : Nat.log 2 n = k := by
    have hge : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hlo
    have hlt : Nat.log 2 n < k + 1 := Nat.log_lt_of_lt_pow hne hhi
    omega
  rw [permEval, dite_eq_right hne]
  exact permEvalAux_congr hlog _ _

private lemma permEval_bounds {s : PermSpace} {n : ℕ} (hn : n ≠ 0) :
    2 ^ Nat.log 2 n ≤ permEval s n ∧ permEval s n < 2 ^ (Nat.log 2 n + 1) := by
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  rw [permEval_eq_of_bounds s hlo hhi]
  have hlt := (s (Nat.log 2 n) ⟨n - 2 ^ Nat.log 2 n, by
    rw [pow_succ, mul_two] at hhi; omega⟩).isLt
  have h2 : 2 ^ (Nat.log 2 n + 1) = 2 ^ Nat.log 2 n + 2 ^ Nat.log 2 n := by
    rw [pow_succ, mul_two]
  omega

private lemma permEval_ne_zero {s : PermSpace} {n : ℕ} (hn : n ≠ 0) :
    permEval s n ≠ 0 := by
  have h1 := (permEval_bounds (s := s) hn).1
  have h2 : 0 < 2 ^ Nat.log 2 n := Nat.two_pow_pos _
  omega

private lemma permEval_inv (s : PermSpace) (n : ℕ) :
    permEval (permInv s) (permEval s n) = n := by
  by_cases hn : n = 0
  · subst hn
    simp [permEval]
  · set k := Nat.log 2 n with hk_def
    have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn
    have hhi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    obtain ⟨hlo', hhi'⟩ := permEval_bounds (s := s) hn
    rw [← hk_def] at hlo' hhi'
    rw [permEval_eq_of_bounds (permInv s) hlo' hhi']
    have hval := permEval_eq_of_bounds s hlo hhi
    have hlt_n : n - 2 ^ k < 2 ^ k := by rw [pow_succ, mul_two] at hhi; omega
    have hfin : (⟨permEval s n - 2 ^ k, by
        rw [pow_succ, mul_two] at hhi'; omega⟩ : Fin (2 ^ k)) =
        s k ⟨n - 2 ^ k, hlt_n⟩ := by
      ext
      simp [hval]
    rw [permInv, hfin, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact Nat.add_sub_of_le hlo

private lemma permEval_block (s : PermSpace) (i : ℕ) (j : Fin (2 ^ i)) :
    permEval s (2 ^ i + j.val) = 2 ^ i + (s i j).val := by
  have hlo : 2 ^ i ≤ 2 ^ i + j.val := Nat.le_add_right _ _
  have hhi : 2 ^ i + j.val < 2 ^ (i + 1) := by
    have hj := j.isLt
    rw [pow_succ, mul_two]
    omega
  rw [permEval_eq_of_bounds s hlo hhi]
  congr 2
  ext
  simp

/-- Adjacency relation for the graph $G_s$ on $\mathbb{Z}$ with doubly infinite spine and
even-to-even chords $2n \sim -2\tilde{s}(n)$ for $n \ge 1$. -/
private def permAdj (s : PermSpace) (x y : ℤ) : Prop :=
  y = x + 1 ∨ x = y + 1 ∨
  (∃ n : ℕ, 1 ≤ n ∧ x = 2 * (n : ℤ) ∧ y = -2 * (permEval s n : ℤ)) ∨
  (∃ n : ℕ, 1 ≤ n ∧ y = 2 * (n : ℤ) ∧ x = -2 * (permEval s n : ℤ))

/-- The graph $G_s$ on $\mathbb{Z}$ associated with `s : PermSpace`. -/
private def permGraph (s : PermSpace) : SimpleGraph ℤ where
  Adj := permAdj s
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | ⟨n, hn, hx, hy⟩ | ⟨n, hn, hy, hx⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨n, hn, hx, hy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨n, hn, hy, hx⟩))⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h | ⟨n, hn, hx, hy⟩ | ⟨n, hn, hy, hx⟩ <;> omega⟩

private lemma permGraph_connected (s : PermSpace) : (permGraph s).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hpos : ∀ n : ℕ, (permGraph s).Reachable 0 (n : ℤ) := by
    intro n
    induction n with
    | zero => exact Reachable.refl 0
    | succ n ih =>
      refine ih.trans (Adj.reachable ?_)
      left
      push_cast
      ring
  have hneg : ∀ n : ℕ, (permGraph s).Reachable 0 (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (Adj.reachable ?_)
      right
      left
      push_cast
      ring
  have h0 : ∀ z : ℤ, (permGraph s).Reachable 0 z := by
    intro z
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · exact hpos n
    · exact hneg n
  exact (h0 x).symm.trans (h0 y)

private lemma permGraph_degree_lt_four (s : PermSpace) (u : ℤ) :
    ((permGraph s).neighborSet u).encard < 4 := by
  have hsub : ∃ z : ℤ, (permGraph s).neighborSet u ⊆ {u + 1, u - 1, z} := by
    by_cases hpos : ∃ n : ℕ, 1 ≤ n ∧ u = 2 * (n : ℤ)
    · rcases hpos with ⟨n, hn, rfl⟩
      refine ⟨-2 * (permEval s n : ℤ), fun y hy ↦ ?_⟩
      rcases hy with h | h | ⟨m, hm, h1, h2⟩ | ⟨m, hm, h1, h2⟩
      · simp [h]
      · simp [show y = 2 * (n : ℤ) - 1 by omega]
      · have hmn : m = n := by omega
        subst hmn
        simp [h2]
      · omega
    · by_cases hneg : ∃ m : ℕ, 1 ≤ m ∧ u = -2 * (m : ℤ)
      · rcases hneg with ⟨m, hm, rfl⟩
        refine ⟨2 * (permEval (permInv s) m : ℤ), fun y hy ↦ ?_⟩
        rcases hy with h | h | ⟨n, hn, h1, h2⟩ | ⟨n, hn, h1, h2⟩
        · simp [h]
        · simp [show y = -2 * (m : ℤ) - 1 by omega]
        · omega
        · have heq : permEval s n = m := by omega
          have hn' : n = permEval (permInv s) m := by
            rw [← heq, permEval_inv]
          simp [h1, hn']
      · refine ⟨u, fun y hy ↦ ?_⟩
        rcases hy with h | h | ⟨n, hn, h1, _⟩ | ⟨n, hn, _, h2⟩
        · simp [h]
        · simp [show y = u - 1 by omega]
        · exact absurd ⟨n, hn, h1⟩ hpos
        · exact absurd
            ⟨permEval s n, Nat.pos_of_ne_zero (permEval_ne_zero (by omega)), h2⟩ hneg
  rcases hsub with ⟨z, hz⟩
  have hle : ((permGraph s).neighborSet u).encard ≤ ({u + 1, u - 1, z} : Set ℤ).encard :=
    Set.encard_le_encard hz
  have h3 : ({u + 1, u - 1, z} : Set ℤ).encard ≤ 3 := by
    calc ({u + 1, u - 1, z} : Set ℤ).encard
        ≤ ({u - 1, z} : Set ℤ).encard + 1 := Set.encard_insert_le _ _
      _ ≤ ({z} : Set ℤ).encard + 1 + 1 := by gcongr; exact Set.encard_insert_le _ _
      _ = 3 := by simp [Set.encard_singleton]; norm_num
  exact lt_of_le_of_lt (hle.trans h3) (by decide)

/-- Finite symmetric interval $(-2^{i+2}, 2^{i+2}) \cap \mathbb{Z}$. -/
private def box (i : ℕ) : Set ℤ := {x : ℤ | x.natAbs < 2 ^ (i + 2)}

private lemma zero_mem_box (i : ℕ) : (0 : ℤ) ∈ box i := by
  simp [box]

/-- Induced subgraph of $G_s$ on `box i`. -/
private def permGraphBox (s : PermSpace) (i : ℕ) : SimpleGraph (box i) :=
  (permGraph s).induce (box i)

private lemma permGraphBox_adj_iff (s : PermSpace) (i : ℕ) (x y : box i) :
    (permGraphBox s i).Adj x y ↔ (permGraph s).Adj x.1 y.1 := Iff.rfl

private lemma permGraphBox_pos_adj (s : PermSpace) (i k : ℕ)
    (hk1 : (k : ℤ) ∈ box i) (hk2 : ((k + 1 : ℕ) : ℤ) ∈ box i) :
    (permGraphBox s i).Adj ⟨(k : ℤ), hk1⟩ ⟨((k + 1 : ℕ) : ℤ), hk2⟩ := by
  rw [permGraphBox_adj_iff]
  left
  push_cast
  ring

private lemma permGraphBox_neg_adj (s : PermSpace) (i k : ℕ)
    (hk1 : (-(k : ℤ)) ∈ box i) (hk2 : (-((k + 1 : ℕ) : ℤ)) ∈ box i) :
    (permGraphBox s i).Adj ⟨-(k : ℤ), hk1⟩ ⟨-((k + 1 : ℕ) : ℤ), hk2⟩ := by
  rw [permGraphBox_adj_iff]
  right
  left
  push_cast
  ring

private lemma permGraphBox_chord_adj (s : PermSpace) (i : ℕ) (j : Fin (2 ^ i))
    (hx : (2 * ((2 ^ i + j.val : ℕ) : ℤ)) ∈ box i)
    (hy : (-2 * ((2 ^ i + (s i j).val : ℕ) : ℤ)) ∈ box i) :
    (permGraphBox s i).Adj
      ⟨2 * ((2 ^ i + j.val : ℕ) : ℤ), hx⟩
      ⟨-2 * ((2 ^ i + (s i j).val : ℕ) : ℤ), hy⟩ := by
  rw [permGraphBox_adj_iff]
  right
  right
  left
  refine ⟨2 ^ i + j.val, by have := Nat.two_pow_pos i; omega, rfl, ?_⟩
  rw [permEval_block]

/-- The set of sequences `s` for which `permGraphBox s i` embeds into `H` mapping `0 ↦ v`. -/
private def embedSet {V : Type*} (H : SimpleGraph V) (v : V) (i : ℕ) : Set PermSpace :=
  {s | ∃ f : (permGraphBox s i).Copy H, f ⟨0, zero_mem_box i⟩ = v}

/-- The set of sequences `s` whose finite boxes all embed into `H` mapping `0 ↦ v`. -/
private def embedAll {V : Type*} (H : SimpleGraph V) (v : V) : Set PermSpace :=
  ⋂ i : ℕ, embedSet H v i

/-- The finite set of $i$-th block permutations appearing in `embedSet H v i`. -/
private noncomputable def projFinset {V : Type*} (H : SimpleGraph V) (v : V) (i : ℕ) :
    Finset (BlockPerm i) := by
  classical
  exact Finset.univ.filter (fun σ ↦ ∃ s ∈ embedSet H v i, s i = σ)

private lemma projFinset_card_lower {V : Type*} (H : SimpleGraph V) (v : V) (i : ℕ) :
    permProb (embedAll H v) * ((2 ^ i).factorial : ℝ≥0∞) ≤
      ((projFinset H v i).card : ℝ≥0∞) := by
  have hsub : embedAll H v ⊆ ⋃ σ ∈ projFinset H v i, {s : PermSpace | s i = σ} := by
    intro s hs
    have hsi : s ∈ embedSet H v i := Set.mem_iInter.mp hs i
    refine Set.mem_biUnion ?_ rfl
    classical
    simp only [Finset.mem_coe, projFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, hsi, rfl⟩
  have hle : permProb (embedAll H v) ≤
      ((projFinset H v i).card : ℝ≥0∞) * ((2 ^ i).factorial : ℝ≥0∞)⁻¹ := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [Finset.sum_congr rfl fun σ _ ↦ permProb_coord_eq i σ, Finset.sum_const, nsmul_eq_mul]
  have hfac_pos : (0 : ℝ≥0∞) < ((2 ^ i).factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.factorial_pos (2 ^ i)
  calc permProb (embedAll H v) * ((2 ^ i).factorial : ℝ≥0∞)
      ≤ ((projFinset H v i).card : ℝ≥0∞) * ((2 ^ i).factorial : ℝ≥0∞)⁻¹ *
          ((2 ^ i).factorial : ℝ≥0∞) := mul_le_mul_left hle _
    _ = ((projFinset H v i).card : ℝ≥0∞) *
          (((2 ^ i).factorial : ℝ≥0∞)⁻¹ * ((2 ^ i).factorial : ℝ≥0∞)) := by
        rw [mul_assoc]
    _ = ((projFinset H v i).card : ℝ≥0∞) := by
        rw [ENNReal.inv_mul_cancel hfac_pos.ne' (ENNReal.natCast_ne_top _), mul_one]

private lemma projFinset_card_upper {V : Type*} {H : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (H.neighborSet u).encard ≤ Δ) (v : V) (i : ℕ) :
    (projFinset H v i).card ≤ (Δ + 1) ^ (9 * 2 ^ i) := by
  classical
  have hEmb : ∀ u : V, Nonempty (H.neighborSet u ↪ Fin Δ) := fun u ↦ by
    have hfin : (H.neighborSet u).Finite := Set.finite_of_encard_le_coe (hΔ u)
    let _ : Fintype (H.neighborSet u) := hfin.fintype
    have hcard : Fintype.card (H.neighborSet u) ≤ Δ :=
      Nat.cast_le.mp ((Set.coe_fintypeCard (s := H.neighborSet u)).trans_le (hΔ u))
    exact Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let nbrIdx : ∀ u : V, H.neighborSet u ↪ Fin Δ := fun u ↦ Classical.choice (hEmb u)
  have hnbr_eq : ∀ {u₁ u₂ w₁ w₂ : V} (hu : u₁ = u₂)
      (hw₁ : w₁ ∈ H.neighborSet u₁) (hw₂ : w₂ ∈ H.neighborSet u₂),
      nbrIdx u₁ ⟨w₁, hw₁⟩ = nbrIdx u₂ ⟨w₂, hw₂⟩ → w₁ = w₂ := by
    intro u₁ u₂ w₁ w₂ hu hw₁ hw₂ h
    subst hu
    exact congrArg Subtype.val ((nbrIdx u₁).injective h)
  have hWit : ∀ σ : projFinset H v i,
      ∃ s : PermSpace, s i = σ.1 ∧
        ∃ f : (permGraphBox s i).Copy H, f ⟨0, zero_mem_box i⟩ = v := by
    intro σ
    have hmem : σ.1 ∈ projFinset H v i := σ.2
    simp only [projFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨s, hs, hsi⟩
    exact ⟨s, hsi, hs⟩
  let witS : projFinset H v i → PermSpace := fun σ ↦ (hWit σ).choose
  have hwitS_eq : ∀ σ, witS σ i = σ.1 := fun σ ↦ (hWit σ).choose_spec.1
  let witF : ∀ σ : projFinset H v i, (permGraphBox (witS σ) i).Copy H :=
    fun σ ↦ (hWit σ).choose_spec.2.choose
  have hwitF_zero : ∀ σ, witF σ ⟨0, zero_mem_box i⟩ = v :=
    fun σ ↦ (hWit σ).choose_spec.2.choose_spec
  set M : ℕ := 2 ^ (i + 2) - 1
  have hM_lt : M < 2 ^ (i + 2) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  let posMem : ∀ k : ℕ, k < 2 ^ (i + 2) → (k : ℤ) ∈ box i := fun k hk ↦ by
    simpa [box] using hk
  let negMem : ∀ k : ℕ, k < 2 ^ (i + 2) → (-(k : ℤ)) ∈ box i := fun k hk ↦ by
    simpa [box] using hk
  let posStep (σ : projFinset H v i) (k : Fin M) : Fin Δ :=
    have hk1 : k.val < 2 ^ (i + 2) := lt_trans k.isLt hM_lt
    have hk2 : k.val + 1 < 2 ^ (i + 2) := by omega
    nbrIdx (witF σ ⟨(k.val : ℤ), posMem _ hk1⟩)
      ⟨witF σ ⟨((k.val + 1 : ℕ) : ℤ), posMem _ hk2⟩,
        (witF σ).toHom.map_rel (permGraphBox_pos_adj (witS σ) i k.val _ _)⟩
  let negStep (σ : projFinset H v i) (k : Fin M) : Fin Δ :=
    have hk1 : k.val < 2 ^ (i + 2) := lt_trans k.isLt hM_lt
    have hk2 : k.val + 1 < 2 ^ (i + 2) := by omega
    nbrIdx (witF σ ⟨-(k.val : ℤ), negMem _ hk1⟩)
      ⟨witF σ ⟨-((k.val + 1 : ℕ) : ℤ), negMem _ hk2⟩,
        (witF σ).toHom.map_rel (permGraphBox_neg_adj (witS σ) i k.val _ _)⟩
  have h2pow : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  let chordPosMem (j : Fin (2 ^ i)) : (2 * ((2 ^ i + j.val : ℕ) : ℤ)) ∈ box i := by
    simp only [box, Set.mem_ofPred_eq]
    have hj := j.isLt
    have hnat : (2 * ((2 ^ i + j.val : ℕ) : ℤ)).natAbs = 2 * (2 ^ i + j.val) := by omega
    omega
  let chordNegMem (j : Fin (2 ^ i)) : (-2 * ((2 ^ i + j.val : ℕ) : ℤ)) ∈ box i := by
    simp only [box, Set.mem_ofPred_eq]
    have hj := j.isLt
    have hnat : (-2 * ((2 ^ i + j.val : ℕ) : ℤ)).natAbs = 2 * (2 ^ i + j.val) := by omega
    omega
  let chordStep (σ : projFinset H v i) (j : Fin (2 ^ i)) : Fin Δ :=
    have hadj : (permGraphBox (witS σ) i).Adj
        ⟨2 * ((2 ^ i + j.val : ℕ) : ℤ), chordPosMem j⟩
        ⟨-2 * ((2 ^ i + (σ.1 j).val : ℕ) : ℤ), chordNegMem (σ.1 j)⟩ := by
      have h := permGraphBox_chord_adj (witS σ) i j (chordPosMem j) (by
        rw [hwitS_eq]; exact chordNegMem (σ.1 j))
      simpa only [hwitS_eq] using h
    nbrIdx (witF σ ⟨2 * ((2 ^ i + j.val : ℕ) : ℤ), chordPosMem j⟩)
      ⟨witF σ ⟨-2 * ((2 ^ i + (σ.1 j).val : ℕ) : ℤ), chordNegMem (σ.1 j)⟩,
        (witF σ).toHom.map_rel hadj⟩
  let encode : projFinset H v i →
      (Fin M → Fin Δ) × (Fin M → Fin Δ) × (Fin (2 ^ i) → Fin Δ) :=
    fun σ ↦ (posStep σ, negStep σ, chordStep σ)
  have henc_inj : Function.Injective encode := by
    intro σ₁ σ₂ hEq
    have hpos_eq : posStep σ₁ = posStep σ₂ := congrArg Prod.fst hEq
    have hneg_eq : negStep σ₁ = negStep σ₂ := congrArg (fun p ↦ p.2.1) hEq
    have hch_eq : chordStep σ₁ = chordStep σ₂ := congrArg (fun p ↦ p.2.2) hEq
    have hF_pos : ∀ k : ℕ, ∀ hk : k < 2 ^ (i + 2),
        witF σ₁ ⟨(k : ℤ), posMem k hk⟩ = witF σ₂ ⟨(k : ℤ), posMem k hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact (hwitF_zero σ₁).trans (hwitF_zero σ₂).symm
      | succ k ih =>
        intro hk
        have hkM : k < M := by omega
        have hk1 : k < 2 ^ (i + 2) := lt_trans hkM hM_lt
        exact hnbr_eq (ih hk1) _ _ (congrFun hpos_eq ⟨k, hkM⟩)
    have hF_neg : ∀ k : ℕ, ∀ hk : k < 2 ^ (i + 2),
        witF σ₁ ⟨-(k : ℤ), negMem k hk⟩ = witF σ₂ ⟨-(k : ℤ), negMem k hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        simpa using (hwitF_zero σ₁).trans (hwitF_zero σ₂).symm
      | succ k ih =>
        intro hk
        have hkM : k < M := by omega
        have hk1 : k < 2 ^ (i + 2) := lt_trans hkM hM_lt
        exact hnbr_eq (ih hk1) _ _ (congrFun hneg_eq ⟨k, hkM⟩)
    have hF_all : ∀ x : box i, witF σ₁ x = witF σ₂ x := by
      rintro ⟨x, hx⟩
      rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
      · exact hF_pos k (by simpa [box] using hx)
      · exact hF_neg k (by simpa [box] using hx)
    apply Subtype.ext
    ext j
    have hx_eq : witF σ₁ ⟨2 * ((2 ^ i + j.val : ℕ) : ℤ), chordPosMem j⟩ =
        witF σ₂ ⟨2 * ((2 ^ i + j.val : ℕ) : ℤ), chordPosMem j⟩ :=
      hF_all ⟨2 * ((2 ^ i + j.val : ℕ) : ℤ), chordPosMem j⟩
    let y₁ : box i := ⟨-2 * ((2 ^ i + (σ₁.1 j).val : ℕ) : ℤ), chordNegMem (σ₁.1 j)⟩
    let y₂ : box i := ⟨-2 * ((2 ^ i + (σ₂.1 j).val : ℕ) : ℤ), chordNegMem (σ₂.1 j)⟩
    have hval1 : witF σ₁ y₁ = witF σ₂ y₂ :=
      hnbr_eq hx_eq _ _ (congrFun hch_eq j)
    have hval : witF σ₁ y₁ = witF σ₁ y₂ :=
      hval1.trans (hF_all y₂).symm
    have hbox_eq := (witF σ₁).injective hval
    have hint_eq : (-2 * ((2 ^ i + (σ₁.1 j).val : ℕ) : ℤ)) =
        (-2 * ((2 ^ i + (σ₂.1 j).val : ℕ) : ℤ)) := congrArg Subtype.val hbox_eq
    omega
  have hcard : Fintype.card (projFinset H v i) ≤
      Fintype.card ((Fin M → Fin Δ) × (Fin M → Fin Δ) × (Fin (2 ^ i) → Fin Δ)) :=
    Fintype.card_le_of_injective encode henc_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hexp : M + M + 2 ^ i ≤ 9 * 2 ^ i := by omega
  calc (projFinset H v i).card
      ≤ Δ ^ M * (Δ ^ M * Δ ^ 2 ^ i) := hcard
    _ = Δ ^ (M + M + 2 ^ i) := by rw [← pow_add, ← pow_add, add_assoc]
    _ ≤ (Δ + 1) ^ (M + M + 2 ^ i) := Nat.pow_le_pow_left (Nat.le_succ Δ) _
    _ ≤ (Δ + 1) ^ (9 * 2 ^ i) := Nat.pow_le_pow_right (Nat.succ_pos Δ) hexp

private lemma pow_le_add_factorial (m k : ℕ) : m ^ k ≤ (m + k).factorial := by
  induction k with
  | zero =>
    simpa using Nat.succ_le_of_lt (Nat.factorial_pos m)
  | succ k ih =>
    calc m ^ (k + 1) = m ^ k * m := pow_succ m k
      _ ≤ (m + k).factorial * (m + k + 1) := Nat.mul_le_mul ih (by omega)
      _ = (m + (k + 1)).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ, mul_comm]

private lemma pow_self_le_two_mul_factorial (m : ℕ) : m ^ m ≤ (2 * m).factorial := by
  simpa [two_mul] using pow_le_add_factorial m m

private lemma not_factorial_le_exp_of_pos (Δ : ℕ) {ε : ℝ≥0∞}
    (hε : 0 < ε) (hε_top : ε ≠ ⊤)
    (h : ∀ i : ℕ,
      ε * ((2 ^ i).factorial : ℝ≥0∞) ≤ (((Δ + 1) ^ (9 * 2 ^ i) : ℕ) : ℝ≥0∞)) :
    False := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hε.ne')
  have hB_pos : 0 < (Δ + 1) ^ 18 := pow_pos (Nat.succ_pos Δ) 18
  have hfac_le : ∀ k : ℕ, (2 ^ (k + 1)).factorial ≤ N * ((Δ + 1) ^ 18) ^ (2 ^ k) := by
    intro k
    have hexp : (Δ + 1) ^ (9 * 2 ^ (k + 1)) = ((Δ + 1) ^ 18) ^ (2 ^ k) := by
      rw [← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    have hk := h (k + 1)
    rw [hexp] at hk
    have henn : ((2 ^ (k + 1)).factorial : ℝ≥0∞) ≤
        ((N * ((Δ + 1) ^ 18) ^ (2 ^ k) : ℕ) : ℝ≥0∞) := by
      calc ((2 ^ (k + 1)).factorial : ℝ≥0∞)
          = ε⁻¹ * (ε * ((2 ^ (k + 1)).factorial : ℝ≥0∞)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hε.ne' hε_top, one_mul]
        _ ≤ ε⁻¹ * ((((Δ + 1) ^ 18) ^ (2 ^ k) : ℕ) : ℝ≥0∞) := mul_le_mul_right hk _
        _ ≤ (N : ℝ≥0∞) * ((((Δ + 1) ^ 18) ^ (2 ^ k) : ℕ) : ℝ≥0∞) :=
            mul_le_mul_left hN.le _
        _ = ((N * ((Δ + 1) ^ 18) ^ (2 ^ k) : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]
    exact Nat.cast_le.mp henn
  generalize (Δ + 1) ^ 18 = B at hB_pos hfac_le
  set i : ℕ := (N + 1) * B
  have hm_ge : (N + 1) * B ≤ 2 ^ i := le_of_lt (Nat.lt_two_pow_self (n := i))
  have hm_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hstrict : N * B ^ (2 ^ i) < (2 ^ (i + 1)).factorial := by
    have hN_lt : N < (N + 1) ^ (2 ^ i) := by
      have h1 : N + 1 ≤ (N + 1) ^ (2 ^ i) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos N) hm_pos
      omega
    have h1 : N * B ^ (2 ^ i) < ((N + 1) * B) ^ (2 ^ i) := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right hN_lt (pow_pos hB_pos (2 ^ i))
    have h2 : ((N + 1) * B) ^ (2 ^ i) ≤ (2 ^ (i + 1)).factorial := by
      have hpow : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
      rw [← hpow]
      exact (Nat.pow_le_pow_left hm_ge (2 ^ i)).trans (pow_self_le_two_mul_factorial (2 ^ i))
    exact lt_of_lt_of_le h1 h2
  exact Nat.not_lt.mpr (hfac_le i) hstrict

end BoundedDegreeProof

public section

/-- Any countable simple graph $H$ of bounded vertex degree fails to contain some connected simple
graph on $\mathbb{Z}$ whose vertex degrees are all strictly less than $4$. -/
theorem not_contains_maxDegree_lt_four_of_bdd_degree
    {V : Type*} [Countable V] {H : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v : V, (H.neighborSet v).encard ≤ Δ) :
    ∃ G : SimpleGraph ℤ, G.Connected ∧
      (∀ u : ℤ, (G.neighborSet u).encard < 4) ∧ ¬ (G ⊑ H) := by
  let _ : IsProbabilityMeasure permProb := isProbabilityMeasure_permProb
  by_contra hAll
  push Not at hAll
  have hcover : (Set.univ : Set PermSpace) ⊆ ⋃ v : V, embedAll H v := by
    intro s _
    obtain ⟨f⟩ := hAll (permGraph s) (permGraph_connected s) (permGraph_degree_lt_four s)
    refine Set.mem_iUnion.mpr ⟨f 0, Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact ⟨f.comp (Copy.induce (permGraph s) (box i)), rfl⟩
  have hexV : ∃ v : V, 0 < permProb (embedAll H v) := by
    by_contra hzero
    push Not at hzero
    have hsum : ∑' v : V, permProb (embedAll H v) = 0 := by
      simp [le_zero_iff.mp (hzero _)]
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = permProb Set.univ := (measure_univ (μ := permProb)).symm
        _ ≤ permProb (⋃ v : V, embedAll H v) := measure_mono hcover
        _ ≤ ∑' v : V, permProb (embedAll H v) := measure_iUnion_le _
        _ = 0 := hsum
    exact one_ne_zero (le_zero_iff.mp h1)
  obtain ⟨v, hε⟩ := hexV
  refine not_factorial_le_exp_of_pos Δ hε (measure_ne_top permProb _) fun i ↦ ?_
  exact (projFinset_card_lower H v i).trans (Nat.cast_le.mpr (projFinset_card_upper hΔ v i))

/-- If a countable simple graph $H$ contains every connected countable graph on $\mathbb{Z}$ with
all vertex degrees strictly less than $4$, then $H$ has unbounded vertex degrees. -/
theorem unbounded_degree_of_contains_maxDegree_lt_four
    {V : Type*} [Countable V] (H : SimpleGraph V)
    (hH : ∀ (G : SimpleGraph ℤ), G.Connected →
      (∀ u : ℤ, (G.neighborSet u).encard < 4) → G ⊑ H) :
    ∀ Δ : ℕ, ∃ v : V, (Δ : ℕ∞) < (H.neighborSet v).encard := by
  intro Δ
  by_contra hbdd
  push Not at hbdd
  obtain ⟨G, hconn, hdeg, hnot⟩ := not_contains_maxDegree_lt_four_of_bdd_degree hbdd
  exact hnot (hH G hconn hdeg)

/-- Any countable simple graph of bounded vertex degree fails to contain $\mathcal{G}_4$. -/
theorem not_containsClass_boundedDegreeClass_four_of_bdd_degree
    {V : Type*} [Countable V] {H : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v : V, (H.neighborSet v).encard ≤ Δ) :
    ¬ ContainsClass H (boundedDegreeClass 4) := by
  intro hH
  obtain ⟨G, hconn, hdeg, hnot⟩ := not_contains_maxDegree_lt_four_of_bdd_degree hΔ
  let G' : CountableGraph := CountableGraph.ofCountable G hconn
  let e : G ≃g G'.graph := CountableGraph.ofCountableIso G hconn
  have hG' : G' ∈ boundedDegreeClass 4 := by
    rw [mem_boundedDegreeClass_iff]
    intro w
    have heq : G'.graph.neighborSet w = e '' G.neighborSet (e.symm w) := by
      ext y
      simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
      · exact e.map_adj_iff.mp (by simpa using hy)
      · rintro ⟨x, hx, rfl⟩
        simpa using e.map_adj_iff.mpr hx
    rw [heq, e.injective.encard_image]
    exact hdeg (e.symm w)
  have hsub : G'.graph ⊑ H := containsClass_iff.mp hH G' hG'
  exact hnot (hsub.elim fun f ↦ ⟨f.comp e.toCopy⟩)

/-- If a countable simple graph $H$ contains $\mathcal{G}_4$, then $H$ has unbounded vertex
degrees. -/
theorem unbounded_degree_of_containsClass_boundedDegreeClass_four
    {V : Type*} [Countable V] {H : SimpleGraph V}
    (hH : ContainsClass H (boundedDegreeClass 4)) :
    ∀ Δ : ℕ, ∃ v : V, (Δ : ℕ∞) < (H.neighborSet v).encard := by
  intro Δ
  by_contra hbdd
  push Not at hbdd
  exact not_containsClass_boundedDegreeClass_four_of_bdd_degree hbdd hH

/-- If a countable simple graph $H$ contains $\mathcal{G}_d$ for some $d \ge 4$, then $H$ has
unbounded vertex degrees. -/
theorem unbounded_degree_of_containsClass_boundedDegreeClass
    {V : Type*} [Countable V] {H : SimpleGraph V} {d : ℕ} (hd : 4 ≤ d)
    (hH : ContainsClass H (boundedDegreeClass d)) :
    ∀ Δ : ℕ, ∃ v : V, (Δ : ℕ∞) < (H.neighborSet v).encard :=
  unbounded_degree_of_containsClass_boundedDegreeClass_four
    (hH.mono (boundedDegreeClass_mono hd))

/-- For every $d \ge 4$ and $D \in \mathbb{N}$, there is no graph $H \in \mathcal{G}_D$ containing
$\mathcal{G}_d$. -/
theorem not_exists_boundedDegreeClass_containsClass_of_four_le
    {d : ℕ} (hd : 4 ≤ d) (D : ℕ) :
    ¬ ∃ H ∈ boundedDegreeClass D, ContainsClass H.graph (boundedDegreeClass d) := by
  rintro ⟨H, hHD, hH⟩
  obtain ⟨v, hv⟩ := unbounded_degree_of_containsClass_boundedDegreeClass hd hH D
  exact lt_asymm hv (mem_boundedDegreeClass_iff.mp hHD v)

/-- For every $d \ge 4$, the class $\mathcal{G}_d$ has no universal element. -/
theorem not_exists_isUniversalFor_boundedDegreeClass_of_four_le
    {d : ℕ} (hd : 4 ≤ d) :
    ¬ ∃ H : CountableGraph, IsUniversalFor H (boundedDegreeClass d) := by
  rintro ⟨H, hH⟩
  rw [isUniversalFor_iff] at hH
  exact not_exists_boundedDegreeClass_containsClass_of_four_le hd d ⟨H, hH.1, hH.2⟩

end

end Papers.arxiv_2205_12824
