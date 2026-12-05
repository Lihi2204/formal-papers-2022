module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.BasicResults
public import Papers.arxiv_2202_02633.Bipartite
public import Papers.arxiv_2202_02633.GeneralizedCycles

/-!
# Hypercubes: Minimum Distinct Eigenvalues, Maximum Hollow Rank, and Multiplicity Lists

This module formalizes the hypercube results of Section 4 (`\subsection*{Hypercubes}`) of
`arXiv:2202.02633v1` (`main.tex`, lines 746--750) on canonical
`SimpleGraph.hypercubeGraph` and `Matrix` carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Minimum distinct eigenvalues**: $q_0(Q_d) = q(Q_d) = 2$ for every $d \ge 1$ (and $1$ for
  $d = 0$).
- **Maximum hollow rank**: via the spanning coordinate-0 matching `hypercubeCoordZeroMatching`
  and `maxHollowRank_eq_maxGeneralizedCycleOrder`, $\mathrm{MR}_0(Q_m) = 2^m$ for $m \ge 1$ (and
  $0$ for $m = 0$), yielding hollow symmetric matrices on $Q_m$ with $2^m$ simple nonzero
  eigenvalues and origin-symmetric spectrum.
- **Multiplicity lists `(2 ^ k, ..., 2 ^ k)`**: iterating the Lemma 2.11 doubling step on
  `G □ (⊤ : SimpleGraph (Fin 2))` and `G □ SimpleGraph.hypercubeGraph k` shows that
  `List.replicate (2 ^ (d - k)) (2 ^ k) ∈`
  `hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d)` for all $k < d$ (and for
  $k = d = 0$), whereas `[2 ^ d]` is not realizable when $d \ge 1$. In particular, for $d \ge 1$,
  $Q_d$ is potentially hollow orthogonal and `[2^(d-1), 2^(d-1)]` is hollow and bipartite
  spectrally arbitrary.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 4,
`\subsection*{Hypercubes}` (lines 746--750), combining Corollary 2.13, Proposition 2.18,
Lemma 2.11, and Theorem 3.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix SimpleGraph

/-! ### 1. Minimum Distinct Eigenvalues $q_0(Q_d) = q(Q_d) = 2$ -/

section DistinctEigenvalues

/-- For every `d ≥ 1`, `minDistinctEigenvalues (SimpleGraph.hypercubeGraph d) = 2`. -/
theorem minDistinctEigenvalues_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    minDistinctEigenvalues (SimpleGraph.hypercubeGraph d) = 2 := by
  have : Nonempty (Fin d → Bool) := ⟨fun _ ↦ false⟩
  have hne : SimpleGraph.hypercubeGraph d ≠ ⊥ :=
    hypercubeGraph_eq_bot_iff.not.mpr (by omega)
  have hpos := minDistinctEigenvalues_pos (SimpleGraph.hypercubeGraph d)
  have hne1 := mt minDistinctEigenvalues_eq_one_iff.mp hne
  have hle := (minDistinctEigenvalues_le_minHollowDistinctEigenvalues
    (SimpleGraph.hypercubeGraph d)).trans_eq (minHollowDistinctEigenvalues_hypercubeGraph hd)
  omega

/-- For every `d ≥ 1`, $q_0(Q_d) = q(Q_d) = 2$. -/
theorem minHollowDistinctEigenvalues_eq_minDistinctEigenvalues_hypercubeGraph {d : ℕ}
    (hd : 1 ≤ d) :
    minHollowDistinctEigenvalues (SimpleGraph.hypercubeGraph d) =
        minDistinctEigenvalues (SimpleGraph.hypercubeGraph d) ∧
      minDistinctEigenvalues (SimpleGraph.hypercubeGraph d) = 2 :=
  ⟨(minHollowDistinctEigenvalues_hypercubeGraph hd).trans
    (minDistinctEigenvalues_hypercubeGraph hd).symm,
    minDistinctEigenvalues_hypercubeGraph hd⟩

/-- For `d = 0`, `minDistinctEigenvalues (SimpleGraph.hypercubeGraph 0) = 1`. -/
theorem minDistinctEigenvalues_hypercubeGraph_zero :
    minDistinctEigenvalues (SimpleGraph.hypercubeGraph 0) = 1 :=
  minDistinctEigenvalues_eq_one_iff.mpr (hypercubeGraph_eq_bot_iff.mpr rfl)

/-- For `d = 0`, `minHollowDistinctEigenvalues (SimpleGraph.hypercubeGraph 0) = 1`. -/
theorem minHollowDistinctEigenvalues_hypercubeGraph_zero :
    minHollowDistinctEigenvalues (SimpleGraph.hypercubeGraph 0) = 1 :=
  minHollowDistinctEigenvalues_eq_one_iff.mpr (hypercubeGraph_eq_bot_iff.mpr rfl)

end DistinctEigenvalues

/-! ### 2. Coordinate-0 Matching and Maximum Hollow Rank $\mathrm{MR}_0(Q_m) = 2^m$ -/

section MaximumHollowRank

/-- The spanning coordinate-0 matching subgraph of `SimpleGraph.hypercubeGraph m` for `1 ≤ m`. -/
def hypercubeCoordZeroMatching {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.hypercubeGraph m).Subgraph where
  verts := Set.univ
  Adj x y := y = Function.update x ⟨0, hm⟩ (!(x ⟨0, hm⟩))
  adj_sub h := h ▸ SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨⟨0, hm⟩, rfl⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun x y h ↦ by
    subst h
    ext j
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; simp
    · simp [Function.update_of_ne hj]⟩

/-- Definitional expansion of `hypercubeCoordZeroMatching`. -/
theorem hypercubeCoordZeroMatching_def {m : ℕ} (hm : 1 ≤ m) :
    hypercubeCoordZeroMatching hm =
      { verts := Set.univ
        Adj := fun x y ↦ y = Function.update x ⟨0, hm⟩ (!(x ⟨0, hm⟩))
        adj_sub := fun h ↦
          h ▸ SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨⟨0, hm⟩, rfl⟩
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun x y h ↦ by
          subst h; ext j
          by_cases hj : j = ⟨0, hm⟩
          · subst hj; simp
          · simp [Function.update_of_ne hj]⟩ } := by
  rfl

/-- Vertex set of `hypercubeCoordZeroMatching hm` is `Set.univ`. -/
@[simp]
theorem hypercubeCoordZeroMatching_verts {m : ℕ} (hm : 1 ≤ m) :
    (hypercubeCoordZeroMatching hm).verts = Set.univ := by
  rfl

/-- Adjacency in `hypercubeCoordZeroMatching hm` flips coordinate `0`. -/
@[simp, grind =]
theorem hypercubeCoordZeroMatching_adj {m : ℕ} (hm : 1 ≤ m) {x y : Fin m → Bool} :
    (hypercubeCoordZeroMatching hm).Adj x y ↔
      y = Function.update x ⟨0, hm⟩ (!(x ⟨0, hm⟩)) := by
  rfl

/-- For `1 ≤ m`, `hypercubeCoordZeroMatching hm` is a generalized cycle of `hypercubeGraph m`. -/
theorem isGeneralizedCycle_hypercubeCoordZeroMatching {m : ℕ} (hm : 1 ≤ m) :
    IsGeneralizedCycle (SimpleGraph.hypercubeGraph m) (hypercubeCoordZeroMatching hm) := by
  have hnbr : ∀ x : Fin m → Bool,
      (hypercubeCoordZeroMatching hm).neighborSet x =
        {Function.update x ⟨0, hm⟩ (!(x ⟨0, hm⟩))} := fun x ↦ by
    ext y
    simp only [Subgraph.mem_neighborSet, hypercubeCoordZeroMatching_adj, Set.mem_singleton_iff]
  have hdeg : ∀ x : Fin m → Bool,
      ((hypercubeCoordZeroMatching hm).neighborSet x).ncard = 1 := fun x ↦ by
    rw [hnbr x, Set.ncard_singleton]
  exact isGeneralizedCycle_iff_of_finite.mpr
    ⟨fun v _ ↦ Or.inl (hdeg v), fun u v _ ↦ (hdeg u).trans (hdeg v).symm⟩

/-- For `1 ≤ m`, `generalizedCycleOrder (hypercubeCoordZeroMatching hm) = 2 ^ m`. -/
theorem generalizedCycleOrder_hypercubeCoordZeroMatching {m : ℕ} (hm : 1 ≤ m) :
    generalizedCycleOrder (hypercubeCoordZeroMatching hm) = 2 ^ m := by
  rw [generalizedCycleOrder_def, hypercubeCoordZeroMatching_verts, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- For every `m ≥ 1`, $\mathrm{MR}_0(Q_m) = 2^m$. -/
theorem maxHollowRank_hypercubeGraph {m : ℕ} (hm : 1 ≤ m) :
    maxHollowRank (SimpleGraph.hypercubeGraph m) = 2 ^ m := by
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hle : maxHollowRank (SimpleGraph.hypercubeGraph m) ≤ 2 ^ m :=
    hcard ▸ maxHollowRank_le_card (SimpleGraph.hypercubeGraph m)
  have hge : 2 ^ m ≤ maxHollowRank (SimpleGraph.hypercubeGraph m) := by
    rw [maxHollowRank_eq_maxGeneralizedCycleOrder,
      ← generalizedCycleOrder_hypercubeCoordZeroMatching hm]
    exact generalizedCycleOrder_le_maxGeneralizedCycleOrder
      (isGeneralizedCycle_hypercubeCoordZeroMatching hm)
  exact le_antisymm hle hge

/-- For `m = 0`, `maxHollowRank (SimpleGraph.hypercubeGraph 0) = 0`. -/
theorem maxHollowRank_hypercubeGraph_zero :
    maxHollowRank (SimpleGraph.hypercubeGraph 0) = 0 := by
  refine Nat.eq_zero_of_le_zero (maxHollowRank_le_iff.mpr fun A hA ↦ ?_)
  rw [hypercubeGraph_eq_bot_iff.mpr rfl, mem_hollowSymmPattern_bot_iff] at hA
  simp [hA]

end MaximumHollowRank

/-! ### 3. Simple Nonzero Realizations and Doubling Under Cartesian Products with $K_2$ -/

section MultiplicityLists

private lemma card_filter_ne_zero_eq_card_imp {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hSymm : A.IsSymm) (hcard : ((symmSpectrum A).filter (· ≠ 0)).card = Fintype.card V) :
    (0 : ℝ) ∉ symmSpectrum A ∧ (symmSpectrum A).filter (· ≠ 0) = symmSpectrum A := by
  have hsplit := Multiset.card_eq_countP_add_countP (p := (· ≠ (0 : ℝ))) (symmSpectrum A)
  rw [card_symmSpectrum hSymm, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter, hcard] at hsplit
  have hzero_card : ((symmSpectrum A).filter (fun x : ℝ ↦ ¬ x ≠ 0)).card = 0 := by omega
  have hnot : (0 : ℝ) ∉ symmSpectrum A := fun h0 ↦ by
    have hmem : (0 : ℝ) ∈ (symmSpectrum A).filter (fun x : ℝ ↦ ¬ x ≠ 0) :=
      Multiset.mem_filter.mpr ⟨h0, not_not.mpr rfl⟩
    have hpos : 0 < ((symmSpectrum A).filter (fun x : ℝ ↦ ¬ x ≠ 0)).card :=
      Multiset.card_pos.mpr fun heq ↦ by rw [heq] at hmem; exact Multiset.notMem_zero _ hmem
    omega
  refine ⟨hnot, Multiset.filter_eq_self.mpr fun x hx h0 ↦ hnot (h0 ▸ hx)⟩

private lemma orderedMultiplicityList_eq_replicate_one_of_nodup {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hSymm : A.IsSymm) (hnodup : (symmSpectrum A).Nodup) :
    orderedMultiplicityList A = List.replicate (Fintype.card V) 1 := by
  rw [List.eq_replicate_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [length_orderedMultiplicityList, distinctEigenvalueCount_def,
      Multiset.toFinset_card_of_nodup hnodup, card_symmSpectrum hSymm]
  · rw [orderedMultiplicityList_def, List.mem_map] at hk
    obtain ⟨μ, hμ, rfl⟩ := hk
    rw [eigenvalueMultiplicity_def]
    exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup μ)
      (Multiset.count_pos.mpr (mem_distinctEigenvalues_iff.mp hμ))

/-- Applying Proposition 2.18 to `Q_m` (`1 ≤ m`) yields a hollow symmetric matrix with
origin-symmetric spectrum, no zero eigenvalue, and ordered multiplicity list `(1, ..., 1)` of
length `2 ^ m`. -/
theorem exists_hollowSymmPattern_hypercubeGraph_all_one_nonzero {m : ℕ} (hm : 1 ≤ m) :
    ∃ A ∈ hollowSymmPattern (SimpleGraph.hypercubeGraph m) ℝ,
      symmSpectrum A = (symmSpectrum A).map Neg.neg ∧ (0 : ℝ) ∉ symmSpectrum A ∧
        orderedMultiplicityList A = List.replicate (2 ^ m) 1 := by
  obtain ⟨A, hA, hc, hnodup_filt⟩ :=
    exists_hollowSymmPattern_simple_nonzero (SimpleGraph.hypercubeGraph m)
  have hSymm : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA).1.1
  have hcardV : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [maxHollowRank_hypercubeGraph hm, ← hcardV] at hc
  obtain ⟨h0, hfilt_eq⟩ := card_filter_ne_zero_eq_card_imp hSymm hc
  have hnodup : (symmSpectrum A).Nodup := hfilt_eq ▸ hnodup_filt
  have hsym := (symmSpectrum_map_neg_of_isBipartite (isBipartite_hypercubeGraph m) hA).symm
  have homl := (orderedMultiplicityList_eq_replicate_one_of_nodup hSymm hnodup).trans
    (congrArg (fun n ↦ List.replicate n 1) hcardV)
  exact ⟨A, hA, hsym, h0, homl⟩

private lemma countP_or_eq_add {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (M : Multiset α) :
    M.countP (fun x ↦ a = x ∨ b = x) = M.count a + M.count b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.countP_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases hxa : a = x <;> by_cases hxb : b = x
    · exact absurd (hxa.trans hxb.symm) hab
    · simp [hxa, hxb]; omega
    · simp [hxa, hxb]; omega
    · simp [hxa, hxb]

private lemma list_eq_nil_of_sum_eq_zero_of_pos :
    ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → l.sum = 0 → l = []
  | [], _, _ => rfl
  | x :: _, hpos, hsum => by
    have := hpos x (by simp)
    simp only [List.sum_cons] at hsum
    omega

/-- **Multiplicative doubling step (Lemma 2.11)**: if `A ∈ hollowSymmPattern G ℝ` has
origin-symmetric, zero-free spectrum and uniform ordered multiplicity list `List.replicate r c`,
then `G □ (⊤ : SimpleGraph (Fin 2))` admits `B` with origin-symmetric, zero-free spectrum and
ordered multiplicity list `List.replicate r (2 * c)`. -/
theorem exists_mem_hollowSymmPattern_boxProd_top_fin_two_replicate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) (h0 : (0 : ℝ) ∉ symmSpectrum A)
    {r c : ℕ} (homl : orderedMultiplicityList A = List.replicate r c) :
    ∃ B ∈ hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ,
      symmSpectrum B = (symmSpectrum B).map Neg.neg ∧ (0 : ℝ) ∉ symmSpectrum B ∧
        orderedMultiplicityList B = List.replicate r (2 * c) := by
  obtain ⟨B, hB, hspecB, hsymB, h0B⟩ :=
    exists_mem_hollowSymmPattern_boxProd_top_fin_two_symmSpectrum hA
  refine ⟨B, hB, hsymB, h0B, ?_⟩
  let f : ℝ → ℝ := fun ν ↦ Real.sqrt (ν ^ 2 + 1)
  have hf_pos (ν : ℝ) : 0 < f ν := Real.sqrt_pos.mpr (by positivity)
  have hcnt_pos {μ : ℝ} (hμ_mem : μ ∈ symmSpectrum B) (hμ_pos : 0 < μ) :
      (symmSpectrum B).count μ = 2 * c := by
    have hnot_neg : μ ∉ (symmSpectrum A).map (fun ν ↦ -f ν) := by
      rw [Multiset.mem_map]
      rintro ⟨ν, _, rfl⟩
      linarith [hf_pos ν]
    have hmem_pos : μ ∈ (symmSpectrum A).map f := by
      rcases Multiset.mem_add.mp (hspecB ▸ hμ_mem) with h | h
      · exact absurd h hnot_neg
      · exact h
    obtain ⟨ν₀, hν₀_mem, rfl⟩ := Multiset.mem_map.mp hmem_pos
    have hν₀_ne : ν₀ ≠ 0 := fun h ↦ h0 (h ▸ hν₀_mem)
    have hν₀_neg : ν₀ ≠ -ν₀ := fun h ↦ hν₀_ne (by linarith)
    have hcnt0 : ((symmSpectrum A).map (fun ν ↦ -f ν)).count (f ν₀) = 0 :=
      Multiset.count_eq_zero.mpr hnot_neg
    have hf_eq (x : ℝ) : f ν₀ = f x ↔ ν₀ = x ∨ -ν₀ = x := by
      constructor
      · intro h
        have hsq := congrArg (· ^ 2) h
        dsimp only [f] at hsq
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
        have hx2 : x ^ 2 = ν₀ ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> simp [f]
    have hcnt_map : ((symmSpectrum A).map f).count (f ν₀) =
        (symmSpectrum A).count ν₀ + (symmSpectrum A).count (-ν₀) := by
      change Multiset.countP (f ν₀ = ·) ((symmSpectrum A).map f) = _
      rw [Multiset.countP_map, Multiset.filter_congr fun x _ ↦ hf_eq x,
        ← Multiset.countP_eq_card_filter, countP_or_eq_add hν₀_neg]
    have hneg_cnt : (symmSpectrum A).count (-ν₀) = (symmSpectrum A).count ν₀ := by
      conv_lhs => rw [hsym]
      exact Multiset.count_map_eq_count' Neg.neg (symmSpectrum A) neg_injective ν₀
    have hc_eq : (symmSpectrum A).count ν₀ = c := by
      rw [← eigenvalueMultiplicity_def]
      have hmem_oml : eigenvalueMultiplicity A ν₀ ∈ orderedMultiplicityList A :=
        orderedMultiplicityList_def A ▸
          List.mem_map_of_mem (mem_distinctEigenvalues_iff.mpr hν₀_mem)
      rw [homl, List.mem_replicate] at hmem_oml
      exact hmem_oml.2
    rw [hspecB, Multiset.count_add, hcnt0, zero_add, hcnt_map, hneg_cnt, hc_eq, two_mul]
  have hcnt_all {μ : ℝ} (hμ : μ ∈ symmSpectrum B) : (symmSpectrum B).count μ = 2 * c := by
    have hne0 : μ ≠ 0 := fun h ↦ h0B (h ▸ hμ)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hneg_mem : -μ ∈ symmSpectrum B := by
        rw [hsymB]
        exact Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩
      have hsym_cnt : (symmSpectrum B).count μ = (symmSpectrum B).count (-μ) := by
        conv_lhs => rw [← neg_neg μ, hsymB]
        exact Multiset.count_map_eq_count' Neg.neg (symmSpectrum B) neg_injective (-μ)
      rw [hsym_cnt]
      exact hcnt_pos hneg_mem (neg_pos.mpr hlt)
    · exact hcnt_pos hμ hgt
  have homlB_rep : orderedMultiplicityList B =
      List.replicate (orderedMultiplicityList B).length (2 * c) := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun k hk ↦ ?_⟩
    rw [orderedMultiplicityList_def, List.mem_map] at hk
    obtain ⟨μ, hμ, rfl⟩ := hk
    rw [eigenvalueMultiplicity_def]
    exact hcnt_all (mem_distinctEigenvalues_iff.mp hμ)
  have hsumA : r * c = Fintype.card V := by
    have h := sum_orderedMultiplicityList (mem_hollowSymmPattern_iff.mp hA).1.1
    rw [homl, List.sum_replicate, smul_eq_mul] at h
    exact h
  have hsumB : (orderedMultiplicityList B).length * (2 * c) = 2 * Fintype.card V := by
    have h := sum_orderedMultiplicityList (mem_hollowSymmPattern_iff.mp hB).1.1
    conv_lhs at h => rw [homlB_rep]
    rw [List.sum_replicate, smul_eq_mul, Fintype.card_prod, Fintype.card_fin] at h
    linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hV0 : Fintype.card V = 0 := by simpa using hsumA.symm
    have hB0 : (orderedMultiplicityList B).sum = 0 := by
      rw [sum_orderedMultiplicityList (mem_hollowSymmPattern_iff.mp hB).1.1, Fintype.card_prod,
        hV0, zero_mul]
    rw [list_eq_nil_of_sum_eq_zero_of_pos (fun _ hk ↦ pos_of_mem_orderedMultiplicityList hk) hB0]
    simp
  · have hc_mem : c ∈ orderedMultiplicityList A := by
      rw [homl, List.mem_replicate]
      exact ⟨hr_pos.ne', rfl⟩
    have hc_pos : 0 < c := pos_of_mem_orderedMultiplicityList hc_mem
    have hlen : (orderedMultiplicityList B).length = r :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * c) (by linarith)
    rw [homlB_rep, hlen]

private def boxProdIsoCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {p₁ p₂} := by
    rcases p₁; rcases p₂
    simp [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff]

private def hypercubeOneIsoTopFinTwo :
    SimpleGraph.hypercubeGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) :=
  (uniformHammingGraphTwoIsoHypercubeGraph 1).symm.trans (hammingGraphUniqueIsoTop _ _)

private def boxProdHypercubeZeroIso {V : Type*} (G : SimpleGraph V) :
    G ≃g G □ SimpleGraph.hypercubeGraph 0 where
  toEquiv := ⟨(·, default), Prod.fst, fun _ ↦ rfl, fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩
  map_rel_iff' := by simp [boxProd_adj]

private def boxProdAssoc' {U V W : Type*} (G : SimpleGraph U) (H : SimpleGraph V)
    (K : SimpleGraph W) : (G □ H) □ K ≃g G □ (H □ K) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' {p q} := by
    rcases p with ⟨⟨u₁, v₁⟩, w₁⟩; rcases q with ⟨⟨u₂, v₂⟩, w₂⟩
    simp [boxProd_adj]; tauto

private lemma reindex_step {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph U}
    {H : SimpleGraph W} (e : G ≃g H) {A : Matrix U U ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) (h0 : (0 : ℝ) ∉ symmSpectrum A)
    {m : List ℕ} (homl : orderedMultiplicityList A = m) :
    A.reindex e.toEquiv e.toEquiv ∈ hollowSymmPattern H ℝ ∧
      symmSpectrum (A.reindex e.toEquiv e.toEquiv) =
          (symmSpectrum (A.reindex e.toEquiv e.toEquiv)).map Neg.neg ∧
        (0 : ℝ) ∉ symmSpectrum (A.reindex e.toEquiv e.toEquiv) ∧
        orderedMultiplicityList (A.reindex e.toEquiv e.toEquiv) = m :=
  ⟨(reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA,
    by simpa [symmSpectrum_reindex] using hsym,
    by simpa [symmSpectrum_reindex] using h0,
    by simpa [orderedMultiplicityList_reindex] using homl⟩

/-- Iterated Lemma 2.11 for `G □ SimpleGraph.hypercubeGraph k`: multiplies the uniform
multiplicity by `2 ^ k`. -/
theorem exists_mem_hollowSymmPattern_boxProd_hypercubeGraph_replicate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) (h0 : (0 : ℝ) ∉ symmSpectrum A)
    {r c : ℕ} (homl : orderedMultiplicityList A = List.replicate r c) : ∀ k : ℕ,
    ∃ B ∈ hollowSymmPattern (G □ SimpleGraph.hypercubeGraph k) ℝ,
      symmSpectrum B = (symmSpectrum B).map Neg.neg ∧ (0 : ℝ) ∉ symmSpectrum B ∧
        orderedMultiplicityList B = List.replicate r (2 ^ k * c)
  | 0 => by
    obtain ⟨hB, hsymB, h0B, homlB⟩ :=
      reindex_step (boxProdHypercubeZeroIso G) hA hsym h0 homl
    exact ⟨_, hB, hsymB, h0B, by simpa using homlB⟩
  | k + 1 => by
    obtain ⟨Bk, hBk, hsym_Bk, h0_Bk, homl_Bk⟩ :=
      exists_mem_hollowSymmPattern_boxProd_hypercubeGraph_replicate hA hsym h0 homl k
    obtain ⟨B', hB', hsym_B', h0_B', homl_B'⟩ :=
      exists_mem_hollowSymmPattern_boxProd_top_fin_two_replicate hBk hsym_Bk h0_Bk homl_Bk
    let e : (G □ SimpleGraph.hypercubeGraph k) □ (⊤ : SimpleGraph (Fin 2)) ≃g
        G □ SimpleGraph.hypercubeGraph (k + 1) :=
      ((boxProdIsoCongr Iso.refl hypercubeOneIsoTopFinTwo.symm).trans
        (boxProdAssoc' G _ _)).trans
        (boxProdIsoCongr Iso.refl (hypercubeGraphAddIsoBoxProd k 1).symm)
    obtain ⟨hB, hsymB, h0B, homlB⟩ := reindex_step e hB' hsym_B' h0_B' homl_B'
    refine ⟨_, hB, hsymB, h0B, ?_⟩
    rw [homlB, pow_succ', mul_assoc]

/-- For every `k < d`, the uniform multiplicity list `(2 ^ k, ..., 2 ^ k)` of length `2 ^ (d - k)`
belongs to `hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d)`. -/
theorem replicate_mem_hollowOrderedMultiplicityLists_hypercubeGraph {d k : ℕ} (hkd : k < d) :
    List.replicate (2 ^ (d - k)) (2 ^ k) ∈
      hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d) := by
  have hm : 1 ≤ d - k := by omega
  obtain ⟨A, hA, hsym, h0, homl⟩ := exists_hollowSymmPattern_hypercubeGraph_all_one_nonzero hm
  obtain ⟨B, hB, _, _, homlB⟩ :=
    exists_mem_hollowSymmPattern_boxProd_hypercubeGraph_replicate hA hsym h0 homl k
  have hd_eq : d - k + k = d := by omega
  let e : SimpleGraph.hypercubeGraph (d - k) □ SimpleGraph.hypercubeGraph k ≃g
      SimpleGraph.hypercubeGraph d :=
    (hypercubeGraphAddIsoBoxProd (d - k) k).symm.trans (by
      rw [hypercubeGraph_eq_hammingGraph, hypercubeGraph_eq_hammingGraph]
      exact hammingGraphCongr (finCongr hd_eq) (Equiv.refl Bool))
  refine mem_hollowOrderedMultiplicityLists_iff.mpr
    ⟨B.reindex e.toEquiv e.toEquiv, (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hB, ?_⟩
  rw [orderedMultiplicityList_reindex, homlB, mul_one]

/-- Base case `k = d = 0`:
`[1] ∈ hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph 0)`. -/
theorem replicate_mem_hollowOrderedMultiplicityLists_hypercubeGraph_zero :
    List.replicate (2 ^ (0 - 0)) (2 ^ 0) ∈
      hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph 0) := by
  refine mem_hollowOrderedMultiplicityLists_iff.mpr ⟨0, ?_, ?_⟩
  · rw [hypercubeGraph_eq_bot_iff.mpr rfl, mem_hollowSymmPattern_bot_iff]
  · have hspec : symmSpectrum (0 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℝ) =
        ∑ _ : Fin 1, Multiset.replicate 1 (0 : ℝ) := by
      rw [symmSpectrum_zero, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero,
        Fin.sum_univ_one]
    have homl := (orderedMultiplicityList_eq_of_symmSpectrum_eq
      (μ := fun _ : Fin 1 ↦ (0 : ℝ))
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne)
      (fun _ ↦ zero_lt_one) hspec).2
    simpa using homl

/-- Combined realizability statement: for `k < d` or `k = 0 ∧ d = 0`,
`List.replicate (2 ^ (d - k)) (2 ^ k) ∈`
`hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d)`. -/
theorem replicate_mem_hollowOrderedMultiplicityLists_hypercubeGraph_of_lt_or_zero {d k : ℕ}
    (hkd : k < d ∨ (k = 0 ∧ d = 0)) :
    List.replicate (2 ^ (d - k)) (2 ^ k) ∈
      hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d) := by
  rcases hkd with hlt | ⟨rfl, rfl⟩
  · exact replicate_mem_hollowOrderedMultiplicityLists_hypercubeGraph hlt
  · exact replicate_mem_hollowOrderedMultiplicityLists_hypercubeGraph_zero

/-- Sharpness boundary: when `1 ≤ d`, the length-1 list `[2 ^ d]` (`k = d`) does not belong to
`hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d)` since $q_0(Q_d) = 2$. -/
theorem not_mem_hollowOrderedMultiplicityLists_singleton_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    [2 ^ d] ∉ hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d) := by
  intro hmem
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  have hle := minHollowDistinctEigenvalues_le hA
  rw [minHollowDistinctEigenvalues_hypercubeGraph hd, ← length_orderedMultiplicityList, homl]
    at hle
  simp at hle

/-- Specialization `k = d - 1` (`1 ≤ d`): `[2 ^ (d - 1), 2 ^ (d - 1)]` belongs to
`hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d)`. -/
theorem pair_pow_pred_mem_hollowOrderedMultiplicityLists_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    [2 ^ (d - 1), 2 ^ (d - 1)] ∈
      hollowOrderedMultiplicityLists (SimpleGraph.hypercubeGraph d) := by
  have hmem := replicate_mem_hollowOrderedMultiplicityLists_hypercubeGraph (d := d) (k := d - 1)
    (by omega)
  rwa [show d - (d - 1) = 1 by omega, pow_one, List.replicate_succ, List.replicate_one] at hmem

/-- Every hypercube graph $Q_d$ (`1 ≤ d`) is potentially hollow orthogonal. -/
theorem isPotentiallyHollowOrthogonal_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    IsPotentiallyHollowOrthogonal (SimpleGraph.hypercubeGraph d) := by
  have hcard : Fintype.card (Fin d → Bool) = 2 * 2 ^ (d - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp [pow_succ']
  exact (mem_hollowOrderedMultiplicityLists_pair_iff_isPotentiallyHollowOrthogonal
    Nat.one_le_two_pow hcard).mp
    (pair_pow_pred_mem_hollowOrderedMultiplicityLists_hypercubeGraph hd)

/-- For every `d ≥ 1`, `[2 ^ (d - 1), 2 ^ (d - 1)]` is bipartite spectrally arbitrary (and hollow
spectrally arbitrary) for `SimpleGraph.hypercubeGraph d`. -/
theorem isBipartiteSpectrallyArbitrary_hypercubeGraph_pair {d : ℕ} (hd : 1 ≤ d) :
    IsBipartiteSpectrallyArbitrary (SimpleGraph.hypercubeGraph d)
        [2 ^ (d - 1), 2 ^ (d - 1)] ∧
      IsHollowSpectrallyArbitrary (SimpleGraph.hypercubeGraph d)
        [2 ^ (d - 1), 2 ^ (d - 1)] := by
  have hmem := pair_pow_pred_mem_hollowOrderedMultiplicityLists_hypercubeGraph hd
  have hcard : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
  exact ⟨isBipartiteSpectrallyArbitrary_of_pair_mem_of_isBipartite
      (isBipartite_hypercubeGraph d) hmem,
    isHollowSpectrallyArbitrary_of_length_two hcard hmem⟩

end MultiplicityLists

end Papers.arxiv_2202_02633
