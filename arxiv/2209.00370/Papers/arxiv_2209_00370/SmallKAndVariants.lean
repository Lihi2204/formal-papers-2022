module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Adriaens, Aristides Gionis,
   "Diameter Minimization by Shortcutting with Degree Constraints", arXiv:2209.00370,
   https://arxiv.org/abs/2209.00370, DOI: https://doi.org/10.1109/ICDM54844.2022.00095. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00370.Defs
public import Papers.arxiv_2209_00370.SegmentApprox
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-`k` Constant Approximation, Greedy 2-Sweep, and Variants (`arXiv:2209.00370`)

This module formalizes Sections 4.2, 4.3, and 5 of Florian Adriaens and Aristides Gionis,
*"Diameter Minimization by Shortcutting with Degree Constraints"* (`arXiv:2209.00370`):

* **Algorithm 2 (`algo:constalgo`, `main.tex:689–698`)**: `IsKCenterSelection`,
  `IsClusterAssignment`, `IsAlgo2Shortcut`, and their constructive existence theorems
  (`exists_isKCenterSelection`, `exists_isClusterAssignment`, `exists_algo2_shortcut`).
* **Lemma 2 (`lem:approxsmallk`, `main.tex:727–744`)**: `kCenter_edist_le_optEdiam`,
  `algo2_ediam_le`, and `algo2_approx_ratio` showing that when `1 ≤ k`, `1 ≤ δ`, and
  `k ≤ √(δ n) - 1` (equivalently `(k + 1)^2 ≤ δ n`), Algorithm 2 achieves diameter at most
  `4 * D*_{k, δ} + 2`, i.e., a `(4 + 2 / D*_{k, δ})`-approximation even on disconnected graphs.
* **Algorithm 3 (`algo:g2s`, `main.tex:805–819`)**: `IsGreedy2SweepStep`,
  `IsGreedy2SweepExecution`, `exists_isGreedy2SweepExecution`, and
  `isGreedy2SweepExecution_isValidShortcut`.
* **Lemma 3 (`lem:ss`, `main.tex:834–841`)**: `optSingleSourceEdiamDeg`,
  `optSingleSourceDiamDeg`, `singleSource_two_approx_ediam`, and `singleSource_two_approx`.
* **Lemma 4 (`lem:col`, `main.tex:854–865`)**: `coloredEdiam`, `coloredDiam`,
  `optColoredEdiamDeg`, `optColoredDiamDeg`, `colored_two_approx_ediam`, and `colored_two_approx`.
-/

namespace Papers.arxiv_2209_00370

public section

/-! ## Algorithm 2 and Lemma 2: Constant-factor approximation for small `k` (Section 4.2) -/

section SmallK

variable {V : Type*}

/-- Greedy `k`-center selection of `k + 1` (not necessarily distinct) cluster centers
(Line 1 of Algorithm 2, `algo:constalgo`, `main.tex:693, 706–710`, following Dyer–Frieze /
Gonzalez): `c 0` is arbitrary, and each `c i` (`i > 0`) maximizes distance to `{c 0, …, c (i-1)}`.
-/
structure IsKCenterSelection (G : SimpleGraph V) (k : ℕ) (c : Fin (k + 1) → V) : Prop where
  /-- At step `i > 0`, `c i` maximizes distance to the previously chosen centers. -/
  greedy : ∀ (i : Fin (k + 1)), 0 < i.val → ∀ v : V,
    edistToSet G v {x : V | ∃ j : Fin (k + 1), j.val < i.val ∧ x = c j} ≤
    edistToSet G (c i) {x : V | ∃ j : Fin (k + 1), j.val < i.val ∧ x = c j}

/-- Constructive existence of a greedy `k`-center selection on any finite nonempty graph. -/
theorem exists_isKCenterSelection [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    ∃ c : Fin (k + 1) → V, IsKCenterSelection G k c := by
  classical
  have : Fintype V := Fintype.ofFinite V
  induction k with
  | zero =>
    refine ⟨fun _ => Classical.arbitrary V, ⟨fun i hi => ?_⟩⟩
    have := i.isLt
    omega
  | succ m ih =>
    obtain ⟨prev, hprev⟩ := ih
    obtain ⟨vstar, -, hvstar_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset V)
        (fun v => edistToSet G v (Set.range prev)) Finset.univ_nonempty
    let c : Fin (m + 2) → V := Fin.snoc prev vstar
    have hc_cast : ∀ j : Fin (m + 1), c j.castSucc = prev j := fun j => by simp [c]
    have hc_last : c (Fin.last (m + 1)) = vstar := by simp [c]
    refine ⟨c, ⟨fun i => ?_⟩⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro _ v
      have hset : {x : V | ∃ t : Fin (m + 2), t.val < (Fin.last (m + 1)).val ∧ x = c t} =
          Set.range prev := by
        ext x
        simp only [Set.mem_ofPred_eq, Fin.val_last, Set.mem_range]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t.val, ht⟩, (hc_cast ⟨t.val, ht⟩).symm.trans (congrArg c (Fin.ext rfl))⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t.castSucc, t.isLt, (hc_cast t).symm⟩
      rw [hset, hc_last]
      exact hvstar_max v (Finset.mem_univ v)
    · intro hj v
      have hset : {x : V | ∃ t : Fin (m + 2), t.val < j.castSucc.val ∧ x = c t} =
          {x : V | ∃ t : Fin (m + 1), t.val < j.val ∧ x = prev t} := by
        ext x
        simp only [Set.mem_ofPred_eq, Fin.val_castSucc]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have htlt : t.val < m + 1 := lt_trans ht j.isLt
          exact ⟨⟨t.val, htlt⟩, ht,
            (congrArg c (Fin.ext rfl)).trans (hc_cast ⟨t.val, htlt⟩)⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.castSucc, ht, (hc_cast t).symm⟩
      rw [hset, hc_cast j]
      exact hprev.greedy j hj v

/-- **Clustering radius bound (`main.tex:737–739`, Bilò–Gualà–Proietti / Frati et al.)**:
For any greedy `k`-center selection `c` on a finite graph `G` (connected or disconnected), every
vertex `v ∈ V` satisfies `d_G(v, {c_0, …, c_k}) ≤ D*_k`. -/
theorem kCenter_edist_le_optEdiam [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : Fin (k + 1) → V} (hc : IsKCenterSelection G k c) (v : V) :
    edistToSet G v (Set.range c) ≤ optEdiam G k := by
  classical
  by_contra hgt
  push Not at hgt
  cases hα : optEdiam G k with
  | top =>
    rw [hα] at hgt
    exact not_top_lt hgt
  | coe α =>
    rw [hα] at hgt
    let f : Fin (k + 2) → V := fun i =>
      if hi : i.val < k + 1 then c ⟨i.val, hi⟩ else v
    have hpair : ∀ i j : Fin (k + 2), i.val < j.val → (α : ℕ∞) < G.edist (f i) (f j) := by
      intro i j hij
      have hilt : i.val < k + 1 := by omega
      have hfi : f i = c ⟨i.val, hilt⟩ := by simp only [f, hilt, ↓reduceDIte]
      by_cases hjlt : j.val < k + 1
      · have hfj : f j = c ⟨j.val, hjlt⟩ := by simp only [f, hjlt, ↓reduceDIte]
        have hjpos : 0 < j.val := by omega
        have hsub : {x : V | ∃ t : Fin (k + 1), t.val < j.val ∧ x = c t} ⊆ Set.range c := by
          rintro x ⟨t, -, rfl⟩
          exact ⟨t, rfl⟩
        have h1 : edistToSet G v (Set.range c) ≤
            edistToSet G v {x : V | ∃ t : Fin (k + 1), t.val < j.val ∧ x = c t} :=
          edistToSet_anti_set hsub
        have h2 := hc.greedy ⟨j.val, hjlt⟩ hjpos v
        have h3 : edistToSet G (c ⟨j.val, hjlt⟩)
              {x : V | ∃ t : Fin (k + 1), t.val < j.val ∧ x = c t} ≤
            G.edist (c ⟨j.val, hjlt⟩) (c ⟨i.val, hilt⟩) :=
          edistToSet_le ⟨⟨i.val, hilt⟩, hij, rfl⟩
        rw [hfi, hfj, SimpleGraph.edist_comm]
        exact lt_of_lt_of_le hgt (h1.trans (h2.trans h3))
      · have hfj : f j = v := by simp only [f, hjlt, ↓reduceDIte]
        rw [hfi, hfj, SimpleGraph.edist_comm]
        exact lt_of_lt_of_le hgt (edistToSet_le ⟨⟨i.val, hilt⟩, rfl⟩)
    have hdist : ∀ i j : Fin (k + 2), i ≠ j → (α : ℕ∞) < G.edist (f i) (f j) := by
      intro i j hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
      · exact hpair i j hlt
      · rw [SimpleGraph.edist_comm]
        exact hpair j i hgt'
    have hinj : Function.Injective f := by
      intro i j heq
      by_contra hne
      have hlt := hdist i j hne
      rw [heq, SimpleGraph.edist_self] at hlt
      simp at hlt
    let X : Finset V := Finset.univ.image f
    have hXcard : k + 2 ≤ X.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hXsep : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → (α : ℕ∞) < G.edist u w := by
      intro u hu w hw huw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
      exact hdist i j (fun h => huw (congrArg f h))
    have hcontra := lt_optEdiam_of_separated_set hXcard hXsep
    rw [hα] at hcontra
    exact lt_irrefl _ hcontra

/-- Degree-constrained clustering radius bound (`main.tex:741`): every vertex has distance at most
`D*_{k, δ}` to the greedy `k`-center set. -/
theorem kCenter_edist_le_optEdiamDeg [Finite V] {G : SimpleGraph V} {k δ : ℕ}
    {c : Fin (k + 1) → V} (hc : IsKCenterSelection G k c) (v : V) :
    edistToSet G v (Set.range c) ≤ optEdiamDeg G k δ :=
  (kCenter_edist_le_optEdiam hc v).trans (optEdiam_le_optEdiamDeg G k δ)

/-- Nearest-center cluster assignment (`main.tex:711`): every vertex `v` is assigned to a center
index `assign v` minimizing `G.edist v (c i)`. -/
structure IsClusterAssignment (G : SimpleGraph V) {k : ℕ} (c : Fin (k + 1) → V)
    (assign : V → Fin (k + 1)) : Prop where
  /-- Each vertex is assigned to a center achieving the minimum distance `d_G(v, range c)`. -/
  nearest : ∀ v : V, G.edist v (c (assign v)) = edistToSet G v (Set.range c)

/-- Constructive existence of a nearest-center cluster assignment. -/
theorem exists_isClusterAssignment (G : SimpleGraph V) {k : ℕ} (c : Fin (k + 1) → V) :
    ∃ assign : V → Fin (k + 1), IsClusterAssignment G c assign := by
  classical
  have hS : (Finset.univ.image c).Nonempty :=
    ⟨c 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hrange : (Finset.univ.image c : Set V) = Set.range c := by
    ext x; simp
  have hex : ∀ v : V, ∃ i : Fin (k + 1), G.edist v (c i) = edistToSet G v (Set.range c) := by
    intro v
    obtain ⟨u, hu, hu_eq⟩ := exists_mem_edist_eq_edistToSet (G := G) (v := v) hS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨i, by rwa [hrange] at hu_eq⟩
  exact ⟨fun v => Classical.choose (hex v), ⟨fun v => Classical.choose_spec (hex v)⟩⟩

/-- Specification of Algorithm 2's shortcut output (`algo:constalgo`, Lines 2–3,
`main.tex:694–696`): `iMax` is a cluster maximizing `|{v | assign v = i}|`, `M` is a valid
`(k, δ)`-shortcut, and every center `c i ≠ c iMax` is adjacent in `G ⊔ M` to some vertex of the
largest cluster `{v | assign v = iMax}`. -/
structure IsAlgo2Shortcut [Finite V] (G : SimpleGraph V) (k δ : ℕ)
    (c : Fin (k + 1) → V) (assign : V → Fin (k + 1)) (iMax : Fin (k + 1))
    (M : SimpleGraph V) : Prop where
  /-- `iMax` maximizes cluster cardinality among all `k + 1` clusters. -/
  largest_cluster : ∀ i : Fin (k + 1),
    {v : V | assign v = i}.ncard ≤ {v : V | assign v = iMax}.ncard
  /-- `M` is a valid `(k, δ)`-shortcut. -/
  valid : IsValidShortcut G k δ M
  /-- Every center distinct from `c iMax` is adjacent in `G ⊔ M` to a vertex of cluster `iMax`. -/
  shortcuts_centers : ∀ i : Fin (k + 1), c i ≠ c iMax →
    ∃ w : V, assign w = iMax ∧ (G ⊔ M).Adj w (c i)

/-- Constructive realization of Algorithm 2 (`algo:constalgo`, `main.tex:689–698`):
whenever `1 ≤ δ` and `(k + 1)^2 ≤ δ * |V|`, any greedy `k`-center selection and nearest-center
assignment can be completed to a valid `(k, δ)`-shortcut connecting every center `c i ≠ c iMax` to
a vertex in the largest cluster `C_{max}`. -/
theorem exists_algo2_shortcut [Fintype V] {G : SimpleGraph V} {k δ : ℕ}
    (hδ : 1 ≤ δ) (hsmall : (k + 1) ^ 2 ≤ δ * Fintype.card V)
    {c : Fin (k + 1) → V} {assign : V → Fin (k + 1)}
    (hassign : IsClusterAssignment G c assign) :
    ∃ (iMax : Fin (k + 1)) (M : SimpleGraph V), IsAlgo2Shortcut G k δ c assign iMax M := by
  classical
  let cl : Fin (k + 1) → Finset V := fun i => Finset.univ.filter fun v => assign v = i
  have hcl_ncard : ∀ i : Fin (k + 1), {v : V | assign v = i}.ncard = (cl i).card := by
    intro i
    have hset : {v : V | assign v = i} = (cl i : Set V) := by
      ext v; simp [cl]
    rw [hset, Set.ncard_coe_finset]
  obtain ⟨iMax, -, hiMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1))) (fun i => (cl i).card)
      ⟨0, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin (k + 1), (cl i).card = Fintype.card V := by
    have hpart : (Finset.univ : Finset V) = Finset.univ.biUnion cl := by
      ext v
      simp [cl]
    have hdisj :
        ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint cl := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj
      simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hij (hvi.symm.trans hvj)
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  have hmax_bound : Fintype.card V ≤ (k + 1) * (cl iMax).card := by
    calc Fintype.card V = ∑ i : Fin (k + 1), (cl i).card := hsum.symm
      _ ≤ ∑ _i : Fin (k + 1), (cl iMax).card :=
          Finset.sum_le_sum fun i _ => hiMax i (Finset.mem_univ i)
      _ = (k + 1) * (cl iMax).card := by simp
  have hcap : k + 1 ≤ δ * (cl iMax).card := by
    have h1 : (k + 1) * (k + 1) ≤ (k + 1) * (δ * (cl iMax).card) := by
      calc (k + 1) * (k + 1) = (k + 1) ^ 2 := by ring
        _ ≤ δ * Fintype.card V := hsmall
        _ ≤ δ * ((k + 1) * (cl iMax).card) := Nat.mul_le_mul_left δ hmax_bound
        _ = (k + 1) * (δ * (cl iMax).card) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
  let T : Finset V := (Finset.univ.image c).erase (c iMax)
  have hTcard : T.card ≤ k := by
    have hmem : c iMax ∈ Finset.univ.image c :=
      Finset.mem_image.mpr ⟨iMax, Finset.mem_univ _, rfl⟩
    have h1 : (Finset.univ.image c).card ≤ k + 1 := by
      calc (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
            Finset.card_image_le
        _ = k + 1 := by simp
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hT_disj : Disjoint T (cl iMax) := by
    rw [Finset.disjoint_left]
    intro x hxT hxC
    obtain ⟨hne, hximg⟩ := Finset.mem_erase.mp hxT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hximg
    have hass : assign (c i) = iMax := (Finset.mem_filter.mp hxC).2
    have hdist0 : G.edist (c i) (c iMax) = 0 := by
      have h1 := hassign.nearest (c i)
      rw [hass] at h1
      have h2 : edistToSet G (c i) (Set.range c) ≤ G.edist (c i) (c i) :=
        edistToSet_le ⟨i, rfl⟩
      rw [SimpleGraph.edist_self] at h2
      exact le_antisymm (h1 ▸ h2) zero_le
    exact hne (SimpleGraph.edist_eq_zero_iff.mp hdist0)
  have heqT : Nonempty (Fin T.card ≃ {x : V // x ∈ T}) :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm⟩
  have heqC : Nonempty (Fin (cl iMax).card ≃ {x : V // x ∈ cl iMax}) :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe (cl iMax))).symm⟩
  let eT := Classical.choice heqT
  let eC := Classical.choice heqC
  let dst : Fin T.card → V := fun j => (eT j).1
  let src : Fin T.card → V := fun j =>
    (eC ⟨j.val / δ, (Nat.div_lt_iff_lt_mul hδ).mpr (by
      have hj := j.isLt
      have : j.val < δ * (cl iMax).card := by omega
      rwa [mul_comm])⟩).1
  have hdst_mem : ∀ j, dst j ∈ T := fun j => (eT j).2
  have hsrc_mem : ∀ j, src j ∈ cl iMax := fun j => (eC _).2
  have hdst_inj : Function.Injective dst := fun j₁ j₂ h => eT.injective (Subtype.ext h)
  have hsrc_ne_dst : ∀ j₁ j₂, src j₁ ≠ dst j₂ := fun j₁ j₂ h =>
    Finset.disjoint_left.mp hT_disj (hdst_mem j₂) (h ▸ hsrc_mem j₁)
  let M : SimpleGraph V :=
    { Adj := fun u v => ¬ G.Adj u v ∧
        ∃ j : Fin T.card, (u = src j ∧ v = dst j) ∨ (u = dst j ∧ v = src j)
      symm := ⟨fun _ _ ⟨hnG, j, hj⟩ => by
        refine ⟨fun h => hnG h.symm, j, ?_⟩
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩⟩
      loopless := ⟨fun _ ⟨_, j, hj⟩ => by
        rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hsrc_ne_dst j j h
        · exact hsrc_ne_dst j j h.symm⟩ }
  refine ⟨iMax, M, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hcl_ncard, hcl_ncard]
    exact hiMax i (Finset.mem_univ i)
  · rw [disjoint_iff_inf_le]
    intro _ _ ⟨hG, hnG, _⟩
    exact hnG hG
  · let ef : Fin T.card → Sym2 V := fun j => s(src j, dst j)
    have hsub : M.edgeSet ⊆ Set.range ef := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨_, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨j, rfl⟩
        · exact ⟨j, Sym2.eq_swap⟩
    calc M.edgeSet.ncard ≤ (Set.range ef).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (ef '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin T.card)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = T.card := by simp [Set.ncard_univ]
      _ ≤ k := hTcard
  · intro v
    by_cases hvC : v ∈ cl iMax
    · obtain ⟨t, ht⟩ : ∃ t : Fin (cl iMax).card, (eC t).1 = v :=
        ⟨eC.symm ⟨v, hvC⟩, by simp⟩
      let S : Finset (Fin T.card) := Finset.univ.filter fun j => j.val / δ = t.val
      have hsub : M.neighborSet v ⊆ dst '' (S : Set (Fin T.card)) := by
        intro w hw
        rcases hw with ⟨_, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨j, ?_, h2.symm⟩
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have heqC : eC ⟨j.val / δ, _⟩ = eC t := Subtype.ext (h1.symm.trans ht.symm)
          exact congrArg Fin.val (eC.injective heqC)
        · exact absurd (h1 ▸ hvC) (Finset.disjoint_left.mp hT_disj (hdst_mem j))
      have hScard : S.card ≤ δ := by
        let g : Fin T.card → Fin δ := fun j => ⟨j.val % δ, Nat.mod_lt _ hδ⟩
        have hginj : Set.InjOn g (S : Set (Fin T.card)) := by
          intro j₁ hj₁ j₂ hj₂ hEq
          have hq₁ : j₁.val / δ = t.val := (Finset.mem_filter.mp hj₁).2
          have hq₂ : j₂.val / δ = t.val := (Finset.mem_filter.mp hj₂).2
          have hr : j₁.val % δ = j₂.val % δ := congrArg Fin.val hEq
          have h1 := Nat.div_add_mod j₁.val δ
          have h2 := Nat.div_add_mod j₂.val δ
          rw [hq₁] at h1
          rw [hq₂] at h2
          exact Fin.ext (by omega)
        calc S.card = (S.image g).card := (Finset.card_image_of_injOn hginj).symm
          _ ≤ (Finset.univ : Finset (Fin δ)).card := Finset.card_le_univ _
          _ = δ := by simp
      calc (M.neighborSet v).ncard ≤ (dst '' (S : Set (Fin T.card))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (S : Set (Fin T.card)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = S.card := Set.ncard_coe_finset S
        _ ≤ δ := hScard
    · have hsub : Set.Subsingleton (M.neighborSet v) := by
        intro w₁ hw₁ w₂ hw₂
        rcases hw₁ with ⟨_, j₁, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩
        · exact absurd (h1 ▸ hsrc_mem j₁) hvC
        · rcases hw₂ with ⟨_, j₂, ⟨h2, _⟩ | ⟨h2, rfl⟩⟩
          · exact absurd (h2 ▸ hsrc_mem j₂) hvC
          · have : j₁ = j₂ := hdst_inj (h1.symm.trans h2)
            subst this; rfl
      rcases (M.neighborSet v).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
      · simp [hemp]
      · have heq : M.neighborSet v = {w} :=
          Set.Subset.antisymm (fun x hx => hsub hx hw) (Set.singleton_subset_iff.mpr hw)
        rw [heq, Set.ncard_singleton]
        exact hδ
  · intro i hne
    have hciT : c i ∈ T :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    let j : Fin T.card := eT.symm ⟨c i, hciT⟩
    have hdj : dst j = c i := by simp [dst, j]
    refine ⟨src j, (Finset.mem_filter.mp (hsrc_mem j)).2, ?_⟩
    by_cases hG : G.Adj (src j) (c i)
    · exact Or.inl hG
    · exact Or.inr ⟨hG, j, Or.inl ⟨rfl, hdj.symm⟩⟩

/-- **Lemma 2 (`lem:approxsmallk`, `main.tex:727–744`)**, extended diameter bound:
For any finite graph `G` (connected or disconnected), any greedy `k`-center selection `c`,
nearest-center assignment `assign`, and Algorithm 2 shortcut `M`, the augmented graph satisfies
`diam(G ⊔ M) ≤ 4 * D*_{k, δ} + 2`. -/
theorem algo2_ediam_le [Finite V] {G M : SimpleGraph V} {k δ : ℕ}
    {c : Fin (k + 1) → V} {assign : V → Fin (k + 1)} {iMax : Fin (k + 1)}
    (hc : IsKCenterSelection G k c) (hassign : IsClusterAssignment G c assign)
    (halgo : IsAlgo2Shortcut G k δ c assign iMax M) :
    (G ⊔ M).ediam ≤ 4 * optEdiamDeg G k δ + 2 := by
  have hmono : ∀ u v : V, (G ⊔ M).edist u v ≤ G.edist u v := fun _ _ =>
    SimpleGraph.edist_anti le_sup_left
  have hrad : ∀ v : V, G.edist v (c (assign v)) ≤ optEdiamDeg G k δ := fun v => by
    rw [hassign.nearest v]
    exact kCenter_edist_le_optEdiamDeg hc v
  have hcenter : ∀ i : Fin (k + 1),
      (G ⊔ M).edist (c i) (c iMax) ≤ optEdiamDeg G k δ + 1 := fun i => by
    by_cases hci : c i = c iMax
    · rw [hci, SimpleGraph.edist_self]; exact zero_le
    · obtain ⟨w, hw, hadj⟩ := halgo.shortcuts_centers i hci
      have hw1 : (G ⊔ M).edist (c i) w ≤ 1 := by
        simpa using (SimpleGraph.Walk.cons hadj.symm .nil).edist_le
      have hw2 : (G ⊔ M).edist w (c iMax) ≤ optEdiamDeg G k δ := by
        have h1 := hrad w
        rw [hw] at h1
        exact (hmono w (c iMax)).trans h1
      calc (G ⊔ M).edist (c i) (c iMax)
          ≤ (G ⊔ M).edist (c i) w + (G ⊔ M).edist w (c iMax) := SimpleGraph.edist_triangle
        _ ≤ 1 + optEdiamDeg G k δ := add_le_add hw1 hw2
        _ = optEdiamDeg G k δ + 1 := add_comm _ _
  have hto_max : ∀ v : V, (G ⊔ M).edist v (c iMax) ≤ 2 * optEdiamDeg G k δ + 1 := fun v => by
    calc (G ⊔ M).edist v (c iMax)
        ≤ (G ⊔ M).edist v (c (assign v)) + (G ⊔ M).edist (c (assign v)) (c iMax) :=
          SimpleGraph.edist_triangle
      _ ≤ optEdiamDeg G k δ + (optEdiamDeg G k δ + 1) :=
          add_le_add ((hmono _ _).trans (hrad v)) (hcenter (assign v))
      _ = 2 * optEdiamDeg G k δ + 1 := by
          rw [two_mul, add_assoc]
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  have hu := hto_max u
  have hv := hto_max v
  rw [SimpleGraph.edist_comm] at hv
  calc (G ⊔ M).edist u v
      ≤ (G ⊔ M).edist u (c iMax) + (G ⊔ M).edist (c iMax) v := SimpleGraph.edist_triangle
    _ ≤ (2 * optEdiamDeg G k δ + 1) + (2 * optEdiamDeg G k δ + 1) := add_le_add hu hv
    _ = 4 * optEdiamDeg G k δ + 2 := by ring

/-- **Lemma 2 (`lem:approxsmallk`, `main.tex:727–731`)**, combined existence and ratio form:
If `1 ≤ δ`, `(k : ℝ) ≤ √(δ n) - 1`, `2 ≤ n`, and `optEdiamDeg G k δ ≠ ⊤` (in particular for any
connected graph, or any disconnected graph admitting a connecting `(k, δ)`-shortcut), then
Algorithm 2 produces a valid `(k, δ)`-shortcut `M` with
`diam(G ⊔ M) ≤ (4 + 2 / D*_{k, δ}) * D*_{k, δ}`. -/
theorem algo2_approx_ratio [Fintype V] {G : SimpleGraph V} {k δ : ℕ}
    (hδ : 1 ≤ δ) (hn2 : 2 ≤ Fintype.card V)
    (hsmall : (k : ℝ) ≤ Real.sqrt ((δ : ℝ) * (Fintype.card V : ℝ)) - 1)
    (hfin : optEdiamDeg G k δ ≠ ⊤) :
    ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧
      ((G ⊔ M).diam : ℝ) ≤
        (4 + 2 / (optDiamDeg G k δ : ℝ)) * (optDiamDeg G k δ : ℝ) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsmall_nat : (k + 1) ^ 2 ≤ δ * Fintype.card V := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((δ : ℝ) * (Fintype.card V : ℝ)) := by
      push_cast; linarith
    have hsq : (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.sqrt ((δ : ℝ) * (Fintype.card V : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact_mod_cast hsq
  obtain ⟨c, hc⟩ := exists_isKCenterSelection G k
  obtain ⟨assign, hassign⟩ := exists_isClusterAssignment G c
  obtain ⟨iMax, M, halgo⟩ := exists_algo2_shortcut hδ hsmall_nat hassign
  have hed := algo2_ediam_le hc hassign halgo
  have hopt_cast : (optDiamDeg G k δ : ℕ∞) = optEdiamDeg G k δ := by
    rw [optDiamDeg_eq_toNat, ENat.natCast_toNat hfin]
  have hed' : (G ⊔ M).ediam ≤ ((4 * optDiamDeg G k δ + 2 : ℕ) : ℕ∞) := by
    rw [← hopt_cast] at hed
    simpa [Nat.cast_add, Nat.cast_mul] using hed
  have hdiam_nat : (G ⊔ M).diam ≤ 4 * optDiamDeg G k δ + 2 :=
    ENat.toNat_le_of_le_natCast hed'
  have hopt_pos : (0 : ℝ) < (optDiamDeg G k δ : ℝ) := by
    exact_mod_cast one_le_optDiamDeg hfin
  refine ⟨M, halgo.valid, ?_⟩
  have hreal : ((G ⊔ M).diam : ℝ) ≤ 4 * (optDiamDeg G k δ : ℝ) + 2 := by
    exact_mod_cast hdiam_nat
  have hne : (optDiamDeg G k δ : ℝ) ≠ 0 := ne_of_gt hopt_pos
  have heq : (4 + 2 / (optDiamDeg G k δ : ℝ)) * (optDiamDeg G k δ : ℝ) =
      4 * (optDiamDeg G k δ : ℝ) + 2 := by
    field_simp
  linarith

end SmallK

/-! ## Algorithm 3: Greedy 2-Sweep heuristic (Section 4.3, `algo:g2s`, `main.tex:805–819`) -/

section Greedy2Sweep

variable {V : Type*}

/-- One iteration of the Greedy 2-Sweep heuristic (`algo:g2s`, Lines 4–8, `main.tex:812–816`):
pick an available vertex `u` with `< δ` incident shortcut edges, choose an available vertex `v`
maximizing `d_{G ⊔ M}(u, v)`, and add `{u, v}` (if not already in `G ⊔ M` and `u ≠ v`); if no
available vertex exists, keep `M` unchanged. -/
def IsGreedy2SweepStep (G : SimpleGraph V) (δ : ℕ) (M M' : SimpleGraph V) : Prop :=
  (∀ v : V, δ ≤ (M.neighborSet v).ncard) ∧ M' = M ∨
  ∃ u v : V,
    (M.neighborSet u).ncard < δ ∧
    (M.neighborSet v).ncard < δ ∧
    (∀ w : V, (M.neighborSet w).ncard < δ → (G ⊔ M).edist u w ≤ (G ⊔ M).edist u v) ∧
    M' = M ⊔ (SimpleGraph.fromEdgeSet {s(u, v)} \ G)

/-- A `k`-step execution of Algorithm 3 (`algo:g2s`) starting from `M₀ = ⊥` and ending at `M`. -/
def IsGreedy2SweepExecution (G : SimpleGraph V) (k δ : ℕ) (M : SimpleGraph V) : Prop :=
  ∃ seq : Fin (k + 1) → SimpleGraph V,
    seq 0 = ⊥ ∧
    seq (Fin.last k) = M ∧
    ∀ i : Fin k, IsGreedy2SweepStep G δ (seq i.castSucc) (seq i.succ)

/-- Every single Greedy 2-Sweep step preserves disjointness from `G`, increases edge count by at
most `1`, and preserves the per-vertex shortcut degree bound `δ`. -/
theorem isGreedy2SweepStep_preserves [Finite V] {G M M' : SimpleGraph V} {j δ : ℕ}
    (hvalid : IsValidShortcut G j δ M) (hstep : IsGreedy2SweepStep G δ M M') :
    IsValidShortcut G (j + 1) δ M' := by
  classical
  rcases hstep with ⟨_, rfl⟩ | ⟨u, v, hu, hv, _, rfl⟩
  · exact hvalid.mono (Nat.le_succ j) le_rfl
  · let E : SimpleGraph V := SimpleGraph.fromEdgeSet {s(u, v)} \ G
    refine ⟨?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro a b ⟨hG, hME⟩
      rcases hME with hM | hE
      · exact (disjoint_iff_inf_le.mp hvalid.disjoint) ⟨hG, hM⟩
      · exact hE.2 hG
    · have hEsub : E.edgeSet ⊆ {s(u, v)} := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          exact he.1.1
      have hsub : (M ⊔ E).edgeSet ⊆ M.edgeSet ∪ {s(u, v)} := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rcases he with hM | hE
          · exact Or.inl hM
          · exact Or.inr (hEsub hE)
      calc (M ⊔ E).edgeSet.ncard
          ≤ (M.edgeSet ∪ {s(u, v)}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ M.edgeSet.ncard + ({s(u, v)} : Set (Sym2 V)).ncard := Set.ncard_union_le _ _
        _ = M.edgeSet.ncard + 1 := by rw [Set.ncard_singleton]
        _ ≤ j + 1 := Nat.add_le_add_right hvalid.card_le 1
    · intro w
      by_cases hwu : w = u
      · subst hwu
        have hsub : (M ⊔ E).neighborSet w ⊆ insert v (M.neighborSet w) := by
          intro x hx
          rcases hx with hM | hE
          · exact Or.inr hM
          · rcases Sym2.eq_iff.mp hE.1.1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact absurd rfl hE.1.2
        calc ((M ⊔ E).neighborSet w).ncard
            ≤ (insert v (M.neighborSet w)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (M.neighborSet w).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ δ := hu
      · by_cases hwv : w = v
        · subst hwv
          have hsub : (M ⊔ E).neighborSet w ⊆ insert u (M.neighborSet w) := by
            intro x hx
            rcases hx with hM | hE
            · exact Or.inr hM
            · rcases Sym2.eq_iff.mp hE.1.1 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
              · exact absurd rfl hE.1.2
              · exact Or.inl rfl
          calc ((M ⊔ E).neighborSet w).ncard
              ≤ (insert u (M.neighborSet w)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (M.neighborSet w).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ δ := hv
        · have heq : (M ⊔ E).neighborSet w = M.neighborSet w := by
            ext x
            simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, or_iff_left_iff_imp]
            intro hE
            rcases Sym2.eq_iff.mp hE.1.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hwu
            · exact absurd h1 hwv
          rw [heq]
          exact hvalid.degree_le w

/-- Constructive existence of a `k`-step Greedy 2-Sweep execution on any finite graph. -/
theorem exists_isGreedy2SweepExecution [Finite V] (G : SimpleGraph V) (k δ : ℕ) :
    ∃ M : SimpleGraph V, IsGreedy2SweepExecution G k δ M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hstep_exists : ∀ M : SimpleGraph V, ∃ M' : SimpleGraph V, IsGreedy2SweepStep G δ M M' := by
    intro M
    let avail : Finset V := Finset.univ.filter fun w => (M.neighborSet w).ncard < δ
    by_cases hne : avail.Nonempty
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image avail (fun w => (G ⊔ M).edist u w) ⟨u, hu⟩
      refine ⟨M ⊔ (SimpleGraph.fromEdgeSet {s(u, v)} \ G), Or.inr ⟨u, v, ?_, ?_, ?_, rfl⟩⟩
      · exact (Finset.mem_filter.mp hu).2
      · exact (Finset.mem_filter.mp hv).2
      · intro w hw
        exact hvmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨M, Or.inl ⟨fun w => ?_, rfl⟩⟩
      by_contra hlt
      push Not at hlt
      have : w ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩
      simp [hne] at this
  induction k with
  | zero =>
    exact ⟨⊥, fun _ => ⊥, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨Mprev, seq, h0, hlast, hsteps⟩ := ih
    obtain ⟨Mnext, hnext⟩ := hstep_exists Mprev
    let seq' : Fin (m + 2) → SimpleGraph V := Fin.snoc seq Mnext
    have hs_cast : ∀ j : Fin (m + 1), seq' j.castSucc = seq j := fun j => by simp [seq']
    have hs_last : seq' (Fin.last (m + 1)) = Mnext := by simp [seq']
    refine ⟨Mnext, seq', ?_, hs_last, fun i => ?_⟩
    · have : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [this, hs_cast, h0]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
        rw [hs_cast (Fin.last m), h2, hs_last, hlast]
        exact hnext
      · have h2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [hs_cast j.castSucc, h2, hs_cast j.succ]
        exact hsteps j

/-- Validity invariant for Algorithm 3 (`algo:g2s`): every `k`-step Greedy 2-Sweep execution outputs
a valid `(k, δ)`-shortcut. -/
theorem isGreedy2SweepExecution_isValidShortcut [Finite V] {G M : SimpleGraph V} {k δ : ℕ}
    (h : IsGreedy2SweepExecution G k δ M) : IsValidShortcut G k δ M := by
  obtain ⟨seq, h0, hlast, hsteps⟩ := h
  suffices ∀ (m : ℕ) (hm : m ≤ k), IsValidShortcut G m δ (seq ⟨m, by omega⟩) by
    have := this k le_rfl
    have heq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
    rwa [heq, hlast] at this
  intro m
  induction m with
  | zero =>
    intro _
    have heq : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
    rw [heq, h0]
    exact isValidShortcut_bot G 0 δ
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hst := hsteps ⟨m, by omega⟩
    exact isGreedy2SweepStep_preserves hprev hst

end Greedy2Sweep

/-! ## Section 5: Variants — Single-Source (Lemma 3) and Colored Diameter (Lemma 4) -/

section Variants

variable {V : Type*}

/-- Optimal single-source eccentricity `D*_{s, k, δ}` in `ℕ∞` after adding a valid `(k, δ)`-shortcut
(`Section 5`, `main.tex:833`). -/
noncomputable def optSingleSourceEdiamDeg (G : SimpleGraph V) (s : V) (k δ : ℕ) : ℕ∞ :=
  ⨅ (M : SimpleGraph V) (_ : IsValidShortcut G k δ M), (G ⊔ M).eccent s

/-- Natural-number optimal single-source eccentricity `(optSingleSourceEdiamDeg G s k δ).toNat`. -/
noncomputable def optSingleSourceDiamDeg (G : SimpleGraph V) (s : V) (k δ : ℕ) : ℕ :=
  (optSingleSourceEdiamDeg G s k δ).toNat

/-- On any graph `H` and source `s`, `eccent_H(s) ≤ ediam(H)`. -/
theorem eccent_le_ediam (H : SimpleGraph V) (s : V) : H.eccent s ≤ H.ediam := by
  rw [SimpleGraph.eccent]
  exact iSup_le fun _ => SimpleGraph.edist_le_ediam

/-- On any graph `H` and source `s`, `ediam(H) ≤ 2 * eccent_H(s)` by the triangle inequality. -/
theorem ediam_le_two_mul_eccent (H : SimpleGraph V) (s : V) : H.ediam ≤ 2 * H.eccent s := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  have hu : H.edist u s ≤ H.eccent s := by
    rw [SimpleGraph.edist_comm]
    exact SimpleGraph.edist_le_eccent
  have hv : H.edist s v ≤ H.eccent s := SimpleGraph.edist_le_eccent
  calc H.edist u v ≤ H.edist u s + H.edist s v := SimpleGraph.edist_triangle
    _ ≤ H.eccent s + H.eccent s := add_le_add hu hv
    _ = 2 * H.eccent s := (two_mul _).symm

/-- Sandwich bounds relating optimal diameter `D*_{k, δ}` and optimal single-source eccentricity
`D*_{s, k, δ}`: `D*_{s, k, δ} ≤ D*_{k, δ} ≤ 2 * D*_{s, k, δ}`. -/
theorem optSingleSourceEdiamDeg_le_and_two_mul [Finite V] (G : SimpleGraph V) (s : V) (k δ : ℕ) :
    optSingleSourceEdiamDeg G s k δ ≤ optEdiamDeg G k δ ∧
    optEdiamDeg G k δ ≤ 2 * optSingleSourceEdiamDeg G s k δ := by
  constructor
  · obtain ⟨M, hM, hMeq⟩ := exists_isValidShortcut_ediam_eq G k δ
    rw [← hMeq]
    exact (iInf₂_le M hM).trans (eccent_le_ediam (G ⊔ M) s)
  · obtain ⟨M, hM, hMeq⟩ : ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧
        (G ⊔ M).eccent s = optSingleSourceEdiamDeg G s k δ := by
      classical
      let S : Set ℕ∞ := {d | ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧ (G ⊔ M).eccent s = d}
      have hne : S.Nonempty := ⟨G.eccent s, ⊥, isValidShortcut_bot G k δ, by simp⟩
      have hfin : S.Finite := by
        have : Fintype V := Fintype.ofFinite V
        refine (Set.finite_range (fun M : SimpleGraph V => (G ⊔ M).eccent s)).subset ?_
        rintro d ⟨M, -, rfl⟩
        exact ⟨M, rfl⟩
      obtain ⟨d, hdS, hdmin⟩ := hfin.exists_minimalFor id S hne
      obtain ⟨M, hM, rfl⟩ := hdS
      refine ⟨M, hM, le_antisymm ?_ (iInf₂_le M hM)⟩
      refine le_iInf₂ fun M' hM' => ?_
      by_contra hlt
      push Not at hlt
      exact absurd (hdmin ⟨M', hM', rfl⟩ (le_of_lt hlt)) (not_le_of_gt hlt)
    rw [← hMeq]
    exact (optEdiamDeg_le hM).trans (ediam_le_two_mul_eccent (G ⊔ M) s)

/-- **Lemma 3 (`lem:ss`, `main.tex:834–841`)**, `ℕ∞` form:
Any `c`-approximation for `BCMD-δ` is a `(2 * c)`-approximation for the single-source variant. -/
theorem singleSource_two_approx_ediam [Finite V] {G M : SimpleGraph V} {s : V} {k δ c : ℕ}
    (happrox : (G ⊔ M).ediam ≤ (c : ℕ∞) * optEdiamDeg G k δ) :
    (G ⊔ M).eccent s ≤ ((2 * c : ℕ) : ℕ∞) * optSingleSourceEdiamDeg G s k δ := by
  have h2 := (optSingleSourceEdiamDeg_le_and_two_mul G s k δ).2
  calc (G ⊔ M).eccent s ≤ (G ⊔ M).ediam := eccent_le_ediam (G ⊔ M) s
    _ ≤ (c : ℕ∞) * optEdiamDeg G k δ := happrox
    _ ≤ (c : ℕ∞) * (2 * optSingleSourceEdiamDeg G s k δ) := mul_le_mul_right h2 (c : ℕ∞)
    _ = ((2 * c : ℕ) : ℕ∞) * optSingleSourceEdiamDeg G s k δ := by
        push_cast; ring

/-- **Lemma 3 (`lem:ss`, `main.tex:834–841`)**, real-valued ratio form:
Any `α`-approximation (`0 ≤ α`) for `BCMD-δ` yields a `(2 * α)`-approximation for the
single-source variant on every instance with finite optimum (`optEdiamDeg G k δ ≠ ⊤`, e.g. any
connected graph). -/
theorem singleSource_two_approx [Finite V] {G M : SimpleGraph V} {s : V} {k δ : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hfin : optEdiamDeg G k δ ≠ ⊤)
    (happrox : ((G ⊔ M).diam : ℝ) ≤ α * (optDiamDeg G k δ : ℝ)) :
    (((G ⊔ M).eccent s).toNat : ℝ) ≤ (2 * α) * (optSingleSourceDiamDeg G s k δ : ℝ) := by
  have hsand := optSingleSourceEdiamDeg_le_and_two_mul G s k δ
  have hss_fin : optSingleSourceEdiamDeg G s k δ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hsand.1
  have hopt_le : optDiamDeg G k δ ≤ 2 * optSingleSourceDiamDeg G s k δ := by
    have h1 := hsand.2
    rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat hss_fin, ← optDiamDeg_eq_toNat] at h1
    have h2 : (optDiamDeg G k δ : ℕ∞) ≤ ((2 * optSingleSourceDiamDeg G s k δ : ℕ) : ℕ∞) := by
      simpa [optSingleSourceDiamDeg, Nat.cast_mul] using h1
    exact ENat.natCast_le_natCast.mp h2
  have hecc_le : ((G ⊔ M).eccent s).toNat ≤ (G ⊔ M).diam := by
    by_cases hMtop : (G ⊔ M).ediam = ⊤
    · have htop : (G ⊔ M).eccent s = ⊤ := by
        cases he : (G ⊔ M).eccent s with
        | top => rfl
        | coe m =>
          have hle := ediam_le_two_mul_eccent (G ⊔ M) s
          rw [hMtop, he] at hle
          have hfin2 : (2 : ℕ∞) * (m : ℕ∞) ≠ ⊤ := by
            rw [show (2 : ℕ∞) * (m : ℕ∞) = ((2 * m : ℕ) : ℕ∞) by push_cast; rfl]
            exact ENat.natCast_ne_top _
          exact absurd (top_unique hle) hfin2
      simp [htop]
    · exact ENat.toNat_le_toNat (eccent_le_ediam (G ⊔ M) s) hMtop
  have h1 : (((G ⊔ M).eccent s).toNat : ℝ) ≤ ((G ⊔ M).diam : ℝ) := by exact_mod_cast hecc_le
  have h2 : (optDiamDeg G k δ : ℝ) ≤ 2 * (optSingleSourceDiamDeg G s k δ : ℝ) := by
    exact_mod_cast hopt_le
  calc (((G ⊔ M).eccent s).toNat : ℝ)
      ≤ ((G ⊔ M).diam : ℝ) := h1
    _ ≤ α * (optDiamDeg G k δ : ℝ) := happrox
    _ ≤ α * (2 * (optSingleSourceDiamDeg G s k δ : ℝ)) := mul_le_mul_of_nonneg_left h2 hα
    _ = (2 * α) * (optSingleSourceDiamDeg G s k δ : ℝ) := by ring

/-- Colored diameter (`Section 5`, `main.tex:848–850`) in `ℕ∞`: the maximum shortest-path distance
between a vertex in `V₁` and a vertex in `V₂`. -/
noncomputable def coloredEdiam (G : SimpleGraph V) (V₁ V₂ : Set V) : ℕ∞ :=
  ⨆ u ∈ V₁, ⨆ v ∈ V₂, G.edist u v

/-- Natural-number colored diameter `(coloredEdiam G V₁ V₂).toNat`. -/
noncomputable def coloredDiam (G : SimpleGraph V) (V₁ V₂ : Set V) : ℕ :=
  (coloredEdiam G V₁ V₂).toNat

/-- Optimal colored diameter `D*_{col, k, δ}` in `ℕ∞` under `(k, δ)`-shortcuts. -/
noncomputable def optColoredEdiamDeg (G : SimpleGraph V) (V₁ V₂ : Set V) (k δ : ℕ) : ℕ∞ :=
  ⨅ (M : SimpleGraph V) (_ : IsValidShortcut G k δ M), coloredEdiam (G ⊔ M) V₁ V₂

/-- Natural-number optimal colored diameter `(optColoredEdiamDeg G V₁ V₂ k δ).toNat`. -/
noncomputable def optColoredDiamDeg (G : SimpleGraph V) (V₁ V₂ : Set V) (k δ : ℕ) : ℕ :=
  (optColoredEdiamDeg G V₁ V₂ k δ).toNat

/-- For any `u ∈ V₁`, `v ∈ V₂`, `G.edist u v ≤ coloredEdiam G V₁ V₂`. -/
theorem edist_le_coloredEdiam {G : SimpleGraph V} {V₁ V₂ : Set V} {u v : V}
    (hu : u ∈ V₁) (hv : v ∈ V₂) : G.edist u v ≤ coloredEdiam G V₁ V₂ :=
  le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl)

/-- On any graph `H`, `coloredEdiam H V₁ V₂ ≤ H.ediam`. -/
theorem coloredEdiam_le_ediam (H : SimpleGraph V) (V₁ V₂ : Set V) :
    coloredEdiam H V₁ V₂ ≤ H.ediam :=
  iSup₂_le fun _ _ => iSup₂_le fun _ _ => SimpleGraph.edist_le_ediam

/-- On any graph `H` with `V₁, V₂` nonempty and `V₁ ∪ V₂ = Set.univ`,
`H.ediam ≤ 2 * coloredEdiam H V₁ V₂` by the triangle inequality (`main.tex:861`). -/
theorem ediam_le_two_mul_coloredEdiam (H : SimpleGraph V) {V₁ V₂ : Set V}
    (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty) (hcov : V₁ ∪ V₂ = Set.univ) :
    H.ediam ≤ 2 * coloredEdiam H V₁ V₂ := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  have hu : u ∈ V₁ ∨ u ∈ V₂ := by
    have : u ∈ V₁ ∪ V₂ := by rw [hcov]; trivial
    exact this
  have hv : v ∈ V₁ ∨ v ∈ V₂ := by
    have : v ∈ V₁ ∪ V₂ := by rw [hcov]; trivial
    exact this
  rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
  · obtain ⟨w, hw2⟩ := h₂
    calc H.edist u v ≤ H.edist u w + H.edist w v := SimpleGraph.edist_triangle
      _ = H.edist u w + H.edist v w := by rw [SimpleGraph.edist_comm (u := w) (v := v)]
      _ ≤ coloredEdiam H V₁ V₂ + coloredEdiam H V₁ V₂ :=
          add_le_add (edist_le_coloredEdiam hu1 hw2) (edist_le_coloredEdiam hv1 hw2)
      _ = 2 * coloredEdiam H V₁ V₂ := (two_mul _).symm
  · calc H.edist u v ≤ coloredEdiam H V₁ V₂ := edist_le_coloredEdiam hu1 hv2
      _ ≤ coloredEdiam H V₁ V₂ + coloredEdiam H V₁ V₂ := le_self_add
      _ = 2 * coloredEdiam H V₁ V₂ := (two_mul _).symm
  · rw [SimpleGraph.edist_comm]
    calc H.edist v u ≤ coloredEdiam H V₁ V₂ := edist_le_coloredEdiam hv1 hu2
      _ ≤ coloredEdiam H V₁ V₂ + coloredEdiam H V₁ V₂ := le_self_add
      _ = 2 * coloredEdiam H V₁ V₂ := (two_mul _).symm
  · obtain ⟨w, hw1⟩ := h₁
    calc H.edist u v ≤ H.edist u w + H.edist w v := SimpleGraph.edist_triangle
      _ = H.edist w u + H.edist w v := by rw [SimpleGraph.edist_comm (u := u) (v := w)]
      _ ≤ coloredEdiam H V₁ V₂ + coloredEdiam H V₁ V₂ :=
          add_le_add (edist_le_coloredEdiam hw1 hu2) (edist_le_coloredEdiam hw1 hv2)
      _ = 2 * coloredEdiam H V₁ V₂ := (two_mul _).symm

/-- Sandwich bounds relating optimal diameter `D*_{k, δ}` and optimal colored diameter
`D*_{col, k, δ}` (`main.tex:860–861`): `D*_{col, k, δ} ≤ D*_{k, δ} ≤ 2 * D*_{col, k, δ}`. -/
theorem optColoredEdiamDeg_le_and_two_mul [Finite V] (G : SimpleGraph V) {V₁ V₂ : Set V}
    (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty) (hcov : V₁ ∪ V₂ = Set.univ) (k δ : ℕ) :
    optColoredEdiamDeg G V₁ V₂ k δ ≤ optEdiamDeg G k δ ∧
    optEdiamDeg G k δ ≤ 2 * optColoredEdiamDeg G V₁ V₂ k δ := by
  constructor
  · obtain ⟨M, hM, hMeq⟩ := exists_isValidShortcut_ediam_eq G k δ
    rw [← hMeq]
    exact (iInf₂_le M hM).trans (coloredEdiam_le_ediam (G ⊔ M) V₁ V₂)
  · obtain ⟨M, hM, hMeq⟩ : ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧
        coloredEdiam (G ⊔ M) V₁ V₂ = optColoredEdiamDeg G V₁ V₂ k δ := by
      classical
      let S : Set ℕ∞ :=
        {d | ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧ coloredEdiam (G ⊔ M) V₁ V₂ = d}
      have hne : S.Nonempty := ⟨coloredEdiam G V₁ V₂, ⊥, isValidShortcut_bot G k δ, by simp⟩
      have hfin : S.Finite := by
        have : Fintype V := Fintype.ofFinite V
        refine (Set.finite_range (fun M : SimpleGraph V => coloredEdiam (G ⊔ M) V₁ V₂)).subset ?_
        rintro d ⟨M, -, rfl⟩
        exact ⟨M, rfl⟩
      obtain ⟨d, hdS, hdmin⟩ := hfin.exists_minimalFor id S hne
      obtain ⟨M, hM, rfl⟩ := hdS
      refine ⟨M, hM, le_antisymm ?_ (iInf₂_le M hM)⟩
      refine le_iInf₂ fun M' hM' => ?_
      by_contra hlt
      push Not at hlt
      exact absurd (hdmin ⟨M', hM', rfl⟩ (le_of_lt hlt)) (not_le_of_gt hlt)
    rw [← hMeq]
    exact (optEdiamDeg_le hM).trans (ediam_le_two_mul_coloredEdiam (G ⊔ M) h₁ h₂ hcov)

/-- **Lemma 4 (`lem:col`, `main.tex:854–865`)**, `ℕ∞` form:
Any `c`-approximation for `BCMD-δ` is a `(2 * c)`-approximation for the colored diameter variant.
-/
theorem colored_two_approx_ediam [Finite V] {G M : SimpleGraph V} {V₁ V₂ : Set V}
    (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty) (hcov : V₁ ∪ V₂ = Set.univ) {k δ c : ℕ}
    (happrox : (G ⊔ M).ediam ≤ (c : ℕ∞) * optEdiamDeg G k δ) :
    coloredEdiam (G ⊔ M) V₁ V₂ ≤ ((2 * c : ℕ) : ℕ∞) * optColoredEdiamDeg G V₁ V₂ k δ := by
  have h2 := (optColoredEdiamDeg_le_and_two_mul G h₁ h₂ hcov k δ).2
  calc coloredEdiam (G ⊔ M) V₁ V₂ ≤ (G ⊔ M).ediam := coloredEdiam_le_ediam (G ⊔ M) V₁ V₂
    _ ≤ (c : ℕ∞) * optEdiamDeg G k δ := happrox
    _ ≤ (c : ℕ∞) * (2 * optColoredEdiamDeg G V₁ V₂ k δ) := mul_le_mul_right h2 (c : ℕ∞)
    _ = ((2 * c : ℕ) : ℕ∞) * optColoredEdiamDeg G V₁ V₂ k δ := by
        push_cast; ring

/-- **Lemma 4 (`lem:col`, `main.tex:854–865`)**, real-valued ratio form:
For any nonempty partition `V₁ ∪ V₂ = Set.univ`, any `α`-approximation (`0 ≤ α`) for `BCMD-δ` is a
`(2 * α)`-approximation for the colored diameter variant whenever `optEdiamDeg G k δ ≠ ⊤`. -/
theorem colored_two_approx [Finite V] {G M : SimpleGraph V} {V₁ V₂ : Set V}
    (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty) (hcov : V₁ ∪ V₂ = Set.univ)
    {k δ : ℕ} {α : ℝ} (hα : 0 ≤ α) (hfin : optEdiamDeg G k δ ≠ ⊤)
    (happrox : ((G ⊔ M).diam : ℝ) ≤ α * (optDiamDeg G k δ : ℝ)) :
    (coloredDiam (G ⊔ M) V₁ V₂ : ℝ) ≤ (2 * α) * (optColoredDiamDeg G V₁ V₂ k δ : ℝ) := by
  have hsand := optColoredEdiamDeg_le_and_two_mul G h₁ h₂ hcov k δ
  have hcol_fin : optColoredEdiamDeg G V₁ V₂ k δ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hsand.1
  have hopt_le : optDiamDeg G k δ ≤ 2 * optColoredDiamDeg G V₁ V₂ k δ := by
    have h1 := hsand.2
    rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat hcol_fin, ← optDiamDeg_eq_toNat] at h1
    have h2 : (optDiamDeg G k δ : ℕ∞) ≤ ((2 * optColoredDiamDeg G V₁ V₂ k δ : ℕ) : ℕ∞) := by
      simpa [optColoredDiamDeg, Nat.cast_mul] using h1
    exact ENat.natCast_le_natCast.mp h2
  have hcol_le : coloredDiam (G ⊔ M) V₁ V₂ ≤ (G ⊔ M).diam := by
    by_cases hMtop : (G ⊔ M).ediam = ⊤
    · have htop : coloredEdiam (G ⊔ M) V₁ V₂ = ⊤ := by
        cases hc : coloredEdiam (G ⊔ M) V₁ V₂ with
        | top => rfl
        | coe m =>
          have hle := ediam_le_two_mul_coloredEdiam (G ⊔ M) h₁ h₂ hcov
          rw [hMtop, hc] at hle
          have hfin2 : (2 : ℕ∞) * (m : ℕ∞) ≠ ⊤ := by
            rw [show (2 : ℕ∞) * (m : ℕ∞) = ((2 * m : ℕ) : ℕ∞) by push_cast; rfl]
            exact ENat.natCast_ne_top _
          exact absurd (top_unique hle) hfin2
      simp [coloredDiam, htop]
    · exact ENat.toNat_le_toNat (coloredEdiam_le_ediam (G ⊔ M) V₁ V₂) hMtop
  have h1 : (coloredDiam (G ⊔ M) V₁ V₂ : ℝ) ≤ ((G ⊔ M).diam : ℝ) := by exact_mod_cast hcol_le
  have h2 : (optDiamDeg G k δ : ℝ) ≤ 2 * (optColoredDiamDeg G V₁ V₂ k δ : ℝ) := by
    exact_mod_cast hopt_le
  calc (coloredDiam (G ⊔ M) V₁ V₂ : ℝ)
      ≤ ((G ⊔ M).diam : ℝ) := h1
    _ ≤ α * (optDiamDeg G k δ : ℝ) := happrox
    _ ≤ α * (2 * (optColoredDiamDeg G V₁ V₂ k δ : ℝ)) := mul_le_mul_of_nonneg_left h2 hα
    _ = (2 * α) * (optColoredDiamDeg G V₁ V₂ k δ : ℝ) := by ring

end Variants

end

end Papers.arxiv_2209_00370
