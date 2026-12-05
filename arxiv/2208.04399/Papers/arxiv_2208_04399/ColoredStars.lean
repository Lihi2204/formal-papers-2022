module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2208_04399.ColoredPacking
public import Papers.arxiv_2208_04399.ExpanderMixing
public import Papers.arxiv_2208_04399.PaleyColored

/-!
# Edge-Colored Technical Lemmas: Edges, Low-Degree Vertices, Stars, and Matchings

This module proves the technical lemmas in Section 4.1 of `arXiv:2208.04399`: rainbow edge
existence between and within vertex subsets, the low-degree vertex bound via greedy
coloring, vertex-disjoint edge-colored star packing, and
monochromatic disjoint edge/matching lower bounds.

## Main declarations

* `Papers.arxiv_2208_04399.IsNdlGraph.card_mul_card_le_of_forall_not_adj`:
  bipartite hole upper bound `#A * #B ≤ (λ n / d)^2`.
* `Papers.arxiv_2208_04399.IsNdlColored.card_le_of_isIndepSet`,
  `IsNdlColored.exists_adj_between`, `IsNdlColored.exists_adj_within`:
  rainbow edge existence between and within large subsets.
* `Papers.arxiv_2208_04399.IsNdlColored.card_filter_degree_lt_le`:
  bound on low-degree vertices in a fixed color class via greedy coloring.
* `Papers.arxiv_2208_04399.IsNdlColored.le_maxDisjointColoredCopies_starGraph`,
  `IsNdlColored.le_maxDisjointColoredCopies_starGraph_of_card_eq`:
  disjoint edge-colored star packing lower bound.
* `Papers.arxiv_2208_04399.IsNdlColored.le_maxDisjointColoredCopies_edge`,
  `IsNdlColored.exists_isMatching_labelGraph`:
  monochromatic disjoint edge and matching lower bounds.

## Source correspondence

* `main.tex`:
  *  (lines 1023–1067): `IsNdlColored.exists_adj_between`,
    `IsNdlColored.exists_adj_within`.
  *  (lines 1078–1085): `IsNdlColored.card_filter_degree_lt_le`.
  *  (lines 1089–1103): `IsNdlColored.le_maxDisjointColoredCopies_starGraph`,
    `IsNdlColored.le_maxDisjointColoredCopies_starGraph_of_card_eq`.
  *  (lines 1105–1113): `IsNdlColored.le_maxDisjointColoredCopies_edge`,
    `IsNdlColored.exists_isMatching_labelGraph`.

## Formalization Notes

None for this module. Note that `IsNdlColored.le_maxDisjointColoredCopies_edge` strengthens
 by removing the implicit parity assumption on `|U|` and the threshold
`|U| ≥ 2 λ n / d`.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph

/-! ### 1. Technical Lemmas -/

section TechnicalLemmas

/-- If there is no edge of an `(n, d, λ)`-graph `G` between `A` and `B`, then
`#A * #B ≤ (λ * n / d) ^ 2`. -/
theorem IsNdlGraph.card_mul_card_le_of_forall_not_adj {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d)
    {A B : Finset V} (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    (#A : ℝ) * (#B : ℝ) ≤ (lam * (n : ℝ) / (d : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hzero : G.edgeCountBetween A B = 0 := by
    classical
    rw [G.edgeCountBetween_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩; exact hno u hu v hv hadj
  have hmix := hG.abs_edgeCountBetween_sub_le A B
  rw [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hmix
  have hsq : ((d : ℝ) / (n : ℝ) * (#A : ℝ) * (#B : ℝ)) ^ 2 ≤ lam ^ 2 * ((#A : ℝ) * (#B : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hmix 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)])
  by_cases hAB : (#A : ℝ) * (#B : ℝ) = 0
  · rw [hAB]; positivity
  · have hle : ((d : ℝ) / (n : ℝ)) ^ 2 * ((#A : ℝ) * (#B : ℝ)) ≤ lam ^ 2 :=
      le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (by positivity) (Ne.symm hAB))
    rw [show (lam * (n : ℝ) / (d : ℝ)) ^ 2 = lam ^ 2 / ((d : ℝ) / (n : ℝ)) ^ 2 by
      field_simp [hn_pos.ne', hd_pos.ne'], le_div_iff₀ (by positivity)]; linarith

section NdlLemmas

variable {V D : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {C : G.EdgeLabeling D}
  {n d : ℕ} {lam : ℝ}

/-- Any independent set `S` in `C.labelGraph c` has size at most `λ n / d`. -/
theorem IsNdlColored.card_le_of_isIndepSet (hC : IsNdlColored C n d lam) (hd : 0 < d) (c : D)
    {S : Finset V} (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ (C.labelGraph c).Adj u v) :
    (#S : ℝ) ≤ lam * (n : ℝ) / (d : ℝ) :=
  (sq_le_sq₀ (Nat.cast_nonneg #S) (div_nonneg (mul_nonneg hC.lam_nonneg (Nat.cast_nonneg n))
    (Nat.cast_nonneg d))).mp
    (by simpa [sq] using (hC.labelGraph c).card_mul_card_le_of_forall_not_adj hd hind)

/-- **Rainbow edge existence between equal-sized sets**: in an `(n, d, λ)`-colored graph, any two
vertex subsets `A, B` with `#A = #B > λ n / d` determine an edge of every color `c : D` between
`A` and `B`. -/
theorem IsNdlColored.exists_adj_between (hC : IsNdlColored C n d lam) (hd : 0 < d) {A B : Finset V}
    (hcard : #A = #B) (hlt : lam * (n : ℝ) / (d : ℝ) < (#A : ℝ)) :
    ∀ c : D, ∃ u ∈ A, ∃ v ∈ B, (C.labelGraph c).Adj u v := fun c ↦ by
  by_contra hno; push Not at hno
  have hsq := (hC.labelGraph c).card_mul_card_le_of_forall_not_adj hd hno
  rw [← hcard] at hsq
  have hle : (#A : ℝ) ≤ lam * (n : ℝ) / (d : ℝ) :=
    (sq_le_sq₀ (Nat.cast_nonneg #A) (div_nonneg (mul_nonneg hC.lam_nonneg (Nat.cast_nonneg n))
      (Nat.cast_nonneg d))).mp (by simpa [sq] using hsq)
  linarith

/-- Any subset `U` with `#U > λ n / d` in an `(n, d, λ)`-colored graph spans an edge of every
color `c : D`. -/
theorem IsNdlColored.exists_adj_within (hC : IsNdlColored C n d lam) (hd : 0 < d) {U : Finset V}
    (hlt : lam * (n : ℝ) / (d : ℝ) < (#U : ℝ)) :
    ∀ c : D, ∃ u ∈ U, ∃ v ∈ U, (C.labelGraph c).Adj u v :=
  hC.exists_adj_between hd rfl hlt

end NdlLemmas

private lemma exists_fin_coloring_of_card_filter_lt {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] {s : ℕ} (S : Finset V)
    (hdeg : ∀ v ∈ S, #(S.filter (H.Adj v)) < s) :
    ∃ col : {v : V // v ∈ S} → Fin s,
      ∀ x y : {v : V // v ∈ S}, H.Adj x.1 y.1 → col x ≠ col y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun x ↦ absurd x.2 (Finset.notMem_empty _), fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
  | @insert a S ha ih =>
    obtain ⟨col, hcol⟩ := ih fun v hv ↦ lt_of_le_of_lt (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert a S)))
      (hdeg v (Finset.mem_insert_of_mem hv))
    let N : Finset {v : V // v ∈ S} := Finset.univ.filter fun x ↦ H.Adj a x.1
    have hN_lt : #N < #(Finset.univ : Finset (Fin s)) := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt ?_ (hdeg a (Finset.mem_insert_self a S))
      rw [← Finset.card_image_of_injective N Subtype.val_injective]
      exact Finset.card_le_card fun _ hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨⟨w, hw⟩, hNmem, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hw, (Finset.mem_filter.mp hNmem).2⟩
    obtain ⟨c₀, hc₀⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      (lt_of_le_of_lt Finset.card_image_le hN_lt).not_ge (Finset.card_le_card hsub)
    have hc₀_not : c₀ ∉ N.image col := (Finset.mem_sdiff.mp hc₀).2
    refine ⟨fun x ↦ if hx : x.1 = a then c₀
      else col ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩, fun ⟨xv, hxv⟩ ⟨yv, hyv⟩ hxy ↦ ?_⟩
    by_cases hxa : xv = a <;> by_cases hya : yv = a
    · exact absurd (hxa.trans hya.symm) hxy.ne
    · subst xv; simp only [hya, ↓reduceDIte]
      exact fun heq ↦ hc₀_not (Finset.mem_image.mpr
        ⟨⟨yv, (Finset.mem_insert.mp hyv).resolve_left hya⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, heq.symm⟩)
    · subst yv; simp only [hxa, ↓reduceDIte]
      exact fun heq ↦ hc₀_not (Finset.mem_image.mpr
        ⟨⟨xv, (Finset.mem_insert.mp hxv).resolve_left hxa⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, heq⟩)
    · simp only [hxa, hya, ↓reduceDIte]
      exact hcol ⟨xv, (Finset.mem_insert.mp hxv).resolve_left hxa⟩
        ⟨yv, (Finset.mem_insert.mp hyv).resolve_left hya⟩ hxy

/-- **Low-degree vertex bound in a fixed color**: in an `(n, d, λ)`-colored graph, for any
`U : Finset V`, color `c : D`, and `s : ℕ`, at most `s * (λ n / d)` vertices of `U` have fewer
than `s` neighbors of color `c` inside `U`. -/
theorem IsNdlColored.card_filter_degree_lt_le {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ}
    (hC : IsNdlColored C n d lam) (hd : 0 < d) (U : Finset V) (c : D)
    [DecidableRel (C.labelGraph c).Adj] (s : ℕ) :
    (#(U.filter fun v ↦ #((C.labelGraph c).neighborFinset v ∩ U) < s) : ℝ) ≤
      (s : ℝ) * (lam * (n : ℝ) / (d : ℝ)) := by
  let S : Finset V := U.filter fun v ↦ #((C.labelGraph c).neighborFinset v ∩ U) < s
  have hdeg : ∀ v ∈ S, #(S.filter ((C.labelGraph c).Adj v)) < s := fun v hv ↦
    lt_of_le_of_lt (Finset.card_le_card fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      exact Finset.mem_inter.mpr ⟨((C.labelGraph c).mem_neighborFinset v w).mpr hadj,
        (Finset.filter_subset _ U) hwS⟩) (Finset.mem_filter.mp hv).2
  obtain ⟨col, hcol⟩ := exists_fin_coloring_of_card_filter_lt (C.labelGraph c) S hdeg
  let cls : Fin s → Finset V := fun i ↦
    ((Finset.univ : Finset {v : V // v ∈ S}).filter fun x ↦ col x = i).image Subtype.val
  have hcardS : #S = ∑ i : Fin s, #(cls i) := by
    calc #S = #(Finset.univ : Finset {v : V // v ∈ S}) := (Fintype.card_coe S).symm
      _ = ∑ i : Fin s, #((Finset.univ : Finset {v : V // v ∈ S}).filter fun x ↦ col x = i) :=
          Finset.card_eq_sum_card_fiberwise (f := col) (fun _ _ ↦ Finset.mem_univ _)
      _ = ∑ i : Fin s, #(cls i) := Finset.sum_congr rfl fun i _ ↦
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
  have hind : ∀ i : Fin s, ∀ u ∈ cls i, ∀ v ∈ cls i, ¬ (C.labelGraph c).Adj u v := by
    intro i u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact hcol x y hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  calc (#S : ℝ) = ∑ i : Fin s, (#(cls i) : ℝ) := by rw [hcardS, Nat.cast_sum]
    _ ≤ ∑ _i : Fin s, (lam * (n : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hC.card_le_of_isIndepSet hd c (hind i)
    _ = (s : ℝ) * (lam * (n : ℝ) / (d : ℝ)) := by simp

private lemma exists_coloredCopy_starGraph_of_deg_ge {V D : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq D] {G : SimpleGraph V} {C : G.EdgeLabeling D}
    [∀ c, DecidableRel (C.labelGraph c).Adj] {m : ℕ}
    (cStar : (starGraph (0 : Fin (m + 1))).EdgeLabeling D) {R : Finset V} {v : V} (hvR : v ∈ R)
    (hge : ∀ c : D,
      #((Finset.univ : Finset (Fin m)).filter fun i ↦
        cStar.get 0 i.succ (starGraph_center_adj (Fin.succ_ne_zero i).symm) = c) ≤
      #((C.labelGraph c).neighborFinset v ∩ R)) :
    ∃ φ : Fin (m + 1) ↪ V, IsColoredCopy C cStar R φ := by
  let leafColor : Fin m → D := fun i ↦
    cStar.get 0 i.succ (starGraph_center_adj (Fin.succ_ne_zero i).symm)
  have hex : ∀ c : D,
      ∃ ψ : {i : Fin m // leafColor i = c} ↪ {u : V // u ∈ (C.labelGraph c).neighborFinset v ∩ R},
        True := fun c ↦ by
    have hle : Fintype.card {i : Fin m // leafColor i = c} ≤
        Fintype.card {u : V // u ∈ (C.labelGraph c).neighborFinset v ∩ R} := by
      rw [Fintype.card_coe, Fintype.card_subtype]; exact hge c
    obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le hle; exact ⟨ψ, trivial⟩
  choose ψ _ using hex
  have hψ_cast : ∀ {c₁ c₂ : D} (h : c₁ = c₂) (a : Fin m) (ha : leafColor a = c₂),
      (ψ c₁ ⟨a, ha.trans h.symm⟩).1 = (ψ c₂ ⟨a, ha⟩).1 := by rintro c _ rfl _ _; rfl
  let gFun : Fin (m + 1) → V := Fin.cases v fun i ↦ (ψ (leafColor i) ⟨i, rfl⟩).1
  have hg_adj : ∀ i : Fin m, (C.labelGraph (leafColor i)).Adj v (gFun i.succ) := fun i ↦
    ((C.labelGraph (leafColor i)).mem_neighborFinset v _).mp
      (Finset.mem_inter.mp (ψ (leafColor i) ⟨i, rfl⟩).2).1
  have hg_memR : ∀ w : Fin (m + 1), gFun w ∈ R :=
    Fin.cases hvR fun i ↦ (Finset.mem_inter.mp (ψ (leafColor i) ⟨i, rfl⟩).2).2
  have hg_inj : Function.Injective gFun := fun x ↦ Fin.cases
    (fun y ↦ Fin.cases (fun _ ↦ rfl) (fun j hxy ↦ absurd hxy.symm (hg_adj j).ne') y)
    (fun i y ↦ Fin.cases (fun hxy ↦ absurd hxy (hg_adj i).ne') (fun j hxy ↦ by
      have hcol : leafColor i = leafColor j := by
        rcases (EdgeLabeling.labelGraph_adj v (gFun i.succ)).mp (hg_adj i) with ⟨_, hc₁⟩
        rcases (EdgeLabeling.labelGraph_adj v (gFun i.succ)).mp (hxy ▸ hg_adj j) with ⟨_, hc₂⟩
        exact hc₁.symm.trans hc₂
      have hsub : (⟨i, rfl⟩ : {a : Fin m // leafColor a = leafColor i}) = ⟨j, hcol.symm⟩ :=
        (ψ (leafColor i)).injective (Subtype.ext (by
          change gFun i.succ = (ψ (leafColor i) ⟨j, hcol.symm⟩).1
          rw [hψ_cast hcol j rfl]; exact hxy))
      exact congrArg Fin.succ (congrArg Subtype.val hsub)) y) x
  refine ⟨⟨gFun, hg_inj⟩, isColoredCopy_iff.mpr ⟨hg_memR, fun x y hxy ↦ ?_⟩⟩
  rcases (starGraph_adj (r := (0 : Fin (m + 1)))).mp hxy with ⟨hne, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm; simpa [gFun, leafColor] using hg_adj j
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hne
    rw [EdgeLabeling.get_comm 0 i.succ hxy]; exact (hg_adj i).symm

section NdlPacking

variable {V D : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {C : G.EdgeLabeling D}
  {n d : ℕ} {lam : ℝ}

/-- **Disjoint edge-colored star packing**: in an `(n, d, λ)`-colored graph, any subset
`U : Finset V` contains at least `(#U - m * (λ n / d)) / (m + 1)` pairwise vertex-disjoint
colored copies of any fixed edge-coloring of the star `K_{1, m}`. -/
theorem IsNdlColored.le_maxDisjointColoredCopies_starGraph (hC : IsNdlColored C n d lam)
    (hd : 0 < d) (U : Finset V) (m : ℕ) (cStar : (starGraph (0 : Fin (m + 1))).EdgeLabeling D) :
    ((#U : ℝ) - (m : ℝ) * (lam * (n : ℝ) / (d : ℝ))) / ((m + 1 : ℕ) : ℝ) ≤
      (maxDisjointColoredCopies C cStar U : ℝ) := by
  classical
  let k := maxDisjointColoredCopies C cStar U
  obtain ⟨f, hcopy, hdisj⟩ :=
    hasDisjointColoredCopies_iff.mp (hasDisjointColoredCopies_maxDisjointColoredCopies C cStar U)
  let Hverts : Finset V := Finset.univ.biUnion fun i : Fin k ↦ Finset.univ.image (f i)
  have hH_sub : Hverts ⊆ U := biUnion_image_subset_of_isColoredCopy hcopy
  have hH_card : #Hverts = k * (m + 1) := by
    simpa [Hverts] using card_biUnion_image_of_disjoint_range hdisj
  let R : Finset V := U \ Hverts
  let leafColor : Fin m → D := fun i ↦
    cStar.get 0 i.succ (starGraph_center_adj (Fin.succ_ne_zero i).symm)
  let colors : Finset D := Finset.univ.image leafColor
  let mult : D → ℕ := fun c ↦ #((Finset.univ : Finset (Fin m)).filter fun i ↦ leafColor i = c)
  have hsum_mult : ∑ c ∈ colors, mult c = m :=
    (Finset.card_eq_sum_card_fiberwise fun i _ ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ i)).symm.trans (Fintype.card_fin m)
  have hR_sub : R ⊆ colors.biUnion fun c ↦
      R.filter fun v ↦ #((C.labelGraph c).neighborFinset v ∩ R) < mult c := by
    intro v hvR; by_contra hnot
    have hge : ∀ c : D, mult c ≤ #((C.labelGraph c).neighborFinset v ∩ R) := fun c ↦ by
      by_cases hc : c ∈ colors
      · by_contra hlt
        exact hnot (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hvR, lt_of_not_ge hlt⟩⟩)
      · have hm0 : mult c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦
          hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
        omega
    obtain ⟨φ, hφ⟩ := exists_coloredCopy_starGraph_of_deg_ge (C := C) cStar hvR hge
    have hmore : HasDisjointColoredCopies C cStar U (k + 1) := by
      rw [hasDisjointColoredCopies_iff]
      refine ⟨Fin.snoc f φ, Fin.lastCases (by simpa using hφ.mono Finset.sdiff_subset)
        (fun i' ↦ by simpa using hcopy i'), fun i ↦ ?_⟩
      refine Fin.lastCases (fun j ↦ Fin.lastCases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [Set.disjoint_left]
        rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
        exact (Finset.mem_sdiff.mp (hφ.mem w₁)).2 (Finset.mem_biUnion.mpr
          ⟨j', Finset.mem_univ _, Finset.mem_image.mpr ⟨w₂, Finset.mem_univ _, hw₂⟩⟩)) j)
        (fun i' j ↦ Fin.lastCases (fun _ ↦ by
          simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [Set.disjoint_left]
          rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
          exact (Finset.mem_sdiff.mp (hw₂ ▸ hφ.mem w₂)).2 (Finset.mem_biUnion.mpr
            ⟨i', Finset.mem_univ _, Finset.mem_image.mpr ⟨w₁, Finset.mem_univ _, rfl⟩⟩))
          (fun j' hij ↦ by
            simp only [Fin.snoc_castSucc]
            exact hdisj fun heq ↦ hij (congrArg Fin.castSucc heq)) j) i
    exact not_hasDisjointColoredCopies_maxDisjointColoredCopies_succ C cStar U hmore
  have hR_le : (#R : ℝ) ≤ (m : ℝ) * (lam * (n : ℝ) / (d : ℝ)) := by
    have h1 : #R ≤ ∑ c ∈ colors,
        #(R.filter fun v ↦ #((C.labelGraph c).neighborFinset v ∩ R) < mult c) :=
      (Finset.card_le_card hR_sub).trans Finset.card_biUnion_le
    calc (#R : ℝ)
        ≤ ∑ c ∈ colors,
            (#(R.filter fun v ↦ #((C.labelGraph c).neighborFinset v ∩ R) < mult c) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ c ∈ colors, (mult c : ℝ) * (lam * (n : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦ hC.card_filter_degree_lt_le hd R c (mult c)
      _ = (m : ℝ) * (lam * (n : ℝ) / (d : ℝ)) := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_mult]
  have hU_eq : (#Hverts : ℝ) + (#R : ℝ) = (#U : ℝ) := by
    exact_mod_cast (show #Hverts + #R = #U by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hH_sub)
  have hH_cast : (#Hverts : ℝ) = (k : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hH_card
  rw [div_le_iff₀ (by positivity)]; linarith

/-- Parameterized disjoint edge-colored star packing bound for `#U = r * (λ n / d)`:
`((r - m) / (m + 1)) * (λ n / d) ≤ maxDisjointColoredCopies C cStar U`. -/
theorem IsNdlColored.le_maxDisjointColoredCopies_starGraph_of_card_eq {r : ℝ}
    (hC : IsNdlColored C n d lam) (hd : 0 < d) (U : Finset V)
    (hU : (#U : ℝ) = r * (lam * (n : ℝ) / (d : ℝ))) (m : ℕ)
    (cStar : (starGraph (0 : Fin (m + 1))).EdgeLabeling D) :
    (r - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) * (lam * (n : ℝ) / (d : ℝ)) ≤
      (maxDisjointColoredCopies C cStar U : ℝ) := by
  have h := hC.le_maxDisjointColoredCopies_starGraph hd U m cStar
  rw [hU] at h; exact le_trans (le_of_eq (by ring)) h

/-- **Disjoint monochromatic edges (colored-copy form)**: in an `(n, d, λ)`-colored graph, for
any `U : Finset V` and color `c : D`, there are at least `#U / 2 - λ n / d` pairwise
vertex-disjoint `c`-colored edges inside `U`. -/
theorem IsNdlColored.le_maxDisjointColoredCopies_edge (hC : IsNdlColored C n d lam) (hd : 0 < d)
    (U : Finset V) (c : D) :
    (#U : ℝ) / 2 - lam * (n : ℝ) / (d : ℝ) ≤
      (maxDisjointColoredCopies C (constEdgeLabeling (pathGraph 2) c) U : ℝ) := by
  have hgraph : pathGraph 2 = starGraph (0 : Fin 2) := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]
  let e : pathGraph 2 ≃g starGraph (0 : Fin 2) :=
    { toEquiv := Equiv.refl (Fin 2), map_rel_iff' := by rw [hgraph]; exact fun {_ _} ↦ Iff.rfl }
  have hstar := hC.le_maxDisjointColoredCopies_starGraph hd U 1
    (constEdgeLabeling (starGraph (0 : Fin 2)) c)
  rw [← maxDisjointColoredCopies_pullback_iso C _ U e,
    show (constEdgeLabeling (starGraph (0 : Fin 2)) c).pullback e.toHom =
      constEdgeLabeling (pathGraph 2) c from by ext _ _ _; simp] at hstar
  have hnn : 0 ≤ lam * (n : ℝ) / (d : ℝ) :=
    div_nonneg (mul_nonneg hC.lam_nonneg (Nat.cast_nonneg n)) (Nat.cast_nonneg d)
  norm_num at hstar; linarith

/-- **Disjoint monochromatic edges (`Subgraph.IsMatching` form)**: for any `U : Finset V` and
color `c : D`, `C.labelGraph c` contains a matching `M` supported in `U` with
`#U / 2 - λ n / d ≤ M.edgeSet.ncard`. -/
theorem IsNdlColored.exists_isMatching_labelGraph (hC : IsNdlColored C n d lam) (hd : 0 < d)
    (U : Finset V) (c : D) :
    ∃ M : (C.labelGraph c).Subgraph,
      M.IsMatching ∧ M.verts ⊆ (U : Set V) ∧
        (#U : ℝ) / 2 - lam * (n : ℝ) / (d : ℝ) ≤ (M.edgeSet.ncard : ℝ) := by
  let cEdge := constEdgeLabeling (pathGraph 2) c
  let k := maxDisjointColoredCopies C cEdge U
  obtain ⟨f, hcopy, hdisj⟩ :=
    hasDisjointColoredCopies_iff.mp (hasDisjointColoredCopies_maxDisjointColoredCopies C cEdge U)
  have hadj : ∀ i : Fin k, (C.labelGraph c).Adj (f i 0) (f i 1) := fun i ↦ by
    simpa [cEdge] using (hcopy i).adj (show (pathGraph 2).Adj 0 1 by simp [pathGraph_adj])
  let sub : Fin k → (C.labelGraph c).Subgraph := fun i ↦ (C.labelGraph c).subgraphOfAdj (hadj i)
  let M : (C.labelGraph c).Subgraph := ⨆ i : Fin k, sub i
  have hsub_supp : ∀ i : Fin k, (sub i).support ⊆ Set.range (f i) := fun i _ hv ↦ by
    have hv' := (sub i).support_subset_verts hv
    simp only [sub, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv'
    rcases hv' with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hM_verts : M.verts ⊆ (U : Set V) := fun _ hv ↦ by
    simp only [M, Subgraph.verts_iSup, Set.mem_iUnion, sub, SimpleGraph.subgraphOfAdj_verts,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with ⟨i, rfl | rfl⟩ <;> [exact (hcopy i).mem 0; exact (hcopy i).mem 1]
  have hM_edges : M.edgeSet = Set.range (fun i : Fin k ↦ s(f i 0, f i 1)) := by
    ext e; simp only [M, Subgraph.edgeSet_iSup, Set.mem_iUnion, Set.mem_range, sub,
      SimpleGraph.edgeSet_subgraphOfAdj, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  have hinj_e : Function.Injective (fun i : Fin k ↦ s(f i 0, f i 1)) := fun i j hij ↦ by
    dsimp only at hij; by_contra hne
    rcases Sym2.mem_iff.mp (hij ▸ Sym2.mem_mk_left (f i 0) (f i 1)) with h0 | h1
    · exact Set.disjoint_left.mp (hdisj hne) ⟨0, rfl⟩ ⟨0, h0.symm⟩
    · exact Set.disjoint_left.mp (hdisj hne) ⟨0, rfl⟩ ⟨1, h1.symm⟩
  refine ⟨M, SimpleGraph.Subgraph.IsMatching.iSup
      (fun i ↦ Subgraph.IsMatching.subgraphOfAdj (hadj i))
      (fun i j hij ↦ (hdisj hij).mono (hsub_supp i) (hsub_supp j)), hM_verts, ?_⟩
  rw [hM_edges, Set.ncard_range_of_injective hinj_e, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hC.le_maxDisjointColoredCopies_edge hd U c

end NdlPacking

end TechnicalLemmas

end Papers.arxiv_2208_04399
