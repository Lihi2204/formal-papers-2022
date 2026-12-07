module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.RealSubdivision
public import Papers.arxiv_2205_00595.ComplexSubdivision

/-!
# The Real Fixed-Point Set of $T = (23)(56)(89)$ in $|\mathbb{CP}^2_9|$

Formalization of Section 6 (first paragraph, `CP2paper.tex` lines 601–612) of Richard Evan
Schwartz, *Trisecting the $9$-vertex complex projective plane* (`arXiv:2205.00595v4`):

* Explicit $S$-equivariant barycentric embeddings `rp2SixVertexVec` and `rp2SubdivVertexVec`
  identifying $|\mathbb{R}\mathbb{P}^2_6|$ and $|\mathrm{subdiv}(\mathbb{R}\mathbb{P}^2_6)|$ with
  the fixed-point sets of `cp2RealT` and `subdivRealT` (`rp2SixHomeomorphFixedPointsT`,
  `rp2SixSubdivHomeomorphFixedPointsT`).
* Commutation with the $3$-fold symmetry $S$ (`rp2SixHomeomorphFixedPointsT_S`,
  `rp2SixSubdivHomeomorphFixedPointsT_S`) and with the subdivision homeomorphisms
  (`cp2SubdivToOrig_rp2SixSubdivHomeomorphFixedPointsT`).
* Identification of the trisection pieces `rp2BSet j` with `cp2BSet j ∩ Function.fixedPoints
  subdivRealT` (`rp2SixSubdivHomeomorphFixedPointsT_image_rp2BSet`) and decomposition of
  `Function.fixedPoints subdivRealT ∩ B14Set` into the three closed edges `[23][89] ⊂ B14'`,
  `[56][14] ⊂ B14''`, and `[14][147] ⊂ B14''` (`fixedPointsT_inter_B14Set`).
-/

public section

namespace Papers.arxiv_2205_00595.RealFixedSet

open Set Function Topology Finset
open Papers.arxiv_2205_00595.RealCase
open Papers.arxiv_2205_00595.CP2Nine

/-! ### 1. Combinatorial Projections and Bitmask Support Lemmas -/

/-- Orbit projection `Fin 9 → Fin 6` collapsing the $2$-cycles of $T = (23)(56)(89)$. -/
@[expose] def rp2SixProj : Fin 9 → Fin 6 := ![0, 4, 4, 1, 5, 5, 2, 3, 3]

/-- Definitional equation for `RealFixedSet.rp2SixProj`. -/
theorem rp2SixProj_def : rp2SixProj = ![0, 4, 4, 1, 5, 5, 2, 3, 3] := rfl

@[simp] theorem rp2SixProj_apply (i : Fin 9) :
    rp2SixProj i = (![0, 4, 4, 1, 5, 5, 2, 3, 3] : Fin 9 → Fin 6) i := rfl

/-- Orbit projection `CP2SubdivVertex → RP2SubdivVertex` for `subdivPermT`. -/
@[expose] def rp2SubdivProj : CP2SubdivVertex → RP2SubdivVertex
  | .orig i => .orig (rp2SixProj i)
  | .mid14 => .mid12
  | .mid47 => .mid23
  | .mid17 => .mid13
  | .center147 => .center123

@[simp] theorem rp2SubdivProj_orig (i : Fin 9) :
    rp2SubdivProj (.orig i) = .orig (rp2SixProj i) := rfl
@[simp] theorem rp2SubdivProj_mid14 : rp2SubdivProj .mid14 = .mid12 := rfl
@[simp] theorem rp2SubdivProj_mid47 : rp2SubdivProj .mid47 = .mid23 := rfl
@[simp] theorem rp2SubdivProj_mid17 : rp2SubdivProj .mid17 = .mid13 := rfl
@[simp] theorem rp2SubdivProj_center147 : rp2SubdivProj .center147 = .center123 := rfl

private def rp2SixVertexSupp : Fin 6 → Finset (Fin 9)
  | 0 => {0} | 1 => {3} | 2 => {6} | 3 => {7, 8} | 4 => {1, 2} | 5 => {4, 5}

private def rp2SubdivVertexSupp : RP2SubdivVertex → Finset CP2SubdivVertex
  | .orig i => (rp2SixVertexSupp i).image CP2SubdivVertex.orig
  | .mid12 => {.mid14}
  | .mid23 => {.mid47}
  | .mid13 => {.mid17}
  | .center123 => {.center147}

private def rp2SubdivVertexMask : RP2SubdivVertex → ℕ
  | .orig 0 => 1 | .orig 1 => 8 | .orig 2 => 64 | .orig 3 => 384
  | .orig 4 => 6 | .orig 5 => 48 | .mid12 => 512 | .mid23 => 2048
  | .mid13 => 1024 | .center123 => 4096

private lemma rp2SubdivVertexMask_eq (v : RP2SubdivVertex) :
    finsetOfSubdivMask (rp2SubdivVertexMask v) = rp2SubdivVertexSupp v := by
  rcases v with i | _ | _ | _ | _
  · fin_cases i <;> decide
  all_goals decide

private lemma rp2SubdivVertexMask_lt (v : RP2SubdivVertex) : rp2SubdivVertexMask v < 2 ^ 13 := by
  cases v with
  | orig i => fin_cases i <;> decide
  | _ => decide

private def rp2SixSubdivFacetsList : List (List RP2SubdivVertex) :=
  [ [.orig 0, .mid12, .center123], [.orig 0, .mid13, .center123],
    [.orig 1, .mid12, .center123], [.orig 1, .mid23, .center123],
    [.orig 2, .mid23, .center123], [.orig 2, .mid13, .center123],
    [.orig 0, .mid12, .orig 5], [.orig 1, .mid12, .orig 5], [.orig 1, .mid23, .orig 3],
    [.orig 2, .mid23, .orig 3], [.orig 0, .mid13, .orig 4], [.orig 2, .mid13, .orig 4],
    [.orig 0, .orig 3, .orig 5], [.orig 1, .orig 4, .orig 3], [.orig 2, .orig 5, .orig 4],
    [.orig 0, .orig 3, .orig 4], [.orig 1, .orig 4, .orig 5], [.orig 2, .orig 5, .orig 3] ]

private lemma rp2SixSubdivFacets_eq_list :
    rp2SixSubdivFacets = (rp2SixSubdivFacetsList.map List.toFinset).toFinset := by
  rw [rp2SixSubdivFacets_def, rp2SixSubdivFacetsList]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]

private lemma rp2SixFacets_biUnion_supp_mem_cp2Nine :
    ∀ σ ∈ rp2SixFacets, ∃ τ ∈ cp2NineFacets, σ.biUnion rp2SixVertexSupp ⊆ τ := by
  let L6 : List (List (Fin 6)) :=
    [ [0, 1, 2], [0, 1, 5], [1, 2, 3], [2, 0, 4], [0, 3, 5],
      [1, 4, 3], [2, 5, 4], [0, 3, 4], [1, 4, 5], [2, 5, 3] ]
  have hL6 : rp2SixFacets = (L6.map List.toFinset).toFinset := by
    rw [rp2SixFacets_def]
    simp only [L6, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq]
  have hall : L6.all (fun s => cp2NineFacetMasks.any fun m =>
      s.all fun j => decide (rp2SixVertexSupp j ⊆ finsetOfMask 9 m)) = true := by
    decide
  intro σ hσ
  rw [hL6, List.mem_toFinset, List.mem_map] at hσ
  obtain ⟨s, hs, rfl⟩ := hσ
  obtain ⟨m, hm, hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall s hs)
  rw [cp2NineFacets_eq_masks]
  refine ⟨finsetOfMask 9 m, List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩),
    Finset.biUnion_subset.mpr fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp hsub j (List.mem_toFinset.mp hj))⟩

private lemma rp2SixSubdivFacets_biUnion_supp_mem_cp2NineSubdiv :
    ∀ σ ∈ rp2SixSubdivFacets, ∃ τ ∈ cp2NineSubdivFacets, σ.biUnion rp2SubdivVertexSupp ⊆ τ := by
  have hall : rp2SixSubdivFacetsList.all (fun s => cp2NineSubdivMasks.any fun m =>
      s.all fun v => rp2SubdivVertexMask v &&& m == rp2SubdivVertexMask v) = true := by
    decide
  intro σ hσ
  rw [rp2SixSubdivFacets_eq_list, List.mem_toFinset, List.mem_map] at hσ
  obtain ⟨s, hs, rfl⟩ := hσ
  obtain ⟨m, hm, hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall s hs)
  rw [cp2NineSubdivFacets_eq_masks]
  refine ⟨finsetOfSubdivMask m, List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩),
    Finset.biUnion_subset.mpr fun v hv => ?_⟩
  rw [← rp2SubdivVertexMask_eq v, finsetOfSubdivMask_subset_iff (rp2SubdivVertexMask_lt v)]
  exact List.all_eq_true.mp hsub v (List.mem_toFinset.mp hv)

private lemma cp2NineFacets_T_fixed_proj_mem :
    ∀ τ ∈ cp2NineFacets, ∃ σ ∈ rp2SixFacets,
      (τ.filter fun i => cp2PermT i ∈ τ).image rp2SixProj ⊆ σ := by
  intro τ hτ
  rw [cp2NineFacets_eq_masks, List.mem_toFinset, List.mem_map] at hτ
  obtain ⟨m, hm, rfl⟩ := hτ
  exact of_decide_eq_true (List.all_eq_true.mp (by
    rw [rp2SixFacets_def]; decide :
      cp2NineFacetMasks.all (fun k =>
        decide (∃ σ ∈ rp2SixFacets,
          ((finsetOfMask 9 k).filter fun i => cp2PermT i ∈ finsetOfMask 9 k).image
            rp2SixProj ⊆ σ)) = true) m hm)

private lemma cp2NineSubdivFacets_T_fixed_proj_mem :
    ∀ τ ∈ cp2NineSubdivFacets, ∃ σ ∈ rp2SixSubdivFacets,
      (τ.filter fun v => subdivPermT v ∈ τ).image rp2SubdivProj ⊆ σ := by
  intro τ hτ
  rw [cp2NineSubdivFacets_eq_masks, List.mem_toFinset, List.mem_map] at hτ
  obtain ⟨m, hm, rfl⟩ := hτ
  exact of_decide_eq_true (List.all_eq_true.mp (by
    rw [rp2SixSubdivFacets_def]; decide :
      cp2NineSubdivMasks.all (fun k =>
        decide (∃ σ ∈ rp2SixSubdivFacets,
          ((finsetOfSubdivMask k).filter fun v => subdivPermT v ∈ finsetOfSubdivMask k).image
            rp2SubdivProj ⊆ σ)) = true) m hm)

noncomputable section

/-! ### 2. Explicit Barycentric Embeddings and Fixed-Point Homeomorphisms -/

/-- Barycentric vertex embedding `Fin 6 → (Fin 9 →₀ ℝ)` sending
`(0, 1, 2, 3, 4, 5) ↦ (1, 4, 7, [89], [23], [56])`. -/
@[expose] def rp2SixVertexVec : Fin 6 → (Fin 9 →₀ ℝ)
  | 0 => Finsupp.single 0 1
  | 1 => Finsupp.single 3 1
  | 2 => Finsupp.single 6 1
  | 3 => (1 / 2 : ℝ) • Finsupp.single 7 1 + (1 / 2 : ℝ) • Finsupp.single 8 1
  | 4 => (1 / 2 : ℝ) • Finsupp.single 1 1 + (1 / 2 : ℝ) • Finsupp.single 2 1
  | 5 => (1 / 2 : ℝ) • Finsupp.single 4 1 + (1 / 2 : ℝ) • Finsupp.single 5 1

@[simp] theorem rp2SixVertexVec_zero : rp2SixVertexVec 0 = Finsupp.single 0 1 := rfl
@[simp] theorem rp2SixVertexVec_one : rp2SixVertexVec 1 = Finsupp.single 3 1 := rfl
@[simp] theorem rp2SixVertexVec_two : rp2SixVertexVec 2 = Finsupp.single 6 1 := rfl
@[simp] theorem rp2SixVertexVec_three :
    rp2SixVertexVec 3 = (1 / 2 : ℝ) • Finsupp.single 7 1 + (1 / 2 : ℝ) • Finsupp.single 8 1 :=
  rfl
@[simp] theorem rp2SixVertexVec_four :
    rp2SixVertexVec 4 = (1 / 2 : ℝ) • Finsupp.single 1 1 + (1 / 2 : ℝ) • Finsupp.single 2 1 :=
  rfl
@[simp] theorem rp2SixVertexVec_five :
    rp2SixVertexVec 5 = (1 / 2 : ℝ) • Finsupp.single 4 1 + (1 / 2 : ℝ) • Finsupp.single 5 1 :=
  rfl

private lemma rp2SixVertexVec_nonneg (j : Fin 6) (i : Fin 9) : 0 ≤ rp2SixVertexVec j i := by
  fin_cases j <;> simp [Finsupp.single_apply] <;> split_ifs <;> norm_num

private lemma rp2SixVertexVec_sum (j : Fin 6) : ∑ i : Fin 9, rp2SixVertexVec j i = 1 := by
  fin_cases j <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] <;> norm_num

private lemma rp2SixVertexVec_support (j : Fin 6) :
    (rp2SixVertexVec j).support = rp2SixVertexSupp j := by
  ext i; rw [Finsupp.mem_support_iff]
  fin_cases j <;> fin_cases i <;> simp [rp2SixVertexSupp]

/-- Every triangle of `rp2SixFacets` maps under `rp2SixVertexVec` into a facet of
`cp2NineFacets`. -/
theorem rp2SixFacets_map_mem_cp2NineFacets :
    ∀ σ ∈ rp2SixFacets, ∃ τ ∈ cp2NineFacets,
      (σ.biUnion fun j => (rp2SixVertexVec j).support) ⊆ τ := by
  intro σ hσ
  simpa only [Finset.biUnion_congr rfl fun j _ => rp2SixVertexVec_support j] using
    rp2SixFacets_biUnion_supp_mem_cp2Nine σ hσ

/-- Barycentric vertex embedding `RP2SubdivVertex → (CP2SubdivVertex →₀ ℝ)` extending
`rp2SixVertexVec` by `[12] ↦ [14]`, `[23] ↦ [47]`, `[13] ↦ [17]`, `[123] ↦ [147]`. -/
@[expose] def rp2SubdivVertexVec : RP2SubdivVertex → (CP2SubdivVertex →₀ ℝ)
  | .orig i => Finsupp.mapDomain CP2SubdivVertex.orig (rp2SixVertexVec i)
  | .mid12 => Finsupp.single .mid14 1
  | .mid23 => Finsupp.single .mid47 1
  | .mid13 => Finsupp.single .mid17 1
  | .center123 => Finsupp.single .center147 1

@[simp] theorem rp2SubdivVertexVec_orig (i : Fin 6) :
    rp2SubdivVertexVec (.orig i) = Finsupp.mapDomain CP2SubdivVertex.orig (rp2SixVertexVec i) :=
  rfl
@[simp] theorem rp2SubdivVertexVec_mid12 :
    rp2SubdivVertexVec .mid12 = Finsupp.single .mid14 1 := rfl
@[simp] theorem rp2SubdivVertexVec_mid23 :
    rp2SubdivVertexVec .mid23 = Finsupp.single .mid47 1 := rfl
@[simp] theorem rp2SubdivVertexVec_mid13 :
    rp2SubdivVertexVec .mid13 = Finsupp.single .mid17 1 := rfl
@[simp] theorem rp2SubdivVertexVec_center123 :
    rp2SubdivVertexVec .center123 = Finsupp.single .center147 1 := rfl

private lemma mapDomain_orig_apply (x : Fin 9 →₀ ℝ) (w : CP2SubdivVertex) :
    (Finsupp.mapDomain CP2SubdivVertex.orig x) w =
      match w with | .orig j => x j | _ => 0 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  cases w with
  | orig j => simp [Finsupp.single_apply, CP2Nine.orig_injective.eq_iff]
  | mid14 | mid17 | mid47 | center147 => simp

private lemma rp2SubdivVertexVec_nonneg (v : RP2SubdivVertex) (w : CP2SubdivVertex) :
    0 ≤ rp2SubdivVertexVec v w := by
  cases v with
  | orig i =>
    rw [rp2SubdivVertexVec_orig, mapDomain_orig_apply]
    cases w with
    | orig j => exact rp2SixVertexVec_nonneg i j
    | mid14 | mid17 | mid47 | center147 => exact le_rfl
  | mid12 | mid23 | mid13 | center123 =>
    simp [Finsupp.single_apply]; split_ifs <;> norm_num

private lemma rp2SubdivVertexVec_sum (v : RP2SubdivVertex) :
    ∑ w : CP2SubdivVertex, rp2SubdivVertexVec v w = 1 := by
  have huniv : (Finset.univ : Finset CP2SubdivVertex) =
      (Finset.univ.image CP2SubdivVertex.orig) ∪ {.mid14, .mid17, .mid47, .center147} := by
    ext w; cases w <;> simp
  rw [huniv, Finset.sum_union (by decide),
    Finset.sum_image (fun _ _ _ _ h => CP2Nine.orig_injective h),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  cases v with
  | orig i =>
    simp only [rp2SubdivVertexVec_orig, mapDomain_orig_apply, add_zero]
    exact rp2SixVertexVec_sum i
  | mid12 | mid23 | mid13 | center123 => simp

private lemma rp2SubdivVertexVec_support (v : RP2SubdivVertex) :
    (rp2SubdivVertexVec v).support = rp2SubdivVertexSupp v := by
  ext w; rw [Finsupp.mem_support_iff]
  cases v with
  | orig i =>
    rw [rp2SubdivVertexVec_orig, mapDomain_orig_apply]
    cases w with
    | orig j =>
      rw [← Finsupp.mem_support_iff, rp2SixVertexVec_support]
      simp [rp2SubdivVertexSupp, CP2Nine.orig_injective.eq_iff]
    | mid14 | mid17 | mid47 | center147 => simp [rp2SubdivVertexSupp]
  | mid12 | mid23 | mid13 | center123 => cases w <;> simp [rp2SubdivVertexSupp]

/-- Every triangle of `rp2SixSubdivFacets` maps under `rp2SubdivVertexVec` into a facet of
`cp2NineSubdivFacets`. -/
theorem rp2SixSubdivFacets_map_mem_cp2NineSubdivFacets :
    ∀ σ ∈ rp2SixSubdivFacets, ∃ τ ∈ cp2NineSubdivFacets,
      (σ.biUnion fun v => (rp2SubdivVertexVec v).support) ⊆ τ := by
  intro σ hσ
  simpa only [Finset.biUnion_congr rfl fun v _ => rp2SubdivVertexVec_support v] using
    rp2SixSubdivFacets_biUnion_supp_mem_cp2NineSubdiv σ hσ

private lemma linearCombination_apply_fintype {ι κ : Type*} [Fintype ι]
    (vmap : ι → (κ →₀ ℝ)) (x : ι →₀ ℝ) (k : κ) :
    (Finsupp.linearCombination ℝ vmap x) k = ∑ i : ι, x i * vmap i k := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

private lemma linearCombination_nonneg {ι κ : Type*}
    (vmap : ι → (κ →₀ ℝ)) (hv : ∀ i k, 0 ≤ vmap i k) (x : ι →₀ ℝ) (hx : ∀ i, 0 ≤ x i) (k : κ) :
    0 ≤ (Finsupp.linearCombination ℝ vmap x) k := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply']
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hv i k)

private lemma linearCombination_sum {ι κ : Type*} [Fintype κ]
    (vmap : ι → (κ →₀ ℝ)) (hv : ∀ i, ∑ k : κ, vmap i k = 1)
    (x : ι →₀ ℝ) (hx : x.sum (fun _ r => r) = 1) :
    (Finsupp.linearCombination ℝ vmap x).sum (fun _ r => r) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hv, mul_one]
  exact hx

private lemma linearCombination_support {ι κ : Type*} [DecidableEq κ]
    (vmap : ι → (κ →₀ ℝ)) (hv : ∀ i k, 0 ≤ vmap i k) (x : ι →₀ ℝ) (hx : ∀ i, 0 ≤ x i) :
    (Finsupp.linearCombination ℝ vmap x).support = x.support.biUnion fun i => (vmap i).support := by
  ext k
  rw [Finsupp.mem_support_iff, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply',
    Finset.mem_biUnion]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mem_support_iff]
  have hne : (∑ i ∈ x.support, x i * vmap i k ≠ 0) ↔ ∃ i, x i ≠ 0 ∧ x i * vmap i k ≠ 0 := by
    rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hx i) (hv i k)]
    push Not; simp only [Finsupp.mem_support_iff]
  rw [hne]
  refine ⟨fun ⟨i, hi, hmul⟩ => ⟨i, hi, (mul_ne_zero_iff.mp hmul).2⟩,
    fun ⟨i, hi, hvk⟩ => ⟨i, hi, mul_ne_zero hi hvk⟩⟩

private lemma continuous_linearCombination_realization {ι κ : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) (L : AbstractSimplicialComplex κ) (hfin : L.faces.Finite)
    (vmap : ι → (κ →₀ ℝ))
    (hmem : ∀ x : AbstractSimplicialComplex.Realization K,
      Finsupp.linearCombination ℝ vmap x.1 ∈
        (AbstractSimplicialComplex.standardGeometricComplex L).space) :
    Continuous (fun x : AbstractSimplicialComplex.Realization K =>
      (⟨Finsupp.linearCombination ℝ vmap x.1, hmem x⟩ :
        AbstractSimplicialComplex.Realization L)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [(L.isClosedEmbedding_realization_coe hfin).isInducing.continuous_iff]
  refine continuous_pi fun k => ?_
  have heq : (fun x : AbstractSimplicialComplex.Realization K =>
      ((⟨Finsupp.linearCombination ℝ vmap x.1, hmem x⟩ :
        AbstractSimplicialComplex.Realization L).1 : κ → ℝ) k) =
      fun x => ∑ i : ι, x.1 i * vmap i k :=
    funext fun x => linearCombination_apply_fintype vmap x.1 k
  have hsum_cont : Continuous fun x : AbstractSimplicialComplex.Realization K =>
      ∑ i ∈ (Finset.univ : Finset ι), x.1 i * vmap i k := by
    refine Finset.induction_on (Finset.univ : Finset ι) continuous_const fun a s ha ih => ?_
    have hadd : Continuous fun x : AbstractSimplicialComplex.Realization K =>
        x.1 a * vmap a k + ∑ i ∈ s, x.1 i * vmap i k :=
      (((continuous_apply a).comp (AbstractSimplicialComplex.continuous_realization_coe K)).mul
        continuous_const).add ih
    simpa only [Finset.sum_insert ha] using hadd
  exact hsum_cont.congr fun x => (congrFun heq x).symm

private lemma rp2SixLinear_mem (x : AbstractSimplicialComplex.Realization rp2Six) :
    Finsupp.linearCombination ℝ rp2SixVertexVec x.1 ∈
      (AbstractSimplicialComplex.standardGeometricComplex cp2Nine).space := by
  rw [TauCeti.mem_standardGeometricComplex_space_iff, mem_cp2Nine_iff]
  have hnonneg := AbstractSimplicialComplex.Realization.nonneg rp2Six x
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one rp2Six x
  have hsupp : (Finsupp.linearCombination ℝ rp2SixVertexVec x.1).support =
      x.1.support.biUnion rp2SixVertexSupp := by
    rw [linearCombination_support _ rp2SixVertexVec_nonneg _ hnonneg]
    exact Finset.biUnion_congr rfl fun j _ => rp2SixVertexVec_support j
  have hsum1 := linearCombination_sum _ rp2SixVertexVec_sum _ hsum
  have hne : (Finsupp.linearCombination ℝ rp2SixVertexVec x.1).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => by simp [h0] at hsum1
  obtain ⟨_, σ, hσ, hsub⟩ := mem_rp2Six_iff.mp (AbstractSimplicialComplex.support_mem rp2Six x)
  obtain ⟨τ, hτ, hστ⟩ := rp2SixFacets_biUnion_supp_mem_cp2Nine σ hσ
  refine ⟨linearCombination_nonneg _ rp2SixVertexVec_nonneg _ hnonneg, hsum1, hne, τ, hτ,
    hsupp.symm ▸ (Finset.biUnion_subset.mpr fun j hj => ?_).trans hστ⟩
  exact Finset.subset_biUnion_of_mem rp2SixVertexSupp (hsub hj)

private lemma rp2SixLinear_coord (x : Fin 6 →₀ ℝ) (i : Fin 9) :
    (Finsupp.linearCombination ℝ rp2SixVertexVec x) i =
      ![x 0, x 4 / 2, x 4 / 2, x 1, x 5 / 2, x 5 / 2, x 2, x 3 / 2, x 3 / 2] i := by
  rw [linearCombination_apply_fintype, Fin.sum_univ_six]
  fin_cases i <;> simp <;> ring

private lemma rp2SixLinear_fixedT (x : AbstractSimplicialComplex.Realization rp2Six) :
    cp2RealT ⟨Finsupp.linearCombination ℝ rp2SixVertexVec x.1, rp2SixLinear_mem x⟩ =
      ⟨Finsupp.linearCombination ℝ rp2SixVertexVec x.1, rp2SixLinear_mem x⟩ := by
  apply Subtype.ext; ext i
  rw [cp2RealT_val, Finsupp.mapDomain_equiv_apply (f := cp2PermT), cp2PermT_symm,
    rp2SixLinear_coord, rp2SixLinear_coord]
  fin_cases i <;> rfl

private lemma rp2SixPullback_mem (y : Function.fixedPoints cp2RealT) :
    Finsupp.mapDomain rp2SixProj y.1.1 ∈
      (AbstractSimplicialComplex.standardGeometricComplex rp2Six).space := by
  rw [TauCeti.mem_standardGeometricComplex_space_iff, mem_rp2Six_iff]
  have hnonneg := AbstractSimplicialComplex.Realization.nonneg cp2Nine y.1
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one cp2Nine y.1
  have hsupp : (Finsupp.mapDomain rp2SixProj y.1.1).support = y.1.1.support.image rp2SixProj :=
    Finsupp.support_mapDomain_of_nonneg hnonneg rp2SixProj
  have hyT : ∀ i : Fin 9, y.1.1 (cp2PermT i) = y.1.1 i := fun i => by
    have h := congrArg (fun z : AbstractSimplicialComplex.Realization cp2Nine => z.1 i) y.2
    simpa [cp2RealT_val, Finsupp.mapDomain_equiv_apply (f := cp2PermT)] using h
  obtain ⟨hne, τ, hτ, hsub⟩ :=
    mem_cp2Nine_iff.mp (AbstractSimplicialComplex.support_mem cp2Nine y.1)
  obtain ⟨σ, hσ, hτσ⟩ := cp2NineFacets_T_fixed_proj_mem τ hτ
  have hsubT : y.1.1.support ⊆ τ.filter fun i => cp2PermT i ∈ τ := fun i hi =>
    Finset.mem_filter.mpr ⟨hsub hi, hsub (Finsupp.mem_support_iff.mpr
      ((hyT i).symm ▸ Finsupp.mem_support_iff.mp hi))⟩
  refine ⟨fun j => ?_, ?_, hsupp.symm ▸ hne.image rp2SixProj, σ, hσ,
    hsupp.symm ▸ (Finset.image_subset_image hsubT).trans hτσ⟩
  · rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Finsupp.single_apply]; split_ifs
    · exact hnonneg i
    · exact le_rfl
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]; exact hsum

private lemma rp2SixPullback_coord (y : Fin 9 →₀ ℝ) (j : Fin 6) :
    (Finsupp.mapDomain rp2SixProj y) j =
      ![y 0, y 3, y 6, y 7 + y 8, y 1 + y 2, y 4 + y 5] j := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  fin_cases j <;> simp [Fin.sum_univ_succ]

/-- Explicit homeomorphism $|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathrm{Fix}(T) \subseteq
|\mathbb{CP}^2_9|$ induced by `rp2SixVertexVec`. -/
def rp2SixHomeomorphFixedPointsT :
    AbstractSimplicialComplex.Realization rp2Six ≃ₜ Function.fixedPoints cp2RealT := by
  let e : AbstractSimplicialComplex.Realization rp2Six ≃ Function.fixedPoints cp2RealT :=
    { toFun := fun x => ⟨⟨Finsupp.linearCombination ℝ rp2SixVertexVec x.1, rp2SixLinear_mem x⟩,
        rp2SixLinear_fixedT x⟩
      invFun := fun y => ⟨Finsupp.mapDomain rp2SixProj y.1.1, rp2SixPullback_mem y⟩
      left_inv := fun x => by
        apply Subtype.ext; ext j
        rw [rp2SixPullback_coord]
        fin_cases j <;> simp [rp2SixLinear_coord]
      right_inv := fun y => by
        have hyT : ∀ i : Fin 9, y.1.1 (cp2PermT i) = y.1.1 i := fun i => by
          have h := congrArg (fun z : AbstractSimplicialComplex.Realization cp2Nine => z.1 i) y.2
          simpa [cp2RealT_val, Finsupp.mapDomain_equiv_apply (f := cp2PermT)] using h
        have h12 : y.1.1 2 = y.1.1 1 := hyT 1
        have h45 : y.1.1 5 = y.1.1 4 := hyT 4
        have h78 : y.1.1 8 = y.1.1 7 := hyT 7
        apply Subtype.ext; apply Subtype.ext; ext i
        rw [rp2SixLinear_coord]
        fin_cases i <;> simp [rp2SixPullback_coord, h12, h45, h78] }
  have hcont : Continuous e :=
    Continuous.subtype_mk
      (continuous_linearCombination_realization rp2Six cp2Nine (Set.toFinite cp2Nine.faces)
        rp2SixVertexVec rp2SixLinear_mem) _
  exact hcont.homeoOfEquivCompactToT2 (f := e)

@[simp] theorem rp2SixHomeomorphFixedPointsT_apply_coord
    (x : AbstractSimplicialComplex.Realization rp2Six) (i : Fin 9) :
    ((rp2SixHomeomorphFixedPointsT x : AbstractSimplicialComplex.Realization cp2Nine) :
      Fin 9 →₀ ℝ) i =
      ![x.1 0, x.1 4 / 2, x.1 4 / 2, x.1 1, x.1 5 / 2, x.1 5 / 2,
        x.1 2, x.1 3 / 2, x.1 3 / 2] i :=
  rp2SixLinear_coord x.1 i

@[simp] theorem rp2SixHomeomorphFixedPointsT_symm_apply_coord
    (y : Function.fixedPoints cp2RealT) (j : Fin 6) :
    (rp2SixHomeomorphFixedPointsT.symm y : Fin 6 →₀ ℝ) j =
      ![y.1.1 0, y.1.1 3, y.1.1 6, y.1.1 7 + y.1.1 8, y.1.1 1 + y.1.1 2, y.1.1 4 + y.1.1 5] j :=
  rp2SixPullback_coord y.1.1 j

@[simp] theorem rp2SixHomeomorphFixedPointsT_vertex (j : Fin 6) :
    ((rp2SixHomeomorphFixedPointsT (AbstractSimplicialComplex.vertex rp2Six j) :
      AbstractSimplicialComplex.Realization cp2Nine) : Fin 9 →₀ ℝ) = rp2SixVertexVec j := by
  ext i
  rw [rp2SixHomeomorphFixedPointsT_apply_coord]
  fin_cases j <;> fin_cases i <;> simp

private lemma rp2SubdivLinear_mem (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1 ∈
      (AbstractSimplicialComplex.standardGeometricComplex cp2NineSubdiv).space := by
  rw [TauCeti.mem_standardGeometricComplex_space_iff, mem_cp2NineSubdiv_iff]
  have hnonneg := AbstractSimplicialComplex.Realization.nonneg rp2SixSubdiv x
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one rp2SixSubdiv x
  have hsupp : (Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1).support =
      x.1.support.biUnion rp2SubdivVertexSupp := by
    rw [linearCombination_support _ rp2SubdivVertexVec_nonneg _ hnonneg]
    exact Finset.biUnion_congr rfl fun v _ => rp2SubdivVertexVec_support v
  have hsum1 := linearCombination_sum _ rp2SubdivVertexVec_sum _ hsum
  have hne : (Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => by simp [h0] at hsum1
  obtain ⟨_, σ, hσ, hsub⟩ :=
    mem_rp2SixSubdiv_iff.mp (AbstractSimplicialComplex.support_mem rp2SixSubdiv x)
  obtain ⟨τ, hτ, hστ⟩ := rp2SixSubdivFacets_biUnion_supp_mem_cp2NineSubdiv σ hσ
  refine ⟨linearCombination_nonneg _ rp2SubdivVertexVec_nonneg _ hnonneg, hsum1, hne, τ, hτ,
    hsupp.symm ▸ (Finset.biUnion_subset.mpr fun v hv => ?_).trans hστ⟩
  exact Finset.subset_biUnion_of_mem rp2SubdivVertexSupp (hsub hv)

private lemma rp2SubdivLinear_apply (x : RP2SubdivVertex →₀ ℝ) (w : CP2SubdivVertex) :
    (Finsupp.linearCombination ℝ rp2SubdivVertexVec x) w =
      match w with
      | .orig i =>
        ![x (.orig 0), x (.orig 4) / 2, x (.orig 4) / 2, x (.orig 1), x (.orig 5) / 2,
          x (.orig 5) / 2, x (.orig 2), x (.orig 3) / 2, x (.orig 3) / 2] i
      | .mid14 => x .mid12
      | .mid47 => x .mid23
      | .mid17 => x .mid13
      | .center147 => x .center123 := by
  rw [linearCombination_apply_fintype]
  have huniv : (Finset.univ : Finset RP2SubdivVertex) =
      (Finset.univ.image RP2SubdivVertex.orig) ∪ {.mid12, .mid23, .mid13, .center123} := by
    ext v; cases v <;> simp
  rw [huniv, Finset.sum_union (by decide),
    Finset.sum_image (fun _ _ _ _ h => RealCase.orig_injective h),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_six]
  cases w with
  | orig i =>
    fin_cases i <;> simp [mapDomain_orig_apply] <;> ring
  | mid14 | mid17 | mid47 | center147 =>
    simp [mapDomain_orig_apply]

private lemma rp2SubdivLinear_fixedT (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    subdivRealT ⟨Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1, rp2SubdivLinear_mem x⟩ =
      ⟨Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1, rp2SubdivLinear_mem x⟩ := by
  apply Subtype.ext; ext w
  rw [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT), subdivPermT_symm]
  cases w with
  | orig i =>
    rw [subdivPermT_orig, rp2SubdivLinear_apply, rp2SubdivLinear_apply]
    fin_cases i <;> rfl
  | mid14 | mid17 | mid47 | center147 =>
    simp [rp2SubdivLinear_apply]

private lemma rp2SubdivPullback_mem (y : Function.fixedPoints subdivRealT) :
    Finsupp.mapDomain rp2SubdivProj y.1.1 ∈
      (AbstractSimplicialComplex.standardGeometricComplex rp2SixSubdiv).space := by
  rw [TauCeti.mem_standardGeometricComplex_space_iff, mem_rp2SixSubdiv_iff]
  have hnonneg := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y.1
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y.1
  have hsupp : (Finsupp.mapDomain rp2SubdivProj y.1.1).support =
      y.1.1.support.image rp2SubdivProj :=
    Finsupp.support_mapDomain_of_nonneg hnonneg rp2SubdivProj
  have hyT : ∀ w : CP2SubdivVertex, y.1.1 (subdivPermT w) = y.1.1 w := fun w => by
    have h := congrArg (fun z : AbstractSimplicialComplex.Realization cp2NineSubdiv => z.1 w) y.2
    simpa [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT)] using h
  obtain ⟨hne, τ, hτ, hsub⟩ :=
    mem_cp2NineSubdiv_iff.mp (AbstractSimplicialComplex.support_mem cp2NineSubdiv y.1)
  obtain ⟨σ, hσ, hτσ⟩ := cp2NineSubdivFacets_T_fixed_proj_mem τ hτ
  have hsubT : y.1.1.support ⊆ τ.filter fun w => subdivPermT w ∈ τ := fun w hw =>
    Finset.mem_filter.mpr ⟨hsub hw, hsub (Finsupp.mem_support_iff.mpr
      ((hyT w).symm ▸ Finsupp.mem_support_iff.mp hw))⟩
  refine ⟨fun v => ?_, ?_, hsupp.symm ▸ hne.image rp2SubdivProj, σ, hσ,
    hsupp.symm ▸ (Finset.image_subset_image hsubT).trans hτσ⟩
  · rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_nonneg fun w _ => ?_
    simp only [Finsupp.single_apply]; split_ifs
    · exact hnonneg w
    · exact le_rfl
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]; exact hsum

private lemma rp2SubdivPullback_apply (y : CP2SubdivVertex →₀ ℝ) (v : RP2SubdivVertex) :
    (Finsupp.mapDomain rp2SubdivProj y) v =
      match v with
      | .orig j =>
        ![y (.orig 0), y (.orig 3), y (.orig 6), y (.orig 7) + y (.orig 8),
          y (.orig 1) + y (.orig 2), y (.orig 4) + y (.orig 5)] j
      | .mid12 => y .mid14
      | .mid23 => y .mid47
      | .mid13 => y .mid17
      | .center123 => y .center147 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  have huniv : (Finset.univ : Finset CP2SubdivVertex) =
      (Finset.univ.image CP2SubdivVertex.orig) ∪ {.mid14, .mid17, .mid47, .center147} := by
    ext w; cases w <;> simp
  rw [huniv, Finset.sum_union (by decide),
    Finset.sum_image (fun _ _ _ _ h => CP2Nine.orig_injective h),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  cases v with
  | orig j => fin_cases j <;> simp [Fin.sum_univ_succ, Finsupp.single_apply]
  | mid12 | mid23 | mid13 | center123 => simp

/-- Explicit homeomorphism $|\mathrm{subdiv}(\mathbb{R}\mathbb{P}^2_6)| \simeq_t \mathrm{Fix}(T)
\subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$ induced by `rp2SubdivVertexVec`. -/
def rp2SixSubdivHomeomorphFixedPointsT :
    AbstractSimplicialComplex.Realization rp2SixSubdiv ≃ₜ Function.fixedPoints subdivRealT := by
  let e : AbstractSimplicialComplex.Realization rp2SixSubdiv ≃
      Function.fixedPoints subdivRealT :=
    { toFun := fun x =>
        ⟨⟨Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1, rp2SubdivLinear_mem x⟩,
          rp2SubdivLinear_fixedT x⟩
      invFun := fun y => ⟨Finsupp.mapDomain rp2SubdivProj y.1.1, rp2SubdivPullback_mem y⟩
      left_inv := fun x => by
        apply Subtype.ext; ext v
        rw [rp2SubdivPullback_apply]
        cases v with
        | orig j => fin_cases j <;> simp [rp2SubdivLinear_apply]
        | mid12 | mid23 | mid13 | center123 => simp [rp2SubdivLinear_apply]
      right_inv := fun y => by
        have hyT : ∀ w : CP2SubdivVertex, y.1.1 (subdivPermT w) = y.1.1 w := fun w => by
          have h :=
            congrArg (fun z : AbstractSimplicialComplex.Realization cp2NineSubdiv => z.1 w) y.2
          simpa [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT)] using h
        have h12 : y.1.1 (.orig 2) = y.1.1 (.orig 1) := hyT (.orig 1)
        have h45 : y.1.1 (.orig 5) = y.1.1 (.orig 4) := hyT (.orig 4)
        have h78 : y.1.1 (.orig 8) = y.1.1 (.orig 7) := hyT (.orig 7)
        apply Subtype.ext; apply Subtype.ext; ext w
        rw [rp2SubdivLinear_apply]
        cases w with
        | orig i => fin_cases i <;> simp [rp2SubdivPullback_apply, h12, h45, h78]
        | mid14 | mid17 | mid47 | center147 => simp [rp2SubdivPullback_apply] }
  have hcont : Continuous e :=
    Continuous.subtype_mk
      (continuous_linearCombination_realization rp2SixSubdiv cp2NineSubdiv
        (Set.toFinite cp2NineSubdiv.faces) rp2SubdivVertexVec rp2SubdivLinear_mem) _
  exact hcont.homeoOfEquivCompactToT2 (f := e)

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_apply_orig
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) (i : Fin 9) :
    ((rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) (.orig i) =
      ![x.1 (.orig 0), x.1 (.orig 4) / 2, x.1 (.orig 4) / 2, x.1 (.orig 1), x.1 (.orig 5) / 2,
        x.1 (.orig 5) / 2, x.1 (.orig 2), x.1 (.orig 3) / 2, x.1 (.orig 3) / 2] i :=
  rp2SubdivLinear_apply x.1 (.orig i)

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_apply_mid14
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    ((rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) .mid14 =
      x.1 .mid12 :=
  rp2SubdivLinear_apply x.1 .mid14

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_apply_mid47
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    ((rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) .mid47 =
      x.1 .mid23 :=
  rp2SubdivLinear_apply x.1 .mid47

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_apply_mid17
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    ((rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) .mid17 =
      x.1 .mid13 :=
  rp2SubdivLinear_apply x.1 .mid17

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_apply_center147
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    ((rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) .center147 =
      x.1 .center123 :=
  rp2SubdivLinear_apply x.1 .center147

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_symm_apply_orig
    (y : Function.fixedPoints subdivRealT) (j : Fin 6) :
    (rp2SixSubdivHomeomorphFixedPointsT.symm y : RP2SubdivVertex →₀ ℝ) (.orig j) =
      ![y.1.1 (.orig 0), y.1.1 (.orig 3), y.1.1 (.orig 6),
        y.1.1 (.orig 7) + y.1.1 (.orig 8), y.1.1 (.orig 1) + y.1.1 (.orig 2),
        y.1.1 (.orig 4) + y.1.1 (.orig 5)] j :=
  rp2SubdivPullback_apply y.1.1 (.orig j)

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_symm_apply_mid12
    (y : Function.fixedPoints subdivRealT) :
    (rp2SixSubdivHomeomorphFixedPointsT.symm y : RP2SubdivVertex →₀ ℝ) .mid12 =
      y.1.1 .mid14 :=
  rp2SubdivPullback_apply y.1.1 .mid12

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_symm_apply_mid23
    (y : Function.fixedPoints subdivRealT) :
    (rp2SixSubdivHomeomorphFixedPointsT.symm y : RP2SubdivVertex →₀ ℝ) .mid23 =
      y.1.1 .mid47 :=
  rp2SubdivPullback_apply y.1.1 .mid23

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_symm_apply_mid13
    (y : Function.fixedPoints subdivRealT) :
    (rp2SixSubdivHomeomorphFixedPointsT.symm y : RP2SubdivVertex →₀ ℝ) .mid13 =
      y.1.1 .mid17 :=
  rp2SubdivPullback_apply y.1.1 .mid13

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_symm_apply_center123
    (y : Function.fixedPoints subdivRealT) :
    (rp2SixSubdivHomeomorphFixedPointsT.symm y : RP2SubdivVertex →₀ ℝ) .center123 =
      y.1.1 .center147 :=
  rp2SubdivPullback_apply y.1.1 .center123

@[simp] theorem rp2SixSubdivHomeomorphFixedPointsT_vertex (v : RP2SubdivVertex) :
    ((rp2SixSubdivHomeomorphFixedPointsT (AbstractSimplicialComplex.vertex rp2SixSubdiv v) :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) =
      rp2SubdivVertexVec v := by
  ext w
  cases w with
  | orig i =>
    rw [rp2SixSubdivHomeomorphFixedPointsT_apply_orig]
    rcases v with j | _ | _ | _ | _
    · fin_cases j <;> fin_cases i <;> simp [mapDomain_orig_apply]
    all_goals fin_cases i <;> simp
  | mid14 | mid47 | mid17 | center147 =>
    cases v <;> simp [mapDomain_orig_apply]

/-! ### 3. Equivariance, Subdivision Commutation, and Trisection Intersections -/

/-- `rp2SixHomeomorphFixedPointsT` conjugates `rp2RealS` to `cp2RealS`. -/
theorem rp2SixHomeomorphFixedPointsT_S (x : AbstractSimplicialComplex.Realization rp2Six) :
    (rp2SixHomeomorphFixedPointsT (rp2RealS x) :
      AbstractSimplicialComplex.Realization cp2Nine) =
      cp2RealS (rp2SixHomeomorphFixedPointsT x) := by
  apply Subtype.ext; ext i
  rw [rp2SixHomeomorphFixedPointsT_apply_coord, cp2RealS_val,
    Finsupp.mapDomain_equiv_apply (f := cp2PermS), rp2SixHomeomorphFixedPointsT_apply_coord,
    rp2RealS_val]
  have hS6 : ∀ j : Fin 6, (Finsupp.mapDomain rp2PermS x.1) j = x.1 (rp2PermS.symm j) :=
    fun j => Finsupp.mapDomain_equiv_apply (f := rp2PermS) _ j
  simp only [hS6, cp2PermS_symm_apply, rp2PermS_symm_apply]
  fin_cases i <;> rfl

/-- `rp2SixSubdivHomeomorphFixedPointsT` conjugates `rp2SubdivRealS` to `subdivRealS`. -/
theorem rp2SixSubdivHomeomorphFixedPointsT_S
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    (rp2SixSubdivHomeomorphFixedPointsT (rp2SubdivRealS x) :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) =
      subdivRealS (rp2SixSubdivHomeomorphFixedPointsT x) := by
  apply Subtype.ext; ext w
  rw [subdivRealS_val, Finsupp.mapDomain_equiv_apply (f := subdivPermS)]
  have hS : ∀ v : RP2SubdivVertex,
      (Finsupp.mapDomain rp2SubdivPermS x.1) v = x.1 (rp2SubdivPermS.symm v) :=
    fun v => Finsupp.mapDomain_equiv_apply (f := rp2SubdivPermS) _ v
  cases w with
  | orig i =>
    rw [rp2SixSubdivHomeomorphFixedPointsT_apply_orig, subdivPermS_symm_orig,
      rp2SixSubdivHomeomorphFixedPointsT_apply_orig, rp2SubdivRealS_val]
    simp_rw [hS, rp2SubdivPermS_symm_orig, cp2PermS_symm_apply, rp2PermS_symm_apply]
    fin_cases i <;> rfl
  | mid14 =>
    rw [rp2SixSubdivHomeomorphFixedPointsT_apply_mid14, subdivPermS_symm_mid14,
      rp2SixSubdivHomeomorphFixedPointsT_apply_mid17, rp2SubdivRealS_val, hS,
      rp2SubdivPermS_symm_mid12]
  | mid47 =>
    rw [rp2SixSubdivHomeomorphFixedPointsT_apply_mid47, subdivPermS_symm_mid47,
      rp2SixSubdivHomeomorphFixedPointsT_apply_mid14, rp2SubdivRealS_val, hS,
      rp2SubdivPermS_symm_mid23]
  | mid17 =>
    rw [rp2SixSubdivHomeomorphFixedPointsT_apply_mid17, subdivPermS_symm_mid17,
      rp2SixSubdivHomeomorphFixedPointsT_apply_mid47, rp2SubdivRealS_val, hS,
      rp2SubdivPermS_symm_mid13]
  | center147 =>
    rw [rp2SixSubdivHomeomorphFixedPointsT_apply_center147, subdivPermS_symm_center147,
      rp2SixSubdivHomeomorphFixedPointsT_apply_center147, rp2SubdivRealS_val, hS,
      rp2SubdivPermS_symm_center123]

/-- `cp2SubdivToOrig` intertwines `rp2SixSubdivHomeomorphFixedPointsT` and
`rp2SixHomeomorphFixedPointsT` via `rp2SubdivToOrig`. -/
theorem cp2SubdivToOrig_rp2SixSubdivHomeomorphFixedPointsT
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    cp2SubdivToOrig (rp2SixSubdivHomeomorphFixedPointsT x) =
      rp2SixHomeomorphFixedPointsT (rp2SubdivToOrig x) := by
  apply Subtype.ext; ext i
  rw [cp2SubdivToOrig_apply_coord, rp2SixHomeomorphFixedPointsT_apply_coord]
  simp only [rp2SixSubdivHomeomorphFixedPointsT_apply_orig,
    rp2SixSubdivHomeomorphFixedPointsT_apply_mid14,
    rp2SixSubdivHomeomorphFixedPointsT_apply_mid17,
    rp2SixSubdivHomeomorphFixedPointsT_apply_mid47,
    rp2SixSubdivHomeomorphFixedPointsT_apply_center147,
    rp2SubdivToOrig_apply_coord]
  fin_cases i <;> simp

private lemma rp2SixSubdivHomeomorph_support
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    (rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv).1.support =
      x.1.support.biUnion rp2SubdivVertexSupp := by
  have h1 : (rp2SixSubdivHomeomorphFixedPointsT x :
      AbstractSimplicialComplex.Realization cp2NineSubdiv).1 =
      Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1 := rfl
  rw [h1, linearCombination_support _ rp2SubdivVertexVec_nonneg _
    (AbstractSimplicialComplex.Realization.nonneg rp2SixSubdiv x)]
  exact Finset.biUnion_congr rfl fun v _ => rp2SubdivVertexVec_support v

private def rp2BList : Fin 3 → List (List RP2SubdivVertex)
  | 0 => [ [.orig 0, .mid12, .center123], [.orig 0, .mid13, .center123],
           [.orig 0, .mid12, .orig 5], [.orig 0, .mid13, .orig 4],
           [.orig 0, .orig 3, .orig 5], [.orig 0, .orig 3, .orig 4] ]
  | 1 => [ [.orig 1, .mid12, .center123], [.orig 1, .mid23, .center123],
           [.orig 1, .mid12, .orig 5], [.orig 1, .mid23, .orig 3],
           [.orig 1, .orig 4, .orig 3], [.orig 1, .orig 4, .orig 5] ]
  | 2 => [ [.orig 2, .mid23, .center123], [.orig 2, .mid13, .center123],
           [.orig 2, .mid23, .orig 3], [.orig 2, .mid13, .orig 4],
           [.orig 2, .orig 5, .orig 4], [.orig 2, .orig 5, .orig 3] ]

private lemma rp2BFacets_eq_list :
    ∀ j : Fin 3, rp2BFacets j = ((rp2BList j).map List.toFinset).toFinset
  | 0 => by rw [rp2BFacets0_eq]; simp [rp2BList]
  | 1 => by rw [rp2BFacets1_eq]; simp [rp2BList]
  | 2 => by rw [rp2BFacets2_eq]; simp [rp2BList]

private lemma rp2BFacets_biUnion_supp_mem (j : Fin 3) :
    ∀ σ ∈ rp2BFacets j, ∃ τ ∈ cp2BFacets j, σ.biUnion rp2SubdivVertexSupp ⊆ τ := by
  have hall : (List.finRange 3).all (fun k => (rp2BList k).all fun s =>
      cp2NineSubdivMasks.any fun m =>
        m.testBit (coreVert k).val &&
          s.all fun v => rp2SubdivVertexMask v &&& m == rp2SubdivVertexMask v) = true := by
    decide
  intro σ hσ
  rw [rp2BFacets_eq_list, List.mem_toFinset, List.mem_map] at hσ
  obtain ⟨s, hs, rfl⟩ := hσ
  have hk := List.all_eq_true.mp (List.all_eq_true.mp hall j (List.mem_finRange j)) s hs
  obtain ⟨m, hm, hand⟩ := List.any_eq_true.mp hk
  rw [Bool.and_eq_true] at hand
  refine ⟨finsetOfSubdivMask m, Finset.mem_filter.mpr ⟨?_, ?_⟩,
    Finset.biUnion_subset.mpr fun v hv => ?_⟩
  · rw [cp2NineSubdivFacets_eq_masks, List.mem_toFinset, List.mem_map]; exact ⟨m, hm, rfl⟩
  · rw [mem_finsetOfSubdivMask_iff]; exact hand.1
  · rw [← rp2SubdivVertexMask_eq v, finsetOfSubdivMask_subset_iff (rp2SubdivVertexMask_lt v)]
    exact List.all_eq_true.mp hand.2 v (List.mem_toFinset.mp hv)

private lemma cp2BFacets_T_fixed_proj_mem (j : Fin 3) :
    ∀ τ ∈ cp2BFacets j, ∃ σ ∈ rp2BFacets j,
      (τ.filter fun w => subdivPermT w ∈ τ).image rp2SubdivProj ⊆ σ := by
  have hall : (List.finRange 3).all (fun k => cp2NineSubdivMasks.all fun a =>
      !(a.testBit (coreVert k).val) ||
        decide (∃ σ ∈ ((rp2BList k).map List.toFinset).toFinset,
          ((finsetOfSubdivMask a).filter fun w => subdivPermT w ∈ finsetOfSubdivMask a).image
            rp2SubdivProj ⊆ σ)) = true := by
    decide
  intro τ hτ
  obtain ⟨hτ_sub, hcore⟩ := Finset.mem_filter.mp hτ
  rw [cp2NineSubdivFacets_eq_masks, List.mem_toFinset, List.mem_map] at hτ_sub
  obtain ⟨m, hm, rfl⟩ := hτ_sub
  rw [mem_finsetOfSubdivMask_iff] at hcore
  have hk := List.all_eq_true.mp (List.all_eq_true.mp hall j (List.mem_finRange j)) m hm
  have hbit : m.testBit (coreVert j).val = true := by
    fin_cases j <;> exact hcore
  rw [hbit, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hk
  rwa [rp2BFacets_eq_list]

/-- The image of `rp2BSet j` under `rp2SixSubdivHomeomorphFixedPointsT` is
`cp2BSet j ∩ Function.fixedPoints subdivRealT`. -/
theorem rp2SixSubdivHomeomorphFixedPointsT_image_rp2BSet (j : Fin 3) :
    (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
      (rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv)) '' rp2BSet j =
      cp2BSet j ∩ Function.fixedPoints subdivRealT := by
  let φ : AbstractSimplicialComplex.Realization rp2SixSubdiv →
      AbstractSimplicialComplex.Realization cp2NineSubdiv :=
    fun x => rp2SixSubdivHomeomorphFixedPointsT x
  ext y
  rw [Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, (rp2SixSubdivHomeomorphFixedPointsT x).2⟩
    rw [mem_cp2BSet_iff, mem_cp2B_iff]
    obtain ⟨_, σ, hσ, hsub⟩ := hx
    obtain ⟨τ, hτ, hστ⟩ := rp2BFacets_biUnion_supp_mem j σ hσ
    refine ⟨(AbstractSimplicialComplex.support_mem cp2NineSubdiv (φ x)).1, τ, hτ, ?_⟩
    rw [rp2SixSubdivHomeomorph_support]
    exact (Finset.biUnion_subset.mpr fun v hv =>
      Finset.subset_biUnion_of_mem rp2SubdivVertexSupp (hsub hv)).trans hστ
  · rintro ⟨hyB, hyT⟩
    let x := rp2SixSubdivHomeomorphFixedPointsT.symm ⟨y, hyT⟩
    have hφx : φ x = y :=
      congrArg Subtype.val (rp2SixSubdivHomeomorphFixedPointsT.apply_symm_apply ⟨y, hyT⟩)
    refine ⟨x, ?_, hφx⟩
    rw [mem_cp2BSet_iff, mem_cp2B_iff] at hyB
    obtain ⟨_, τ, hτ, hsub⟩ := hyB
    obtain ⟨σ, hσ, hτσ⟩ := cp2BFacets_T_fixed_proj_mem j τ hτ
    have hyT' : ∀ w : CP2SubdivVertex, y.1 (subdivPermT w) = y.1 w := fun w => by
      have h := congrArg (fun z : AbstractSimplicialComplex.Realization cp2NineSubdiv => z.1 w) hyT
      simpa [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT)] using h
    have hsubT : y.1.support ⊆ τ.filter fun w => subdivPermT w ∈ τ := fun w hw =>
      Finset.mem_filter.mpr ⟨hsub hw, hsub (Finsupp.mem_support_iff.mpr
        ((hyT' w).symm ▸ Finsupp.mem_support_iff.mp hw))⟩
    have hxsupp : x.1.support = y.1.support.image rp2SubdivProj := by
      have h1 : x.1 = Finsupp.mapDomain rp2SubdivProj y.1 := rfl
      rw [h1]
      exact Finsupp.support_mapDomain_of_nonneg
        (AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y) rp2SubdivProj
    exact ⟨(AbstractSimplicialComplex.support_mem rp2SixSubdiv x).1, σ, hσ,
      hxsupp.symm ▸ (Finset.image_subset_image hsubT).trans hτσ⟩

/-- The closed edge `[23][89]` in `|cp2NineSubdiv|`, image of edge `{3, 4}` in
`rp2SixSubdiv`. -/
@[expose] def fixedEdge23_89 : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
    (rp2SixSubdivHomeomorphFixedPointsT x : AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
      {x | x.1.support ⊆ {.orig 3, .orig 4}}

/-- The closed edge `[56][14]` in `|cp2NineSubdiv|`, image of edge `{.orig 5, .mid12}` in
`rp2SixSubdiv`. -/
@[expose] def fixedEdge56_14 : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
    (rp2SixSubdivHomeomorphFixedPointsT x : AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
      {x | x.1.support ⊆ {.orig 5, .mid12}}

/-- The closed edge `[14][147]` in `|cp2NineSubdiv|`, image of edge `{.mid12, .center123}` in
`rp2SixSubdiv`. -/
@[expose] def fixedEdge14_147 : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
    (rp2SixSubdivHomeomorphFixedPointsT x : AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
      {x | x.1.support ⊆ {.mid12, .center123}}

theorem fixedEdge23_89_def :
    fixedEdge23_89 = (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
      (rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
        {x | x.1.support ⊆ {.orig 3, .orig 4}} :=
  rfl

theorem fixedEdge56_14_def :
    fixedEdge56_14 = (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
      (rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
        {x | x.1.support ⊆ {.orig 5, .mid12}} :=
  rfl

theorem fixedEdge14_147_def :
    fixedEdge14_147 = (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
      (rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
        {x | x.1.support ⊆ {.mid12, .center123}} :=
  rfl

private lemma subset_of_list_all {t0 t1 : List RP2SubdivVertex} {S : Finset RP2SubdivVertex}
    (h : (t0.all fun v => !(v ∈ t1) || decide (v ∈ S)) = true) :
    t0.toFinset ∩ t1.toFinset ⊆ S := by
  intro v hv
  rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hv
  have hv' := List.all_eq_true.mp h v hv.1
  simpa [hv.2] using hv'

private lemma rp2BSet_zero_inter_one :
    rp2BSet 0 ∩ rp2BSet 1 =
      {x : AbstractSimplicialComplex.Realization rp2SixSubdiv |
          x.1.support ⊆ {.orig 3, .orig 4}} ∪
        {x | x.1.support ⊆ {.orig 5, .mid12}} ∪
        {x | x.1.support ⊆ {.mid12, .center123}} := by
  have hinter : ∀ τ₀ ∈ rp2BFacets 0, ∀ τ₁ ∈ rp2BFacets 1,
      τ₀ ∩ τ₁ ⊆ {.orig 3, .orig 4} ∨ τ₀ ∩ τ₁ ⊆ {.orig 5, .mid12} ∨
        τ₀ ∩ τ₁ ⊆ {.mid12, .center123} := by
    have hall : (rp2BList 0).all (fun t0 => (rp2BList 1).all fun t1 =>
        (t0.all fun v => !(v ∈ t1) || decide (v ∈ ({.orig 3, .orig 4} : Finset _))) ||
        (t0.all fun v => !(v ∈ t1) || decide (v ∈ ({.orig 5, .mid12} : Finset _))) ||
        (t0.all fun v => !(v ∈ t1) || decide (v ∈ ({.mid12, .center123} : Finset _)))) =
        true := by
      decide
    intro τ₀ hτ₀ τ₁ hτ₁
    rw [rp2BFacets_eq_list 0, List.mem_toFinset, List.mem_map] at hτ₀
    rw [rp2BFacets_eq_list 1, List.mem_toFinset, List.mem_map] at hτ₁
    obtain ⟨t0, ht0, rfl⟩ := hτ₀
    obtain ⟨t1, ht1, rfl⟩ := hτ₁
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hall t0 ht0) t1 ht1
    simp only [Bool.or_eq_true] at hp
    rcases hp with (h | h) | h
    · exact Or.inl (subset_of_list_all h)
    · exact Or.inr (Or.inl (subset_of_list_all h))
    · exact Or.inr (Or.inr (subset_of_list_all h))
  have hmem_pair : ∀ a b : RP2SubdivVertex,
      ∀ τ₀ ∈ rp2BFacets 0, ∀ τ₁ ∈ rp2BFacets 1,
      ({a, b} : Finset RP2SubdivVertex) ⊆ τ₀ →
      ({a, b} : Finset RP2SubdivVertex) ⊆ τ₁ →
      ∀ x : AbstractSimplicialComplex.Realization rp2SixSubdiv,
        x.1.support ⊆ {a, b} → x ∈ rp2BSet 0 ∩ rp2BSet 1 := by
    intro a b τ₀ hτ₀ τ₁ hτ₁ h0 h1 x hx
    have hne := (AbstractSimplicialComplex.support_mem rp2SixSubdiv x).1
    exact ⟨⟨hne, τ₀, hτ₀, hx.trans h0⟩, ⟨hne, τ₁, hτ₁, hx.trans h1⟩⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
  change (x.1.support ∈ rp2B 0 ∧ x.1.support ∈ rp2B 1) ↔ _
  constructor
  · rintro ⟨⟨_, τ₀, hτ₀, h0⟩, ⟨_, τ₁, hτ₁, h1⟩⟩
    have h01 : x.1.support ⊆ τ₀ ∩ τ₁ := Finset.subset_inter h0 h1
    rcases hinter τ₀ hτ₀ τ₁ hτ₁ with hs | hs | hs
    · exact Or.inl (Or.inl (h01.trans hs))
    · exact Or.inl (Or.inr (h01.trans hs))
    · exact Or.inr (h01.trans hs)
  · rintro ((hs | hs) | hs)
    · exact hmem_pair (.orig 3) (.orig 4)
        {.orig 0, .orig 3, .orig 4} (by rw [rp2BFacets0_eq]; decide)
        {.orig 1, .orig 4, .orig 3} (by rw [rp2BFacets1_eq]; decide)
        (by decide) (by decide) x hs
    · exact hmem_pair (.orig 5) .mid12
        {.orig 0, .mid12, .orig 5} (by rw [rp2BFacets0_eq]; decide)
        {.orig 1, .mid12, .orig 5} (by rw [rp2BFacets1_eq]; decide)
        (by decide) (by decide) x hs
    · exact hmem_pair .mid12 .center123
        {.orig 0, .mid12, .center123} (by rw [rp2BFacets0_eq]; decide)
        {.orig 1, .mid12, .center123} (by rw [rp2BFacets1_eq]; decide)
        (by decide) (by decide) x hs

/-- The fixed-point locus of `subdivRealT` inside `B14Set` is the union of the three closed edges
`[23][89]`, `[56][14]`, and `[14][147]`. -/
theorem fixedPointsT_inter_B14Set :
    Function.fixedPoints subdivRealT ∩ B14Set =
      fixedEdge23_89 ∪ fixedEdge56_14 ∪ fixedEdge14_147 := by
  let φ : AbstractSimplicialComplex.Realization rp2SixSubdiv →
      AbstractSimplicialComplex.Realization cp2NineSubdiv :=
    fun x => rp2SixSubdivHomeomorphFixedPointsT x
  have hinj : Function.Injective φ :=
    Subtype.val_injective.comp rp2SixSubdivHomeomorphFixedPointsT.injective
  have hB14 : B14Set = cp2BSet 0 ∩ cp2BSet 1 := rfl
  have hinter : Function.fixedPoints subdivRealT ∩ (cp2BSet 0 ∩ cp2BSet 1) =
      (cp2BSet 0 ∩ Function.fixedPoints subdivRealT) ∩
        (cp2BSet 1 ∩ Function.fixedPoints subdivRealT) := by
    ext x; simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hT, h0, h1⟩ => ⟨⟨h0, hT⟩, ⟨h1, hT⟩⟩,
      fun ⟨⟨h0, hT⟩, ⟨h1, _⟩⟩ => ⟨hT, h0, h1⟩⟩
  rw [hB14, hinter,
    ← rp2SixSubdivHomeomorphFixedPointsT_image_rp2BSet 0,
    ← rp2SixSubdivHomeomorphFixedPointsT_image_rp2BSet 1,
    ← Set.image_inter hinj, rp2BSet_zero_inter_one, Set.image_union, Set.image_union]
  rfl

private lemma fixedEdge_mem_ofFacets {a b : RP2SubdivVertex}
    {F : Finset (Finset CP2SubdivVertex)} (τ : Finset CP2SubdivVertex)
    (hτ : τ ∈ F) (ha : rp2SubdivVertexSupp a ⊆ τ) (hb : rp2SubdivVertexSupp b ⊆ τ)
    {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hy : y ∈ (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
      (rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
        {x | x.1.support ⊆ {a, b}}) :
    y.1.support ∈ ofFacetsFinset F := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [mem_ofFacetsFinset_iff]
  refine ⟨(AbstractSimplicialComplex.support_mem cp2NineSubdiv _).1, τ, hτ, ?_⟩
  rw [rp2SixSubdivHomeomorph_support]
  refine Finset.biUnion_subset.mpr fun v hv => ?_
  have hv' := hx hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl
  · exact ha
  · exact hb

/-- The closed edge `[23][89]` is contained in `B14Prime`. -/
theorem fixedEdge23_89_subset_B14Prime :
    fixedEdge23_89 ⊆ {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
      y.1.support ∈ B14Prime} := by
  intro y hy
  rw [Set.mem_ofPred_eq, B14Prime_def]
  exact fixedEdge_mem_ofFacets {.orig 1, .orig 2, .orig 7, .orig 8}
    (by rw [B14PrimeFacets_def]; simp) (by decide) (by decide) hy

/-- The closed edge `[56][14]` is contained in `B14DoublePrime`. -/
theorem fixedEdge56_14_subset_B14DoublePrime :
    fixedEdge56_14 ⊆ {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
      y.1.support ∈ B14DoublePrime} := by
  intro y hy
  rw [Set.mem_ofPred_eq, B14DoublePrime_def]
  exact fixedEdge_mem_ofFacets {.mid14, .orig 1, .orig 4, .orig 5}
    (by rw [B14DoublePrimeFacets_def]; simp) (by decide) (by decide) hy

/-- The closed edge `[14][147]` is contained in `B14DoublePrime`. -/
theorem fixedEdge14_147_subset_B14DoublePrime :
    fixedEdge14_147 ⊆ {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
      y.1.support ∈ B14DoublePrime} := by
  intro y hy
  rw [Set.mem_ofPred_eq, B14DoublePrime_def]
  exact fixedEdge_mem_ofFacets {.mid14, .center147, .orig 1, .orig 5}
    (by rw [B14DoublePrimeFacets_def]; simp) (by decide) (by decide) hy

private lemma fixedEdge_eq_segment (a b : RP2SubdivVertex) (hab : a ≠ b)
    (he : ({a, b} : Finset RP2SubdivVertex) ∈ rp2SixSubdiv) :
    (fun x : AbstractSimplicialComplex.Realization rp2SixSubdiv =>
      (rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv)) ''
        {x | x.1.support ⊆ {a, b}} =
      {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
        ∃ t : unitInterval,
          y.1 = (1 - (t : ℝ)) • rp2SubdivVertexVec a + (t : ℝ) • rp2SubdivVertexVec b} := by
  ext y
  rw [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x.1 b, AbstractSimplicialComplex.Realization.nonneg rp2SixSubdiv x b,
      AbstractSimplicialComplex.Realization.le_one rp2SixSubdiv x b⟩, ?_⟩
    have hsum : x.1 a + x.1 b = 1 := by
      have h1 := AbstractSimplicialComplex.Realization.sum_eq_one rp2SixSubdiv x
      rw [Finsupp.sum_of_support_subset _ hx _ (fun _ _ => rfl),
        Finset.sum_insert (Finset.notMem_singleton.mpr hab), Finset.sum_singleton] at h1
      exact h1
    have hx_eq : x.1 = (1 - x.1 b) • Finsupp.single a 1 + x.1 b • Finsupp.single b 1 := by
      ext v
      by_cases hva : v = a
      · subst hva
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ↓reduceIte,
          hab.symm, smul_eq_mul, mul_one, mul_zero, add_zero]
        linarith
      · by_cases hvb : v = b
        · subst hvb
          simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, hab, ↓reduceIte,
            smul_eq_mul, mul_zero, mul_one, zero_add]
        · have hv0 : x.1 v = 0 := Finsupp.notMem_support_iff.mp fun h => by
            have := hx h; simp [hva, hvb] at this
          simp [hva, hvb, hv0]
    have hcoe : ((rp2SixSubdivHomeomorphFixedPointsT x :
        AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) =
        Finsupp.linearCombination ℝ rp2SubdivVertexVec x.1 := rfl
    rw [hcoe]
    conv_lhs => rw [hx_eq]
    rw [map_add, map_smul, map_smul,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  · rintro ⟨t, hy⟩
    let f : RP2SubdivVertex →₀ ℝ :=
      (1 - (t : ℝ)) • Finsupp.single a 1 + (t : ℝ) • Finsupp.single b 1
    have hsupp : f.support ⊆ {a, b} := by
      intro v hv
      simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hv
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      simp [Ne.symm hmem.1, Ne.symm hmem.2] at hv
    have hf_mem : f ∈ (AbstractSimplicialComplex.standardGeometricComplex rp2SixSubdiv).space := by
      rw [TauCeti.mem_standardGeometricComplex_space_iff]
      refine ⟨fun v => ?_, ?_, ?_⟩
      · simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        split_ifs <;> positivity
      · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        ring
      · obtain ⟨_, τ, hτ, hsub⟩ := mem_rp2SixSubdiv_iff.mp he
        have hsum1 : f.sum (fun _ r => r) = 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl),
            Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
          ring
        exact mem_rp2SixSubdiv_iff.mpr ⟨Finsupp.support_nonempty_iff.mpr fun h0 => by
          simp [h0] at hsum1, τ, hτ, hsupp.trans hsub⟩
    refine ⟨⟨f, hf_mem⟩, hsupp, Subtype.ext ?_⟩
    have hcoe : ((rp2SixSubdivHomeomorphFixedPointsT ⟨f, hf_mem⟩ :
        AbstractSimplicialComplex.Realization cp2NineSubdiv) : CP2SubdivVertex →₀ ℝ) =
        Finsupp.linearCombination ℝ rp2SubdivVertexVec f := rfl
    rw [hcoe, hy]
    simp only [f, map_add, map_smul, Finsupp.linearCombination_single, one_smul]

/-- Parametrization of the closed edge `[23][89]` as the affine segment from `[23]` to `[89]`. -/
theorem fixedEdge23_89_eq_segment :
    fixedEdge23_89 =
      {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
        ∃ t : unitInterval,
          y.1 = (1 - (t : ℝ)) • rp2SubdivVertexVec (.orig 4) +
            (t : ℝ) • rp2SubdivVertexVec (.orig 3)} := by
  rw [fixedEdge23_89_def]
  have hpair : ({.orig 3, .orig 4} : Finset RP2SubdivVertex) = {.orig 4, .orig 3} := by decide
  rw [hpair]
  exact fixedEdge_eq_segment (.orig 4) (.orig 3) (by decide)
    ⟨by simp, {.orig 0, .orig 3, .orig 4}, by rw [rp2SixSubdivFacets_def]; decide, by decide⟩

/-- Parametrization of the closed edge `[56][14]` as the affine segment from `[56]` to `[14]`. -/
theorem fixedEdge56_14_eq_segment :
    fixedEdge56_14 =
      {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
        ∃ t : unitInterval,
          y.1 = (1 - (t : ℝ)) • rp2SubdivVertexVec (.orig 5) +
            (t : ℝ) • rp2SubdivVertexVec .mid12} :=
  fixedEdge_eq_segment (.orig 5) .mid12 (by decide)
    ⟨by simp, {.orig 0, .mid12, .orig 5}, by rw [rp2SixSubdivFacets_def]; decide, by decide⟩

/-- Parametrization of the closed edge `[14][147]` as the affine segment from `[14]` to `[147]`. -/
theorem fixedEdge14_147_eq_segment :
    fixedEdge14_147 =
      {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
        ∃ t : unitInterval,
          y.1 = (1 - (t : ℝ)) • rp2SubdivVertexVec .mid12 +
            (t : ℝ) • rp2SubdivVertexVec .center123} :=
  fixedEdge_eq_segment .mid12 .center123 (by decide)
    ⟨by simp, {.orig 0, .mid12, .center123}, by rw [rp2SixSubdivFacets_def]; decide, by decide⟩

end

end Papers.arxiv_2205_00595.RealFixedSet
