module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sierpinski Triangle Graphs and Empirical Curvature Scaling (Section 7.2 of arXiv:2212.04406)

Formalization of Section 7.2 ("Investigating Sectional Curvature Distribution of Fractals") of
`main.tex`: canonical gasket graphs
`Papers.arxiv_2212_04406.sierpinskiGraph n`
($\hat{S}_3^n$) on coordinate triples summing to $2^n$, vertex count $(3^{n+1}+3)/2$, edge count
$3^{n+1}$, connectivity, corner distance $2^n$, canonical embeddings
$\hat{S}_3^n \hookrightarrow \hat{S}_3^{n+1}$, and the two-exponential empirical scaling law
with critical/subcritical/supercritical asymptotics and threshold $1/(2\ln 2) \in (0.721, 0.722)$.

## Main declarations

- Sierpinski graphs: `Papers.arxiv_2212_04406.sierpinskiVertexFinset`,
  `Papers.arxiv_2212_04406.SierpinskiVertex`,
  `Papers.arxiv_2212_04406.sierpinskiCorner`, `Papers.arxiv_2212_04406.sierpinskiAdj`,
  `Papers.arxiv_2212_04406.sierpinskiGraph`,
  `Papers.arxiv_2212_04406.sum_coords_of_mem_sierpinskiVertexFinset`,
  `Papers.arxiv_2212_04406.corner_mem_sierpinskiVertexFinset`,
  `Papers.arxiv_2212_04406.two_mul_card_sierpinskiVertexFinset`,
  `Papers.arxiv_2212_04406.card_edges_sierpinskiGraph`,
  `Papers.arxiv_2212_04406.sierpinskiGraph_connected`,
  `Papers.arxiv_2212_04406.sierpinskiGraph_dist_corners`,
  `Papers.arxiv_2212_04406.sierpinskiGraphEmbed`.
- Empirical scaling law: `Papers.arxiv_2212_04406.sierpinskiEmpiricalLaw`,
  `Papers.arxiv_2212_04406.tendsto_sierpinskiEmpiricalLaw_critical`,
  `Papers.arxiv_2212_04406.tendsto_sierpinskiEmpiricalLaw_subcritical`,
  `Papers.arxiv_2212_04406.tendsto_sierpinskiEmpiricalLaw_supercritical`,
  `Papers.arxiv_2212_04406.exp_neg_inv_two_mul_mem_Ioo_iff`,
  `Papers.arxiv_2212_04406.critical_threshold_bounds`.

## Source correspondence

- `main.tex`, Section 7.2 (`\label{sec:apps}`, lines 460–520, Table 1): $\hat{S}_3^n$ and empirical
  scaling law asymptotics.

## Formalization Notes

None.
-/

open Filter Topology

@[expose] public section

namespace Papers.arxiv_2212_04406

/-! ### 1. Sierpinski Triangle Graphs $\hat{S}_3^n$ (Section 7.2) -/

/-- The corner vector $2^n e_i \in \mathbb{N}^3$ of the $n$-th Sierpinski triangle graph. -/
def sierpinskiCorner (n : ℕ) (i : Fin 3) : Fin 3 → ℕ :=
  Pi.single i (2 ^ n)

/-- Definitional unfolding of `sierpinskiCorner`. -/
theorem sierpinskiCorner_def (n : ℕ) (i : Fin 3) :
    sierpinskiCorner n i = Pi.single i (2 ^ n) := rfl

/-- Finite vertex set of the $n$-th Sierpinski triangle graph $\hat{S}_3^n$ as vectors in
$\mathbb{N}^3$ with coordinate sum $2^n$. -/
def sierpinskiVertexFinset : ℕ → Finset (Fin 3 → ℕ)
  | 0 => {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
  | n + 1 =>
      (Finset.univ : Finset (Fin 3)).biUnion
        (fun i ↦ (sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single i (2 ^ n)))

/-- Vertex type of the $n$-th Sierpinski triangle graph $\hat{S}_3^n$. -/
abbrev SierpinskiVertex (n : ℕ) := {v // v ∈ sierpinskiVertexFinset n}

/-- Adjacency predicate of the $n$-th Sierpinski triangle graph $\hat{S}_3^n$ on $\mathbb{N}^3$. -/
def sierpinskiAdj : (n : ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop
  | 0, u, v => u ∈ sierpinskiVertexFinset 0 ∧ v ∈ sierpinskiVertexFinset 0 ∧ u ≠ v
  | n + 1, u, v =>
      ∃ i : Fin 3, ∃ u' v',
        sierpinskiAdj n u' v' ∧ u = u' + Pi.single i (2 ^ n) ∧ v = v' + Pi.single i (2 ^ n)

/-- Every vertex $v \in V(\hat{S}_3^n)$ has coordinate sum $\sum_{i=0}^2 v_i = 2^n$. -/
theorem sum_coords_of_mem_sierpinskiVertexFinset :
    ∀ {n : ℕ} {v : Fin 3 → ℕ}, v ∈ sierpinskiVertexFinset n → ∑ i : Fin 3, v i = 2 ^ n
  | 0, v, hv => by
      simp only [sierpinskiVertexFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
  | n + 1, v, hv => by
      simp only [sierpinskiVertexFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at hv
      rcases hv with ⟨i, w, hw, rfl⟩
      rw [Finset.sum_congr rfl (fun j _ ↦ Pi.add_apply w (Pi.single i (2 ^ n)) j),
        Finset.sum_add_distrib, sum_coords_of_mem_sierpinskiVertexFinset hw]
      have hsingle : ∑ j : Fin 3, (Pi.single i (2 ^ n) : Fin 3 → ℕ) j = 2 ^ n := by
        rw [Finset.sum_eq_single i]
        · exact Pi.single_eq_same i (2 ^ n)
        · intro j _ hji; exact Pi.single_eq_of_ne hji (2 ^ n)
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hsingle]; ring

/-- Every corner vector `sierpinskiCorner n i` belongs to `sierpinskiVertexFinset n`. -/
theorem corner_mem_sierpinskiVertexFinset :
    ∀ (n : ℕ) (i : Fin 3), sierpinskiCorner n i ∈ sierpinskiVertexFinset n
  | 0, i => by fin_cases i <;> simp [sierpinskiCorner, sierpinskiVertexFinset]
  | n + 1, i => by
      simp only [sierpinskiVertexFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      refine ⟨i, sierpinskiCorner n i, corner_mem_sierpinskiVertexFinset n i, ?_⟩
      ext j; simp only [sierpinskiCorner, Pi.add_apply]
      by_cases hij : j = i
      · subst hij; simp [pow_succ, mul_two]
      · simp [Pi.single_eq_of_ne hij]

/-- Corner vertex of `SierpinskiVertex n` corresponding to index $i \in \mathrm{Fin}\, 3$. -/
def sierpinskiCornerVertex (n : ℕ) (i : Fin 3) : SierpinskiVertex n :=
  ⟨sierpinskiCorner n i, corner_mem_sierpinskiVertexFinset n i⟩

/-- Nonemptiness of `SierpinskiVertex n` witnessed by corner $0$. -/
instance instNonemptySierpinskiVertex (n : ℕ) : Nonempty (SierpinskiVertex n) :=
  ⟨sierpinskiCornerVertex n 0⟩

private lemma sierpinskiVertex_shift_mem {n : ℕ} (i : Fin 3) {v : Fin 3 → ℕ}
    (hv : v ∈ sierpinskiVertexFinset n) :
    v + Pi.single i (2 ^ n) ∈ sierpinskiVertexFinset (n + 1) := by
  simp only [sierpinskiVertexFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  exact ⟨i, v, hv, rfl⟩

private lemma sierpinskiVertex_coord_le {n : ℕ} {v : Fin 3 → ℕ}
    (hv : v ∈ sierpinskiVertexFinset n) (i : Fin 3) : v i ≤ 2 ^ n := by
  have hsum := sum_coords_of_mem_sierpinskiVertexFinset hv
  have hle : v i ≤ ∑ j : Fin 3, v j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma eq_corner_of_coord_eq_pow {n : ℕ} {v : Fin 3 → ℕ}
    (hv : v ∈ sierpinskiVertexFinset n) {i : Fin 3} (hi : v i = 2 ^ n) :
    v = sierpinskiCorner n i := by
  have hsum := sum_coords_of_mem_sierpinskiVertexFinset hv
  ext j
  by_cases hji : j = i
  · subst hji; simp [sierpinskiCorner, hi]
  · simp only [sierpinskiCorner, Pi.single_eq_of_ne hji]
    have hpair : v i + v j ≤ ∑ k : Fin 3, v k := by
      have hle := Finset.sum_le_sum_of_subset (f := v) (Finset.subset_univ ({i, j} : Finset _))
      rwa [Finset.sum_pair (Ne.symm hji)] at hle
    omega

private lemma sierpinskiVertex_shift_inter {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {u w : Fin 3 → ℕ} (hu : u ∈ sierpinskiVertexFinset n) (hw : w ∈ sierpinskiVertexFinset n)
    (heq : u + Pi.single i (2 ^ n) = w + Pi.single j (2 ^ n)) :
    u = sierpinskiCorner n j ∧ w = sierpinskiCorner n i := by
  have hi_eq := congr_fun heq i
  have hj_eq := congr_fun heq j
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne hij.symm, add_zero] at hi_eq hj_eq
  have hw_le := sierpinskiVertex_coord_le hw i
  have hu_le := sierpinskiVertex_coord_le hu j
  have hwi : w i = 2 ^ n := by omega
  have huj : u j = 2 ^ n := by omega
  exact ⟨eq_corner_of_coord_eq_pow hu huj, eq_corner_of_coord_eq_pow hw hwi⟩

private lemma sierpinskiVertex_shift_inter_eq {n : ℕ} {i j : Fin 3} (hij : i ≠ j) :
    ((sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single i (2 ^ n))) ∩
      ((sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single j (2 ^ n))) =
      {Pi.single i (2 ^ n) + Pi.single j (2 ^ n)} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, heq⟩⟩
    obtain ⟨rfl, _⟩ := sierpinskiVertex_shift_inter hij hu hw heq.symm
    simp only [sierpinskiCorner, add_comm]
  · rintro rfl
    refine ⟨⟨sierpinskiCorner n j, corner_mem_sierpinskiVertexFinset n j, ?_⟩,
      ⟨sierpinskiCorner n i, corner_mem_sierpinskiVertexFinset n i, ?_⟩⟩
    · simp only [sierpinskiCorner, add_comm]
    · simp only [sierpinskiCorner]

private lemma sierpinskiVertex_triple_inter_empty (n : ℕ) :
    (((sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single (0 : Fin 3) (2 ^ n))) ∩
      ((sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single (1 : Fin 3) (2 ^ n)))) ∩
      ((sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single (2 : Fin 3) (2 ^ n))) = ∅ := by
  rw [sierpinskiVertex_shift_inter_eq (by decide : (0 : Fin 3) ≠ 1),
    Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_image] at hx
  rcases hx with ⟨rfl, w, hw, heq⟩
  have h2 := congr_fun heq 2
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), zero_add] at h2
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- Exact vertex count of the $n$-th Sierpinski triangle graph $\hat{S}_3^n$:
$2 |V(\hat{S}_3^n)| = 3^{n+1} + 3$ (so $|V(\hat{S}_3^n)| = (3^{n+1} + 3) / 2$). -/
theorem two_mul_card_sierpinskiVertexFinset :
    ∀ n : ℕ, 2 * (sierpinskiVertexFinset n).card = 3 ^ (n + 1) + 3
  | 0 => by decide
  | n + 1 => by
      set S0 := (sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single (0 : Fin 3) (2 ^ n))
      set S1 := (sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single (1 : Fin 3) (2 ^ n))
      set S2 := (sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single (2 : Fin 3) (2 ^ n))
      have hunion : sierpinskiVertexFinset (n + 1) = (S0 ∪ S1) ∪ S2 := by
        ext x
        simp only [sierpinskiVertexFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union, S0, S1, S2]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i
          · exact Or.inl (Or.inl hi)
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi
        · rintro ((h | h) | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
      have hcard_shift : ∀ i : Fin 3,
          ((sierpinskiVertexFinset n).image (fun v ↦ v + Pi.single i (2 ^ n))).card =
            (sierpinskiVertexFinset n).card := fun i ↦
        Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)
      have h0 : S0.card = (sierpinskiVertexFinset n).card := hcard_shift 0
      have h1 : S1.card = (sierpinskiVertexFinset n).card := hcard_shift 1
      have h2 : S2.card = (sierpinskiVertexFinset n).card := hcard_shift 2
      have h01 : (S0 ∩ S1).card = 1 := by
        rw [sierpinskiVertex_shift_inter_eq (by decide : (0 : Fin 3) ≠ 1), Finset.card_singleton]
      have h02 : (S0 ∩ S2).card = 1 := by
        rw [sierpinskiVertex_shift_inter_eq (by decide : (0 : Fin 3) ≠ 2), Finset.card_singleton]
      have h12 : (S1 ∩ S2).card = 1 := by
        rw [sierpinskiVertex_shift_inter_eq (by decide : (1 : Fin 3) ≠ 2), Finset.card_singleton]
      have h012 : ((S0 ∩ S2) ∩ (S1 ∩ S2)).card = 0 := by
        have hre : (S0 ∩ S2) ∩ (S1 ∩ S2) = (S0 ∩ S1) ∩ S2 := by ext x; simp
        rw [hre, sierpinskiVertex_triple_inter_empty n, Finset.card_empty]
      have h_u01_inter_2 : ((S0 ∪ S1) ∩ S2).card = 2 := by
        rw [Finset.union_inter_distrib_right]
        have := Finset.card_union_add_card_inter (S0 ∩ S2) (S1 ∩ S2); omega
      have h_u01 : (S0 ∪ S1).card + 1 = 2 * (sierpinskiVertexFinset n).card := by
        have := Finset.card_union_add_card_inter S0 S1; omega
      have h_all : ((S0 ∪ S1) ∪ S2).card + 2 = (S0 ∪ S1).card + S2.card := by
        have := Finset.card_union_add_card_inter (S0 ∪ S1) S2; omega
      have ih := two_mul_card_sierpinskiVertexFinset n
      have hpow : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
      rw [hunion]; omega

/-- Endpoints of any edge in `sierpinskiAdj n` belong to `sierpinskiVertexFinset n`. -/
theorem sierpinskiAdj_mem :
    ∀ {n : ℕ} {u v : Fin 3 → ℕ}, sierpinskiAdj n u v →
      u ∈ sierpinskiVertexFinset n ∧ v ∈ sierpinskiVertexFinset n
  | 0, _, _, h => ⟨h.1, h.2.1⟩
  | _ + 1, _, _, ⟨i, _, _, hadj, rfl, rfl⟩ =>
      let ⟨hu', hv'⟩ := sierpinskiAdj_mem hadj
      ⟨sierpinskiVertex_shift_mem i hu', sierpinskiVertex_shift_mem i hv'⟩

private lemma sierpinskiAdj_symm :
    ∀ {n : ℕ} {u v : Fin 3 → ℕ}, sierpinskiAdj n u v → sierpinskiAdj n v u
  | 0, _, _, h => ⟨h.2.1, h.1, h.2.2.symm⟩
  | _ + 1, _, _, ⟨i, u', v', hadj, hu, hv⟩ => ⟨i, v', u', sierpinskiAdj_symm hadj, hv, hu⟩

private lemma sierpinskiAdj_loopless :
    ∀ {n : ℕ} {u : Fin 3 → ℕ}, ¬ sierpinskiAdj n u u
  | 0, _, h => h.2.2 rfl
  | _ + 1, _, ⟨_, u', v', hadj, hu, hv⟩ => by
      have : u' = v' := add_right_cancel (hu.symm.trans hv)
      subst this; exact sierpinskiAdj_loopless hadj

/-- The $n$-th Sierpinski triangle (gasket) graph $\hat{S}_3^n$ as a `SimpleGraph`. -/
def sierpinskiGraph (n : ℕ) : SimpleGraph (SierpinskiVertex n) where
  Adj u v := sierpinskiAdj n u.1 v.1
  symm := ⟨by intro _ _ h; exact sierpinskiAdj_symm h⟩
  loopless := ⟨by intro _ h; exact sierpinskiAdj_loopless h⟩

@[simp, grind =]
theorem sierpinskiGraph_adj_iff (n : ℕ) (u v : SierpinskiVertex n) :
    (sierpinskiGraph n).Adj u v ↔ sierpinskiAdj n u.1 v.1 := Iff.rfl

/-- Decidability of adjacency in $\hat{S}_3^n$. -/
instance instDecidableRelSierpinskiAdj :
    ∀ n : ℕ, DecidableRel (sierpinskiAdj n)
  | 0 => fun u v ↦ by dsimp only [sierpinskiAdj]; infer_instance
  | n + 1 => fun u v ↦ by
      let _ : DecidableRel (sierpinskiAdj n) := instDecidableRelSierpinskiAdj n
      have hiff : sierpinskiAdj (n + 1) u v ↔
          ∃ i : Fin 3, ∃ u' ∈ sierpinskiVertexFinset n, ∃ v' ∈ sierpinskiVertexFinset n,
            sierpinskiAdj n u' v' ∧
              u = u' + Pi.single i (2 ^ n) ∧ v = v' + Pi.single i (2 ^ n) := by
        constructor
        · rintro ⟨i, u', v', hadj, hu, hv⟩
          exact ⟨i, u', (sierpinskiAdj_mem hadj).1, v', (sierpinskiAdj_mem hadj).2, hadj, hu, hv⟩
        · rintro ⟨i, u', _, v', _, hadj, hu, hv⟩
          exact ⟨i, u', v', hadj, hu, hv⟩
      exact decidable_of_iff' _ hiff

/-- Decidability of adjacency on `sierpinskiGraph n`. -/
instance instDecidableRelSierpinskiGraphAdj (n : ℕ) :
    DecidableRel (sierpinskiGraph n).Adj :=
  fun u v ↦ instDecidableRelSierpinskiAdj n u.1 v.1

/-- Shift embedding of $\hat{S}_3^n$ into copy $i \in \mathrm{Fin}\, 3$ of $\hat{S}_3^{n+1}$. -/
def sierpinskiGraphShiftEmbed (n : ℕ) (i : Fin 3) :
    sierpinskiGraph n ↪g sierpinskiGraph (n + 1) where
  toFun v := ⟨v.1 + Pi.single i (2 ^ n), by exact sierpinskiVertex_shift_mem i v.2⟩
  inj' u v h := by
    apply Subtype.ext; exact add_right_cancel (congrArg Subtype.val h)
  map_rel_iff' {u v} := by
    simp only [sierpinskiGraph_adj_iff]
    constructor
    · rintro ⟨j, u', v', hadj, hu, hv⟩
      by_cases hij : i = j
      · subst hij
        have hu' : u.1 = u' := add_right_cancel hu
        have hv' : v.1 = v' := add_right_cancel hv
        rwa [hu', hv']
      · obtain ⟨hu_corner, _⟩ :=
          sierpinskiVertex_shift_inter hij u.2 (sierpinskiAdj_mem hadj).1 hu
        obtain ⟨hv_corner, _⟩ :=
          sierpinskiVertex_shift_inter hij v.2 (sierpinskiAdj_mem hadj).2 hv
        have huv : u.1 = v.1 := hu_corner.trans hv_corner.symm
        have hv2 : u.1 + Pi.single i (2 ^ n) = v' + Pi.single j (2 ^ n) := by rwa [huv]
        have hu'v' : u' = v' := add_right_cancel (hu.symm.trans hv2)
        subst hu'v'; exact False.elim (sierpinskiAdj_loopless hadj)
    · intro hadj; exact ⟨i, u.1, v.1, hadj, rfl, rfl⟩

/-- Canonical graph embedding $\hat{S}_3^n \hookrightarrow \hat{S}_3^{n+1}$ sending
$v \mapsto v + 2^n e_0$. -/
def sierpinskiGraphEmbed (n : ℕ) : sierpinskiGraph n ↪g sierpinskiGraph (n + 1) :=
  sierpinskiGraphShiftEmbed n 0

@[simp, grind =]
theorem sierpinskiGraphEmbed_apply (n : ℕ) (v : SierpinskiVertex n) :
    (sierpinskiGraphEmbed n v).1 = v.1 + Pi.single 0 (2 ^ n) := rfl

private lemma sierpinskiGraphShift_edge_disjoint {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {u₁ v₁ u₂ v₂ : SierpinskiVertex n} (h₁ : (sierpinskiGraph n).Adj u₁ v₁) :
    s(sierpinskiGraphShiftEmbed n i u₁, sierpinskiGraphShiftEmbed n i v₁) ≠
      s(sierpinskiGraphShiftEmbed n j u₂, sierpinskiGraphShiftEmbed n j v₂) := by
  intro heq; rw [Sym2.eq_iff] at heq
  rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨hu, _⟩ := sierpinskiVertex_shift_inter hij u₁.2 u₂.2 (congrArg Subtype.val ha)
    obtain ⟨hv, _⟩ := sierpinskiVertex_shift_inter hij v₁.2 v₂.2 (congrArg Subtype.val hb)
    have : u₁ = v₁ := Subtype.ext (hu.trans hv.symm)
    subst this; exact (sierpinskiGraph n).loopless.irrefl u₁ h₁
  · obtain ⟨hu, _⟩ := sierpinskiVertex_shift_inter hij u₁.2 v₂.2 (congrArg Subtype.val ha)
    obtain ⟨hv, _⟩ := sierpinskiVertex_shift_inter hij v₁.2 u₂.2 (congrArg Subtype.val hb)
    have : u₁ = v₁ := Subtype.ext (hu.trans hv.symm)
    subst this; exact (sierpinskiGraph n).loopless.irrefl u₁ h₁

/-- Exact edge count of the $n$-th Sierpinski triangle graph $\hat{S}_3^n$:
$|E(\hat{S}_3^n)| = 3^{n+1}$. -/
theorem card_edges_sierpinskiGraph :
    ∀ n : ℕ, (sierpinskiGraph n).edgeFinset.card = 3 ^ (n + 1)
  | 0 => by
      have h3 : (sierpinskiGraph 0).edgeFinset =
          {s(sierpinskiCornerVertex 0 0, sierpinskiCornerVertex 0 1),
           s(sierpinskiCornerVertex 0 0, sierpinskiCornerVertex 0 2),
           s(sierpinskiCornerVertex 0 1, sierpinskiCornerVertex 0 2)} := by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, sierpinskiGraph_adj_iff,
          sierpinskiAdj, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Subtype.ext_iff,
          sierpinskiCornerVertex, sierpinskiCorner, pow_zero]
        have hu := u.2; have hv := v.2
        have hmem : ∀ i : Fin 3, (Pi.single i 1 : Fin 3 → ℕ) ∈ sierpinskiVertexFinset 0 :=
          fun i ↦ by fin_cases i <;> simp [sierpinskiVertexFinset]
        have h01 : (Pi.single 0 1 : Fin 3 → ℕ) ≠ Pi.single 1 1 := by decide
        have h02 : (Pi.single 0 1 : Fin 3 → ℕ) ≠ Pi.single 2 1 := by decide
        have h12 : (Pi.single 1 1 : Fin 3 → ℕ) ≠ Pi.single 2 1 := by decide
        simp only [sierpinskiVertexFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
          simp [hu, hv, h01, h02, h12, h01.symm, h02.symm, h12.symm, hmem 0, hmem 1, hmem 2]
      rw [h3]; decide
  | n + 1 => by
      let f : Fin 3 → Sym2 (SierpinskiVertex n) → Sym2 (SierpinskiVertex (n + 1)) :=
        fun i ↦ Sym2.map (sierpinskiGraphShiftEmbed n i)
      have hunion : (sierpinskiGraph (n + 1)).edgeFinset =
          (Finset.univ : Finset (Fin 3)).biUnion
            (fun i ↦ (sierpinskiGraph n).edgeFinset.image (f i)) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, sierpinskiGraph_adj_iff,
            Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨i, u', v', hadj, hu, hv⟩
            have hu' := (sierpinskiAdj_mem hadj).1
            have hv' := (sierpinskiAdj_mem hadj).2
            refine ⟨i, s(⟨u', hu'⟩, ⟨v', hv'⟩), hadj, ?_⟩
            change s(sierpinskiGraphShiftEmbed n i ⟨u', hu'⟩,
              sierpinskiGraphShiftEmbed n i ⟨v', hv'⟩) = s(u, v)
            congr 1
            · exact Subtype.ext hu.symm
            · exact Subtype.ext hv.symm
          · rintro ⟨i, e', he', heq⟩
            induction e' using Sym2.ind with
            | _ u' v' =>
              change s(sierpinskiGraphShiftEmbed n i u', sierpinskiGraphShiftEmbed n i v') =
                s(u, v) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact ⟨i, u'.1, v'.1, he', (congrArg Subtype.val hu).symm,
                  (congrArg Subtype.val hv).symm⟩
              · exact ⟨i, v'.1, u'.1, sierpinskiAdj_symm he', (congrArg Subtype.val hv).symm,
                  (congrArg Subtype.val hu).symm⟩
      rw [hunion, Finset.card_biUnion]
      · have hcard : ∀ i : Fin 3,
            ((sierpinskiGraph n).edgeFinset.image (f i)).card = 3 ^ (n + 1) := by
          intro i
          rw [Finset.card_image_of_injective _
            (Sym2.map.injective (sierpinskiGraphShiftEmbed n i).injective)]
          exact card_edges_sierpinskiGraph n
        simp [hcard, pow_succ, mul_comm]
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset] at he1 he2
        rcases he1 with ⟨e₁, he₁, rfl⟩
        rcases he2 with ⟨e₂, he₂, heq⟩
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            exact sierpinskiGraphShift_edge_disjoint hij he₁ heq.symm

private lemma sierpinskiShift_corner_self (n : ℕ) (i : Fin 3) :
    sierpinskiGraphShiftEmbed n i (sierpinskiCornerVertex n i) =
      sierpinskiCornerVertex (n + 1) i := by
  apply Subtype.ext; ext j
  change (Pi.single i (2 ^ n) + Pi.single i (2 ^ n) : Fin 3 → ℕ) j =
    (Pi.single i (2 ^ (n + 1)) : Fin 3 → ℕ) j
  simp only [Pi.add_apply]
  by_cases hj : j = i
  · subst hj; simp [pow_succ, mul_two]
  · simp [Pi.single_eq_of_ne hj]

private lemma sierpinskiShift_corner_comm (n : ℕ) (i j : Fin 3) :
    sierpinskiGraphShiftEmbed n i (sierpinskiCornerVertex n j) =
      sierpinskiGraphShiftEmbed n j (sierpinskiCornerVertex n i) := by
  apply Subtype.ext
  change (Pi.single j (2 ^ n) : Fin 3 → ℕ) + Pi.single i (2 ^ n) =
    Pi.single i (2 ^ n) + Pi.single j (2 ^ n)
  exact add_comm _ _

/-- Connectivity of every Sierpinski triangle graph $\hat{S}_3^n$. -/
theorem sierpinskiGraph_connected : ∀ n : ℕ, (sierpinskiGraph n).Connected
  | 0 => ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable ⟨u.2, v.2, fun h ↦ huv (Subtype.ext h)⟩⟩
  | n + 1 => by
      have ih := sierpinskiGraph_connected n
      have hcopy : ∀ (i : Fin 3) (u v : SierpinskiVertex n),
          (sierpinskiGraph (n + 1)).Reachable
            (sierpinskiGraphShiftEmbed n i u) (sierpinskiGraphShiftEmbed n i v) := fun i u v ↦
        (ih u v).map (sierpinskiGraphShiftEmbed n i).toHom
      have hto0 : ∀ (u : SierpinskiVertex (n + 1)),
          (sierpinskiGraph (n + 1)).Reachable u (sierpinskiCornerVertex (n + 1) 0) := by
        intro u; have hu := u.2
        simp only [sierpinskiVertexFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image] at hu
        rcases hu with ⟨i, w, hw, hweq⟩
        rw [show u = sierpinskiGraphShiftEmbed n i ⟨w, hw⟩ from Subtype.ext hweq.symm]
        have hstep1 := hcopy i ⟨w, hw⟩ (sierpinskiCornerVertex n 0)
        rw [sierpinskiShift_corner_comm n i 0] at hstep1
        have hstep2 := hcopy 0 (sierpinskiCornerVertex n i) (sierpinskiCornerVertex n 0)
        rw [sierpinskiShift_corner_self n 0] at hstep2
        exact hstep1.trans hstep2
      exact ⟨fun u v ↦ (hto0 u).trans (hto0 v).symm⟩

private lemma sierpinskiAdj_coord_diff :
    ∀ {n : ℕ} {u v : Fin 3 → ℕ}, sierpinskiAdj n u v →
      ∀ i : Fin 3, u i ≤ v i + 1 ∧ v i ≤ u i + 1
  | 0, u, v, h, i => by
      have hu := sierpinskiVertex_coord_le h.1 i
      have hv := sierpinskiVertex_coord_le h.2.1 i
      simp only [pow_zero] at hu hv; omega
  | _ + 1, _, _, ⟨_, _, _, hadj, rfl, rfl⟩, i => by
      have ih := sierpinskiAdj_coord_diff hadj i
      simp only [Pi.add_apply]; omega

private lemma sierpinskiWalk_coord_le {n : ℕ} {u v : SierpinskiVertex n}
    (p : (sierpinskiGraph n).Walk u v) (i : Fin 3) :
    u.1 i ≤ v.1 i + p.length := by
  induction p with
  | nil => simp
  | @cons _ _ _ hab _ ih =>
      have hstep := (sierpinskiAdj_coord_diff hab i).1
      simp only [SimpleGraph.Walk.length_cons]; omega

private lemma sierpinskiGraph_dist_corners_le :
    ∀ (n : ℕ) {i j : Fin 3}, i ≠ j →
      (sierpinskiGraph n).dist (sierpinskiCornerVertex n i) (sierpinskiCornerVertex n j) ≤ 2 ^ n
  | 0, i, j, hij => by
      have hadj : (sierpinskiGraph 0).Adj (sierpinskiCornerVertex 0 i)
          (sierpinskiCornerVertex 0 j) := by
        refine ⟨corner_mem_sierpinskiVertexFinset 0 i, corner_mem_sierpinskiVertexFinset 0 j, ?_⟩
        intro heq
        have h : (Pi.single i 1 : Fin 3 → ℕ) i = (Pi.single j 1 : Fin 3 → ℕ) i := congr_fun heq i
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h
        omega
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
  | n + 1, i, j, hij => by
      obtain ⟨p, hp⟩ := (sierpinskiGraph_connected n).exists_walk_length_eq_dist
        (sierpinskiCornerVertex n i) (sierpinskiCornerVertex n j)
      have hp_le : p.length ≤ 2 ^ n := hp ▸ sierpinskiGraph_dist_corners_le n hij
      let p1 := p.map (sierpinskiGraphShiftEmbed n i).toHom
      let p2 := p.map (sierpinskiGraphShiftEmbed n j).toHom
      let q : (sierpinskiGraph (n + 1)).Walk
          (sierpinskiCornerVertex (n + 1) i) (sierpinskiCornerVertex (n + 1) j) :=
        (p1.copy (sierpinskiShift_corner_self n i) (sierpinskiShift_corner_comm n i j)).append
          (p2.copy rfl (sierpinskiShift_corner_self n j))
      have hq_len : q.length = p.length + p.length := by simp [q, p1, p2]
      calc (sierpinskiGraph (n + 1)).dist
              (sierpinskiCornerVertex (n + 1) i) (sierpinskiCornerVertex (n + 1) j)
          ≤ q.length := SimpleGraph.dist_le q
        _ = p.length + p.length := hq_len
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hp_le hp_le
        _ = 2 ^ (n + 1) := by ring

/-- Exact corner-to-corner graph distance in the $n$-th Sierpinski triangle graph $\hat{S}_3^n$:
for any two distinct corners $i \ne j$, $\mathrm{dist}(c_i, c_j) = 2^n$. -/
theorem sierpinskiGraph_dist_corners (n : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (sierpinskiGraph n).dist (sierpinskiCornerVertex n i) (sierpinskiCornerVertex n j) = 2 ^ n := by
  apply le_antisymm (sierpinskiGraph_dist_corners_le n hij)
  obtain ⟨p, hp⟩ := (sierpinskiGraph_connected n).exists_walk_length_eq_dist
    (sierpinskiCornerVertex n i) (sierpinskiCornerVertex n j)
  have hcoord := sierpinskiWalk_coord_le p i
  simp only [sierpinskiCornerVertex, sierpinskiCorner, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, zero_add] at hcoord
  rwa [← hp]

/-! ### 2. Empirical Two-Exponential Scaling Law and Critical Threshold (Section 7.2) -/

/-- Two-exponential empirical scaling law
$S(n) = \varepsilon_1 e^{(n_1 - n)/a_1} + \varepsilon_2 e^{(n_2 - n)/a_2}$ for curvature
statistics on $\hat{S}_3^n$. -/
noncomputable def sierpinskiEmpiricalLaw (ε₁ n₁ a₁ ε₂ n₂ a₂ : ℝ) (n : ℕ) : ℝ :=
  ε₁ * Real.exp ((n₁ - (n : ℝ)) / a₁) + ε₂ * Real.exp ((n₂ - (n : ℝ)) / a₂)

/-- Definitional unfolding of `sierpinskiEmpiricalLaw`. -/
theorem sierpinskiEmpiricalLaw_def (ε₁ n₁ a₁ ε₂ n₂ a₂ : ℝ) (n : ℕ) :
    sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n =
      ε₁ * Real.exp ((n₁ - (n : ℝ)) / a₁) + ε₂ * Real.exp ((n₂ - (n : ℝ)) / a₂) := rfl

private lemma zpow_neg_two_pow_eq_exp {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    (ℓ ^ n) ^ (-2 : ℤ) = Real.exp ((-2 * Real.log ℓ) * (n : ℝ)) := by
  rw [zpow_neg, zpow_two, ← mul_pow, ← inv_pow]
  have hbase : (ℓ * ℓ)⁻¹ = Real.exp (-2 * Real.log ℓ) := by
    rw [show (-2 : ℝ) * Real.log ℓ = -(Real.log ℓ + Real.log ℓ) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log hℓ]
  rw [hbase, ← Real.exp_nat_mul]; congr 1; ring

private lemma tendsto_exp_neg_const_mul_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.exp (-r * (n : ℝ))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_natCast_atTop_atTop)

private lemma scaled_exp_term {ℓ ε m a : ℝ} (hℓ : 0 < ℓ) (ha : a ≠ 0) (n : ℕ) :
    (ℓ ^ n) ^ (-2 : ℤ) * (ε * Real.exp ((m - (n : ℝ)) / a)) =
      (ε * Real.exp (m / a)) * Real.exp (-(2 * Real.log ℓ + 1 / a) * (n : ℝ)) := by
  rw [zpow_neg_two_pow_eq_exp hℓ, mul_left_comm, ← Real.exp_add, mul_assoc ε, ← Real.exp_add]
  congr 2; field_simp [ha]; ring

/-- Critical edge-length scaling $\ell = e^{-1/(2 a_1)}$: for $0 < a_2 < a_1$, the rescaled
empirical law $(\ell^n)^{-2} S(n)$ converges to the finite limit $\varepsilon_1 e^{n_1 / a_1}$. -/
theorem tendsto_sierpinskiEmpiricalLaw_critical {ε₁ n₁ a₁ ε₂ n₂ a₂ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ < a₁) :
    let ℓ := Real.exp (-1 / (2 * a₁))
    Tendsto (fun n : ℕ ↦ (ℓ ^ n) ^ (-2 : ℤ) * sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n)
      atTop (nhds (ε₁ * Real.exp (n₁ / a₁))) := by
  intro ℓ
  have ha₁ : 0 < a₁ := ha₂.trans ha
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hlog : Real.log ℓ = -1 / (2 * a₁) := Real.log_exp _
  have hrew : ∀ n : ℕ,
      (ℓ ^ n) ^ (-2 : ℤ) * sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n =
        ε₁ * Real.exp (n₁ / a₁) +
          (ε₂ * Real.exp (n₂ / a₂)) * Real.exp (-(1 / a₂ - 1 / a₁) * (n : ℝ)) := by
    intro n
    rw [sierpinskiEmpiricalLaw_def, mul_add, scaled_exp_term hℓ ha₁.ne',
      scaled_exp_term hℓ ha₂.ne', hlog]
    have h0 : -(2 * (-1 / (2 * a₁)) + 1 / a₁) * (n : ℝ) = 0 := by field_simp [ha₁.ne']; ring
    have h2 : -(2 * (-1 / (2 * a₁)) + 1 / a₂) * (n : ℝ) = -(1 / a₂ - 1 / a₁) * (n : ℝ) := by
      field_simp [ha₁.ne', ha₂.ne']; ring
    rw [h0, h2, Real.exp_zero, mul_one]
  simp_rw [hrew]
  have hrate : 0 < 1 / a₂ - 1 / a₁ := sub_pos.mpr (one_div_lt_one_div_of_lt ha₂ ha)
  simpa using tendsto_const_nhds.add
    ((tendsto_exp_neg_const_mul_nat hrate).const_mul (ε₂ * Real.exp (n₂ / a₂)))

/-- Subcritical edge-length scaling $\ell > e^{-1/(2 a_1)}$: for $0 < a_2 < a_1$, the rescaled
empirical law $(\ell^n)^{-2} S(n)$ converges to $0$. -/
theorem tendsto_sierpinskiEmpiricalLaw_subcritical {ε₁ n₁ a₁ ε₂ n₂ a₂ ℓ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hℓ : Real.exp (-1 / (2 * a₁)) < ℓ) :
    Tendsto (fun n : ℕ ↦ (ℓ ^ n) ^ (-2 : ℤ) * sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n)
      atTop (nhds 0) := by
  have ha₁ : 0 < a₁ := ha₂.trans ha
  have hℓpos : 0 < ℓ := (Real.exp_pos _).trans hℓ
  have hlog : -1 / (2 * a₁) < Real.log ℓ := by
    rw [← Real.log_exp (-1 / (2 * a₁))]; exact Real.log_lt_log (Real.exp_pos _) hℓ
  have hr1 : 0 < 2 * Real.log ℓ + 1 / a₁ := by
    have hmul := mul_lt_mul_of_pos_left hlog (by norm_num : (0 : ℝ) < 2)
    have heq : 2 * (-1 / (2 * a₁)) = -(1 / a₁) := by field_simp [ha₁.ne']
    linarith
  have hr2 : 0 < 2 * Real.log ℓ + 1 / a₂ := by linarith [one_div_lt_one_div_of_lt ha₂ ha]
  have hrew : ∀ n : ℕ,
      (ℓ ^ n) ^ (-2 : ℤ) * sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n =
        (ε₁ * Real.exp (n₁ / a₁)) * Real.exp (-(2 * Real.log ℓ + 1 / a₁) * (n : ℝ)) +
          (ε₂ * Real.exp (n₂ / a₂)) * Real.exp (-(2 * Real.log ℓ + 1 / a₂) * (n : ℝ)) := by
    intro n
    rw [sierpinskiEmpiricalLaw_def, mul_add, scaled_exp_term hℓpos ha₁.ne',
      scaled_exp_term hℓpos ha₂.ne']
  simp_rw [hrew]
  simpa using ((tendsto_exp_neg_const_mul_nat hr1).const_mul (ε₁ * Real.exp (n₁ / a₁))).add
    ((tendsto_exp_neg_const_mul_nat hr2).const_mul (ε₂ * Real.exp (n₂ / a₂)))

/-- Supercritical edge-length scaling $0 < \ell < e^{-1/(2 a_1)}$: for $0 < a_2 < a_1$ and
$\varepsilon_1 \ne 0$, the magnitude $|(\ell^n)^{-2} S(n)|$ diverges to $+\infty$. -/
theorem tendsto_sierpinskiEmpiricalLaw_supercritical {ε₁ n₁ a₁ ε₂ n₂ a₂ ℓ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hℓpos : 0 < ℓ) (hℓ : ℓ < Real.exp (-1 / (2 * a₁)))
    (hε₁ : ε₁ ≠ 0) :
    Tendsto (fun n : ℕ ↦ |(ℓ ^ n) ^ (-2 : ℤ) * sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n|)
      atTop atTop := by
  have ha₁ : 0 < a₁ := ha₂.trans ha
  set ℓc := Real.exp (-1 / (2 * a₁))
  have hℓc_pos : 0 < ℓc := Real.exp_pos _
  have hratio : 1 < ℓc / ℓ := (one_lt_div hℓpos).mpr hℓ
  have hbase : 1 < (ℓc / ℓ) ^ 2 := by nlinarith
  have hcrit := tendsto_sierpinskiEmpiricalLaw_critical (ε₁ := ε₁) (n₁ := n₁) (ε₂ := ε₂)
    (n₂ := n₂) ha₂ ha
  have hlim_pos : 0 < |ε₁ * Real.exp (n₁ / a₁)| :=
    abs_pos.mpr (mul_ne_zero hε₁ (Real.exp_pos _).ne')
  have hprod : Tendsto
      (fun n : ℕ ↦ ((ℓc / ℓ) ^ 2) ^ n *
        |(ℓc ^ n) ^ (-2 : ℤ) * sierpinskiEmpiricalLaw ε₁ n₁ a₁ ε₂ n₂ a₂ n|)
      atTop atTop :=
    Tendsto.atTop_mul_pos hlim_pos (tendsto_pow_atTop_atTop_of_one_lt hbase) hcrit.abs
  refine hprod.congr fun n ↦ ?_
  have hnn : 0 ≤ ((ℓc / ℓ) ^ 2) ^ n := by positivity
  rw [← abs_of_nonneg hnn, ← abs_mul, ← mul_assoc]
  congr 2
  rw [zpow_neg, zpow_neg, zpow_two, zpow_two, div_pow, div_pow, ← pow_mul, ← pow_mul,
    show 2 * n = n + n by omega, pow_add, pow_add]
  field_simp [hℓpos.ne', hℓc_pos.ne']

/-- Geometric fractal-limit condition for the critical scale $\ell = e^{-1/(2 a_1)}$:
for $0 < a_1$, $1/2 < e^{-1/(2 a_1)} < 1$ holds if and only if $1 / (2 \ln 2) < a_1$. -/
theorem exp_neg_inv_two_mul_mem_Ioo_iff {a₁ : ℝ} (ha₁ : 0 < a₁) :
    (1 / 2 < Real.exp (-1 / (2 * a₁)) ∧ Real.exp (-1 / (2 * a₁)) < 1) ↔
      1 / (2 * Real.log 2) < a₁ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt1 : Real.exp (-1 / (2 * a₁)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  constructor
  · rintro ⟨hl, _⟩
    have h1 : Real.log (1 / 2) < -1 / (2 * a₁) := by
      rw [← Real.log_exp (-1 / (2 * a₁))]; exact Real.log_lt_log (by norm_num) hl
    rw [one_div, Real.log_inv, neg_div] at h1
    have h2 : 1 / (2 * a₁) < Real.log 2 := by linarith
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a₁)] at h2
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * Real.log 2)]; linarith
  · intro ha
    refine ⟨?_, hlt1⟩
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * Real.log 2)] at ha
    have h1 : 1 / (2 * a₁) < Real.log 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a₁)]; linarith
    have h2 : Real.log (1 / 2) < -1 / (2 * a₁) := by rw [one_div, Real.log_inv, neg_div]; linarith
    calc (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (-1 / (2 * a₁)) := Real.exp_lt_exp.mpr h2

/-- Numerical bound for the critical scaling threshold:
$0.721 < 1 / (2 \ln 2) < 0.722$. -/
theorem critical_threshold_bounds :
    (0.721 : ℝ) < 1 / (2 * Real.log 2) ∧ 1 / (2 * Real.log 2) < 0.722 := by
  have hlo := Real.log_two_gt_d9; have hhi := Real.log_two_lt_d9
  have hpos : 0 < 2 * Real.log 2 := by linarith
  exact ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩


end Papers.arxiv_2212_04406

end
