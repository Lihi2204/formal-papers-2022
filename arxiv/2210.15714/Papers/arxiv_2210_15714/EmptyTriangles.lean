module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.RepresentationExpansion

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empty Triangles, Weight Ratios, and Core Selection in the Representation Complex

Formalizes Appendix A.2 (`subsec:on-k-1-empty-triangles`), the combinatorial edge-weight and
canonical-core lemmas of Appendix A.3 (`edges-in-k-and-k-1`, `choice-of-cores`), and the
empty-triangle perturbation lemmas of Appendix A.4 (`empty-to-full-lemma`,
`cost-of-fixing-to-co-cycle`) of Gotlib and Kaufman,
*List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `IsEmptyTriangle`: predicate characterizing `(k' + 1)`-dimensional empty triangles `{u, v, w}`
  whose pairwise intersections form a triangle in `R̂^{k'}(K)`.
* `emptyTriangleError`: weighted norm `ε_△^k(f)` of `(k - 1)`-empty triangles where `f` fails
  the triangle holonomy check (`main.tex:2498`, `main.tex:2546`).

## Main results

* `isEmptyTriangle_symmDiff`: construction of empty triangles from `A ∈ powersetCard k' (u ∩ v)`
  (`finding-the-empty-triangles`, `main.tex:2302`).
* `eq_symmDiff_union_of_isEmptyTriangle`: complete characterization of empty triangles
  (`structure-of-an-empty-triangle`, `main.tex:2325`).
* `card_supportedEmptyTriangles`: every edge of `R̂^{k'+1}(K)` supports exactly `k' + 1` empty
  triangles (`supported-empty-triangles`, `main.tex:2347`).
* `weight_edge_div_emptyTriangle` and `sum_weight_supportedEmptyTriangles`: exact weight ratios
  `k / 3` (`main.tex:2354`) and `1 / 3` (`triangles-affected-by-change`, `main.tex:2374`).
* `sum_weight_edges_with_core_eq`: exact edge-weight identity between `R̂^{k'}(K)` and
  `R̂^{k'+1}(K)` (`edges-in-k-and-k-1`, `main.tex:2402`).
* `exists_canonicalCores_le`: existence of canonical cores bounding incident `R̂^{k'}(K)` error by
  `(2 / (k + 1)) * dist(f̌, φ)` (`choice-of-cores`, `main.tex:2430`).
* `emptyTriangleError_le_add_three_mul_dist`: empty-triangle error increases by at most
  `3 * dist(f, g)` (`empty-to-full-lemma`, `cost-of-fixing-to-co-cycle`, `main.tex:2523-2552`).
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

/-! ### Empty Triangles in `R̂^{k' + 1}(K)` (Appendix A.2) -/

/-- A triple `(u, v, w)` of `k`-faces (`k = k' + 1`) forms a `k'`-empty triangle in `R̂^{k' + 1}(K)`
if `{u, v}`, `{v, w}`, `{w, u}` are edges of `R̂^{k' + 1}(K)` and `{u ∩ v, v ∩ w, w ∩ u}` is a
triangle (`2`-face) of `R̂^{k'}(K)` (Definition in Appendix A, `main.tex:2300-2345`). -/
def IsEmptyTriangle [DecidableEq V] (K : PureComplex V d) {k' : ℕ} (hk : k' + 1 ≤ d)
    (u v w : Finset V) : Prop :=
  (repComplex K (k' + 1) hk).toTwoComplex.Adj u v ∧
  (repComplex K (k' + 1) hk).toTwoComplex.Adj v w ∧
  (repComplex K (k' + 1) hk).toTwoComplex.Adj w u ∧
  ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) ∈ (repComplex K k' (by omega)).facesOfDim 2

/-- Unfolding characterization of `IsEmptyTriangle`. -/
theorem isEmptyTriangle_iff [DecidableEq V] (K : PureComplex V d) {k' : ℕ} (hk : k' + 1 ≤ d)
    {u v w : Finset V} :
    IsEmptyTriangle K hk u v w ↔
      (repComplex K (k' + 1) hk).toTwoComplex.Adj u v ∧
      (repComplex K (k' + 1) hk).toTwoComplex.Adj v w ∧
      (repComplex K (k' + 1) hk).toTwoComplex.Adj w u ∧
      ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) ∈ (repComplex K k' (by omega)).facesOfDim 2 :=
  by rfl

/-- Helper: given a triangle `t = {a, b, c} ∈ R̂^{k'}(K)(2)` (`a, b, c` distinct), the pairwise
unions `u = a ∪ b`, `v = b ∪ c`, `w = c ∪ a` satisfy `u ∩ v = b`, `v ∩ w = c`, `w ∩ u = a`,
`u ∪ v = v ∪ w = w ∪ u = a ∪ b ∪ c`, and form an empty triangle in `R̂^{k' + 1}(K)`. -/
theorem isEmptyTriangle_of_lowerTriangle [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {a b c : Finset V}
    (ht : ({a, b, c} : Finset (Finset V)) ∈ (repComplex K k' (by omega)).facesOfDim 2)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (a ∪ b) ∩ (b ∪ c) = b ∧
    (b ∪ c) ∩ (c ∪ a) = c ∧
    (c ∪ a) ∩ (a ∪ b) = a ∧
    (a ∪ b) ∪ (b ∪ c) = a ∪ b ∪ c ∧
    IsEmptyTriangle K hk (a ∪ b) (b ∪ c) (c ∪ a) := by
  obtain ⟨_, hverts, hrep, hcore_card⟩ :=
    (mem_repComplex_facesOfDim_of_pos K (by omega : k' ≤ d) (by omega : 1 ≤ 2)).mp ht
  have ha : a ∈ K.facesOfDim k' := hverts a (by simp)
  have hb : b ∈ K.facesOfDim k' := hverts b (by simp)
  have hc : c ∈ K.facesOfDim k' := hverts c (by simp)
  have hcard : ∀ x ∈ ({a, b, c} : Finset (Finset V)), x.card = k' + 1 :=
    fun x hx => ((K.mem_facesOfDim k').mp (hverts x hx)).2
  have hrep_eq : repUnion ({a, b, c} : Finset (Finset V)) = a ∪ b ∪ c := by
    ext x; simp [mem_repUnion]
  rw [hrep_eq] at hrep
  have hrepK : a ∪ b ∪ c ∈ K.toComplex := ((K.mem_facesOfDim (k' + 2)).mp hrep).1
  have hrepcard : (a ∪ b ∪ c).card = k' + 3 := ((K.mem_facesOfDim (k' + 2)).mp hrep).2
  have hcore_ab : a ∩ b = faceCore {a, b, c} :=
    inter_eq_faceCore_of_card hcard hcore_card (by simp) (by simp) hab
  have hcore_bc : b ∩ c = faceCore {a, b, c} :=
    inter_eq_faceCore_of_card hcard hcore_card (by simp) (by simp) hbc
  have hcore_ca : c ∩ a = faceCore {a, b, c} :=
    inter_eq_faceCore_of_card hcard hcore_card (by simp) (by simp) hca
  have hac_sub_b : a ∩ c ⊆ b := by
    rw [inter_comm, hcore_ca]
    exact faceCore_subset_of_mem (by simp)
  have hab_sub_c : a ∩ b ⊆ c := by
    rw [hcore_ab]
    exact faceCore_subset_of_mem (by simp)
  have hbc_sub_a : b ∩ c ⊆ a := by
    rw [hcore_bc]
    exact faceCore_subset_of_mem (by simp)
  have h1 : (a ∪ b) ∩ (b ∪ c) = b := by
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hxa | hxb, hxb' | hxc⟩
      · exact hxb'
      · exact hac_sub_b (mem_inter.mpr ⟨hxa, hxc⟩)
      · exact hxb
      · exact hxb
    · intro hxb; exact ⟨Or.inr hxb, Or.inl hxb⟩
  have h2 : (b ∪ c) ∩ (c ∪ a) = c := by
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hxb | hxc, hxc' | hxa⟩
      · exact hxc'
      · exact hab_sub_c (mem_inter.mpr ⟨hxa, hxb⟩)
      · exact hxc
      · exact hxc
    · intro hxc; exact ⟨Or.inr hxc, Or.inl hxc⟩
  have h3 : (c ∪ a) ∩ (a ∪ b) = a := by
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hxc | hxa, hxa' | hxb⟩
      · exact hxa'
      · exact hbc_sub_a (mem_inter.mpr ⟨hxb, hxc⟩)
      · exact hxa
      · exact hxa
    · intro hxa; exact ⟨Or.inr hxa, Or.inl hxa⟩
  have hcard_ab : (a ∪ b).card = k' + 2 := by
    have := Finset.card_union_add_card_inter a b
    have ha' := ((K.mem_facesOfDim k').mp ha).2
    have hb' := ((K.mem_facesOfDim k').mp hb).2
    rw [hcore_ab, hcore_card] at this
    omega
  have hcard_bc : (b ∪ c).card = k' + 2 := by
    have := Finset.card_union_add_card_inter b c
    have hb' := ((K.mem_facesOfDim k').mp hb).2
    have hc' := ((K.mem_facesOfDim k').mp hc).2
    rw [hcore_bc, hcore_card] at this
    omega
  have hcard_ca : (c ∪ a).card = k' + 2 := by
    have := Finset.card_union_add_card_inter c a
    have hc' := ((K.mem_facesOfDim k').mp hc).2
    have ha' := ((K.mem_facesOfDim k').mp ha).2
    rw [hcore_ca, hcore_card] at this
    omega
  have hab_dim : a ∪ b ∈ K.facesOfDim (k' + 1) :=
    (K.mem_facesOfDim (k' + 1)).mpr
      ⟨(K.toComplex.isRelLowerSet_faces hrepK).2 subset_union_left (Finset.card_pos.mp (by omega)),
        hcard_ab⟩
  have hbc_dim : b ∪ c ∈ K.facesOfDim (k' + 1) :=
    (K.mem_facesOfDim (k' + 1)).mpr
      ⟨(K.toComplex.isRelLowerSet_faces hrepK).2
        (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
        (Finset.card_pos.mp (by omega)), hcard_bc⟩
  have hca_dim : c ∪ a ∈ K.facesOfDim (k' + 1) :=
    (K.mem_facesOfDim (k' + 1)).mpr
      ⟨(K.toComplex.isRelLowerSet_faces hrepK).2
        (union_subset subset_union_right (subset_union_left.trans subset_union_left))
        (Finset.card_pos.mp (by omega)), hcard_ca⟩
  have hu1 : (a ∪ b) ∪ (b ∪ c) = a ∪ b ∪ c := by ext x; simp
  have hu2 : (b ∪ c) ∪ (c ∪ a) = a ∪ b ∪ c := by ext x; simp [or_left_comm, or_comm]
  have hu3 : (c ∪ a) ∪ (a ∪ b) = a ∪ b ∪ c := by ext x; simp [or_assoc, or_comm]
  have hne1 : a ∪ b ≠ b ∪ c := by
    intro heq
    have : (a ∪ b) ∩ (b ∪ c) = a ∪ b := by rw [heq, inter_self]
    rw [h1] at this
    have hc1 := congrArg Finset.card this
    have := ((K.mem_facesOfDim k').mp hb).2
    omega
  have hne2 : b ∪ c ≠ c ∪ a := by
    intro heq
    have : (b ∪ c) ∩ (c ∪ a) = b ∪ c := by rw [heq, inter_self]
    rw [h2] at this
    have hc1 := congrArg Finset.card this
    have := ((K.mem_facesOfDim k').mp hc).2
    omega
  have hne3 : c ∪ a ≠ a ∪ b := by
    intro heq
    have : (c ∪ a) ∩ (a ∪ b) = c ∪ a := by rw [heq, inter_self]
    rw [h3] at this
    have hc1 := congrArg Finset.card this
    have := ((K.mem_facesOfDim k').mp ha).2
    omega
  have htri_eq : ({b, c, a} : Finset (Finset V)) = {a, b, c} := by
    ext x; simp [or_comm, or_left_comm]
  refine ⟨h1, h2, h3, hu1, ?_, ?_, ?_, ?_⟩
  · exact (repComplex_adj_iff K hk).mpr
      ⟨hne1, hab_dim, hbc_dim, hu1 ▸ hrep, by rw [h1]; exact ((K.mem_facesOfDim k').mp hb).2⟩
  · exact (repComplex_adj_iff K hk).mpr
      ⟨hne2, hbc_dim, hca_dim, hu2 ▸ hrep, by rw [h2]; exact ((K.mem_facesOfDim k').mp hc).2⟩
  · exact (repComplex_adj_iff K hk).mpr
      ⟨hne3, hca_dim, hab_dim, hu3 ▸ hrep, by rw [h3]; exact ((K.mem_facesOfDim k').mp ha).2⟩
  · rwa [h1, h2, h3, htri_eq]

/-- Lemma `finding-the-empty-triangles` (Appendix A.2, `main.tex:2302-2324`):
for every edge `(u, v)` of `R̂^{k' + 1}(K)` and every `A ∈ powersetCard k' (u ∩ v)`,
`w := symmDiff u v ∪ A` forms a `k'`-empty triangle with `u` and `v`. -/
theorem isEmptyTriangle_symmDiff [DecidableEq V] (K : PureComplex V d) {k' : ℕ} (hk : k' + 1 ≤ d)
    {u v A : Finset V} (huv : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v)
    (hA : A ∈ (u ∩ v).powersetCard k') :
    IsEmptyTriangle K hk u v (symmDiff u v ∪ A) ∧
      u ∩ v ∩ (symmDiff u v ∪ A) = A ∧
      u ∪ v ∪ (symmDiff u v ∪ A) = u ∪ v := by
  obtain ⟨hne, hu, hv, huv_dim, hinter_card⟩ := (repComplex_adj_iff K hk).mp huv
  obtain ⟨hA_sub, hA_card⟩ := mem_powersetCard.mp hA
  have hu_card : u.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hu).2
  have hv_card : v.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hv).2
  have huv_K : u ∪ v ∈ K.toComplex := ((K.mem_facesOfDim (k' + 2)).mp huv_dim).1
  have huv_card : (u ∪ v).card = k' + 3 := ((K.mem_facesOfDim (k' + 2)).mp huv_dim).2
  have hsd_u : (u \ v).card = 1 := by
    have := card_sdiff_add_card_inter u v
    omega
  have hsd_v : (v \ u).card = 1 := by
    have := card_sdiff_add_card_inter v u
    rw [inter_comm] at this
    omega
  set w := symmDiff u v ∪ A
  have huw : u ∩ w = (u \ v) ∪ A := by
    ext x
    simp only [w, mem_inter, mem_union, mem_symmDiff, mem_sdiff]
    constructor
    · rintro ⟨hxu, (⟨_, hxv⟩ | ⟨_, hxu'⟩) | hxA⟩
      · exact Or.inl ⟨hxu, hxv⟩
      · exact absurd hxu hxu'
      · exact Or.inr hxA
    · rintro (⟨hxu, hxv⟩ | hxA)
      · exact ⟨hxu, Or.inl (Or.inl ⟨hxu, hxv⟩)⟩
      · exact ⟨(mem_inter.mp (hA_sub hxA)).1, Or.inr hxA⟩
  have hvw : v ∩ w = (v \ u) ∪ A := by
    ext x
    simp only [w, mem_inter, mem_union, mem_symmDiff, mem_sdiff]
    constructor
    · rintro ⟨hxv, (⟨_, hxv'⟩ | ⟨_, hxu⟩) | hxA⟩
      · exact absurd hxv hxv'
      · exact Or.inl ⟨hxv, hxu⟩
      · exact Or.inr hxA
    · rintro (⟨hxv, hxu⟩ | hxA)
      · exact ⟨hxv, Or.inl (Or.inr ⟨hxv, hxu⟩)⟩
      · exact ⟨(mem_inter.mp (hA_sub hxA)).2, Or.inr hxA⟩
  have huvw_inter : u ∩ v ∩ w = A := by
    ext x
    simp only [w, mem_inter, mem_union, mem_symmDiff]
    constructor
    · rintro ⟨⟨hxu, hxv⟩, (⟨_, hxv'⟩ | ⟨_, hxu'⟩) | hxA⟩
      · exact absurd hxv hxv'
      · exact absurd hxu hxu'
      · exact hxA
    · intro hxA
      exact ⟨mem_inter.mp (hA_sub hxA), Or.inr hxA⟩
  have hw_sub : w ⊆ u ∪ v := by
    intro x hx
    simp only [w, mem_union, mem_symmDiff] at hx
    rcases hx with (⟨hxu, _⟩ | ⟨hxv, _⟩) | hxA
    · exact mem_union_left v hxu
    · exact mem_union_right u hxv
    · exact mem_union_left v (mem_inter.mp (hA_sub hxA)).1
  have hdis_uA : Disjoint (u \ v) A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp hx).2 (mem_inter.mp (hA_sub hxA)).2
  have hdis_vA : Disjoint (v \ u) A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp hx).2 (mem_inter.mp (hA_sub hxA)).1
  have hdis_sdA : Disjoint (symmDiff u v) A := Finset.disjoint_left.mpr fun x hx hxA => by
    simp only [mem_symmDiff] at hx
    rcases hx with ⟨_, hxv⟩ | ⟨_, hxu⟩
    · exact hxv (mem_inter.mp (hA_sub hxA)).2
    · exact hxu (mem_inter.mp (hA_sub hxA)).1
  have hsd_card : (symmDiff u v).card = 2 := by
    rw [Finset.symmDiff_def, card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1),
      hsd_u, hsd_v]
  have hw_card : w.card = k' + 2 := by
    rw [card_union_of_disjoint hdis_sdA, hsd_card, hA_card]; omega
  have huw_card : (u ∩ w).card = k' + 1 := by
    rw [huw, card_union_of_disjoint hdis_uA, hsd_u, hA_card]; omega
  have hvw_card : (v ∩ w).card = k' + 1 := by
    rw [hvw, card_union_of_disjoint hdis_vA, hsd_v, hA_card]; omega
  have hwu_card : (w ∩ u).card = k' + 1 := by rw [inter_comm]; exact huw_card
  have hw_dim : w ∈ K.facesOfDim (k' + 1) :=
    (K.mem_facesOfDim (k' + 1)).mpr
      ⟨(K.toComplex.isRelLowerSet_faces huv_K).2 hw_sub (Finset.card_pos.mp (by omega)), hw_card⟩
  have hvw_union : v ∪ w = u ∪ v := by
    apply Finset.eq_of_subset_of_card_le (union_subset subset_union_right hw_sub)
    have := Finset.card_union_add_card_inter v w
    omega
  have hwu_union : w ∪ u = u ∪ v := by
    apply Finset.eq_of_subset_of_card_le (union_subset hw_sub subset_union_left)
    have := Finset.card_union_add_card_inter w u
    omega
  have hvw_ne : v ≠ w := by
    intro heq; rw [heq, inter_self] at hvw_card; omega
  have hwu_ne : w ≠ u := by
    intro heq; rw [heq, inter_self] at hwu_card; omega
  have hne_12 : u ∩ v ≠ v ∩ w := by
    intro heq
    have : u ∩ v ∩ w = u ∩ v := by rw [inter_assoc, ← heq, ← inter_assoc, inter_self]
    rw [huvw_inter] at this
    have := congrArg Finset.card this
    omega
  have hne_23 : v ∩ w ≠ w ∩ u := by
    intro heq
    have : u ∩ v ∩ w = w ∩ u := by
      calc u ∩ v ∩ w = (v ∩ w) ∩ u := by ext x; simp [and_comm, and_left_comm]
        _ = (w ∩ u) ∩ u := by rw [heq]
        _ = w ∩ u := by ext x; simp
    rw [huvw_inter] at this
    have := congrArg Finset.card this
    omega
  have hne_31 : w ∩ u ≠ u ∩ v := by
    intro heq
    have : u ∩ v ∩ w = u ∩ v := by
      calc u ∩ v ∩ w = (w ∩ u) ∩ v := by ext x; simp [and_assoc, and_comm]
        _ = (u ∩ v) ∩ v := by rw [heq]
        _ = u ∩ v := by ext x; simp
    rw [huvw_inter] at this
    have := congrArg Finset.card this
    omega
  have htri_lower : ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) ∈
      (repComplex K k' (by omega)).facesOfDim 2 := by
    refine (mem_repComplex_facesOfDim_of_pos K (by omega) (by omega)).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hne_12, hne_31.symm]), Finset.card_pair hne_23]
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (K.mem_facesOfDim k').mpr
          ⟨(K.toComplex.isRelLowerSet_faces huv_K).2
            (inter_subset_left.trans subset_union_left) (Finset.card_pos.mp (by omega)),
            hinter_card⟩
      · exact (K.mem_facesOfDim k').mpr
          ⟨(K.toComplex.isRelLowerSet_faces huv_K).2
            (inter_subset_left.trans subset_union_right) (Finset.card_pos.mp (by omega)),
            hvw_card⟩
      · exact (K.mem_facesOfDim k').mpr
          ⟨(K.toComplex.isRelLowerSet_faces huv_K).2
            (inter_subset_right.trans subset_union_left) (Finset.card_pos.mp (by omega)),
            hwu_card⟩
    · have hrep_eq : repUnion ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) = u ∪ v := by
        ext x
        simp only [mem_repUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
        rw [inter_comm w u, huw, hvw]
        simp only [mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hxu, _⟩ | (⟨hxv, _⟩ | hxA) | (⟨hxu, _⟩ | hxA))
          · exact Or.inl hxu
          · exact Or.inr hxv
          · exact Or.inl (mem_inter.mp (hA_sub hxA)).1
          · exact Or.inl hxu
          · exact Or.inl (mem_inter.mp (hA_sub hxA)).1
        · rintro (hxu | hxv)
          · by_cases hxv : x ∈ v
            · exact Or.inl ⟨hxu, hxv⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hxu, hxv⟩))
          · by_cases hxu : x ∈ u
            · exact Or.inl ⟨hxu, hxv⟩
            · exact Or.inr (Or.inl (Or.inl ⟨hxv, hxu⟩))
      rwa [hrep_eq]
    · have hfc_eq : faceCore ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) = A := by
        ext x
        rw [mem_faceCore (by simp)]
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_inter]
        constructor
        · intro h
          rw [← huvw_inter, mem_inter, mem_inter]
          exact ⟨⟨h.1.1, h.1.2⟩, h.2.1.2⟩
        · intro hxA
          have hmem : x ∈ u ∩ v ∩ w := huvw_inter ▸ hxA
          obtain ⟨⟨hxu, hxv⟩, hxw⟩ := mem_inter.mp hmem |>.imp mem_inter.mp id
          exact ⟨⟨hxu, hxv⟩, ⟨hxv, hxw⟩, ⟨hxw, hxu⟩⟩
      rw [hfc_eq, hA_card]
  refine ⟨⟨huv, (repComplex_adj_iff K hk).mpr ⟨hvw_ne, hv, hw_dim, hvw_union ▸ huv_dim, hvw_card⟩,
      (repComplex_adj_iff K hk).mpr ⟨hwu_ne, hw_dim, hu, hwu_union ▸ huv_dim, hwu_card⟩,
      htri_lower⟩,
    huvw_inter, union_eq_left.mpr hw_sub⟩

/-- Lemma `structure-of-an-empty-triangle` (Appendix A.2, `main.tex:2325-2345`):
if `(u, v, w)` is a `k'`-empty triangle in `R̂^{k' + 1}(K)`, then `A := u ∩ v ∩ w` lies in
`(u ∩ v).powersetCard k'` and `w = symmDiff u v ∪ A`. -/
theorem eq_symmDiff_union_of_isEmptyTriangle [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {u v w : Finset V} (h : IsEmptyTriangle K hk u v w) :
    u ∩ v ∩ w ∈ (u ∩ v).powersetCard k' ∧ w = symmDiff u v ∪ (u ∩ v ∩ w) ∧
      repUnion ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) = u ∪ v := by
  obtain ⟨huv, hvw, hwu, htri⟩ := h
  obtain ⟨huv_ne, hu, hv, _, huv_card⟩ := (repComplex_adj_iff K hk).mp huv
  obtain ⟨hvw_ne, _, hw, _, hvw_card⟩ := (repComplex_adj_iff K hk).mp hvw
  obtain ⟨hwu_ne, _, _, _, hwu_card⟩ := (repComplex_adj_iff K hk).mp hwu
  have hu_card : u.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hu).2
  have hv_card : v.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hv).2
  have hw_card : w.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hw).2
  obtain ⟨htricard, _, hrep_dim, hcore_card⟩ :=
    (mem_repComplex_facesOfDim_of_pos K (by omega : k' ≤ d) (by omega : 1 ≤ 2)).mp htri
  have hfc_eq : faceCore ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) = u ∩ v ∩ w := by
    ext x
    rw [mem_faceCore (by simp)]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_inter]
    tauto
  have hA_card : (u ∩ v ∩ w).card = k' := by rwa [← hfc_eq]
  have hA_mem : u ∩ v ∩ w ∈ (u ∩ v).powersetCard k' :=
    mem_powersetCard.mpr ⟨inter_subset_left, hA_card⟩
  -- Since `u ∪ v ⊆ repUnion {u ∩ v, v ∩ w, w ∩ u}`? Better: show `u \ v ⊆ w` and `v \ u ⊆ w`.
  -- `u ∩ v ∩ w ⊂ u ∩ v` has size `k'`, while `u ∩ w` has size `k' + 1` and `u ∩ w ⊆ u`.
  -- Every element of `u ∩ w \ (u ∩ v ∩ w)` lies in `u \ v` (size 1), so `u \ v ⊆ w`!
  have hsd_u_card : (u \ v).card = 1 := by
    have := card_sdiff_add_card_inter u v; omega
  have hsd_v_card : (v \ u).card = 1 := by
    have := card_sdiff_add_card_inter v u; rw [inter_comm] at this; omega
  have hsub_u : u \ v ⊆ w := by
    have hsub' : (u ∩ w) \ (u ∩ v ∩ w) ⊆ u \ v := by
      intro x hx
      simp only [mem_sdiff, mem_inter] at hx ⊢
      exact ⟨hx.1.1, fun hxv => hx.2 ⟨⟨hx.1.1, hxv⟩, hx.1.2⟩⟩
    have hcard' : ((u ∩ w) \ (u ∩ v ∩ w)).card = 1 := by
      have hinc : u ∩ v ∩ w ⊆ u ∩ w := fun x hx => by
        simp only [mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
      rw [card_sdiff_of_subset hinc, inter_comm u w, hwu_card, hA_card]; omega
    have heq := Finset.eq_of_subset_of_card_le hsub' (by omega)
    intro x hx
    rw [← heq] at hx
    exact (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hsub_v : v \ u ⊆ w := by
    have hsub' : (v ∩ w) \ (u ∩ v ∩ w) ⊆ v \ u := by
      intro x hx
      simp only [mem_sdiff, mem_inter] at hx ⊢
      exact ⟨hx.1.1, fun hxu => hx.2 ⟨⟨hxu, hx.1.1⟩, hx.1.2⟩⟩
    have hcard' : ((v ∩ w) \ (u ∩ v ∩ w)).card = 1 := by
      have hinc : u ∩ v ∩ w ⊆ v ∩ w := fun x hx => by
        simp only [mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
      rw [card_sdiff_of_subset hinc, hvw_card, hA_card]; omega
    have heq := Finset.eq_of_subset_of_card_le hsub' (by omega)
    intro x hx
    rw [← heq] at hx
    exact (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hsub_w : symmDiff u v ∪ (u ∩ v ∩ w) ⊆ w := by
    rw [Finset.symmDiff_def]
    exact union_subset (union_subset hsub_u hsub_v) inter_subset_right
  have hdis_sd : Disjoint (symmDiff u v) (u ∩ v ∩ w) := Finset.disjoint_left.mpr fun x hx hA => by
    simp only [mem_symmDiff] at hx
    simp only [mem_inter] at hA
    rcases hx with ⟨_, hxv⟩ | ⟨_, hxu⟩
    · exact hxv hA.1.2
    · exact hxu hA.1.1
  have hsd_card : (symmDiff u v).card = 2 := by
    rw [Finset.symmDiff_def, card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1),
      hsd_u_card, hsd_v_card]
  have hw_eq : w = symmDiff u v ∪ (u ∩ v ∩ w) :=
    (Finset.eq_of_subset_of_card_le hsub_w (by
      rw [card_union_of_disjoint hdis_sd, hsd_card, hA_card, hw_card]; omega)).symm
  have hrep_eq : repUnion ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) = u ∪ v := by
    ext x
    simp only [mem_repUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      mem_inter, mem_union]
    constructor
    · rintro (⟨hxu, _⟩ | ⟨hxv, _⟩ | ⟨_, hxu⟩)
      · exact Or.inl hxu
      · exact Or.inr hxv
      · exact Or.inl hxu
    · rintro (hxu | hxv)
      · by_cases hxv : x ∈ v
        · exact Or.inl ⟨hxu, hxv⟩
        · exact Or.inr (Or.inr ⟨hsub_u (mem_sdiff.mpr ⟨hxu, hxv⟩), hxu⟩)
      · by_cases hxu : x ∈ u
        · exact Or.inl ⟨hxu, hxv⟩
        · exact Or.inr (Or.inl ⟨hxv, hsub_v (mem_sdiff.mpr ⟨hxv, hxu⟩)⟩)
  exact ⟨hA_mem, hw_eq, hrep_eq⟩

/-- The finite set of vertices `w ∈ K(k' + 1)` forming a `k'`-empty triangle with an edge `(u, v)`.
-/
noncomputable def supportedEmptyTriangles [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) (u v : Finset V) : Finset (Finset V) := by
  classical
  exact (K.facesOfDim (k' + 1)).filter (fun w => IsEmptyTriangle K hk u v w)

/-- Explicit image characterization of `supportedEmptyTriangles`. -/
theorem supportedEmptyTriangles_eq_image [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {u v : Finset V}
    (huv : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v) :
    supportedEmptyTriangles K hk u v =
      ((u ∩ v).powersetCard k').image (fun A => symmDiff u v ∪ A) := by
  classical
  ext w
  simp only [supportedEmptyTriangles, mem_filter, mem_image]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨hA, hw, _⟩ := eq_symmDiff_union_of_isEmptyTriangle K hk h
    exact ⟨u ∩ v ∩ w, hA, hw.symm⟩
  · rintro ⟨A, hA, rfl⟩
    have h := (isEmptyTriangle_symmDiff K hk huv hA).1
    have hw_dim : symmDiff u v ∪ A ∈ K.facesOfDim (k' + 1) :=
      ((repComplex_adj_iff K hk).mp h.2.1).2.2.1
    exact ⟨hw_dim, h⟩

/-- Lemma `supported-empty-triangles` (Appendix A.2, `main.tex:2347-2352`):
every edge `(u, v)` of `R̂^{k' + 1}(K)` supports exactly `k' + 1` empty triangles. -/
theorem card_supportedEmptyTriangles [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {u v : Finset V}
    (huv : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v) :
    (supportedEmptyTriangles K hk u v).card = k' + 1 := by
  rw [supportedEmptyTriangles_eq_image K hk huv]
  rw [Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq => by
    have h1 := (isEmptyTriangle_symmDiff K hk huv hA₁).2.1
    have h2 := (isEmptyTriangle_symmDiff K hk huv hA₂).2.1
    rw [← h1, heq, h2]]
  have hinter : (u ∩ v).card = k' + 1 := ((repComplex_adj_iff K hk).mp huv).2.2.2.2
  rw [Finset.card_powersetCard, hinter, Nat.choose_succ_self_right]

/-- Lemma (Appendix A.2, `main.tex:2354-2373`): for every `k'`-empty triangle `(u, v, w)` in
`R̂^{k' + 1}(K)`, `3 * w_{R̂^{k'+1}}({u, v}) = (k' + 1) * w_{R̂^{k'}}({u ∩ v, v ∩ w, w ∩ u})`, i.e.,
the weight ratio equals `(k' + 1) / 3`. -/
theorem three_mul_weight_edge_eq_emptyTriangle [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {u v w : Finset V} (h : IsEmptyTriangle K hk u v w) :
    3 * (repComplex K (k' + 1) hk).weight {u, v} =
      ((k' + 1 : ℕ) : ℝ) *
        (repComplex K k' (by omega)).weight {u ∩ v, v ∩ w, w ∩ u} := by
  have ⟨huv, _, _, htri⟩ := h
  have ⟨hne, _, _, huv_dim, _⟩ := (repComplex_adj_iff K hk).mp huv
  have ⟨_, _, hrep_tri⟩ := eq_symmDiff_union_of_isEmptyTriangle K hk h
  have huv_edge : ({u, v} : Finset (Finset V)) ∈ (repComplex K (k' + 1) hk).facesOfDim 1 := by
    have := ((repComplex K (k' + 1) hk).toTwoComplex.adj_iff_pair_mem_edges u v).mp huv
    rwa [(repComplex K (k' + 1) hk).toTwoComplex_edges] at this
  have hpre1 : ({u, v} : Finset (Finset V)) ∈ repPreimage K (k' + 1) hk 1 (u ∪ v) :=
    (mem_repPreimage K hk).mpr ⟨huv_edge, repUnion_pair u v⟩
  have hpre2 : ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) ∈
      repPreimage K k' (by omega) 2 (u ∪ v) :=
    (mem_repPreimage K (by omega)).mpr ⟨htri, hrep_tri⟩
  have huv_dim' : u ∪ v ∈ K.facesOfDim (k' + 2) := huv_dim
  rw [weight_repComplex_eq K hk huv_dim hpre1, card_repPreimage K hk huv_dim,
    weight_repComplex_eq K (by omega) huv_dim' hpre2, card_repPreimage K (by omega) huv_dim']
  simp only [Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  have hch_ne1 : (((k' + 1) + 1 + 1).choose (k' + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch_ne2 : ((k' + 2 + 1).choose k' : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcomb : 3 * ((k' + 2 + 1).choose k' : ℕ) =
      (k' + 1) * (((k' + 1) + 1 + 1).choose (k' + 1)) := by
    have h1 := Nat.choose_succ_right_eq (k' + 3) k'
    have h2 : k' + 3 - k' = 3 := by omega
    rw [h2] at h1
    have h3 : (k' + 1) + 1 + 1 = k' + 3 := by omega
    have h4 : k' + 2 + 1 = k' + 3 := by omega
    rw [h3, h4]
    linarith
  have hcombR : (3 : ℝ) * ((k' + 2 + 1).choose k' : ℝ) =
      ((k' + 1 : ℕ) : ℝ) * (((k' + 1) + 1 + 1).choose (k' + 1) : ℝ) := by
    exact_mod_cast hcomb
  field_simp [hch_ne1, hch_ne2]
  linarith [congrArg (fun x => K.weight (u ∪ v) * x) hcombR]

/-- Ratio form of Lemma `main.tex:2354`:
`w_{R̂^{k'+1}}({u, v}) / w_{R̂^{k'}}({u ∩ v, v ∩ w, w ∩ u}) = (k' + 1) / 3`. -/
theorem weight_edge_div_emptyTriangle [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {u v w : Finset V} (h : IsEmptyTriangle K hk u v w) :
    (repComplex K (k' + 1) hk).weight {u, v} /
        (repComplex K k' (by omega)).weight {u ∩ v, v ∩ w, w ∩ u} =
      ((k' + 1 : ℕ) : ℝ) / 3 := by
  have hpos : 0 < (repComplex K k' (by omega)).weight {u ∩ v, v ∩ w, w ∩ u} :=
    (repComplex K k' (by omega)).weight_pos_of_mem
      (((repComplex K k' (by omega)).mem_facesOfDim 2).mp h.2.2.2).1
  rw [div_eq_div_iff hpos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
  linarith [three_mul_weight_edge_eq_emptyTriangle K hk h]

/-- Corollary `triangles-affected-by-change` (Appendix A.2, `main.tex:2374-2388`):
the total `R̂^{k'}`-weight of the `k' + 1` empty triangles supported by an edge `(u, v)` equals
`3 * w_{R̂^{k'+1}}({u, v})`. -/
theorem sum_weight_supportedEmptyTriangles [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) {u v : Finset V}
    (huv : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v) :
    ∑ w ∈ supportedEmptyTriangles K hk u v,
        (repComplex K k' (by omega)).weight {u ∩ v, v ∩ w, w ∩ u} =
      3 * (repComplex K (k' + 1) hk).weight {u, v} := by
  have hterm : ∀ w ∈ supportedEmptyTriangles K hk u v,
      (repComplex K k' (by omega)).weight {u ∩ v, v ∩ w, w ∩ u} =
        3 * (repComplex K (k' + 1) hk).weight {u, v} / ((k' + 1 : ℕ) : ℝ) := by
    intro w hw
    have htri : IsEmptyTriangle K hk u v w := by
      classical
      exact (mem_filter.mp hw).2
    have hne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hne, mul_comm]
    exact (three_mul_weight_edge_eq_emptyTriangle K hk htri).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_supportedEmptyTriangles K hk huv]
  have hne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

/-! ### Edge-Weight Identity and Canonical Core Selection (Appendix A.3) -/

/-- Lemma `edges-in-k-and-k-1` (Appendix A.3, `main.tex:2402-2424`):
for `k = k' + 1` (`k + 1 ≤ d`), `u ∈ K(k)`, and distinct `k`-element cores `c₁, c₂ ⊂ u`,
the sum of `w_{R̂^k}({u, u'})` over all edges `{u, u'}` with `u ∩ u' = c₂` equals
`(k' + 1) * w_{R̂^{k'}}({c₁, c₂})`. -/
theorem sum_weight_edges_with_core_eq [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 2 ≤ d) {u c₁ c₂ : Finset V} (hu : u ∈ K.facesOfDim (k' + 1))
    (hc₁ : c₁ ∈ u.powersetCard (k' + 1)) (hc₂ : c₂ ∈ u.powersetCard (k' + 1)) (h12 : c₁ ≠ c₂) :
    ∑ u' ∈ (K.facesOfDim (k' + 1)).filter
        (fun u' => (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u u' ∧ u ∩ u' = c₂),
        (repComplex K (k' + 1) (by omega)).weight {u, u'} =
      ((k' + 1 : ℕ) : ℝ) * (repComplex K k' (by omega)).weight {c₁, c₂} := by
  classical
  have hu_card : u.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hu).2
  have hu_K : u ∈ K.toComplex := ((K.mem_facesOfDim (k' + 1)).mp hu).1
  obtain ⟨hc₁u, hc₁card⟩ := mem_powersetCard.mp hc₁
  obtain ⟨hc₂u, hc₂card⟩ := mem_powersetCard.mp hc₂
  -- Compute `w_{R̂^{k'}}({c₁, c₂}) = w_K(u) / C(k' + 2, k')`.
  have hc12_union : c₁ ∪ c₂ = u := by
    have hss : c₁ ⊂ c₁ ∪ c₂ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq => by
      have hsub : c₂ ⊆ c₁ := subset_union_right.trans heq.symm.subset
      exact h12 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
    have := Finset.card_lt_card hss
    exact Finset.eq_of_subset_of_card_le (union_subset hc₁u hc₂u) (by omega)
  have hc12_inter : (c₁ ∩ c₂).card = k' := by
    have := Finset.card_union_add_card_inter c₁ c₂
    rw [hc12_union, hu_card, hc₁card, hc₂card] at this
    omega
  have hc12_pre : ({c₁, c₂} : Finset (Finset V)) ∈ repPreimage K k' (by omega) 1 u := by
    refine (mem_repPreimage K (by omega)).mpr
      ⟨(mem_repComplex_edges_iff K (by omega) h12).mpr ⟨?_, ?_,
        hc12_union ▸ hu, hc12_inter⟩, by rw [repUnion_pair, hc12_union]⟩
    · exact (K.mem_facesOfDim k').mpr
        ⟨(K.toComplex.isRelLowerSet_faces hu_K).2 hc₁u (Finset.card_pos.mp (by omega)), hc₁card⟩
    · exact (K.mem_facesOfDim k').mpr
        ⟨(K.toComplex.isRelLowerSet_faces hu_K).2 hc₂u (Finset.card_pos.mp (by omega)), hc₂card⟩
  have hw_lower : (repComplex K k' (by omega)).weight {c₁, c₂} =
      K.weight u / ((k' + 2).choose k' : ℝ) := by
    rw [weight_repComplex_eq K (by omega) hu hc12_pre, card_repPreimage K (by omega) hu]
    simp only [Nat.one_ne_zero, ↓reduceIte]
  -- Biject `{u' | Adj u u' ∧ u ∩ u' = c₂}` with `{η ∈ K(k' + 2) | u ⊆ η}` via `u' ↦ u ∪ u'`.
  have hsum_bij :
      ∑ u' ∈ (K.facesOfDim (k' + 1)).filter
          (fun u' => (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u u' ∧ u ∩ u' = c₂),
          (repComplex K (k' + 1) (by omega)).weight {u, u'} =
        ∑ η ∈ (K.facesOfDim (k' + 2)).filter (fun η => u ⊆ η),
          K.weight η / ((k' + 3).choose (k' + 1) : ℝ) := by
    refine Finset.sum_bij (fun u' _ => u ∪ u') ?_ ?_ ?_ ?_
    · intro u' hu'
      obtain ⟨_, hadj, _⟩ := mem_filter.mp hu'
      have hdim := ((repComplex_adj_iff K (by omega)).mp hadj).2.2.2.1
      exact mem_filter.mpr ⟨hdim, subset_union_left⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨hu₁dim, hadj₁, hinter₁⟩ := mem_filter.mp hu₁
      obtain ⟨hu₂dim, hadj₂, hinter₂⟩ := mem_filter.mp hu₂
      have hu₁c := ((K.mem_facesOfDim (k' + 1)).mp hu₁dim).2
      have hu₂c := ((K.mem_facesOfDim (k' + 1)).mp hu₂dim).2
      have hsd₁ : u₁ \ u = (u ∪ u₁) \ u := by ext x; simp
      have hsd₂ : u₂ \ u = (u ∪ u₂) \ u := by ext x; simp
      have hsd_eq : u₁ \ u = u₂ \ u := by rw [hsd₁, heq, ← hsd₂]
      calc u₁ = (u₁ \ u) ∪ (u ∩ u₁) := by ext x; simp [or_comm]; tauto
        _ = (u₂ \ u) ∪ (u ∩ u₂) := by rw [hsd_eq, hinter₁, hinter₂]
        _ = u₂ := by ext x; simp [or_comm]; tauto
    · intro η hη
      obtain ⟨hηdim, huη⟩ := mem_filter.mp hη
      have hηK := ((K.mem_facesOfDim (k' + 2)).mp hηdim).1
      have hηcard := ((K.mem_facesOfDim (k' + 2)).mp hηdim).2
      set u' := c₂ ∪ (η \ u)
      have hdis : Disjoint c₂ (η \ u) :=
        Finset.disjoint_left.mpr fun x hx h2 => (mem_sdiff.mp h2).2 (hc₂u hx)
      have hsd_card : (η \ u).card = 1 := by rw [card_sdiff_of_subset huη, hηcard, hu_card]; omega
      have hu'_card : u'.card = k' + 2 := by
        rw [card_union_of_disjoint hdis, hc₂card, hsd_card]
      have hu'_sub : u' ⊆ η := union_subset (hc₂u.trans huη) sdiff_subset
      have hu'_dim : u' ∈ K.facesOfDim (k' + 1) :=
        (K.mem_facesOfDim (k' + 1)).mpr
          ⟨(K.toComplex.isRelLowerSet_faces hηK).2 hu'_sub (Finset.card_pos.mp (by omega)),
            hu'_card⟩
      have huu'_union : u ∪ u' = η := by
        ext x
        simp only [u', mem_union, mem_sdiff]
        constructor
        · rintro (hxu | hxc | ⟨hxη, _⟩)
          · exact huη hxu
          · exact huη (hc₂u hxc)
          · exact hxη
        · intro hxη
          by_cases hxu : x ∈ u
          · exact Or.inl hxu
          · exact Or.inr (Or.inr ⟨hxη, hxu⟩)
      have huu'_inter : u ∩ u' = c₂ := by
        ext x
        simp only [u', mem_inter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨hxu, hxc | ⟨_, hxu'⟩⟩
          · exact hxc
          · exact absurd hxu hxu'
        · intro hxc; exact ⟨hc₂u hxc, Or.inl hxc⟩
      have hne : u ≠ u' := by
        intro heq; rw [heq, inter_self] at huu'_inter
        have := congrArg Finset.card huu'_inter
        omega
      have hadj : (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u u' :=
        (repComplex_adj_iff K (by omega)).mpr
          ⟨hne, hu, hu'_dim, huu'_union ▸ hηdim, huu'_inter ▸ hc₂card⟩
      exact ⟨u', mem_filter.mpr ⟨hu'_dim, hadj, huu'_inter⟩, huu'_union⟩
    · intro u' hu'
      obtain ⟨_, hadj, _⟩ := mem_filter.mp hu'
      have hne : u ≠ u' := ((repComplex_adj_iff K (by omega)).mp hadj).1
      have hdim : u ∪ u' ∈ K.facesOfDim ((k' + 1) + 1) :=
        ((repComplex_adj_iff K (by omega)).mp hadj).2.2.2.1
      have hedge : ({u, u'} : Finset (Finset V)) ∈
          (repComplex K (k' + 1) (by omega)).facesOfDim 1 := by
        have := ((repComplex K (k' + 1) (by omega)).toTwoComplex.adj_iff_pair_mem_edges u u').mp
          hadj
        rwa [(repComplex K (k' + 1) (by omega)).toTwoComplex_edges] at this
      have hpre : ({u, u'} : Finset (Finset V)) ∈ repPreimage K (k' + 1) (by omega) 1 (u ∪ u') :=
        (mem_repPreimage K (by omega)).mpr ⟨hedge, repUnion_pair u u'⟩
      rw [weight_repComplex_eq K (by omega) hdim hpre, card_repPreimage K (by omega) hdim]
      simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [hsum_bij, hw_lower, ← Finset.sum_div]
  have hsum_K :
      ∑ η ∈ (K.facesOfDim (k' + 2)).filter (fun η => u ⊆ η), K.weight η =
        ((k' + 3).choose (k' + 2) : ℝ) * K.weight u := by
    rw [K.facesOfDim_eq_facesOfCard]
    exact K.sum_weight_filter_subset (m := k' + 2) (n := k' + 3) (by omega) (by omega)
      (σ := u) (K.facesOfDim_eq_facesOfCard (k' + 1) ▸ hu)
  rw [hsum_K]
  have hne1 : ((k' + 3).choose (k' + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne2 : ((k' + 2).choose k' : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcomb : (k' + 3).choose (k' + 2) * (k' + 2).choose k' =
      (k' + 1) * (k' + 3).choose (k' + 1) := by
    have h1 := choose_sub_mul_choose (d := k' + 2) (m := k' + 1) (n := k' + 2) (by omega) (by omega)
    have h2 : (k' + 2).choose k' = (k' + 2).choose 2 := by
      simpa using Nat.choose_symm (by omega : 2 ≤ k' + 2)
    have h3 : (k' + 3).choose (k' + 1) = (k' + 3).choose 2 := by
      simpa using Nat.choose_symm (by omega : 2 ≤ k' + 3)
    rw [Nat.choose_succ_self_right, h2, h3, Nat.choose_two_right, Nat.choose_two_right]
    have hmul : (k' + 3) * ((k' + 2) * (k' + 1)) = (k' + 1) * ((k' + 3) * (k' + 2)) := by ring
    have heven1 : 2 ∣ (k' + 2) * (k' + 1) := by
      rcases Nat.even_or_odd k' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    have heven2 : 2 ∣ (k' + 3) * (k' + 2) := by
      rcases Nat.even_or_odd k' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
      · exact ⟨(m + 2) * (2 * m + 3), by ring⟩
    obtain ⟨q₁, hq₁⟩ := heven1
    obtain ⟨q₂, hq₂⟩ := heven2
    have hq1' : (k' + 2) * (k' + 2 - 1) / 2 = q₁ := by
      have : k' + 2 - 1 = k' + 1 := by omega
      rw [this, hq₁]; omega
    have hq2' : (k' + 3) * (k' + 3 - 1) / 2 = q₂ := by
      have : k' + 3 - 1 = k' + 2 := by omega
      rw [this, hq₂]; omega
    rw [hq1', hq2']
    have : 2 * ((k' + 3) * q₁) = 2 * ((k' + 1) * q₂) := by
      calc 2 * ((k' + 3) * q₁) = (k' + 3) * (2 * q₁) := by ring
        _ = (k' + 3) * ((k' + 2) * (k' + 1)) := by rw [← hq₁]
        _ = (k' + 1) * ((k' + 3) * (k' + 2)) := by ring
        _ = (k' + 1) * (2 * q₂) := by rw [hq₂]
        _ = 2 * ((k' + 1) * q₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) this
  have hcombR : ((k' + 3).choose (k' + 2) : ℝ) * ((k' + 2).choose k' : ℝ) =
      ((k' + 1 : ℕ) : ℝ) * ((k' + 3).choose (k' + 1) : ℝ) := by
    exact_mod_cast hcomb
  field_simp [hne1, hne2]
  linarith [congrArg (fun x => K.weight u * x) hcombR]

/-- Lemma `choice-of-cores` (Appendix A.3, `main.tex:2430-2459`):
for any two `1`-cochains `fLow, φ ∈ C¹(R̂^{k'}(K); G)`, there exists a choice of canonical core
`coreOf u ∈ u.powersetCard (k' + 1)` for every `u ∈ K(k' + 1)` such that
`∑ u ∈ K(k' + 1), ∑ c ∈ u.powersetCard (k' + 1) with c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ ...,
  w_{R̂^{k'}}({coreOf u, c}) ≤ (2 / (k' + 2)) * dist_{R̂^{k'}}(fLow, φ)`. -/
theorem exists_canonicalCores_le [DecidableEq V] {G : Type*} [Group G] [DecidableEq G]
    (K : PureComplex V d) {k' : ℕ} (hk : k' + 1 ≤ d)
    (fLow φ : TauCeti.Cochain (repComplex K k' (by omega)).toTwoComplex G) :
    ∃ coreOf : Finset V → Finset V,
      (∀ u ∈ K.facesOfDim (k' + 1), coreOf u ∈ u.powersetCard (k' + 1)) ∧
      ∑ u ∈ K.facesOfDim (k' + 1),
        ∑ c ∈ (u.powersetCard (k' + 1)).filter
            (fun c => c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ (coreOf u) c),
          (repComplex K k' (by omega)).weight {coreOf u, c} ≤
        (2 / ((k' + 2 : ℕ) : ℝ)) *
          PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ := by
  classical
  -- For each `u ∈ K(k' + 1)` and candidate core `a ∈ u.powersetCard (k' + 1)`, define its cost.
  let cost : Finset V → Finset V → ℝ := fun u a =>
    ∑ c ∈ (u.powersetCard (k' + 1)).filter (fun c => c ≠ a ∧ fLow a c ≠ φ a c),
      (repComplex K k' (by omega)).weight {a, c}
  -- Pick a minimizer `coreOf u ∈ u.powersetCard (k' + 1)` for each `u ∈ K(k' + 1)`.
  have hex : ∀ u ∈ K.facesOfDim (k' + 1),
      ∃ a ∈ u.powersetCard (k' + 1),
        ∀ b ∈ u.powersetCard (k' + 1), cost u a ≤ cost u b := by
    intro u hu
    have hne : (u.powersetCard (k' + 1)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, ((K.mem_facesOfDim (k' + 1)).mp hu).2,
        Nat.choose_succ_self_right]
      omega
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (u.powersetCard (k' + 1)) (cost u) hne
    exact ⟨a, ha, hmin⟩
  let coreOf : Finset V → Finset V := fun u =>
    if hu : u ∈ K.facesOfDim (k' + 1) then (hex u hu).choose else ∅
  have hcore_mem : ∀ u ∈ K.facesOfDim (k' + 1), coreOf u ∈ u.powersetCard (k' + 1) := by
    intro u hu
    simp only [coreOf, hu, dite_true]
    exact (hex u hu).choose_spec.1
  have hcore_min : ∀ u ∈ K.facesOfDim (k' + 1),
      ∀ b ∈ u.powersetCard (k' + 1), cost u (coreOf u) ≤ cost u b := by
    intro u hu
    simp only [coreOf, hu, dite_true]
    exact (hex u hu).choose_spec.2
  refine ⟨coreOf, hcore_mem, ?_⟩
  -- For each `u ∈ K(k' + 1)`, `((k' + 2) : ℝ) * cost u (coreOf u) ≤ ∑ a, cost u a = 2 * ε_u`.
  let epsU : Finset V → ℝ := fun u =>
    ∑ e ∈ ((repComplex K k' (by omega)).facesOfDim 1).filter
        (fun e => repUnion e = u ∧ ∃ x ∈ e, ∃ y ∈ e, fLow x y ≠ φ x y),
      (repComplex K k' (by omega)).weight e
  have hperU : ∀ u ∈ K.facesOfDim (k' + 1),
      ((k' + 2 : ℕ) : ℝ) * cost u (coreOf u) ≤ 2 * epsU u := by
    intro u hu
    have hu_card : u.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hu).2
    have hu_K : u ∈ K.toComplex := ((K.mem_facesOfDim (k' + 1)).mp hu).1
    have hpc_card : (u.powersetCard (k' + 1)).card = k' + 2 := by
      rw [Finset.card_powersetCard, hu_card, Nat.choose_succ_self_right]
    have hle : ((k' + 2 : ℕ) : ℝ) * cost u (coreOf u) ≤
        ∑ a ∈ u.powersetCard (k' + 1), cost u a := by
      calc ((k' + 2 : ℕ) : ℝ) * cost u (coreOf u)
          = ∑ _a ∈ u.powersetCard (k' + 1), cost u (coreOf u) := by
              rw [Finset.sum_const, nsmul_eq_mul, hpc_card]
        _ ≤ ∑ a ∈ u.powersetCard (k' + 1), cost u a :=
              Finset.sum_le_sum fun a ha => hcore_min u hu a ha
    refine hle.trans_eq ?_
    -- Show `∑ a ∈ powersetCard (k'+1) u, cost u a = 2 * epsU u` by double counting oriented edges.
    have hpair :
        ∑ a ∈ u.powersetCard (k' + 1), cost u a =
          ∑ e ∈ ((repComplex K k' (by omega)).facesOfDim 1).filter
              (fun e => repUnion e = u ∧ ∃ x ∈ e, ∃ y ∈ e, fLow x y ≠ φ x y),
            2 * (repComplex K k' (by omega)).weight e := by
      have hcomm :
          ∑ a ∈ u.powersetCard (k' + 1), cost u a =
            ∑ a ∈ u.powersetCard (k' + 1),
              ∑ c ∈ u.powersetCard (k' + 1),
                if c ≠ a ∧ fLow a c ≠ φ a c then
                  (repComplex K k' (by omega)).weight {a, c}
                else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [cost, Finset.sum_filter]
      rw [hcomm, ← Finset.sum_product']
      let P := ((u.powersetCard (k' + 1)) ×ˢ (u.powersetCard (k' + 1))).filter
        (fun p => p.2 ≠ p.1 ∧ fLow p.1 p.2 ≠ φ p.1 p.2)
      let E := ((repComplex K k' (by omega)).facesOfDim 1).filter
        (fun e => repUnion e = u ∧ ∃ x ∈ e, ∃ y ∈ e, fLow x y ≠ φ x y)
      have hLHS :
          ∑ p ∈ (u.powersetCard (k' + 1)) ×ˢ (u.powersetCard (k' + 1)),
              (if p.2 ≠ p.1 ∧ fLow p.1 p.2 ≠ φ p.1 p.2 then
                (repComplex K k' (by omega)).weight {p.1, p.2} else 0) =
            ∑ p ∈ P, (repComplex K k' (by omega)).weight {p.1, p.2} := by
        rw [Finset.sum_filter]
      rw [hLHS]
      have hfiber :
          ∑ p ∈ P, (repComplex K k' (by omega)).weight {p.1, p.2} =
            ∑ e ∈ E, ∑ p ∈ P.filter (fun p => ({p.1, p.2} : Finset (Finset V)) = e),
              (repComplex K k' (by omega)).weight {p.1, p.2} := by
        refine (Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _).symm
        obtain ⟨hp_prod, hne, hdiff⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp_prod
        obtain ⟨h1u, h1c⟩ := mem_powersetCard.mp hp1
        obtain ⟨h2u, h2c⟩ := mem_powersetCard.mp hp2
        have hunion : p.1 ∪ p.2 = u := by
          have hss : p.1 ⊂ p.1 ∪ p.2 := Finset.ssubset_iff_subset_ne.mpr
            ⟨subset_union_left, fun heq => hne (Finset.eq_of_subset_of_card_le
              (subset_union_right.trans heq.symm.subset) (by omega))⟩
          have := Finset.card_lt_card hss
          exact Finset.eq_of_subset_of_card_le (union_subset h1u h2u) (by omega)
        have hinter : (p.1 ∩ p.2).card = k' := by
          have := Finset.card_union_add_card_inter p.1 p.2
          rw [hunion, hu_card, h1c, h2c] at this; omega
        have hedge : ({p.1, p.2} : Finset (Finset V)) ∈
            (repComplex K k' (by omega)).facesOfDim 1 := by
          refine (mem_repComplex_edges_iff K (by omega) hne.symm).mpr ⟨?_, ?_,
            hunion ▸ hu, hinter⟩
          · exact (K.mem_facesOfDim k').mpr
              ⟨(K.toComplex.isRelLowerSet_faces hu_K).2 h1u (Finset.card_pos.mp (by omega)), h1c⟩
          · exact (K.mem_facesOfDim k').mpr
              ⟨(K.toComplex.isRelLowerSet_faces hu_K).2 h2u (Finset.card_pos.mp (by omega)), h2c⟩
        exact mem_filter.mpr
          ⟨hedge, by rw [repUnion_pair, hunion], p.1, by simp, p.2, by simp, hdiff⟩
      rw [hfiber]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨he1, hrep_e, hdiff_e⟩ := mem_filter.mp he
      have he_card : e.card = 2 := ((repComplex K k' (by omega)).mem_facesOfDim 1).mp he1 |>.2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_card
      have hx_mem : x ∈ u.powersetCard (k' + 1) := by
        have hx' := ((mem_repComplex_edges_iff K (by omega) hxy).mp he1).1
        rw [repUnion_pair] at hrep_e
        exact mem_powersetCard.mpr ⟨hrep_e ▸ subset_union_left, ((K.mem_facesOfDim k').mp hx').2⟩
      have hy_mem : y ∈ u.powersetCard (k' + 1) := by
        have hy' := ((mem_repComplex_edges_iff K (by omega) hxy).mp he1).2.1
        rw [repUnion_pair] at hrep_e
        exact mem_powersetCard.mpr ⟨hrep_e ▸ subset_union_right, ((K.mem_facesOfDim k').mp hy').2⟩
      have hfxy : fLow x y ≠ φ x y := PureComplex.exists_mem_pair_cochain_ne_iff.mp hdiff_e
      have hfyx : fLow y x ≠ φ y x := by
        intro heq; apply hfxy
        rw [← inv_inj, ← fLow.apply_swap, ← φ.apply_swap]; exact heq
      have hfilt_eq :
          P.filter (fun p => ({p.1, p.2} : Finset (Finset V)) = {x, y}) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [P, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hab, _⟩, hpair_eq⟩
          have ha : a ∈ ({x, y} : Finset (Finset V)) := hpair_eq ▸ mem_insert_self a {b}
          have hb : b ∈ ({x, y} : Finset (Finset V)) :=
            hpair_eq ▸ mem_insert_of_mem (mem_singleton_self b)
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hx_mem, hy_mem⟩, hxy.symm, hfxy⟩, rfl⟩
          · exact ⟨⟨⟨hy_mem, hx_mem⟩, hxy, hfyx⟩, pair_comm a b⟩
      have hne_pair : ((x, y) : Finset V × Finset V) ≠ (y, x) := by
        intro h; exact hxy (congrArg Prod.fst h)
      rw [hfilt_eq, Finset.sum_pair hne_pair, pair_comm y x]
      ring
    rw [hpair, ← Finset.mul_sum]
  -- Sum over `u ∈ K(k' + 1)` and observe `∑ u, epsU u = dist_{R̂^{k'}}(fLow, φ)`.
  have hsum_eps :
      ∑ u ∈ K.facesOfDim (k' + 1), epsU u =
        PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ := by
    rw [PureComplex.cochain1Dist_eq, PureComplex.faceNorm_eq_sum]
    simp only [epsU]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext e
      simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨u, _, he1, _, hdiff⟩
        exact ⟨he1, hdiff⟩
      · rintro ⟨he1, hdiff⟩
        have hrep := ((mem_repComplex_facesOfDim_of_pos K (by omega) le_rfl).mp he1).2.2.1
        exact ⟨repUnion e, hrep, he1, rfl, hdiff⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((mem_filter.mp he₁).2.1.symm.trans (mem_filter.mp he₂).2.1)
  have htotal :
      ((k' + 2 : ℕ) : ℝ) * ∑ u ∈ K.facesOfDim (k' + 1), cost u (coreOf u) ≤
        2 * PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ := by
    rw [Finset.mul_sum, ← hsum_eps, Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => hperU u hu
  have hpos : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_div : ∑ u ∈ K.facesOfDim (k' + 1), cost u (coreOf u) ≤
      (2 * PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ) / ((k' + 2 : ℕ) : ℝ) :=
    (le_div_iff₀' hpos).mpr htotal
  calc ∑ u ∈ K.facesOfDim (k' + 1), cost u (coreOf u)
      ≤ (2 * PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ) / ((k' + 2 : ℕ) : ℝ) :=
        hle_div
    _ = (2 / ((k' + 2 : ℕ) : ℝ)) *
          PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ := by
        ring

/-! ### Empty-Triangle Error and Perturbation Bound (Appendix A.4) -/

section EmptyTriangleError

variable {G : Type*} [Group G]

/-- The weighted empty-triangle error `ε_△^k(f)` of a `1`-cochain `f ∈ C¹(R̂ᵏ(K); G)`
(Definition in Appendix A.4, `main.tex:2498`, `main.tex:2546`).
For `k = 0` there are no empty triangles so the error is `0`; for `k = k' + 1` it is the
`R̂^{k'}(K)`-norm of triangles `t = {a, b, c} ∈ R̂^{k'}(K)(2)` whose induced empty triangle
`{a ∪ b, b ∪ c, c ∪ a}` has nontrivial holonomy under `f`. -/
noncomputable def emptyTriangleError [DecidableEq V] (K : PureComplex V d) :
    (k : ℕ) → (hk : k ≤ d) → TauCeti.Cochain (repComplex K k hk).toTwoComplex G → ℝ
  | 0, _, _ => 0
  | k' + 1, hk, f => by
      classical
      exact (repComplex K k' (by omega)).faceNorm
        (((repComplex K k' (by omega)).facesOfDim 2).filter
          (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
            f.holonomy (a ∪ b) (b ∪ c) (c ∪ a) ≠ 1))

theorem emptyTriangleError_zero [DecidableEq V] (K : PureComplex V d)
    (f : TauCeti.Cochain (repComplex K 0 (Nat.zero_le d)).toTwoComplex G) :
    emptyTriangleError K 0 (Nat.zero_le d) f = 0 := by rfl

theorem emptyTriangleError_succ_eq [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) (f : TauCeti.Cochain (repComplex K (k' + 1) hk).toTwoComplex G)
    [DecidablePred (fun t : Finset (Finset V) =>
      ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        f.holonomy (a ∪ b) (b ∪ c) (c ∪ a) ≠ 1)] :
    emptyTriangleError K (k' + 1) hk f =
      (repComplex K k' (by omega)).faceNorm
        (((repComplex K k' (by omega)).facesOfDim 2).filter
          (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
            f.holonomy (a ∪ b) (b ∪ c) (c ∪ a) ≠ 1)) := by
  simp only [emptyTriangleError]
  refine congrArg (repComplex K k' (by omega)).faceNorm ?_
  ext t
  simp

theorem emptyTriangleError_nonneg [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    (f : TauCeti.Cochain (repComplex K k hk).toTwoComplex G) :
    0 ≤ emptyTriangleError K k hk f := by
  cases k with
  | zero => exact le_rfl
  | succ k' =>
    classical
    rw [emptyTriangleError_succ_eq]
    exact (repComplex K k' (by omega)).faceNorm_nonneg _

/-- Every `1`-coboundary has `0` empty-triangle error (completeness of the empty-triangle branch of
Algorithm `alg:empty-triangle-test`). -/
theorem emptyTriangleError_of_isOneCoboundary [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k ≤ d) {f : TauCeti.Cochain (repComplex K k hk).toTwoComplex G}
    (hf : PureComplex.IsOneCoboundary (repComplex K k hk) f) :
    emptyTriangleError K k hk f = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    classical
    rw [emptyTriangleError_succ_eq, PureComplex.faceNorm_eq_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨ht2, a, ha, b, hb, c, hc, hab, hbc, hca, hne⟩ := mem_filter.mp ht
    have htcard : t.card = 3 := ((repComplex K k' (by omega)).mem_facesOfDim 2).mp ht2 |>.2
    have hteq : t = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩)
      (by rw [htcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_pair hbc])).symm
    have hET := (isEmptyTriangle_of_lowerTriangle K hk (hteq ▸ ht2) hab hbc hca).2.2.2.2
    exact absurd (hf.holonomy_eq_one hET.1 hET.2.1 hET.2.2.1) hne

/-- Lemma `empty-to-full-lemma` and Lemma `cost-of-fixing-to-co-cycle` (Appendix A.4,
`main.tex:2523-2552`): modifying `f` to `g` increases the empty-triangle error by at most
`3 * dist_{R̂^{k'+1}}(f, g)`. -/
theorem emptyTriangleError_le_add_three_mul_dist [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d) (f g : TauCeti.Cochain (repComplex K (k' + 1) hk).toTwoComplex G) :
    emptyTriangleError K (k' + 1) hk g ≤
      emptyTriangleError K (k' + 1) hk f +
        3 * PureComplex.cochain1Dist (repComplex K (k' + 1) hk) f g := by
  classical
  let Tbad : Finset (Finset (Finset V)) :=
    ((repComplex K k' (by omega)).facesOfDim 2).filter
      (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        g.holonomy (a ∪ b) (b ∪ c) (c ∪ a) ≠ 1)
  let Tf : Finset (Finset (Finset V)) :=
    ((repComplex K k' (by omega)).facesOfDim 2).filter
      (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        f.holonomy (a ∪ b) (b ∪ c) (c ∪ a) ≠ 1)
  let Tdiff : Finset (Finset (Finset V)) :=
    ((repComplex K k' (by omega)).facesOfDim 2).filter
      (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        (f (a ∪ b) (b ∪ c) ≠ g (a ∪ b) (b ∪ c) ∨
         f (b ∪ c) (c ∪ a) ≠ g (b ∪ c) (c ∪ a) ∨
         f (c ∪ a) (a ∪ b) ≠ g (c ∪ a) (a ∪ b)))
  have hsub1 : Tbad ⊆ Tf ∪ Tdiff := by
    intro t ht
    obtain ⟨ht2, a, ha, b, hb, c, hc, hab, hbc, hca, hgne⟩ := mem_filter.mp ht
    by_cases h1 : f (a ∪ b) (b ∪ c) = g (a ∪ b) (b ∪ c) ∧
        f (b ∪ c) (c ∪ a) = g (b ∪ c) (c ∪ a) ∧
        f (c ∪ a) (a ∪ b) = g (c ∪ a) (a ∪ b)
    · refine mem_union_left _ (mem_filter.mpr ⟨ht2, a, ha, b, hb, c, hc, hab, hbc, hca, ?_⟩)
      rw [TauCeti.Cochain.holonomy_def] at hgne ⊢
      rwa [h1.1, h1.2.1, h1.2.2]
    · push Not at h1
      refine mem_union_right _ (mem_filter.mpr ⟨ht2, a, ha, b, hb, c, hc, hab, hbc, hca, ?_⟩)
      by_cases e1 : f (a ∪ b) (b ∪ c) = g (a ∪ b) (b ∪ c)
      · by_cases e2 : f (b ∪ c) (c ∪ a) = g (b ∪ c) (c ∪ a)
        · exact Or.inr (Or.inr (h1 e1 e2))
        · exact Or.inr (Or.inl e2)
      · exact Or.inl e1
  -- Embed `Tdiff` into the union over edges `e` where `f ≠ g` of supported empty triangles
  -- (`empty-to-full-lemma`, `main.tex:2523-2538`).
  let Ediff : Finset (Finset (Finset V)) :=
    ((repComplex K (k' + 1) hk).facesOfDim 1).filter
      (fun e => ∃ u ∈ e, ∃ v ∈ e, f u v ≠ g u v)
  let cover : Finset (Finset V) → Finset (Finset (Finset V)) := fun e =>
    if h2 : e.card = 2 then
      let p := Finset.card_eq_two.mp h2
      let u := p.choose
      let v := p.choose_spec.choose
      (supportedEmptyTriangles K hk u v).image
        (fun w => ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)))
    else ∅
  have hsub2 : Tdiff ⊆ Ediff.biUnion cover := by
    intro t ht
    obtain ⟨ht2, a, ha, b, hb, c, hc, hab, hbc, hca, hfg⟩ := mem_filter.mp ht
    have htcard : t.card = 3 := ((repComplex K k' (by omega)).mem_facesOfDim 2).mp ht2 |>.2
    have hteq : t = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩)
      (by rw [htcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_pair hbc])).symm
    -- Pick a disagreeing edge `{u, v}` among `{a ∪ b, b ∪ c, c ∪ a}` with third vertex `w`.
    have hex_edge : ∃ u v w : Finset V,
        IsEmptyTriangle K hk u v w ∧ f u v ≠ g u v ∧
          ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V)) = t := by
      rcases hfg with h1 | h2 | h3
      · have hET := isEmptyTriangle_of_lowerTriangle K hk (hteq ▸ ht2) hab hbc hca
        refine ⟨a ∪ b, b ∪ c, c ∪ a, hET.2.2.2.2, h1, ?_⟩
        rw [hET.1, hET.2.1, hET.2.2.1, hteq]
        ext x; simp [or_comm, or_left_comm]
      · have htri' : ({b, c, a} : Finset (Finset V)) ∈
            (repComplex K k' (by omega)).facesOfDim 2 := by
          have : ({b, c, a} : Finset (Finset V)) = {a, b, c} := by
            ext x; simp [or_comm, or_left_comm]
          rw [this, ← hteq]; exact ht2
        have hET := isEmptyTriangle_of_lowerTriangle K hk htri' hbc hca hab
        refine ⟨b ∪ c, c ∪ a, a ∪ b, hET.2.2.2.2, h2, ?_⟩
        rw [hET.1, hET.2.1, hET.2.2.1, hteq]
        ext x; simp [or_comm, or_left_comm]
      · have htri' : ({c, a, b} : Finset (Finset V)) ∈
            (repComplex K k' (by omega)).facesOfDim 2 := by
          have : ({c, a, b} : Finset (Finset V)) = {a, b, c} := by
            ext x; simp [or_comm, or_left_comm]
          rw [this, ← hteq]; exact ht2
        have hET := isEmptyTriangle_of_lowerTriangle K hk htri' hca hab hbc
        refine ⟨c ∪ a, a ∪ b, b ∪ c, hET.2.2.2.2, h3, ?_⟩
        rw [hET.1, hET.2.1, hET.2.2.1, hteq]
    obtain ⟨u, v, w, hET, hne_fg, ht_eq_tri⟩ := hex_edge
    have hedge : ({u, v} : Finset (Finset V)) ∈ Ediff := by
      have hadj := hET.1
      have he1 : ({u, v} : Finset (Finset V)) ∈ (repComplex K (k' + 1) hk).facesOfDim 1 := by
        have := ((repComplex K (k' + 1) hk).toTwoComplex.adj_iff_pair_mem_edges u v).mp hadj
        rwa [(repComplex K (k' + 1) hk).toTwoComplex_edges] at this
      exact mem_filter.mpr ⟨he1, u, by simp, v, by simp, hne_fg⟩
    refine mem_biUnion.mpr ⟨{u, v}, hedge, ?_⟩
    have h2 : ({u, v} : Finset (Finset V)).card = 2 :=
      ((repComplex K (k' + 1) hk).mem_facesOfDim 1).mp (mem_filter.mp hedge).1 |>.2
    simp only [cover, h2, dite_true, mem_image]
    let p := Finset.card_eq_two.mp h2
    let u' := p.choose
    let v' := p.choose_spec.choose
    have hp_spec : u' ≠ v' ∧ ({u, v} : Finset (Finset V)) = {u', v'} := p.choose_spec.choose_spec
    have hcases : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) := by
      have h1 : u' ∈ ({u, v} : Finset (Finset V)) := hp_spec.2 ▸ mem_insert_self u' {v'}
      have h2' : v' ∈ ({u, v} : Finset (Finset V)) :=
        hp_spec.2 ▸ mem_insert_of_mem (mem_singleton_self v')
      simp only [mem_insert, mem_singleton] at h1 h2'
      rcases h1 with hu' | hu' <;> rcases h2' with hv' | hv'
      · exact absurd (hu'.trans hv'.symm) hp_spec.1
      · exact Or.inl ⟨hu', hv'⟩
      · exact Or.inr ⟨hu', hv'⟩
      · exact absurd (hu'.trans hv'.symm) hp_spec.1
    have hw_dim : w ∈ K.facesOfDim (k' + 1) := ((repComplex_adj_iff K hk).mp hET.2.1).2.2.1
    change ∃ w' ∈ supportedEmptyTriangles K hk u' v', ({u' ∩ v', v' ∩ w', w' ∩ u'} : Finset _) = t
    rcases hcases with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · rw [hu', hv']
      exact ⟨w, mem_filter.mpr ⟨hw_dim, hET⟩, ht_eq_tri⟩
    · rw [hu', hv']
      have hET' : IsEmptyTriangle K hk v u w := by
        refine ⟨hET.1.symm, hET.2.2.1.symm, hET.2.1.symm, ?_⟩
        have heq : ({v ∩ u, u ∩ w, w ∩ v} : Finset (Finset V)) = {u ∩ v, v ∩ w, w ∩ u} := by
          rw [inter_comm v u, inter_comm u w, inter_comm w v]
          ext x; simp [or_comm]
        rw [heq]; exact hET.2.2.2
      refine ⟨w, mem_filter.mpr ⟨hw_dim, hET'⟩, ?_⟩
      rw [inter_comm v u, inter_comm u w, inter_comm w v, ← ht_eq_tri]
      ext x; simp [or_comm]
  -- Bound `faceNorm Tdiff ≤ 3 * dist(f, g)` using Corollary `triangles-affected-by-change`.
  have hcover_le : ∀ e ∈ Ediff,
      (repComplex K k' (by omega)).faceNorm (cover e) ≤
        3 * (repComplex K (k' + 1) hk).weight e := by
    intro e he
    have he1 := (mem_filter.mp he).1
    have h2 : e.card = 2 := ((repComplex K (k' + 1) hk).mem_facesOfDim 1).mp he1 |>.2
    simp only [cover, h2, dite_true, PureComplex.faceNorm_eq_sum]
    set p := Finset.card_eq_two.mp h2
    set u := p.choose
    set v := p.choose_spec.choose
    have hp_spec : u ≠ v ∧ e = {u, v} := p.choose_spec.choose_spec
    have hadj : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v :=
      ((repComplex K (k' + 1) hk).toTwoComplex.adj_iff_pair_mem_edges u v).mpr
        ((repComplex K (k' + 1) hk).toTwoComplex_edges ▸ (hp_spec.2 ▸ he1))
    calc ∑ t ∈ (supportedEmptyTriangles K hk u v).image
            (fun w => ({u ∩ v, v ∩ w, w ∩ u} : Finset (Finset V))),
            (repComplex K k' (by omega)).weight t
        ≤ ∑ w ∈ supportedEmptyTriangles K hk u v,
            (repComplex K k' (by omega)).weight {u ∩ v, v ∩ w, w ∩ u} :=
          Finset.sum_image_le_of_nonneg fun w _ => (repComplex K k' (by omega)).weight_nonneg _
      _ = 3 * (repComplex K (k' + 1) hk).weight {u, v} :=
          sum_weight_supportedEmptyTriangles K hk hadj
      _ = 3 * (repComplex K (k' + 1) hk).weight e := by rw [← hp_spec.2]
  have hdiff_le : (repComplex K k' (by omega)).faceNorm Tdiff ≤
      3 * PureComplex.cochain1Dist (repComplex K (k' + 1) hk) f g := by
    calc (repComplex K k' (by omega)).faceNorm Tdiff
        ≤ (repComplex K k' (by omega)).faceNorm (Ediff.biUnion cover) :=
          (repComplex K k' (by omega)).faceNorm_mono hsub2
      _ ≤ ∑ e ∈ Ediff, (repComplex K k' (by omega)).faceNorm (cover e) :=
          (repComplex K k' (by omega)).faceNorm_biUnion_le Ediff cover
      _ ≤ ∑ e ∈ Ediff, 3 * (repComplex K (k' + 1) hk).weight e :=
          Finset.sum_le_sum hcover_le
      _ = 3 * PureComplex.cochain1Dist (repComplex K (k' + 1) hk) f g := by
          rw [← Finset.mul_sum, PureComplex.cochain1Dist_eq, PureComplex.faceNorm_eq_sum]
  rw [emptyTriangleError_succ_eq, emptyTriangleError_succ_eq]
  calc (repComplex K k' (by omega)).faceNorm Tbad
      ≤ (repComplex K k' (by omega)).faceNorm (Tf ∪ Tdiff) :=
        (repComplex K k' (by omega)).faceNorm_mono hsub1
    _ ≤ (repComplex K k' (by omega)).faceNorm Tf +
          (repComplex K k' (by omega)).faceNorm Tdiff :=
        (repComplex K k' (by omega)).faceNorm_union_le Tf Tdiff
    _ ≤ (repComplex K k' (by omega)).faceNorm Tf +
          3 * PureComplex.cochain1Dist (repComplex K (k' + 1) hk) f g :=
        add_le_add le_rfl hdiff_le

end EmptyTriangleError

end Papers.arxiv_2210_15714
