module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.ChromaticAlgebra

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.RelClasses

/-!
# Dichromatic Order Structure for `E_{n+1}^{\{2\}}` (`arxiv-2201.03098`, Section 6, Part 1)

Formalizes Section 6 Part 1 (, `Algebras \mathfrak{E}_{n+1}^{\{2\}}`) of
Al Juaid–Jackson–Koussas–Kowalski (`arXiv:2201.03098`): `obs:2-feeble`, `lem:extend`,
`lem:order`, `NaturallyOrderedSubgraph`, `lem:about-ell`, `lem:ell`, `lem:3-cases`,
Corollary `1-forces-n`, and `lem:3-cases-n`.

## Source correspondence

- : `dichromaticOrderColoring`,
  `isFeebleColoring_dichromaticOrderColoring`, `isFeeblyRepresentable_of_two_mem`.
- : `adjacentColors`, `chromaticDegree`, `IsChromaticallySaturated`,
  `extendVertexColoring`, `exists_saturated_qualColoring`.
- : `NaturallyOrderedSubgraph`, `saturatedOrderRel`,
  `isStrictTotalOrder_saturatedOrderRel`, `exists_naturallyOrderedSubgraph`.
- , , : `IsLargestRepeat`,
  `exists_isLargestRepeat`, `about_ell`, `ell_eq_pred_or_succ`, `three_cases`.
- , : `one_forces_n_one`, `one_forces_n_two`,
  `one_forces_n_three`, `one_forces_n`, `three_cases_n`.

## Formalization Notes

- `main.tex` L987 writes `\mathfrak{E}_{n+1}^{\{1,3\}}` as a
  minor typographical slip for the dichromatic algebra `\mathfrak{E}_{n+1}^{\{2\}}`.
-/

namespace Papers.arxiv_2201_03098

public section

universe u v

/-! ### Dichromatic triangle condition and color-equivalence invariance -/

section DichromaticTriangles

variable {V : Type v} {C : Type u}

private lemma get_symm (c : SimpleGraph.TopEdgeLabeling V C) {x y : V} (h : x ≠ y) :
    c.get x y h = c.get y x h.symm := SimpleGraph.EdgeLabeling.get_comm y x h

private lemma val_of_fin_eq {n : ℕ} {x : Fin n} {k : ℕ} {hk : k < n}
    (h : x = ⟨k, hk⟩) : x.val = k := congrArg Fin.val h

/-- Every triangle in `c` has exactly `2` distinct edge colors. -/
def HasOnlyDichromaticTriangles (c : SimpleGraph.TopEdgeLabeling V C) : Prop :=
  ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
    ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard = 2

@[simp] lemma hasOnlyDichromaticTriangles_iff (c : SimpleGraph.TopEdgeLabeling V C) :
    HasOnlyDichromaticTriangles c ↔ ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard = 2 := by
  unfold HasOnlyDichromaticTriangles; rfl

lemma IsFeebleColoring.hasOnlyDichromaticTriangles {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : IsFeebleColoring {2} c) : HasOnlyDichromaticTriangles c := by
  rw [isFeebleColoring_iff] at hc
  exact (hasOnlyDichromaticTriangles_iff c).mpr fun x y z _ _ _ ↦ Set.mem_singleton_iff.mp (hc.2 ..)

lemma IsQualColoring.hasOnlyDichromaticTriangles {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : IsQualColoring {2} c) : HasOnlyDichromaticTriangles c := by
  rw [isQualColoring_iff] at hc; exact (hasOnlyDichromaticTriangles_iff c).mpr fun x y z _ _ _ ↦
    Set.mem_singleton_iff.mp ((hc.2 _ _ _).mpr ⟨x, y, z, _, _, _, rfl, rfl, rfl⟩)

lemma HasOnlyDichromaticTriangles.mem_pair_of_ne {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : HasOnlyDichromaticTriangles c) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hne : c.get x z hxz ≠ c.get y z hyz) :
    c.get x y hxy = c.get x z hxz ∨ c.get x y hxy = c.get y z hyz := by
  have h2 := ((hasOnlyDichromaticTriangles_iff c).mp hc) x y z hxz hyz.symm hxy
  rw [get_symm c hyz.symm, ncard_triple_eq_two] at h2
  rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  exacts [False.elim (hne h), Or.inl h.symm, Or.inr h.symm]

lemma HasOnlyDichromaticTriangles.ne_of_eq {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : HasOnlyDichromaticTriangles c) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : c.get x z hxz = c.get y z hyz) : c.get x y hxy ≠ c.get x z hxz := by
  have h2 := ((hasOnlyDichromaticTriangles_iff c).mp hc) x y z hxz hyz.symm hxy
  rw [get_symm c hyz.symm, ncard_triple_eq_two] at h2
  rcases h2 with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ <;> intro h
  exacts [hne (heq.symm.trans h.symm), hne heq, hne heq]

lemma HasOnlyDichromaticTriangles.eq_of_inter {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : HasOnlyDichromaticTriangles c) {x y a b : V}
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) (hxb : x ≠ b) (hyb : y ≠ b)
    {ℓ α β : C} (hαβ : α ≠ β) (hℓα : ℓ ≠ α) (hℓβ : ℓ ≠ β)
    (hxa_c : c.get x a hxa = ℓ) (hya_c : c.get y a hya = α)
    (hxb_c : c.get x b hxb = ℓ) (hyb_c : c.get y b hyb = β) : c.get x y hxy = ℓ := by
  have hm1 := hc.mem_pair_of_ne hxy hxa hya (by rw [hxa_c, hya_c]; exact hℓα)
  have hm2 := hc.mem_pair_of_ne hxy hxb hyb (by rw [hxb_c, hyb_c]; exact hℓβ)
  rw [hxa_c, hya_c] at hm1; rw [hxb_c, hyb_c] at hm2
  exact hm1.elim id fun h ↦ hm2.resolve_right fun h' ↦ hαβ (h.symm.trans h')

lemma isSurjectiveColoring_compRight {C' : Type*} {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : IsSurjectiveColoring c) (e : C ≃ C') : IsSurjectiveColoring (c.compRight e) := by
  rw [isSurjectiveColoring_iff] at hc ⊢; refine ⟨hc.1, fun a ↦ ?_⟩
  obtain ⟨x, y, hxy, hget⟩ := hc.2 (e.symm a); exact ⟨x, y, hxy, by simp [hget]⟩

lemma isQualColoring_compRight {C' : Type*} {S : Set ℕ} {c : SimpleGraph.TopEdgeLabeling V C}
    (hc : IsQualColoring S c) (e : C ≃ C') : IsQualColoring S (c.compRight e) := by
  rw [isQualColoring_iff] at hc ⊢
  refine ⟨isSurjectiveColoring_compRight hc.1 e, fun a b d ↦ ?_⟩
  have hcard : ({a, b, d} : Set C').ncard = ({e.symm a, e.symm b, e.symm d} : Set C).ncard := by
    simpa using (Set.ncard_image_of_injective ({a, b, d} : Set C') e.symm.injective).symm
  rw [hcard, hc.2 (e.symm a) (e.symm b) (e.symm d)]
  refine ⟨fun ⟨x, y, z, hxz, hzy, hxy, ha, hb, hd⟩ ↦
      ⟨x, y, z, hxz, hzy, hxy, by simp [ha], by simp [hb], by simp [hd]⟩,
    fun ⟨x, y, z, hxz, hzy, hxy, ha, hb, hd⟩ ↦ ⟨x, y, z, hxz, hzy, hxy,
      e.eq_symm_apply.mpr (by simpa using ha), e.eq_symm_apply.mpr (by simpa using hb),
      e.eq_symm_apply.mpr (by simpa using hd)⟩⟩

end DichromaticTriangles

/-! ### Observation `obs:2-feeble` -/

section TwoFeeble

/-- Canonical dichromatic-order `n`-coloring on `Fin (n + 1)` (`obs:2-feeble`). -/
def dichromaticOrderColoring (n : ℕ) : SimpleGraph.TopEdgeLabeling (Fin (n + 1)) (Fin n) :=
  SimpleGraph.EdgeLabeling.mk (fun i j hij ↦ ⟨max i.val j.val - 1, by
      have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij; omega⟩)
    (fun _ _ _ ↦ Fin.ext (by simp [Nat.max_comm]))

lemma dichromaticOrderColoring_get_of_lt (n : ℕ) {i j : Fin (n + 1)} (hij : i < j) :
    (dichromaticOrderColoring n).get i j hij.ne = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  unfold dichromaticOrderColoring; rw [SimpleGraph.EdgeLabeling.get_mk]
  exact Fin.ext (by simp [Nat.max_eq_right hij.le])

lemma dichromaticOrderColoring_get_of_gt (n : ℕ) {i j : Fin (n + 1)} (hji : j < i) :
    (dichromaticOrderColoring n).get i j hji.ne' = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  rw [get_symm _ hji.ne', dichromaticOrderColoring_get_of_lt n hji]

/-- For every `n : ℕ`, `dichromaticOrderColoring n` is a feeble `{2}`-coloring on `Fin (n + 1)`. -/
theorem isFeebleColoring_dichromaticOrderColoring (n : ℕ) :
    IsFeebleColoring ({2} : Set ℕ) (dichromaticOrderColoring n) := by
  rw [isFeebleColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨0⟩, fun a ↦ ⟨0, a.succ, (Fin.succ_ne_zero a).symm, ?_⟩⟩, fun x y z hxz hzy hxy ↦ ?_⟩
  · rw [dichromaticOrderColoring_get_of_lt n (Fin.succ_pos a)]; exact Fin.ext (by simp)
  · have hv : ∀ (a b : Fin (n + 1)) (h : a ≠ b),
        ((dichromaticOrderColoring n).get a b h).val = max a.val b.val - 1 := fun a b h ↦ by
      unfold dichromaticOrderColoring; rw [SimpleGraph.EdgeLabeling.get_mk]
    have h1 := hv x z hxz; have h2 := hv z y hzy; have h3 := hv x y hxy
    rw [Set.mem_singleton_iff, ncard_triple_eq_two]; simp only [Fin.ext_iff, h1, h2, h3]
    have := Fin.val_ne_of_ne hxz; have := Fin.val_ne_of_ne hzy; have := Fin.val_ne_of_ne hxy; omega

/-- Observation `obs:2-feeble`: if `2 ∈ S`, `ChromaticAlg (Fin n) S` is feebly representable. -/
theorem isFeeblyRepresentable_of_two_mem {n : ℕ} {S : Set ℕ} (h2S : 2 ∈ S) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) S) := by
  refine isFeeblyRepresentable_mono (Set.singleton_subset_iff.mpr h2S) ?_
  rw [isFeeblyRepresentable_iff_coloring]
  exact ⟨Fin (n + 1), dichromaticOrderColoring n, isFeebleColoring_dichromaticOrderColoring n⟩

end TwoFeeble

/-! ### Chromatic degree, saturation, and Lemma `lem:extend` -/

section ExtendVertex

variable {V : Type v} {C : Type u}

/-- Proper colors appearing on edges incident to `v`. -/
def adjacentColors (c : SimpleGraph.TopEdgeLabeling V C) (v : V) : Set C :=
  {a : C | ∃ (w : V) (h : v ≠ w), c.get v w h = a}

@[simp] lemma mem_adjacentColors (c : SimpleGraph.TopEdgeLabeling V C) (v : V) (a : C) :
    a ∈ adjacentColors c v ↔ ∃ (w : V) (h : v ≠ w), c.get v w h = a := by
  unfold adjacentColors; rfl

/-- Chromatic degree `deg_χ(v)`: number of distinct proper colors incident to `v`. -/
noncomputable def chromaticDegree (c : SimpleGraph.TopEdgeLabeling V C) (v : V) : ℕ :=
  (adjacentColors c v).ncard

lemma chromaticDegree_def (c : SimpleGraph.TopEdgeLabeling V C) (v : V) :
    chromaticDegree c v = (adjacentColors c v).ncard := by unfold chromaticDegree; rfl

/-- Vertex `v` is chromatically saturated when every color in `C` is incident to `v`. -/
def IsChromaticallySaturated (c : SimpleGraph.TopEdgeLabeling V C) (v : V) : Prop :=
  ∀ a : C, ∃ (w : V) (h : v ≠ w), c.get v w h = a

@[simp] lemma isChromaticallySaturated_iff (c : SimpleGraph.TopEdgeLabeling V C) (v : V) :
    IsChromaticallySaturated c v ↔ ∀ a : C, ∃ (w : V) (h : v ≠ w), c.get v w h = a := by
  unfold IsChromaticallySaturated; rfl

lemma chromaticDegree_le {n : ℕ} (c : SimpleGraph.TopEdgeLabeling V (Fin n)) (v : V) :
    chromaticDegree c v ≤ n := by
  rw [chromaticDegree_def]
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)

lemma isChromaticallySaturated_iff_chromaticDegree_eq {n : ℕ}
    (c : SimpleGraph.TopEdgeLabeling V (Fin n)) (v : V) :
    IsChromaticallySaturated c v ↔ chromaticDegree c v = n := by
  have h1 : IsChromaticallySaturated c v ↔ adjacentColors c v = Set.univ := by
    simp [Set.eq_univ_iff_forall]
  rw [h1, chromaticDegree_def]; have huniv : (Set.univ : Set (Fin n)).ncard = n := by simp
  exact ⟨fun h ↦ by rw [h, huniv],
    fun h ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [h, huniv]) (Set.toFinite _)⟩

/-- One-step vertex-cloning extension of `c` at `v₀` with `(none, some v₀)` colored `d`. -/
noncomputable def extendVertexColoring (c : SimpleGraph.TopEdgeLabeling V C) (v₀ : V) (d : C) :
    SimpleGraph.TopEdgeLabeling (Option V) C := by
  classical
  exact SimpleGraph.EdgeLabeling.mk
    (fun x y hxy ↦ match x, y with
      | none, none => False.elim (hxy rfl)
      | none, some w => if hw : w = v₀ then d else c.get v₀ w (Ne.symm hw)
      | some u, none => if hu : u = v₀ then d else c.get v₀ u (Ne.symm hu)
      | some u, some w => c.get u w (fun h ↦ hxy (congrArg some h)))
    (fun x y hxy ↦ by
      cases x <;> cases y <;> first | exact False.elim (hxy rfl) | rfl |
        exact SimpleGraph.EdgeLabeling.get_comm _ _ _)

@[simp] lemma extendVertexColoring_get_some_some (c : SimpleGraph.TopEdgeLabeling V C) (v₀ : V)
    (d : C) {x y : V} (h : (some x : Option V) ≠ some y) :
    (extendVertexColoring c v₀ d).get (some x) (some y) h =
      c.get x y (fun hxy ↦ h (congrArg some hxy)) := by
  unfold extendVertexColoring; rw [SimpleGraph.EdgeLabeling.get_mk]

@[simp] lemma extendVertexColoring_get_none_some_self (c : SimpleGraph.TopEdgeLabeling V C) (v₀ : V)
    (d : C) : (extendVertexColoring c v₀ d).get none (some v₀) (by simp) = d := by
  unfold extendVertexColoring; rw [SimpleGraph.EdgeLabeling.get_mk]; simp

@[simp] lemma extendVertexColoring_get_none_some_ne (c : SimpleGraph.TopEdgeLabeling V C) (v₀ : V)
    (d : C) {w : V} (hw : w ≠ v₀) :
    (extendVertexColoring c v₀ d).get none (some w) (by simp) = c.get v₀ w (Ne.symm hw) := by
  unfold extendVertexColoring; rw [SimpleGraph.EdgeLabeling.get_mk]; simp [hw]

lemma adjacentColors_extendVertexColoring_some (c : SimpleGraph.TopEdgeLabeling V C) (v₀ : V)
    (d : C) :
    adjacentColors (extendVertexColoring c v₀ d) (some v₀) = insert d (adjacentColors c v₀) := by
  ext a; simp only [mem_adjacentColors, Set.mem_insert_iff]; constructor
  · rintro ⟨w, hw, hget⟩; rcases w with _ | w'
    · left; rw [get_symm _ hw, extendVertexColoring_get_none_some_self] at hget; exact hget.symm
    · right; rw [extendVertexColoring_get_some_some] at hget
      exact ⟨w', fun h ↦ hw (congrArg some h), hget⟩
  · rintro (rfl | ⟨w, hw, hget⟩)
    · exact ⟨none, by simp, by rw [get_symm, extendVertexColoring_get_none_some_self]⟩
    · exact ⟨some w, fun h ↦ hw (Option.some.inj h), by rwa [extendVertexColoring_get_some_some]⟩

lemma chromaticDegree_extendVertexColoring_some [Finite C]
    (c : SimpleGraph.TopEdgeLabeling V C) (v₀ : V) {d : C} (hd : d ∉ adjacentColors c v₀) :
    chromaticDegree (extendVertexColoring c v₀ d) (some v₀) = chromaticDegree c v₀ + 1 := by
  rw [chromaticDegree_def, chromaticDegree_def, adjacentColors_extendVertexColoring_some,
    Set.ncard_insert_of_notMem hd (Set.toFinite _)]

private lemma ncard_extend_triangle {S : Set ℕ} (h2S : 2 ∈ S)
    (c : SimpleGraph.TopEdgeLabeling V C)
    (hc : ∀ (x y z : V) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      ({c.get x z hxz, c.get z y hzy, c.get x y hxy} : Set C).ncard ∈ S)
    (v₀ : V) {d : C} (hd : d ∉ adjacentColors c v₀) {u w : V} (huw : u ≠ w)
    (hnu : (none : Option V) ≠ some u) (huwn : (some u : Option V) ≠ some w)
    (hnw : (none : Option V) ≠ some w) :
    ({(extendVertexColoring c v₀ d).get none (some u) hnu,
      (extendVertexColoring c v₀ d).get (some u) (some w) huwn,
      (extendVertexColoring c v₀ d).get none (some w) hnw} : Set C).ncard ∈ S := by
  by_cases hu : u = v₀
  · rcases hu with rfl; rw [extendVertexColoring_get_none_some_self,
      extendVertexColoring_get_some_some, extendVertexColoring_get_none_some_ne c u d huw.symm]
    have hne : d ≠ c.get u w huw := fun h ↦ hd ((mem_adjacentColors c u d).mpr ⟨w, huw, h.symm⟩)
    exact ((ncard_triple_eq_two _ _ _).mpr (Or.inr (Or.inr ⟨rfl, hne⟩))).symm ▸ h2S
  · by_cases hw : w = v₀
    · rcases hw with rfl; rw [extendVertexColoring_get_none_some_ne c w d hu,
        extendVertexColoring_get_some_some, extendVertexColoring_get_none_some_self, get_symm c huw]
      have hne : d ≠ c.get w u (Ne.symm hu) := fun h ↦
        hd ((mem_adjacentColors c w d).mpr ⟨u, Ne.symm hu, h.symm⟩)
      exact ((ncard_triple_eq_two _ _ _).mpr (Or.inl ⟨rfl, hne.symm⟩)).symm ▸ h2S
    · rw [extendVertexColoring_get_none_some_ne c v₀ d hu, extendVertexColoring_get_some_some,
        extendVertexColoring_get_none_some_ne c v₀ d hw]
      exact hc v₀ w u (Ne.symm hu) huw (Ne.symm hw)

lemma isQualColoring_extendVertexColoring {S : Set ℕ} (h2S : 2 ∈ S)
    (c : SimpleGraph.TopEdgeLabeling V C) (hc : IsQualColoring S c)
    (v₀ : V) {d : C} (hd : d ∉ adjacentColors c v₀) :
    IsQualColoring S (extendVertexColoring c v₀ d) := by
  rw [isQualColoring_iff] at hc ⊢; rcases hc with ⟨hsurj, htri⟩
  rw [isSurjectiveColoring_iff] at hsurj ⊢; refine ⟨⟨⟨none⟩, fun a ↦ ?_⟩, fun a b e ↦ ?_⟩
  · obtain ⟨x, y, hxy, hget⟩ := hsurj.2 a
    exact ⟨some x, some y, by simpa using hxy, by rwa [extendVertexColoring_get_some_some]⟩
  · constructor
    · intro hmem; obtain ⟨x, y, z, hxz, hzy, hxy, _, _, _⟩ := (htri a b e).mp hmem
      refine ⟨some x, some y, some z, fun h ↦ hxz (Option.some.inj h),
        fun h ↦ hzy (Option.some.inj h), fun h ↦ hxy (Option.some.inj h), ?_, ?_, ?_⟩ <;>
        simpa [extendVertexColoring_get_some_some]
    · rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
      have hc_tri : ∀ (p q r : V) (hpq : p ≠ r) (hqr : r ≠ q) (hpr : p ≠ q),
          ({c.get p r hpq, c.get r q hqr, c.get p q hpr} : Set C).ncard ∈ S :=
        fun p q r hpq hqr hpr ↦ (htri _ _ _).mpr ⟨p, q, r, hpq, hqr, hpr, rfl, rfl, rfl⟩
      rcases x with _ | x' <;> rcases y with _ | y' <;> rcases z with _ | z' <;>
        try first | exact False.elim (hxy rfl) | exact False.elim (hxz rfl) |
          exact False.elim (hzy rfl)
      · exact ncard_extend_triangle h2S c hc_tri v₀ hd (fun h ↦ hzy (congrArg some h)) hxz hzy hxy
      · rw [get_symm _ hxz, get_symm _ hzy, get_symm _ hxy, Set.insert_comm]
        exact ncard_extend_triangle h2S c hc_tri v₀ hd
          (fun h ↦ hxz (congrArg some h).symm) hzy.symm hxz.symm hxy.symm
      · have h := ncard_extend_triangle h2S c hc_tri v₀ hd
          (fun h ↦ hxy (congrArg some h)) hxz.symm hxy hzy
        rwa [get_symm _ hxz, Set.pair_comm]
      · simp only [extendVertexColoring_get_some_some]
        exact hc_tri x' y' z' (fun h ↦ hxz (congrArg some h))
          (fun h ↦ hzy (congrArg some h)) (fun h ↦ hxy (congrArg some h))

/-- Lemma `lem:extend`: extend any qualitative `S`-coloring (`2 ∈ S`) so `e v₀` is saturated. -/
theorem exists_saturated_qualColoring {n : ℕ} {S : Set ℕ} (h2S : 2 ∈ S)
    (c : SimpleGraph.TopEdgeLabeling V (Fin n)) (hc : IsQualColoring S c) (v₀ : V) :
    ∃ (V' : Type v) (e : V ↪ V') (c' : SimpleGraph.TopEdgeLabeling V' (Fin n)),
      (Finite V → Finite V') ∧
      (∀ (x y : V) (hxy : x ≠ y), c'.get (e x) (e y) (e.injective.ne hxy) = c.get x y hxy) ∧
      IsQualColoring S c' ∧ IsChromaticallySaturated c' (e v₀) := by
  suffices h : ∀ (k : ℕ) {W : Type v} (cw : SimpleGraph.TopEdgeLabeling W (Fin n)),
      IsQualColoring S cw → ∀ w₀ : W, n - chromaticDegree cw w₀ ≤ k →
      ∃ (W' : Type v) (e : W ↪ W') (cw' : SimpleGraph.TopEdgeLabeling W' (Fin n)),
        (Finite W → Finite W') ∧ (∀ (x y : W) (hxy : x ≠ y),
          cw'.get (e x) (e y) (e.injective.ne hxy) = cw.get x y hxy) ∧
        IsQualColoring S cw' ∧ IsChromaticallySaturated cw' (e w₀) from
    h (n - chromaticDegree c v₀) c hc v₀ le_rfl
  intro k; induction k with
  | zero =>
    exact fun {W} cw hcw w₀ hk ↦ ⟨W, Function.Embedding.refl W, cw, id, fun _ _ _ ↦ rfl, hcw,
      (isChromaticallySaturated_iff_chromaticDegree_eq cw w₀).mpr
        (by have := chromaticDegree_le cw w₀; omega)⟩
  | succ k ih =>
    intro W cw hcw w₀ hk; by_cases hsat : IsChromaticallySaturated cw w₀
    · exact ⟨W, Function.Embedding.refl W, cw, id, fun _ _ _ ↦ rfl, hcw, hsat⟩
    · rw [isChromaticallySaturated_iff] at hsat; push Not at hsat; obtain ⟨d, hd_not⟩ := hsat
      have hd : d ∉ adjacentColors cw w₀ := fun h ↦
        let ⟨w, hw, hget⟩ := (mem_adjacentColors cw w₀ d).mp h; hd_not w hw hget
      obtain ⟨W', e', cw', hfin, hagree, hqc', hsat'⟩ := ih (extendVertexColoring cw w₀ d)
        (isQualColoring_extendVertexColoring h2S cw hcw w₀ hd) (some w₀)
        (by rw [chromaticDegree_extendVertexColoring_some cw w₀ hd]; omega)
      exact ⟨W', Function.Embedding.trans ⟨some, Option.some_injective W⟩ e', cw',
        fun _ ↦ hfin (inferInstance : Finite (Option W)), fun x y hxy ↦ by
          simpa [extendVertexColoring_get_some_some] using
            hagree (some x) (some y) (fun h ↦ hxy (Option.some.inj h)), hqc', hsat'⟩

end ExtendVertex

/-! ### Naturally ordered subgraphs and Lemma `lem:order` -/

section NaturalOrder

/-- A naturally ordered subgraph `G` of size `n + 1` inside `(V, c)`: `v : Fin (n + 1) ↪ V`
with `(v i, v j)` colored `j - 1` (0-indexed) whenever `i < j`. -/
@[ext] structure NaturallyOrderedSubgraph {V : Type v} {n : ℕ}
    (c : SimpleGraph.TopEdgeLabeling V (Fin n)) where
  /-- Vertex embedding `{0, ..., n} ↪ V`. -/
  v : Fin (n + 1) ↪ V
  /-- Coloring law: for `i < j`, edge `(v i, v j)` has color `j - 1`. -/
  edge_eq : ∀ {i j : Fin (n + 1)} (hij : i < j),
    c.get (v i) (v j) (v.injective.ne hij.ne) = ⟨j.val - 1, by have := j.isLt; omega⟩

namespace NaturallyOrderedSubgraph

variable {V : Type v} {n : ℕ} {c : SimpleGraph.TopEdgeLabeling V (Fin n)}

lemma ne (G : NaturallyOrderedSubgraph c) {i j : Fin (n + 1)} (hij : i ≠ j) :
    G.v i ≠ G.v j := G.v.injective.ne hij

lemma ne_of_notMem (G : NaturallyOrderedSubgraph c) {u : V} (hu : u ∉ Set.range G.v)
    (i : Fin (n + 1)) : u ≠ G.v i := fun h ↦ hu ⟨i, h.symm⟩

lemma get_of_lt (G : NaturallyOrderedSubgraph c) {i j : Fin (n + 1)} (hij : i < j) :
    c.get (G.v i) (G.v j) (G.ne hij.ne) = ⟨j.val - 1, by have := j.isLt; omega⟩ := G.edge_eq hij

lemma get_of_gt (G : NaturallyOrderedSubgraph c) {i j : Fin (n + 1)} (hji : j < i) :
    c.get (G.v i) (G.v j) (G.ne hji.ne') = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  rw [get_symm c (G.ne hji.ne'), G.get_of_lt hji]

lemma get_succ_of_lt (G : NaturallyOrderedSubgraph c) {i : Fin (n + 1)} {k : Fin n}
    (hik : i < k.succ) : c.get (G.v i) (G.v k.succ) (G.ne hik.ne) = k := by
  rw [G.get_of_lt hik]; exact Fin.ext (by simp)

/-- Canonical naturally ordered subgraph inhabiting `dichromaticOrderColoring n`. -/
def canonical (n : ℕ) : NaturallyOrderedSubgraph (dichromaticOrderColoring n) where
  v := Function.Embedding.refl (Fin (n + 1))
  edge_eq hij := dichromaticOrderColoring_get_of_lt n hij

end NaturallyOrderedSubgraph

variable {V : Type v} {n : ℕ}

/-- Edge-induced strict relation `v_i ⊏ v_j`: `j ≠ 0`, `i ≠ j`, and `c(v_i, v_j) = j.pred`. -/
def saturatedOrderRel (c : SimpleGraph.TopEdgeLabeling V (Fin n)) (v : Fin (n + 1) ↪ V)
    (i j : Fin (n + 1)) : Prop :=
  ∃ (hj : j ≠ 0) (hij : i ≠ j), c.get (v i) (v j) (v.injective.ne hij) = Fin.pred j hj

lemma saturatedOrderRel_iff (c : SimpleGraph.TopEdgeLabeling V (Fin n)) (v : Fin (n + 1) ↪ V)
    (i j : Fin (n + 1)) : saturatedOrderRel c v i j ↔
      ∃ (hj : j ≠ 0) (hij : i ≠ j), c.get (v i) (v j) (v.injective.ne hij) = Fin.pred j hj := by
  unfold saturatedOrderRel; rfl

/-- Lemma `lem:order`: `saturatedOrderRel c v` is a strict total order on `Fin (n + 1)`. -/
theorem isStrictTotalOrder_saturatedOrderRel (c : SimpleGraph.TopEdgeLabeling V (Fin n))
    (hc : HasOnlyDichromaticTriangles c) (v : Fin (n + 1) ↪ V)
    (hv : ∀ k : Fin n, c.get (v 0) (v k.succ) (v.injective.ne (Fin.succ_ne_zero k).symm) = k) :
    IsStrictTotalOrder (Fin (n + 1)) (saturatedOrderRel c v) := by
  have hv_pred : ∀ {j : Fin (n + 1)} (hj : j ≠ 0),
      c.get (v 0) (v j) (v.injective.ne (Ne.symm hj)) = Fin.pred j hj := fun {j} hj ↦ by
    simpa only [Fin.succ_pred] using hv (Fin.pred j hj)
  have hpred_inj : ∀ {a b : Fin (n + 1)} (ha : a ≠ 0) (hb : b ≠ 0),
      a ≠ b → Fin.pred a ha ≠ Fin.pred b hb := fun ha hb hab heq ↦
    hab (by simpa [Fin.succ_pred] using congrArg Fin.succ heq)
  have hirrefl : Std.Irrefl (saturatedOrderRel c v) :=
    ⟨fun _ h ↦ ((saturatedOrderRel_iff _ _ _ _).mp h).2.1 rfl⟩
  have htrans : IsTrans (Fin (n + 1)) (saturatedOrderRel c v) := ⟨fun p q r hpq hqr ↦ by
    rcases (saturatedOrderRel_iff _ _ _ _).mp hpq with ⟨hq0, hpq_ne, hpq_col⟩
    rcases (saturatedOrderRel_iff _ _ _ _).mp hqr with ⟨hr0, hqr_ne, hqr_col⟩
    rw [saturatedOrderRel_iff]
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨hr0, Ne.symm hr0, hv_pred hr0⟩
    · by_cases hpr : p = r
      · subst hpr; rw [get_symm c (v.injective.ne hpq_ne)] at hpq_col
        exact False.elim (hpred_inj hq0 hr0 (Ne.symm hpq_ne) (hpq_col.symm.trans hqr_col))
      · refine ⟨hr0, hpr, ?_⟩
        have hcol := hc.eq_of_inter (v.injective.ne (Ne.symm hpr))
          (v.injective.ne hr0) (v.injective.ne hp0) (v.injective.ne (Ne.symm hqr_ne))
          (v.injective.ne hpq_ne) (hpred_inj hp0 hq0 hpq_ne) (hpred_inj hr0 hp0 (Ne.symm hpr))
          (hpred_inj hr0 hq0 (Ne.symm hqr_ne)) (by rw [get_symm]; exact hv_pred hr0)
          (by rw [get_symm]; exact hv_pred hp0) (by rw [get_symm]; exact hqr_col) hpq_col
        rwa [get_symm] at hcol⟩
  have htrich : Std.Trichotomous (saturatedOrderRel c v) := ⟨fun p q hpq hqp ↦ by
    by_contra hne
    rcases eq_or_ne p 0 with rfl | hp0
    · exact hpq ((saturatedOrderRel_iff _ _ _ _).mpr ⟨Ne.symm hne, hne, hv_pred _⟩)
    · rcases eq_or_ne q 0 with rfl | hq0
      · exact hqp ((saturatedOrderRel_iff _ _ _ _).mpr ⟨hp0, Ne.symm hne, hv_pred _⟩)
      · have hmem := hc.mem_pair_of_ne (v.injective.ne hne) (v.injective.ne hp0)
          (v.injective.ne hq0) (by rw [get_symm c (v.injective.ne hp0),
            get_symm c (v.injective.ne hq0), hv_pred hp0, hv_pred hq0]; exact hpred_inj hp0 hq0 hne)
        rw [get_symm c (v.injective.ne hp0), get_symm c (v.injective.ne hq0),
          hv_pred hp0, hv_pred hq0] at hmem
        exact hmem.elim (fun h ↦ hqp ((saturatedOrderRel_iff _ _ _ _).mpr
          ⟨hp0, Ne.symm hne, by rw [get_symm]; exact h⟩))
          fun h ↦ hpq ((saturatedOrderRel_iff _ _ _ _).mpr ⟨hq0, hne, h⟩)⟩
  exact {}

/-- Construct a color permutation `σ` and a `NaturallyOrderedSubgraph` of `c.compRight σ`
from any chromatically saturated vertex `v₀`. -/
theorem exists_naturallyOrderedSubgraph (c : SimpleGraph.TopEdgeLabeling V (Fin n))
    (hc : HasOnlyDichromaticTriangles c) {v₀ : V} (hsat : IsChromaticallySaturated c v₀) :
    ∃ (σ : Equiv.Perm (Fin n)), Nonempty (NaturallyOrderedSubgraph (c.compRight σ)) := by
  classical
  have hrep := (isChromaticallySaturated_iff c v₀).mp hsat
  let rep : Fin n → V := fun k ↦ (hrep k).choose
  have hrep_spec := fun k : Fin n ↦ (hrep k).choose_spec
  have hw_inj : Function.Injective (Fin.cases v₀ rep) := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · rfl
    · exact False.elim ((hrep_spec m).1 hij)
    · exact False.elim ((hrep_spec k).1 hij.symm)
    · congr 1
      have h {a b : V} (e : a = b) ha hb : c.get v₀ a ha = c.get v₀ b hb := by subst e; rfl
      exact (hrep_spec k).2.symm.trans ((h hij _ _).trans (hrep_spec m).2)
  let w : Fin (n + 1) ↪ V := ⟨Fin.cases v₀ rep, hw_inj⟩
  have hsto := isStrictTotalOrder_saturatedOrderRel c hc w fun k ↦ (hrep_spec k).2
  let lo := linearOrderOfSTO (saturatedOrderRel c w)
  let eo := @Fintype.orderIsoFinOfCardEq (Fin (n + 1)) lo inferInstance (n + 1) (Fintype.card_fin _)
  let e := eo.toEquiv
  have he_mono : ∀ i j, i < j → saturatedOrderRel c w (e i) (e j) :=
    fun _ _ hij ↦ @OrderIso.strictMono _ _ _ lo.toPreorder eo _ _ hij
  have he0 : e 0 = 0 := by
    by_contra hne0
    have hrel := he_mono 0 (e.symm 0)
      (Fin.pos_of_ne_zero fun h ↦ hne0 (by simpa [h] using e.apply_symm_apply 0))
    rw [e.apply_symm_apply, saturatedOrderRel_iff] at hrel; exact hrel.1 rfl
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun a ↦ (e.symm a.succ).pred fun h ↦
        Fin.succ_ne_zero a (by rw [← he0, ← h, e.apply_symm_apply])
      invFun := fun b ↦ (e b.succ).pred fun h ↦ Fin.succ_ne_zero b (e.injective (h.trans he0.symm))
      left_inv := fun a ↦ by simp only [Fin.succ_pred, e.apply_symm_apply, Fin.pred_succ]
      right_inv := fun b ↦ by simp only [Fin.succ_pred, e.symm_apply_apply, Fin.pred_succ] }
  refine ⟨σ, ⟨{ v := e.toEmbedding.trans w, edge_eq := fun {i j} hij ↦ ?_ }⟩⟩
  rcases (saturatedOrderRel_iff _ _ _ _).mp (he_mono i j hij) with ⟨hej, _, hcol⟩
  simp only [SimpleGraph.EdgeLabeling.compRight_get]; change σ (c.get (w (e i)) (w (e j)) _) = _
  rw [hcol]; dsimp [σ]; simp only [Fin.succ_pred, e.symm_apply_apply]; exact Fin.ext (by simp)

end NaturalOrder

/-! ### Largest repeat `(p, q, ℓ)` and Lemmas `lem:about-ell`, `lem:ell`, `lem:3-cases` -/

section VertexOutside

variable {V : Type v} {n : ℕ}

/-- `(p, q, ℓ)` is a largest repeat from `u ∉ G` when `p < q`, `c(u, v_p) = c(u, v_q) = ℓ`,
and all vertices `s ≠ t` with `q ≤ s, t` receive distinct colors from `u`. -/
def IsLargestRepeat (c : SimpleGraph.TopEdgeLabeling V (Fin n)) (G : NaturallyOrderedSubgraph c)
    (u : V) (hu : u ∉ Set.range G.v) (p q : Fin (n + 1)) (ℓ : Fin n) : Prop :=
  p < q ∧ c.get u (G.v p) (G.ne_of_notMem hu p) = ℓ ∧
  c.get u (G.v q) (G.ne_of_notMem hu q) = ℓ ∧
  ∀ ⦃s t : Fin (n + 1)⦄, q ≤ s → q ≤ t → s ≠ t →
    c.get u (G.v s) (G.ne_of_notMem hu s) ≠ c.get u (G.v t) (G.ne_of_notMem hu t)

lemma isLargestRepeat_iff (c : SimpleGraph.TopEdgeLabeling V (Fin n))
    (G : NaturallyOrderedSubgraph c) (u : V) (hu : u ∉ Set.range G.v)
    (p q : Fin (n + 1)) (ℓ : Fin n) :
    IsLargestRepeat c G u hu p q ℓ ↔ p < q ∧ c.get u (G.v p) (G.ne_of_notMem hu p) = ℓ ∧
      c.get u (G.v q) (G.ne_of_notMem hu q) = ℓ ∧
      ∀ ⦃s t : Fin (n + 1)⦄, q ≤ s → q ≤ t → s ≠ t →
        c.get u (G.v s) (G.ne_of_notMem hu s) ≠ c.get u (G.v t) (G.ne_of_notMem hu t) := by
  unfold IsLargestRepeat; rfl

/-- Pigeonhole on `n + 1 > n`: any `u ∉ G` admits a largest repeat `(p, q, ℓ)`. -/
theorem exists_isLargestRepeat (c : SimpleGraph.TopEdgeLabeling V (Fin n))
    (G : NaturallyOrderedSubgraph c) {u : V} (hu : u ∉ Set.range G.v) :
    ∃ (p q : Fin (n + 1)) (ℓ : Fin n), IsLargestRepeat c G u hu p q ℓ := by
  classical
  let f : Fin (n + 1) → Fin n := fun i ↦ c.get u (G.v i) (G.ne_of_notMem hu i)
  obtain ⟨s₁, s₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun q ↦ ∃ p : Fin (n + 1), p < q ∧ f p = f q
  have hS : S.Nonempty := (lt_or_gt_of_ne hne).elim
    (fun h ↦ ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₁, h, hfeq⟩⟩)
    (fun h ↦ ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₂, h, hfeq.symm⟩⟩)
  let q := S.max' hS; obtain ⟨p, hpq, hfpq⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  refine ⟨p, q, f q, (isLargestRepeat_iff c G u hu p q (f q)).mpr ⟨hpq, hfpq, rfl, ?_⟩⟩
  exact fun s t hqs hqt hst hfst ↦ (lt_or_gt_of_ne hst).elim
    (fun h ↦ (hqs.trans_lt h).not_ge
      (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, h, hfst⟩)))
    (fun h ↦ (hqt.trans_lt h).not_ge
      (Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, h, hfst.symm⟩)))

/-- Lemma `lem:about-ell`: the six edge-color equations for a largest repeat `(p, q, ℓ)` from
`u ∉ G`. -/
theorem about_ell {c : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles c)
    (G : NaturallyOrderedSubgraph c) {u : V} (hu : u ∉ Set.range G.v)
    {p q : Fin (n + 1)} {ℓ : Fin n} (hrep : IsLargestRepeat c G u hu p q ℓ) :
    (p ≠ ℓ.succ → ∀ r : Fin (n + 1), r ≤ p → c.get u (G.v r) (G.ne_of_notMem hu r) = ℓ) ∧
    (p = ℓ.succ → ∀ r : Fin (n + 1), r < p →
      c.get u (G.v r) (G.ne_of_notMem hu r) =
        ⟨q.val - 1, by have : p.val < q.val := hrep.1; have := q.isLt; omega⟩) ∧
    (∀ r r' : Fin (n + 1), r < p → r' < p →
      c.get u (G.v r) (G.ne_of_notMem hu r) = c.get u (G.v r') (G.ne_of_notMem hu r')) ∧
    (p < ℓ.succ → ℓ.succ < q →
      c.get u (G.v ℓ.succ) (G.ne_of_notMem hu ℓ.succ) =
        ⟨q.val - 1, by have : p.val < q.val := hrep.1; have := q.isLt; omega⟩) ∧
    (∀ r : Fin (n + 1), p < r → r < q → r ≠ ℓ.succ →
      c.get u (G.v r) (G.ne_of_notMem hu r) = ℓ) ∧
    (∀ (r : Fin (n + 1)) (hqr : q < r), r ≠ ℓ.succ →
      c.get u (G.v r) (G.ne_of_notMem hu r) =
        ⟨r.val - 1, by have : q.val < r.val := hqr; have := r.isLt; omega⟩) := by
  rcases (isLargestRepeat_iff c G u hu p q ℓ).mp hrep with ⟨hpq, hup, huq, hmax⟩
  have hpq_v : p.val < q.val := hpq
  have hℓ_ne_q : ℓ ≠ ⟨q.val - 1, by have := q.isLt; omega⟩ := fun heq ↦
    hc.ne_of_eq (G.ne_of_notMem hu p) (G.ne_of_notMem hu q) (G.ne hpq.ne)
      (by rw [huq, G.get_of_lt hpq, heq]) (hup.trans huq.symm)
  have hne_succ : ∀ {a : Fin (n + 1)}, a ≠ ℓ.succ → 0 < a.val →
      ℓ ≠ ⟨a.val - 1, by have := a.isLt; have := ℓ.isLt; omega⟩ := fun h1 ha h2 ↦
    h1 (Fin.ext (by have := val_of_fin_eq h2; simp only [Fin.val_succ]; omega))
  have hne_val : ∀ {a b : Fin (n + 1)} (hab : a < b), 0 < a.val →
      (⟨a.val - 1, by have : a.val < b.val := hab; have := b.isLt; omega⟩ : Fin n) ≠
        ⟨b.val - 1, by have : a.val < b.val := hab; have := b.isLt; omega⟩ :=
    fun {a b} hab ha heq ↦ by have : a.val < b.val := hab; have := Fin.mk.inj heq; omega
  have h1 : p ≠ ℓ.succ → ∀ r : Fin (n + 1), r ≤ p →
      c.get u (G.v r) (G.ne_of_notMem hu r) = ℓ := fun hne r hrp ↦
    hrp.eq_or_lt.elim (fun h ↦ h ▸ hup) fun hrp' ↦
      hc.eq_of_inter (G.ne_of_notMem hu r) (G.ne_of_notMem hu p) (G.ne hrp'.ne)
        (G.ne_of_notMem hu q) (G.ne (hrp'.trans hpq).ne) (hne_val hpq hrp'.pos)
        (hne_succ hne hrp'.pos) hℓ_ne_q hup (G.get_of_lt hrp') huq (G.get_of_lt (hrp'.trans hpq))
  have hq_opp : ∀ {x y : Fin (n + 1)} (hxq : x < q) (hxy : x ≠ y),
      c.get u (G.v y) (G.ne_of_notMem hu y) = ℓ → c.get (G.v x) (G.v y) (G.ne hxy) = ℓ →
      c.get u (G.v x) (G.ne_of_notMem hu x) = ⟨q.val - 1, by have := q.isLt; omega⟩ := by
    intro x y hxq hxy huy hxy_c
    have hmem := hc.mem_pair_of_ne (G.ne_of_notMem hu x) (G.ne_of_notMem hu q)
      (G.ne hxq.ne) (by rw [huq, G.get_of_lt hxq]; exact hℓ_ne_q)
    rw [huq, G.get_of_lt hxq] at hmem
    have hneq := hc.ne_of_eq (G.ne_of_notMem hu x) (G.ne_of_notMem hu y) (G.ne hxy)
      (huy.trans hxy_c.symm)
    exact hmem.resolve_left (by rwa [huy] at hneq)
  have h2 : p = ℓ.succ → ∀ r : Fin (n + 1), r < p →
      c.get u (G.v r) (G.ne_of_notMem hu r) = ⟨q.val - 1, by have := q.isLt; omega⟩ :=
    fun hpℓ r hrp ↦ hq_opp (hrp.trans hpq) hrp.ne (hpℓ ▸ hup)
      (by subst hpℓ; exact G.get_succ_of_lt hrp)
  refine ⟨h1, h2, fun r r' hr hr' ↦ if hpℓ : p = ℓ.succ then
        (h2 hpℓ r hr).trans (h2 hpℓ r' hr').symm
      else (h1 hpℓ r hr.le).trans (h1 hpℓ r' hr'.le).symm,
    fun hpℓ hℓq ↦ hq_opp hℓq hpℓ.ne' hup (by rw [get_symm]; exact G.get_succ_of_lt hpℓ),
    fun r hpr hrq hrℓ ↦ hc.eq_of_inter (G.ne_of_notMem hu r) (G.ne_of_notMem hu p) (G.ne hpr.ne')
      (G.ne_of_notMem hu q) (G.ne hrq.ne) (hne_val hrq hpr.pos) (hne_succ hrℓ hpr.pos)
      hℓ_ne_q hup (G.get_of_gt hpr) huq (G.get_of_lt hrq), fun r hqr hrℓ ↦ ?_⟩
  have hmem := hc.mem_pair_of_ne (G.ne_of_notMem hu r) (G.ne_of_notMem hu q) (G.ne hqr.ne')
    (by rw [huq, G.get_of_gt hqr]; exact hne_succ hrℓ (Nat.zero_lt_of_lt hqr))
  rw [huq, G.get_of_gt hqr] at hmem
  exact hmem.resolve_left fun hcol ↦ hmax le_rfl hqr.le hqr.ne (huq.trans hcol.symm)

/-- Lemma `lem:ell`: for a largest repeat `(p, q, ℓ)` from `u ∉ G`, `ℓ + 1 = q - 1` or
`ℓ + 1 = q + 1`. -/
theorem ell_eq_pred_or_succ {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : HasOnlyDichromaticTriangles c) (G : NaturallyOrderedSubgraph c) {u : V}
    (hu : u ∉ Set.range G.v) {p q : Fin (n + 1)} {ℓ : Fin n}
    (hrep : IsLargestRepeat c G u hu p q ℓ) :
    ℓ.succ.val + 1 = q.val ∨ ℓ.succ.val = q.val + 1 := by
  have hab := about_ell hc G hu hrep
  rcases (isLargestRepeat_iff c G u hu p q ℓ).mp hrep with ⟨hpq, hup, huq, hmax⟩
  have hpq_v : p.val < q.val := hpq; have hℓ_v := ℓ.val_succ
  rcases lt_trichotomy ℓ.succ q with hℓq | rfl | hqℓ
  · refine Or.inl (by_contra fun hstep ↦ ?_); have hℓq_v : ℓ.succ.val < q.val := hℓq
    have hmid : ∀ {x r : Fin (n + 1)} (hxr : x < r) (hpr : p < r) (hrq : r < q)
        (hℓr : ℓ.succ < r),
        c.get u (G.v x) (G.ne_of_notMem hu x) = ⟨q.val - 1, by have := q.isLt; omega⟩ →
        False := fun {x r} hxr hpr hrq hℓr hux ↦ by
      have : ℓ.succ.val < r.val := hℓr; have : r.val < q.val := hrq
      have hmem := hc.mem_pair_of_ne (G.ne_of_notMem hu x) (G.ne_of_notMem hu r) (G.ne hxr.ne)
        (by rw [hab.2.2.2.2.1 r hpr hrq hℓr.ne', G.get_of_lt hxr]
            exact fun h ↦ by have := val_of_fin_eq h; omega)
      rw [hab.2.2.2.2.1 r hpr hrq hℓr.ne', G.get_of_lt hxr, hux] at hmem
      exact hmem.elim (fun h ↦ by have := val_of_fin_eq h.symm; omega)
        (fun h ↦ by have := Fin.mk.inj h; omega)
    rcases lt_trichotomy p ℓ.succ with hpℓ | rfl | hℓp
    · have : p.val < ℓ.succ.val := hpℓ
      let r : Fin (n + 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
      have hℓr : ℓ.succ < r := Fin.lt_def.mpr (by dsimp [r]; omega)
      exact hmid hℓr (hpℓ.trans hℓr) (Nat.sub_lt (by omega) zero_lt_one) hℓr (hab.2.2.2.1 hpℓ hℓq)
    · let r : Fin (n + 1) := ⟨ℓ.succ.val + 1, by have := q.isLt; omega⟩
      have hpr : ℓ.succ < r := Fin.lt_def.mpr (by dsimp [r]; omega)
      exact hmid ((Fin.succ_pos ℓ).trans hpr) hpr (Fin.lt_def.mpr (by dsimp [r]; omega)) hpr
        (hab.2.1 rfl 0 (Fin.succ_pos ℓ))
    · have h0ℓ : (0 : Fin (n + 1)) < ℓ.succ := Fin.succ_pos ℓ
      have hbad := hc.ne_of_eq (G.ne_of_notMem hu ℓ.succ) (G.ne_of_notMem hu 0) (G.ne h0ℓ.ne')
        (by rw [hab.1 hℓp.ne' 0 (h0ℓ.trans hℓp).le, get_symm _ (G.ne h0ℓ.ne'),
          G.get_succ_of_lt h0ℓ])
      rw [hab.1 hℓp.ne' 0 (h0ℓ.trans hℓp).le] at hbad; exact hbad (hab.1 hℓp.ne' ℓ.succ hℓp.le)
  · exact False.elim (hc.ne_of_eq (G.ne_of_notMem hu p) (G.ne_of_notMem hu ℓ.succ) (G.ne hpq.ne)
      (by rw [huq, G.get_succ_of_lt hpq]) (hup.trans huq.symm))
  · refine Or.inr (by_contra fun hstep ↦ ?_); have hqℓ_v : q.val < ℓ.succ.val := hqℓ
    let r : Fin (n + 1) := ⟨q.val + 1, by have := ℓ.succ.isLt; omega⟩
    have hqr : q < r := Fin.lt_def.mpr (by dsimp [r]; omega)
    have hrℓ : r < ℓ.succ := Fin.lt_def.mpr (by dsimp [r]; omega)
    have hur := hab.2.2.2.2.2 r hqr hrℓ.ne
    have hmem := hc.mem_pair_of_ne (G.ne_of_notMem hu ℓ.succ) (G.ne_of_notMem hu r) (G.ne hrℓ.ne')
      (by rw [hur, get_symm _ (G.ne hrℓ.ne'), G.get_succ_of_lt hrℓ]
          exact fun h ↦ hrℓ.ne (Fin.ext (by have := val_of_fin_eq h; dsimp [r] at *; omega)))
    rw [hur, get_symm _ (G.ne hrℓ.ne'), G.get_succ_of_lt hrℓ] at hmem
    have hneℓ : c.get u (G.v ℓ.succ) (G.ne_of_notMem hu ℓ.succ) ≠ ℓ := by
      have hbad := hc.ne_of_eq (G.ne_of_notMem hu ℓ.succ) (G.ne_of_notMem hu q) (G.ne hqℓ.ne')
        (by rw [huq, get_symm _ (G.ne hqℓ.ne'), G.get_succ_of_lt hqℓ]); rwa [huq] at hbad
    exact hmax hqr.le hqℓ.le hrℓ.ne (hur.trans (hmem.resolve_right hneℓ).symm)

/-- Lemma `lem:3-cases`: for a largest repeat `(p, q, ℓ)` from `u ∉ G`, exactly one of the three
global coloring patterns holds. -/
theorem three_cases {c : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles c)
    (G : NaturallyOrderedSubgraph c) {u : V} (hu : u ∉ Set.range G.v)
    {p q : Fin (n + 1)} {ℓ : Fin n} (hrep : IsLargestRepeat c G u hu p q ℓ) :
    let C1 : Prop := ∃ hqn : q.val + 1 ≤ n,
      (∀ i : Fin (n + 1), i ≤ q → c.get u (G.v i) (G.ne_of_notMem hu i) = ⟨q.val, hqn⟩) ∧
      ((c.get u (G.v ⟨q.val + 1, by omega⟩) (G.ne_of_notMem hu _)).val < q.val) ∧
      (∀ j : Fin (n + 1), q.val + 2 ≤ j.val →
        c.get u (G.v j) (G.ne_of_notMem hu j) = ⟨j.val - 1, by have := j.isLt; omega⟩)
    let C2 : Prop := ∃ _ : 2 ≤ q.val,
      (∀ i : Fin (n + 1), (i.val + 2 ≤ q.val ∨ i = q) →
        c.get u (G.v i) (G.ne_of_notMem hu i) = ⟨q.val - 2, by have := q.isLt; omega⟩) ∧
      (c.get u (G.v ⟨q.val - 1, by have := q.isLt; omega⟩) (G.ne_of_notMem hu _) =
        ⟨q.val - 1, by have := q.isLt; omega⟩) ∧
      (∀ (j : Fin (n + 1)) (hj : q < j), c.get u (G.v j) (G.ne_of_notMem hu j) =
        ⟨j.val - 1, by have : q.val < j.val := hj; have := j.isLt; omega⟩)
    let C3 : Prop := ∃ _ : 2 ≤ q.val,
      (∀ i : Fin (n + 1), i.val + 2 ≤ q.val →
        c.get u (G.v i) (G.ne_of_notMem hu i) = ⟨q.val - 1, by have := q.isLt; omega⟩) ∧
      (c.get u (G.v ⟨q.val - 1, by have := q.isLt; omega⟩) (G.ne_of_notMem hu _) =
        ⟨q.val - 2, by have := q.isLt; omega⟩) ∧
      (c.get u (G.v q) (G.ne_of_notMem hu q) = ⟨q.val - 2, by have := q.isLt; omega⟩) ∧
      (∀ (j : Fin (n + 1)) (hj : q < j), c.get u (G.v j) (G.ne_of_notMem hu j) =
        ⟨j.val - 1, by have : q.val < j.val := hj; have := j.isLt; omega⟩)
    (C1 ∨ C2 ∨ C3) ∧ ¬(C1 ∧ C2) ∧ ¬(C1 ∧ C3) ∧ ¬(C2 ∧ C3) := by
  intro C1 C2 C3; have hab := about_ell hc G hu hrep; have hell := ell_eq_pred_or_succ hc G hu hrep
  rcases (isLargestRepeat_iff c G u hu p q ℓ).mp hrep with ⟨hpq, hup, huq, hmax⟩
  have hpq_v : p.val < q.val := hpq; have hℓ_v := ℓ.val_succ; refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hell with hpred | hsucc
    · have hq2 : 2 ≤ q.val := by omega
      have hℓ_eq : ℓ = ⟨q.val - 2, by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
      have hq1 : (⟨q.val - 1, by have := q.isLt; omega⟩ : Fin (n + 1)) = ℓ.succ :=
        Fin.ext (by dsimp; omega)
      have htail : ∀ (j : Fin (n + 1)) (hj : q < j), c.get u (G.v j) (G.ne_of_notMem hu j) =
          ⟨j.val - 1, by have : q.val < j.val := hj; have := j.isLt; omega⟩ :=
        fun j hj ↦ hab.2.2.2.2.2 j hj fun h ↦ by have : q.val < j.val := hj; rw [h] at this; omega
      rcases (Fin.le_iff_val_le_val.mpr (by omega) : p ≤ ℓ.succ).eq_or_lt with rfl | hp_lt
      · refine Or.inr (Or.inr ⟨hq2, fun i hi ↦ hab.2.1 rfl i (Fin.lt_def.mpr (by omega)),
          by rw [hq1, hup, hℓ_eq], by rw [huq, hℓ_eq], htail⟩)
      · refine Or.inr (Or.inl ⟨hq2, fun i hi ↦ ?_,
          by rw [hq1]; exact hab.2.2.2.1 hp_lt (Fin.lt_def.mpr (by omega)), htail⟩)
        exact hi.elim (fun hi ↦ if hip : i ≤ p then (hab.1 hp_lt.ne i hip).trans hℓ_eq
          else (hab.2.2.2.2.1 i (not_le.mp hip) (Fin.lt_def.mpr (by omega))
            fun h ↦ by have := congrArg Fin.val h; omega).trans hℓ_eq) fun h ↦ h ▸ huq.trans hℓ_eq
    · have hqn : q.val + 1 ≤ n := by have := ℓ.isLt; omega
      have hℓ_eq : ℓ = ⟨q.val, hqn⟩ := Fin.ext (by dsimp; omega)
      have hqℓ : q < ℓ.succ := Fin.lt_def.mpr (by omega)
      refine Or.inl ⟨hqn, fun i hiq ↦ ?_, ?_, fun j hj ↦ hab.2.2.2.2.2 j
          (Fin.lt_def.mpr (by omega)) (fun h ↦ by have := congrArg Fin.val h; omega)⟩
      · exact if hip : i ≤ p then (hab.1 (hpq.trans hqℓ).ne i hip).trans hℓ_eq
          else hiq.eq_or_lt.elim (fun h ↦ h ▸ huq.trans hℓ_eq) fun hiq' ↦
            (hab.2.2.2.2.1 i (not_le.mp hip) hiq' (hiq'.trans hqℓ).ne).trans hℓ_eq
      · rw [show (⟨q.val + 1, by omega⟩ : Fin (n + 1)) = ℓ.succ from Fin.ext (by dsimp; omega)]
        by_contra hnot; set r := c.get u (G.v ℓ.succ) (G.ne_of_notMem hu ℓ.succ)
        rcases (not_lt.mp hnot).eq_or_lt with hreq | hrgt
        · exact hmax le_rfl hqℓ.le hqℓ.ne
            (huq.trans (Fin.ext (by have := congrArg Fin.val hℓ_eq; dsimp at this; omega)).symm)
        · have hqr : q < r.succ := Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)
          have hℓr : ℓ.succ < r.succ := Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)
          exact hmax hqℓ.le hqr.le hℓr.ne ((Fin.ext (by simp) :
            r = ⟨r.succ.val - 1, by have := r.succ.isLt; omega⟩).trans
              (hab.2.2.2.2.2 r.succ hqr hℓr.ne').symm)
  · rintro ⟨⟨_, h1, _, _⟩, ⟨_, h2, _, _⟩⟩
    have := val_of_fin_eq (h1 q le_rfl); have := val_of_fin_eq (h2 q (Or.inr rfl)); omega
  · rintro ⟨⟨_, h1, _, _⟩, ⟨_, _, _, h3, _⟩⟩
    have := val_of_fin_eq (h1 q le_rfl); have := val_of_fin_eq h3; omega
  · rintro ⟨⟨_, _, h2, _⟩, ⟨_, _, h3, _, _⟩⟩
    have := val_of_fin_eq h2; have := val_of_fin_eq h3; omega

end VertexOutside

/-! ### Corollary `1-forces-n` and Lemma `lem:3-cases-n` -/

section ForcesAndTop

variable {V : Type v} {n : ℕ}

private lemma int_abs_sub_le_one {a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    |(a : ℤ) - (b : ℤ)| ≤ 1 := by
  by_cases h : 0 ≤ (a : ℤ) - (b : ℤ) <;>
    [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;> omega

/-- Corollary `1-forces-n(1)`: if `λ(u, v_i) < i`, then `λ(u, v_j) = j` for all `j > i`. -/
theorem one_forces_n_one {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : HasOnlyDichromaticTriangles c) (G : NaturallyOrderedSubgraph c) {u : V}
    (hu : u ∉ Set.range G.v) {i j : Fin (n + 1)}
    (hi : (c.get u (G.v i) (G.ne_of_notMem hu i)).val + 1 < i.val) (hij : i < j) :
    c.get u (G.v j) (G.ne_of_notMem hu j) =
      ⟨j.val - 1, by have : i.val < j.val := hij; have := j.isLt; omega⟩ := by
  have hij_v : i.val < j.val := hij; obtain ⟨p, q, ℓ, hrep⟩ := exists_isLargestRepeat c G hu
  have hgt : (∀ k : Fin (n + 1), k < q →
      k.val ≤ (c.get u (G.v k) (G.ne_of_notMem hu k)).val + 1) →
      (∀ (k : Fin (n + 1)) (hk : q < k), c.get u (G.v k) (G.ne_of_notMem hu k) =
        ⟨k.val - 1, by have : q.val < k.val := hk; have := k.isLt; omega⟩) →
      c.get u (G.v j) (G.ne_of_notMem hu j) = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
    intro hle hge; rcases lt_trichotomy i q with hiq | rfl | hqi
    · exact absurd (hle i hiq) (by omega)
    · exact hge j hij
    · have := val_of_fin_eq (hge i hqi); have : q.val < i.val := hqi; omega
  rcases (three_cases hc G hu hrep).1 with ⟨hqn, h1, _, h3⟩ | ⟨hq2, h1, h2, h3⟩ |
    ⟨hq2, h1, h2, _, h4⟩
  · by_cases hiq : i ≤ q
    · have := val_of_fin_eq (h1 i hiq); omega
    · have : q.val < i.val := not_le.mp hiq
      exact if hi1 : i.val = q.val + 1 then h3 j (by omega)
        else False.elim (by have := val_of_fin_eq (h3 i (by omega)); omega)
  · refine hgt (fun k hk ↦ ?_) h3; have : k.val < q.val := hk
    by_cases hk2 : k.val + 2 ≤ q.val
    · have := val_of_fin_eq (h1 k (Or.inl hk2)); omega
    · rw [show k = ⟨q.val - 1, by have := q.isLt; omega⟩ from Fin.ext (by dsimp; omega)]
      have := val_of_fin_eq h2; dsimp; omega
  · refine hgt (fun k hk ↦ ?_) h4; have : k.val < q.val := hk
    by_cases hk2 : k.val + 2 ≤ q.val
    · have := val_of_fin_eq (h1 k hk2); omega
    · rw [show k = ⟨q.val - 1, by have := q.isLt; omega⟩ from Fin.ext (by dsimp; omega)]
      have := val_of_fin_eq h2; dsimp; omega

/-- Corollary `1-forces-n(2)`: if `λ(u, v_j) = j` and `λ(u, v_{j-1}) = j - 1` (`j ≥ 1`), then
`λ(u, v_i) < i` for some `i < j - 1`. -/
theorem one_forces_n_two {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : HasOnlyDichromaticTriangles c) (G : NaturallyOrderedSubgraph c) {u : V}
    (hu : u ∉ Set.range G.v) {j : Fin (n + 1)} (hj : 1 ≤ j.val)
    (hcj : (c.get u (G.v j) (G.ne_of_notMem hu j)).val + 1 = j.val)
    (hcj1 : (c.get u (G.v ⟨j.val - 1, by have := j.isLt; omega⟩)
      (G.ne_of_notMem hu _)).val + 1 = j.val - 1) :
    ∃ i : Fin (n + 1), i.val + 1 < j.val ∧
      (c.get u (G.v i) (G.ne_of_notMem hu i)).val + 1 < i.val := by
  have hj_lt := j.isLt; obtain ⟨p, q, ℓ, hrep⟩ := exists_isLargestRepeat c G hu
  have hq_lt' := q.isLt; let j1 : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  have hj1_val : j1.val = j.val - 1 := rfl
  have hcj1' : (c.get u (G.v j1) (G.ne_of_notMem hu j1)).val + 1 = j.val - 1 := hcj1
  rcases (three_cases hc G hu hrep).1 with ⟨hqn, h1, h2, _⟩ | ⟨hq2, h1, h2, _⟩ |
    ⟨hq2, h1, _, h3, _⟩
  · refine ⟨⟨q.val + 1, by omega⟩, by_contra fun hnot ↦ ?_, by dsimp; omega⟩
    dsimp only at hnot; by_cases hj1q : j1 ≤ q
    · have : j1.val ≤ q.val := hj1q; have := val_of_fin_eq (h1 j1 hj1q); omega
    · have : q.val < j1.val := not_le.mp hj1q
      have heq : j1 = ⟨q.val + 1, by omega⟩ := Fin.ext (by dsimp [j1]; omega)
      rw [heq] at hcj1'; omega
  · refine ⟨q, by_contra fun hnot ↦ ?_, by have := val_of_fin_eq (h1 q (Or.inr rfl)); omega⟩
    rcases (Fin.le_iff_val_le_val.mpr (by omega : j1.val ≤ q.val)).eq_or_lt with heq | hj1q
    · rw [heq] at hcj1'; have := val_of_fin_eq (h1 q (Or.inr rfl)); omega
    · have : j1.val < q.val := hj1q; by_cases hle : j1.val + 2 ≤ q.val
      · have := val_of_fin_eq (h1 j1 (Or.inl hle)); omega
      · have heq : j1 = ⟨q.val - 1, by omega⟩ := Fin.ext (by dsimp [j1]; omega)
        rw [heq] at hcj1'; have := val_of_fin_eq h2; omega
  · refine ⟨q, by_contra fun hnot ↦ ?_, by have := val_of_fin_eq h3; omega⟩
    rcases (Fin.le_iff_val_le_val.mpr (by omega : j1.val ≤ q.val)).eq_or_lt with heq | hj1q
    · rw [heq] at hcj1'; have := val_of_fin_eq h3; omega
    · have : j1.val < q.val := hj1q; by_cases hle : j1.val + 2 ≤ q.val
      · have := val_of_fin_eq (h1 j1 hle); omega
      · have heq : j = q := Fin.ext (by omega); rw [heq] at hcj
        have := val_of_fin_eq h3; omega

/-- Corollary `1-forces-n(3)`: `|λ(u, v_0) - λ(u, v_1)| ≤ 1` for every `u ∉ G` (`1 ≤ n`). -/
theorem one_forces_n_three (hn : 1 ≤ n) {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : HasOnlyDichromaticTriangles c) (G : NaturallyOrderedSubgraph c) {u : V}
    (hu : u ∉ Set.range G.v) :
    |((c.get u (G.v 0) (G.ne_of_notMem hu 0)).val : ℤ) -
      ((c.get u (G.v ⟨1, by omega⟩) (G.ne_of_notMem hu _)).val : ℤ)| ≤ 1 := by
  obtain ⟨p, q, ℓ, hrep⟩ := exists_isLargestRepeat c G hu
  have hpq : p.val < q.val := hrep.1; have hq_lt := q.isLt
  have htwo : ∀ a b : ℕ, (a = q.val - 1 ∨ a = q.val - 2) → (b = q.val - 1 ∨ b = q.val - 2) →
      |(a : ℤ) - (b : ℤ)| ≤ 1 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> exact int_abs_sub_le_one (by omega) (by omega)
  rcases (three_cases hc G hu hrep).1 with ⟨hqn, h1, _, _⟩ | ⟨hq2, h1, h2, _⟩ |
    ⟨hq2, h1, h2, _, _⟩
  · have := val_of_fin_eq (h1 0 (Fin.zero_le q))
    have := val_of_fin_eq (h1 ⟨1, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
    exact int_abs_sub_le_one (by omega) (by omega)
  · refine htwo _ _ (Or.inr (val_of_fin_eq (h1 0 (Or.inl (by dsimp; omega))))) ?_
    by_cases hq2' : q.val = 2
    · rw [show (⟨1, by omega⟩ : Fin _) = ⟨q.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact Or.inl (val_of_fin_eq h2)
    · exact Or.inr (val_of_fin_eq (h1 ⟨1, by omega⟩ (Or.inl (by dsimp; omega))))
  · refine htwo _ _ (Or.inl (val_of_fin_eq (h1 0 (by dsimp; omega)))) ?_
    by_cases hq2' : q.val = 2
    · rw [show (⟨1, by omega⟩ : Fin _) = ⟨q.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact Or.inr (val_of_fin_eq h2)
    · exact Or.inl (val_of_fin_eq (h1 ⟨1, by omega⟩ (by dsimp; omega)))

/-- Corollary `1-forces-n`: bundled form of all three items for `u ∉ G` (`1 ≤ n`). -/
theorem one_forces_n (hn : 1 ≤ n) {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : HasOnlyDichromaticTriangles c) (G : NaturallyOrderedSubgraph c) {u : V}
    (hu : u ∉ Set.range G.v) :
    (∀ {i : Fin (n + 1)}, (c.get u (G.v i) (G.ne_of_notMem hu i)).val + 1 < i.val →
      ∀ {j : Fin (n + 1)} (hij : i < j), c.get u (G.v j) (G.ne_of_notMem hu j) =
        ⟨j.val - 1, by have : i.val < j.val := hij; have := j.isLt; omega⟩) ∧
    (∀ {j : Fin (n + 1)} (hj : 1 ≤ j.val),
      (c.get u (G.v j) (G.ne_of_notMem hu j)).val + 1 = j.val →
      (c.get u (G.v ⟨j.val - 1, by have := j.isLt; omega⟩)
        (G.ne_of_notMem hu _)).val + 1 = j.val - 1 →
      ∃ i : Fin (n + 1), i.val + 1 < j.val ∧
        (c.get u (G.v i) (G.ne_of_notMem hu i)).val + 1 < i.val) ∧
    |((c.get u (G.v 0) (G.ne_of_notMem hu 0)).val : ℤ) -
      ((c.get u (G.v ⟨1, by omega⟩) (G.ne_of_notMem hu _)).val : ℤ)| ≤ 1 :=
  ⟨fun hi _ hij ↦ one_forces_n_one hc G hu hi hij,
   fun hj hcj hcj1 ↦ one_forces_n_two hc G hu hj hcj hcj1, one_forces_n_three hn hc G hu⟩

/-- Lemma `lem:3-cases-n`: if `u ∉ G` and `λ(u, v_n) ≠ n`, then exactly one of the three top-end
configurations holds. -/
theorem three_cases_n (hn : 1 ≤ n) {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : HasOnlyDichromaticTriangles c) (G : NaturallyOrderedSubgraph c) {u : V}
    (hu : u ∉ Set.range G.v)
    (hun : c.get u (G.v (Fin.last n)) (G.ne_of_notMem hu _) ≠ ⟨n - 1, by omega⟩) :
    let N1 : Prop :=
      (∀ i : Fin (n + 1), i.val < n → c.get u (G.v i) (G.ne_of_notMem hu i) = ⟨n - 1, by omega⟩) ∧
      (c.get u (G.v (Fin.last n)) (G.ne_of_notMem hu _) ≠ ⟨n - 1, by omega⟩)
    let N2 : Prop := ∃ _ : 2 ≤ n,
      (∀ i : Fin (n + 1), (i.val + 2 ≤ n ∨ i = Fin.last n) →
        c.get u (G.v i) (G.ne_of_notMem hu i) = ⟨n - 2, by omega⟩) ∧
      (c.get u (G.v ⟨n - 1, by omega⟩) (G.ne_of_notMem hu _) = ⟨n - 1, by omega⟩)
    let N3 : Prop := ∃ _ : 2 ≤ n,
      (∀ i : Fin (n + 1), i.val + 2 ≤ n →
        c.get u (G.v i) (G.ne_of_notMem hu i) = ⟨n - 1, by omega⟩) ∧
      (c.get u (G.v ⟨n - 1, by omega⟩) (G.ne_of_notMem hu _) = ⟨n - 2, by omega⟩) ∧
      (c.get u (G.v (Fin.last n)) (G.ne_of_notMem hu _) = ⟨n - 2, by omega⟩)
    (N1 ∨ N2 ∨ N3) ∧ ¬(N1 ∧ N2) ∧ ¬(N1 ∧ N3) ∧ ¬(N2 ∧ N3) := by
  intro N1 N2 N3; refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨p, q, ℓ, hrep⟩ := exists_isLargestRepeat c G hu; have hq_lt := q.isLt
    rcases (three_cases hc G hu hrep).1 with ⟨hqn, h1, _, h3⟩ | ⟨hq2, h1, h2, h3⟩ |
      ⟨hq2, h1, h2, h3, h4⟩
    · have hq_eq : q.val = n - 1 := by by_contra hne; exact hun (h3 (Fin.last n) (by simp; omega))
      exact Or.inl ⟨fun i hi ↦ (h1 i (Fin.le_iff_val_le_val.mpr (by omega))).trans
        (Fin.ext (by dsimp; omega)), hun⟩
    · obtain rfl : q = Fin.last n :=
        by_contra fun hne ↦ hun (h3 (Fin.last n) (lt_of_le_of_ne (Fin.le_last q) hne))
      simp only [Fin.val_last] at hq2 h1 h2; exact Or.inr (Or.inl ⟨hq2, h1, h2⟩)
    · obtain rfl : q = Fin.last n :=
        by_contra fun hne ↦ hun (h4 (Fin.last n) (lt_of_le_of_ne (Fin.le_last q) hne))
      simp only [Fin.val_last] at hq2 h1 h2 h3; exact Or.inr (Or.inr ⟨hq2, h1, h2, h3⟩)
  · rintro ⟨⟨h1, _⟩, ⟨_, h2, _⟩⟩
    have := val_of_fin_eq (h1 0 (by dsimp; omega))
    have := val_of_fin_eq (h2 0 (Or.inl (by dsimp; omega))); omega
  · rintro ⟨⟨h1, _⟩, ⟨_, _, h3, _⟩⟩
    have := val_of_fin_eq (h1 ⟨n - 1, by omega⟩ (by dsimp; omega))
    have := val_of_fin_eq h3; omega
  · rintro ⟨⟨_, _, h2⟩, ⟨_, _, h3, _⟩⟩
    have := val_of_fin_eq h2; have := val_of_fin_eq h3; omega

end ForcesAndTop

end

end Papers.arxiv_2201_03098
