module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14286.ChainComplexTools
public import Papers.arxiv_2209_14286.SimplicialHomology
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Augmented Simplicial Chain Complexes, Cone Acyclicity, and Mayer-Vietoris

Purely linear-algebraic augmented simplicial chain complex engine supporting Sections 3, 4, and 6
of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum Algorithms for Topological
Data Analysis* (`arXiv:2209.14286`).

## Main definitions

* `Papers.arxiv_2209_14286.posSign`, `Papers.arxiv_2209_14286.AugFace`,
  `Papers.arxiv_2209_14286.AugChain`, `Papers.arxiv_2209_14286.augBoundary`,
  `Papers.arxiv_2209_14286.augChainComplex`, `Papers.arxiv_2209_14286.reducedBettiNumber`:
  augmented simplicial chain complex `C̃_*(K; 𝕜)` (index `0` is degree `-1`, index `k + 1` is
  degree `k`) for arbitrary `PreAbstractSimplicialComplex V`.
* `Papers.arxiv_2209_14286.IsConeApex`, `Papers.arxiv_2209_14286.augInclusionLinear`,
  `Papers.arxiv_2209_14286.augInclusionMap`, `Papers.arxiv_2209_14286.mayerVietorisSeq`.

## Main results

* `Papers.arxiv_2209_14286.reducedBettiNumber_succ_succ_eq_simplicialBettiNumber` and
  `Papers.arxiv_2209_14286.reducedBettiNumber_one_add_one`: bridge to `simplicialBettiNumber`.
* `Papers.arxiv_2209_14286.reducedBettiNumber_eq_zero_of_isCone`: cone acyclicity via an
  explicit contracting homotopy.
* `Papers.arxiv_2209_14286.reducedBettiNumber_sup_eq_of_acyclic`,
  `Papers.arxiv_2209_14286.reducedBettiNumber_sup_eq_add_of_acyclic_factor`,
  `Papers.arxiv_2209_14286.reducedBettiNumber_sup_le_add_of_acyclic_right`,
  `Papers.arxiv_2209_14286.reducedBettiNumber_sup_of_inf_bot_succ`,
  `Papers.arxiv_2209_14286.reducedBettiNumber_sup_of_inf_bot_one`: Mayer-Vietoris corollaries.
-/

public section

namespace Papers.arxiv_2209_14286

section Chains

variable {V : Type*} [LinearOrder V]

/-- Orientation sign `(-1)^{|{x ∈ s | x < a}|}` for removing `a` from `s` in increasing order. -/
@[expose] def posSign (𝕜 : Type*) [Ring 𝕜] (s : Finset V) (a : V) : 𝕜 :=
  (-1 : 𝕜) ^ (s.filter (· < a)).card

/-- Formula for `posSign 𝕜 s a` as a power of `-1`. -/
theorem posSign_eq_pow (𝕜 : Type*) [Ring 𝕜] (s : Finset V) (a : V) :
    posSign 𝕜 s a = (-1 : 𝕜) ^ (s.filter (· < a)).card :=
  rfl

/-- Key sign relation for removing two distinct elements `a < b`: removing `a` shifts the index of
`b` down by `1`, while removing `b` leaves the index of `a` unchanged. -/
private theorem posSign_erase_lt {𝕜 : Type*} [Ring 𝕜] {s : Finset V} {a b : V}
    (ha : a ∈ s) (hab : a < b) :
    posSign 𝕜 s a * posSign 𝕜 (s.erase a) b = -(posSign 𝕜 s b * posSign 𝕜 (s.erase b) a) := by
  have h1 : (s.erase b).filter (· < a) = s.filter (· < a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hxs⟩, hxa⟩ => ⟨hxs, hxa⟩,
      fun ⟨hxs, hxa⟩ => ⟨⟨ne_of_lt (lt_trans hxa hab), hxs⟩, hxa⟩⟩
  have h2 : insert a ((s.erase a).filter (· < b)) = s.filter (· < b) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨⟨_, hxs⟩, hxb⟩)
      · exact ⟨ha, hab⟩
      · exact ⟨hxs, hxb⟩
    · rintro ⟨hxs, hxb⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr ⟨⟨hxa, hxs⟩, hxb⟩
  have ha_not : a ∉ (s.erase a).filter (· < b) := by simp
  have hcard : (s.filter (· < b)).card = ((s.erase a).filter (· < b)).card + 1 := by
    rw [← h2, Finset.card_insert_of_notMem ha_not]
  unfold posSign
  rw [h1, hcard, pow_succ]
  set p := (s.filter (· < a)).card
  set q := ((s.erase a).filter (· < b)).card
  have hcomm : (-1 : 𝕜) ^ p * (-1 : 𝕜) ^ q = (-1 : 𝕜) ^ q * (-1 : 𝕜) ^ p := by
    rw [← pow_add, ← pow_add, add_comm]
  calc (-1 : 𝕜) ^ p * (-1 : 𝕜) ^ q
      = (-1 : 𝕜) ^ q * (-1 : 𝕜) ^ p := hcomm
    _ = -((-1 : 𝕜) ^ q * (-1 : 𝕜) * (-1 : 𝕜) ^ p) := by simp

/-- Augmented faces of cardinality `m`: `{∅}` when `m = 0`, and `(m - 1)`-simplices of `K` when
`m ≥ 1`. -/
abbrev AugFace (K : PreAbstractSimplicialComplex V) (m : ℕ) :=
  {s : Finset V // (s = ∅ ∨ s ∈ K) ∧ s.card = m}

/-- Erasing a vertex `a ∈ s` from an `(m + 1)`-vertex augmented face yields an `m`-vertex
augmented face. -/
@[expose] def augErase {K : PreAbstractSimplicialComplex V} {m : ℕ}
    (s : AugFace K (m + 1)) {a : V} (ha : a ∈ s.1) : AugFace K m :=
  ⟨s.1.erase a, by
    have hcard : (s.1.erase a).card = m := by
      rw [Finset.card_erase_of_mem ha, s.2.2]
      omega
    refine ⟨?_, hcard⟩
    by_cases he : (s.1.erase a).Nonempty
    · right
      have hsK : s.1 ∈ K := s.2.1.resolve_left (Finset.ne_empty_of_mem ha)
      exact (K.isRelLowerSet_faces hsK).2 (Finset.erase_subset a s.1) he
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp he⟩

/-- Underlying vertex finset of `augErase s ha`. -/
theorem augErase_val {K : PreAbstractSimplicialComplex V} {m : ℕ}
    (s : AugFace K (m + 1)) {a : V} (ha : a ∈ s.1) :
    (augErase s ha).1 = s.1.erase a :=
  rfl

/-- Augmented simplicial `m`-chains `C̃_{m-1}(K; 𝕜)`. -/
abbrev AugChain (K : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Semiring 𝕜] (m : ℕ) :=
  AugFace K m →₀ 𝕜

/-- Boundary of a single `(m + 1)`-vertex augmented face. -/
@[expose] noncomputable def augBoundaryCell (K : PreAbstractSimplicialComplex V) (𝕜 : Type*)
    [Ring 𝕜] {m : ℕ} (s : AugFace K (m + 1)) : AugChain K 𝕜 m :=
  ∑ a ∈ s.1.attach, posSign 𝕜 s.1 a.1 • Finsupp.single (augErase s a.2) (1 : 𝕜)

/-- Expansion of `augBoundaryCell K 𝕜 s` as a signed sum over boundary faces. -/
theorem augBoundaryCell_eq_sum (K : PreAbstractSimplicialComplex V) (𝕜 : Type*)
    [Ring 𝕜] {m : ℕ} (s : AugFace K (m + 1)) :
    augBoundaryCell K 𝕜 s =
      ∑ a ∈ s.1.attach, posSign 𝕜 s.1 a.1 • Finsupp.single (augErase s a.2) (1 : 𝕜) :=
  rfl

/-- The augmented simplicial boundary operator `∂̃ : AugChain K 𝕜 (m + 1) →ₗ[𝕜] AugChain K 𝕜 m`. -/
noncomputable def augBoundary (K : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Ring 𝕜] (m : ℕ) :
    AugChain K 𝕜 (m + 1) →ₗ[𝕜] AugChain K 𝕜 m :=
  Finsupp.linearCombination 𝕜 (augBoundaryCell K 𝕜 (m := m))

/-- Action of `augBoundary` on a basis element. -/
@[simp]
theorem augBoundary_single (K : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Ring 𝕜] {m : ℕ}
    (s : AugFace K (m + 1)) (c : 𝕜) :
    augBoundary K 𝕜 m (Finsupp.single s c) = c • augBoundaryCell K 𝕜 s := by
  simp [augBoundary]

/-- Coefficient of `t` in `augBoundaryCell K 𝕜 s`. -/
theorem augBoundaryCell_apply (K : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Ring 𝕜] {m : ℕ}
    (s : AugFace K (m + 1)) (t : AugFace K m) :
    augBoundaryCell K 𝕜 s t =
      if h : ∃ a ∈ s.1, s.1.erase a = t.1 then posSign 𝕜 s.1 h.choose else 0 := by
  classical
  unfold augBoundaryCell
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨ha, heq⟩ := h.choose_spec
    rw [Finset.sum_eq_single ⟨h.choose, ha⟩]
    · have ht : augErase s ha = t := Subtype.ext heq
      simp [ht]
    · intro b _ hne
      have hne_f : augErase s b.2 ≠ t := by
        intro hEq
        have he1 : s.1.erase b.1 = s.1.erase h.choose :=
          (congrArg Subtype.val hEq).trans heq.symm
        have hb_eq : b.1 = h.choose := (Finset.erase_inj s.1 b.2).mp he1
        exact hne (Subtype.ext hb_eq)
      simp [hne_f]
    · intro hnot
      exact (hnot (Finset.mem_attach _ _)).elim
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne_f : augErase s b.2 ≠ t := by
      intro hEq
      exact h ⟨b.1, b.2, congrArg Subtype.val hEq⟩
    simp [hne_f]

/-- The augmented boundary squares to zero: `∂̃_m ∘ ∂̃_{m+1} = 0`. -/
theorem augBoundary_comp_augBoundary (K : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Ring 𝕜]
    (m : ℕ) :
    (augBoundary K 𝕜 m).comp (augBoundary K 𝕜 (m + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    augBoundary_single, one_smul]
  ext t
  simp only [Finsupp.zero_apply]
  unfold augBoundaryCell
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, augBoundary_single, one_smul, Finsupp.smul_apply, smul_eq_mul,
    augBoundaryCell_apply]
  by_cases hsub : t.1 ⊆ s.1
  · have hcard : (s.1 \ t.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, s.2.2, t.2.2]
      omega
    obtain ⟨a, b, hab, hsdiff⟩ := Finset.card_eq_two.mp hcard
    have ha_s : a ∈ s.1 := (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_self a {b})).1
    have hb_s : b ∈ s.1 :=
      (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have ha_nt : a ∉ t.1 := (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_self a {b})).2
    have hb_nt : b ∉ t.1 :=
      (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    have herase_ab : (s.1.erase a).erase b = t.1 := by
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hxb, hxa, hxs⟩
        by_contra hxt
        have hx : x ∈ s.1 \ t.1 := Finset.mem_sdiff.mpr ⟨hxs, hxt⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim hxa hxb
      · intro hxt
        exact ⟨fun h => hb_nt (h ▸ hxt), fun h => ha_nt (h ▸ hxt), hsub hxt⟩
    have herase_ba : (s.1.erase b).erase a = t.1 := by
      rw [Finset.erase_right_comm, herase_ab]
    have hsum :
        ∑ x ∈ s.1.attach, posSign 𝕜 s.1 x.1 *
            (if h : ∃ y ∈ (augErase s x.2).1, (augErase s x.2).1.erase y = t.1 then
              posSign 𝕜 (augErase s x.2).1 h.choose
            else 0) =
          posSign 𝕜 s.1 a * posSign 𝕜 (s.1.erase a) b +
            posSign 𝕜 s.1 b * posSign 𝕜 (s.1.erase b) a := by
      have hpair : ∀ x ∈ s.1.attach, x ≠ ⟨a, ha_s⟩ ∧ x ≠ ⟨b, hb_s⟩ →
          posSign 𝕜 s.1 x.1 *
            (if h : ∃ y ∈ (augErase s x.2).1, (augErase s x.2).1.erase y = t.1 then
              posSign 𝕜 (augErase s x.2).1 h.choose
            else 0) = 0 := by
        rintro x _ ⟨hxa, hxb⟩
        have hx_t : x.1 ∈ t.1 := by
          by_contra hxt
          have hx : x.1 ∈ s.1 \ t.1 := Finset.mem_sdiff.mpr ⟨x.2, hxt⟩
          rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (fun h => hxa (Subtype.ext h)) (fun h => hxb (Subtype.ext h))
        have hnot : ¬ ∃ y ∈ (augErase s x.2).1, (augErase s x.2).1.erase y = t.1 := by
          rintro ⟨y, _, hy⟩
          have hx_mem : x.1 ∈ (s.1.erase x.1).erase y := hy.symm ▸ hx_t
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1 rfl
        simp only [hnot, ↓reduceDIte, mul_zero]
      rw [Finset.sum_eq_add ⟨a, ha_s⟩ ⟨b, hb_s⟩ (fun h => hab (congrArg Subtype.val h))
        hpair (fun h => (h (Finset.mem_attach _ _)).elim)
        (fun h => (h (Finset.mem_attach _ _)).elim)]
      have hex_a : ∃ y ∈ (augErase s ha_s).1, (augErase s ha_s).1.erase y = t.1 :=
        ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb_s⟩, herase_ab⟩
      have hex_b : ∃ y ∈ (augErase s hb_s).1, (augErase s hb_s).1.erase y = t.1 :=
        ⟨a, Finset.mem_erase.mpr ⟨hab, ha_s⟩, herase_ba⟩
      simp only [hex_a, hex_b, ↓reduceDIte]
      have hca : hex_a.choose = b := by
        have hspec := hex_a.choose_spec
        exact (Finset.erase_inj (s.1.erase a) hspec.1).mp (hspec.2.trans herase_ab.symm)
      have hcb : hex_b.choose = a := by
        have hspec := hex_b.choose_spec
        exact (Finset.erase_inj (s.1.erase b) hspec.1).mp (hspec.2.trans herase_ba.symm)
      rw [hca, hcb]
      rfl
    rw [hsum]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [posSign_erase_lt ha_s hlt, neg_add_cancel]
    · rw [posSign_erase_lt hb_s hgt, add_neg_cancel]
  · refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : ¬ ∃ y ∈ (augErase s x.2).1, (augErase s x.2).1.erase y = t.1 := by
      rintro ⟨y, _, hy⟩
      apply hsub
      rw [← hy]
      exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    simp only [hnot, ↓reduceDIte, mul_zero]

/-- Equivalence between `RealizationCell K k` and `AugFace K (k + 1)`. -/
def realizationCellEquivAugFace (K : AbstractSimplicialComplex V) (k : ℕ) :
    AbstractSimplicialComplex.RealizationCell K k ≃
      AugFace K.toPreAbstractSimplicialComplex (k + 1) where
  toFun c := ⟨c.1.1, Or.inr c.1.2, c.2⟩
  invFun s :=
    ⟨⟨s.1, s.2.1.resolve_left (Finset.card_pos.mp (by omega)).ne_empty⟩, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `posSign` of the `j`-th vertex in increasing order equals `(-1)^j`. -/
private theorem posSign_vertexEmbedding {K : AbstractSimplicialComplex V} {k : ℕ} (𝕜 : Type*)
    [Ring 𝕜] (c : AbstractSimplicialComplex.RealizationCell K k) (j : Fin (k + 1)) :
    posSign 𝕜 c.1.1 (c.vertexEmbedding j) = (-1 : 𝕜) ^ (j : ℕ) := by
  unfold posSign
  congr 1
  have hEq : c.1.1.filter (· < c.vertexEmbedding j) =
      (Finset.Iio j).image c.vertexEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hxc, hxlt⟩
      have hmem : x ∈ Finset.univ.image c.vertexEmbedding := by
        simpa only [AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding] using hxc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨i, c.strictMono_vertexEmbedding.lt_iff_lt.mp hxlt, rfl⟩
    · rintro ⟨i, hij, rfl⟩
      exact ⟨c.vertexEmbedding_mem i, c.strictMono_vertexEmbedding hij⟩
  rw [hEq, Finset.card_image_of_injective _ c.vertexEmbedding.injective, Fin.card_Iio]

/-- `augBoundary` intertwines with `TauCeti.OrderedSimplicialChain.boundary` in degrees `k ≥ 0`. -/
private theorem augBoundary_intertwines (K : AbstractSimplicialComplex V) (𝕜 : Type*) [Field 𝕜]
    (k : ℕ) :
    (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 1)).comp
        (Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (realizationCellEquivAugFace K (k + 1))).toLinearMap =
      (Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (realizationCellEquivAugFace K k)).toLinearMap.comp
        (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 k) := by
  classical
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    Finsupp.domLCongr_single, augBoundary_single, one_smul,
    TauCeti.OrderedSimplicialChain.boundary_single_one]
  ext t
  rw [augBoundaryCell_apply]
  let d := (realizationCellEquivAugFace K k).symm t
  have ht : realizationCellEquivAugFace K k d = t :=
    (realizationCellEquivAugFace K k).apply_symm_apply t
  rw [← ht, Finsupp.domLCongr_apply]
  change (if h : ∃ a ∈ (realizationCellEquivAugFace K (k + 1) c).1,
        (realizationCellEquivAugFace K (k + 1) c).1.erase a = (realizationCellEquivAugFace K k d).1
      then posSign 𝕜 (realizationCellEquivAugFace K (k + 1) c).1 h.choose else 0) =
    TauCeti.OrderedSimplicialChain.boundaryCell 𝕜 c
      ((realizationCellEquivAugFace K k).symm (realizationCellEquivAugFace K k d))
  rw [Equiv.symm_apply_apply]
  by_cases hsub : d.1.1 ⊆ c.1.1
  · obtain ⟨j, hj⟩ := (c.exists_face_eq_iff_subset d).mpr hsub
    have hex : ∃ a ∈ (realizationCellEquivAugFace K (k + 1) c).1,
        (realizationCellEquivAugFace K (k + 1) c).1.erase a =
          (realizationCellEquivAugFace K k d).1 :=
      ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j, by
        simpa [realizationCellEquivAugFace] using congrArg (fun x => x.1.1) hj⟩
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = c.vertexEmbedding j := by
      have hspec := hex.choose_spec
      exact (Finset.erase_inj c.1.1 hspec.1).mp (hspec.2.trans (by
        simpa [realizationCellEquivAugFace] using congrArg (fun x => x.1.1) hj.symm))
    rw [hch, ← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    exact posSign_vertexEmbedding 𝕜 c j
  · have hnot : ¬ ∃ a ∈ (realizationCellEquivAugFace K (k + 1) c).1,
        (realizationCellEquivAugFace K (k + 1) c).1.erase a =
          (realizationCellEquivAugFace K k d).1 := by
      rintro ⟨a, _, ha⟩
      apply hsub
      rw [show d.1.1 = c.1.1.erase a from ha.symm]
      exact Finset.erase_subset _ _
    simp only [hnot, ↓reduceDIte]
    exact (TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset 𝕜 c d hsub).symm

/-- Linear map on augmented chains induced by an inclusion of subcomplexes `K ≤ L`. -/
noncomputable def augInclusionLinear {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) : AugChain K 𝕜 m →ₗ[𝕜] AugChain L 𝕜 m :=
  Finsupp.linearCombination 𝕜 fun s : AugFace K m =>
    Finsupp.single (⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩ : AugFace L m) (1 : 𝕜)

omit [LinearOrder V] in
/-- Action of `augInclusionLinear` on a single face basis vector. -/
@[simp]
theorem augInclusionLinear_single {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (s : AugFace K m) (c : 𝕜) :
    augInclusionLinear hKL 𝕜 m (Finsupp.single s c) =
      Finsupp.single ⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩ c := by
  simp [augInclusionLinear]

omit [LinearOrder V] in
/-- Evaluation of `augInclusionLinear` at a face `t` belonging to `K` (or empty). -/
theorem augInclusionLinear_apply_of_mem {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (x : AugChain K 𝕜 m) (t : AugFace L m)
    (ht : t.1 = ∅ ∨ t.1 ∈ K) :
    augInclusionLinear hKL 𝕜 m x t = x ⟨t.1, ht, t.2.2⟩ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, Finsupp.add_apply, ih₁, ih₂]
  | single s c =>
    rw [augInclusionLinear_single]
    by_cases hst : s.1 = t.1
    · have hs1 : (⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩ : AugFace L m) = t :=
        Subtype.ext hst
      have hs2 : s = ⟨t.1, ht, t.2.2⟩ := Subtype.ext hst
      rw [hs1, hs2, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hs1 : t ≠ (⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩ : AugFace L m) :=
        fun heq => hst (congrArg Subtype.val heq).symm
      have hs2 : (⟨t.1, ht, t.2.2⟩ : AugFace K m) ≠ s :=
        fun heq => hst (congrArg Subtype.val heq).symm
      rw [Finsupp.single_eq_of_ne hs1, Finsupp.single_eq_of_ne hs2]

omit [LinearOrder V] in
/-- Evaluation of `augInclusionLinear` at a face `t` outside `K` (and nonempty). -/
theorem augInclusionLinear_apply_of_notMem {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (x : AugChain K 𝕜 m) (t : AugFace L m)
    (ht : ¬(t.1 = ∅ ∨ t.1 ∈ K)) :
    augInclusionLinear hKL 𝕜 m x t = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
  | single s c =>
    rw [augInclusionLinear_single]
    have hs1 : t ≠ (⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩ : AugFace L m) := by
      intro heq
      have hst : t.1 = s.1 := congrArg Subtype.val heq
      exact ht (hst.symm ▸ s.2.1)
    rw [Finsupp.single_eq_of_ne hs1]

omit [LinearOrder V] in
/-- Injectivity of `augInclusionLinear`. -/
theorem augInclusionLinear_injective {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) :
    Function.Injective (augInclusionLinear hKL 𝕜 m) := by
  intro x y hxy
  ext s
  have h := DFunLike.congr_fun hxy ⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩
  rw [augInclusionLinear_apply_of_mem hKL 𝕜 x _ s.2.1,
    augInclusionLinear_apply_of_mem hKL 𝕜 y _ s.2.1] at h
  exact h

/-- `augInclusionLinear` commutes with `augBoundary`. -/
theorem augInclusionLinear_comm {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) :
    (augBoundary L 𝕜 m).comp (augInclusionLinear hKL 𝕜 (m + 1)) =
      (augInclusionLinear hKL 𝕜 m).comp (augBoundary K 𝕜 m) := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, augInclusionLinear_single,
    augBoundary_single, one_smul]
  unfold augBoundaryCell
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [augInclusionLinear_single, augErase]

/-- Pointwise commutation of `augInclusionLinear` with `augBoundary`. -/
theorem augInclusionLinear_comm_apply {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) (x : AugChain K 𝕜 (m + 1)) :
    augBoundary L 𝕜 m (augInclusionLinear hKL 𝕜 (m + 1) x) =
      augInclusionLinear hKL 𝕜 m (augBoundary K 𝕜 m x) :=
  LinearMap.congr_fun (augInclusionLinear_comm hKL 𝕜 m) x

end Chains

section FiniteHomology

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Finite-type instance on `AugFace K m`. -/
noncomputable local instance instFintypeAugFace (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    Fintype (AugFace K m) := by
  classical
  exact Subtype.fintype _

/-- Dimension of `AugChain K 𝕜 m` equals `Fintype.card (AugFace K m)`. -/
theorem finrank_augChain (K : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    Module.finrank 𝕜 (AugChain K 𝕜 m) = Fintype.card (AugFace K m) :=
  Module.finrank_eq_card_basis (Finsupp.basisSingleOne)

/-- The augmented simplicial chain complex of `K` over a field `𝕜` as a `FiniteChainComplex`. -/
noncomputable abbrev augChainComplex (K : PreAbstractSimplicialComplex V) (𝕜 : Type*)
    [Field 𝕜] : FiniteChainComplex 𝕜 where
  X m := AugChain K 𝕜 m
  instAdd _ := inferInstance
  instMod _ := inferInstance
  instFin _ := Module.Finite.of_basis (Finsupp.basisSingleOne)
  d m := augBoundary K 𝕜 m
  d_comp_d m := augBoundary_comp_augBoundary K 𝕜 m

/-- The reduced Betti number `dim H̃_{m-1}(K; 𝕜)` (index `0` is `H̃_{-1}`, index `k + 1` is
`H̃_k`). -/
@[expose] noncomputable def reducedBettiNumber (K : PreAbstractSimplicialComplex V)
    (𝕜 : Type*) [Field 𝕜] (m : ℕ) : ℕ :=
  (augChainComplex K 𝕜).betti m

/-- Characterization of `reducedBettiNumber` via `augChainComplex`. -/
theorem reducedBettiNumber_eq_betti (K : PreAbstractSimplicialComplex V)
    (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber K 𝕜 m = (augChainComplex K 𝕜).betti m :=
  rfl

/-- The empty complex `⊥` has `dim H̃_{-1}(⊥) = 1`. -/
theorem reducedBettiNumber_bot_zero (𝕜 : Type*) [Field 𝕜] :
    reducedBettiNumber (⊥ : PreAbstractSimplicialComplex V) 𝕜 0 = 1 := by
  rw [reducedBettiNumber, FiniteChainComplex.betti_eq]
  have hcyc : Module.finrank 𝕜 ((augChainComplex (⊥ : PreAbstractSimplicialComplex V) 𝕜).cycles 0) =
      1 := by
    change Module.finrank 𝕜
      (⊤ : Submodule 𝕜 (AugChain (⊥ : PreAbstractSimplicialComplex V) 𝕜 0)) = 1
    rw [finrank_top, finrank_augChain]
    have : Unique (AugFace (⊥ : PreAbstractSimplicialComplex V) 0) :=
      { default := ⟨∅, Or.inl rfl, rfl⟩
        uniq := fun s => Subtype.ext (Finset.card_eq_zero.mp s.2.2) }
    exact Fintype.card_unique
  have hbdry :
      Module.finrank 𝕜 ((augChainComplex (⊥ : PreAbstractSimplicialComplex V) 𝕜).boundaries 0) =
        0 := by
    have : IsEmpty (AugFace (⊥ : PreAbstractSimplicialComplex V) 1) :=
      ⟨fun s => by
        have hne : s.1 ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
        exact s.2.1.resolve_left hne⟩
    have h0 : Module.finrank 𝕜 (AugChain (⊥ : PreAbstractSimplicialComplex V) 𝕜 (0 + 1)) = 0 := by
      rw [finrank_augChain]
      exact Fintype.card_eq_zero
    have hle := LinearMap.finrank_range_le
      (augBoundary (⊥ : PreAbstractSimplicialComplex V) 𝕜 0)
    change Module.finrank 𝕜
      (LinearMap.range (augBoundary (⊥ : PreAbstractSimplicialComplex V) 𝕜 0)) = 0
    omega
  rw [hcyc, hbdry]

/-- All non-negative reduced Betti numbers of the empty complex `⊥` vanish. -/
theorem reducedBettiNumber_bot_succ (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber (⊥ : PreAbstractSimplicialComplex V) 𝕜 (m + 1) = 0 := by
  rw [reducedBettiNumber, FiniteChainComplex.betti_eq]
  have : IsEmpty (AugFace (⊥ : PreAbstractSimplicialComplex V) (m + 1)) :=
    ⟨fun s => by
      have hne : s.1 ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
      exact s.2.1.resolve_left hne⟩
  have h0 : Module.finrank 𝕜 (AugChain (⊥ : PreAbstractSimplicialComplex V) 𝕜 (m + 1)) = 0 := by
    rw [finrank_augChain]
    exact Fintype.card_eq_zero
  have hle : Module.finrank 𝕜
      ((augChainComplex (⊥ : PreAbstractSimplicialComplex V) 𝕜).cycles (m + 1)) ≤ 0 :=
    h0 ▸ Submodule.finrank_le _
  omega

/-- Any complex containing at least one vertex has `β̃_{-1}(K) = 0`. -/
theorem reducedBettiNumber_zero_of_singleton_mem {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K) (𝕜 : Type*) [Field 𝕜] :
    reducedBettiNumber K 𝕜 0 = 0 := by
  have hdim0 : Module.finrank 𝕜 (AugChain K 𝕜 0) = 1 := by
    rw [finrank_augChain]
    have : Unique (AugFace K 0) :=
      { default := ⟨∅, Or.inl rfl, rfl⟩
        uniq := fun s => Subtype.ext (Finset.card_eq_zero.mp s.2.2) }
    exact Fintype.card_unique
  let sv : AugFace K 1 := ⟨{v}, Or.inr hv, Finset.card_singleton v⟩
  let s0 : AugFace K 0 := ⟨∅, Or.inl rfl, rfl⟩
  have hsurj : Function.Surjective (augBoundary K 𝕜 0) := by
    have hact : augBoundary K 𝕜 0 (Finsupp.single sv 1) = Finsupp.single s0 1 := by
      rw [augBoundary_single, one_smul]
      ext t
      have ht : t = s0 := Subtype.ext (Finset.card_eq_zero.mp t.2.2)
      subst ht
      rw [augBoundaryCell_apply]
      have hex : ∃ a ∈ sv.1, sv.1.erase a = s0.1 :=
        ⟨v, Finset.mem_singleton_self v, by simp [sv, s0]⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = v := Finset.mem_singleton.mp hex.choose_spec.1
      rw [hch]
      simp [sv, posSign, Finset.filter_singleton]
    intro y
    refine ⟨Finsupp.single sv (y s0), ?_⟩
    rw [← Finsupp.smul_single_one, map_smul, hact]
    ext t
    have ht : t = s0 := Subtype.ext (Finset.card_eq_zero.mp t.2.2)
    subst ht
    simp
  rw [reducedBettiNumber, FiniteChainComplex.betti_eq]
  have hcyc : Module.finrank 𝕜 ((augChainComplex K 𝕜).cycles 0) = 1 := by
    change Module.finrank 𝕜 (⊤ : Submodule 𝕜 (AugChain K 𝕜 0)) = 1
    rw [finrank_top, hdim0]
  have hbdry : Module.finrank 𝕜 ((augChainComplex K 𝕜).boundaries 0) = 1 := by
    change Module.finrank 𝕜 (LinearMap.range (augBoundary K 𝕜 0)) = 1
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim0]
  omega

/-- **Bridge for `k ≥ 1`**: for any finite `AbstractSimplicialComplex`, the reduced Betti number
at index `k + 2` (degree `k + 1`) equals `simplicialBettiNumber K 𝕜 (k + 1)`. -/
theorem reducedBettiNumber_succ_succ_eq_simplicialBettiNumber
    (K : AbstractSimplicialComplex V) (𝕜 : Type*) [Field 𝕜] (k : ℕ) :
    reducedBettiNumber K.toPreAbstractSimplicialComplex 𝕜 (k + 2) =
      simplicialBettiNumber K 𝕜 (k + 1) := by
  rw [reducedBettiNumber, FiniteChainComplex.betti_eq, simplicialBettiNumber_succ_eq]
  let e := fun j => Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (realizationCellEquivAugFace K j)
  have hker :
      Module.finrank 𝕜
          ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).cycles (k + 2)) =
        Module.finrank 𝕜
          (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 k)) := by
    have hcomm := augBoundary_intertwines K 𝕜 k
    have hmap :
        Submodule.map (e (k + 1)).toLinearMap
            (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 k)) =
          LinearMap.ker (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 1)) := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h := LinearMap.congr_fun hcomm x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
        change (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 1)) ((e (k + 1)) x) = 0
        rw [show (e (k + 1)) x =
          (Finsupp.domLCongr (realizationCellEquivAugFace K (k + 1))) x from rfl, h, hx, map_zero]
      · intro hy
        refine ⟨(e (k + 1)).symm y, ?_, (e (k + 1)).apply_symm_apply y⟩
        apply (e k).injective
        have h := LinearMap.congr_fun hcomm ((e (k + 1)).symm y)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
        change (e k) _ = (e k) 0
        rw [show (e k) ((TauCeti.OrderedSimplicialChain.boundary 𝕜 k) ((e (k + 1)).symm y)) =
          (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 1))
            ((e (k + 1)) ((e (k + 1)).symm y)) from h.symm,
          LinearEquiv.apply_symm_apply, hy, map_zero]
    change Module.finrank 𝕜
      (LinearMap.ker (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 1))) = _
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hbdry :
      Module.finrank 𝕜
          ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).boundaries (k + 2)) =
        Module.finrank 𝕜
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (k + 1))) := by
    have hcomm := augBoundary_intertwines K 𝕜 (k + 1)
    have hmap :
        Submodule.map (e (k + 1)).toLinearMap
            (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (k + 1))) =
          LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 2)) := by
      rw [← LinearMap.range_comp, ← hcomm,
        LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (e (k + 2)))]
    change Module.finrank 𝕜
      (LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (k + 2))) = _
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [hker, hbdry]

/-- **Bridge for `k = 0`**: on a nonempty finite vertex set, `β̃_0(K) + 1 = β_0(K)`. -/
theorem reducedBettiNumber_one_add_one [Nonempty V]
    (K : AbstractSimplicialComplex V) (𝕜 : Type*) [Field 𝕜] :
    reducedBettiNumber K.toPreAbstractSimplicialComplex 𝕜 1 + 1 =
      simplicialBettiNumber K 𝕜 0 := by
  rw [reducedBettiNumber, FiniteChainComplex.betti_eq, simplicialBettiNumber_zero_eq]
  let e := fun j => Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (realizationCellEquivAugFace K j)
  have hdim0 : Module.finrank 𝕜 (AugChain K.toPreAbstractSimplicialComplex 𝕜 0) = 1 := by
    rw [finrank_augChain]
    have : Unique (AugFace K.toPreAbstractSimplicialComplex 0) :=
      { default := ⟨∅, Or.inl rfl, rfl⟩
        uniq := fun s => Subtype.ext (Finset.card_eq_zero.mp s.2.2) }
    exact Fintype.card_unique
  have hsurj :
      Function.Surjective (augBoundary K.toPreAbstractSimplicialComplex 𝕜 0) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    let sv : AugFace K.toPreAbstractSimplicialComplex 1 :=
      ⟨{v}, Or.inr (K.singleton_mem v), Finset.card_singleton v⟩
    let s0 : AugFace K.toPreAbstractSimplicialComplex 0 := ⟨∅, Or.inl rfl, rfl⟩
    have hact : augBoundary K.toPreAbstractSimplicialComplex 𝕜 0 (Finsupp.single sv 1) =
        Finsupp.single s0 1 := by
      rw [augBoundary_single, one_smul]
      ext t
      have ht : t = s0 := Subtype.ext (Finset.card_eq_zero.mp t.2.2)
      subst ht
      rw [augBoundaryCell_apply]
      have hex : ∃ a ∈ sv.1, sv.1.erase a = s0.1 :=
        ⟨v, Finset.mem_singleton_self v, by simp [sv, s0]⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = v := Finset.mem_singleton.mp hex.choose_spec.1
      rw [hch]
      simp [sv, posSign, Finset.filter_singleton]
    intro y
    refine ⟨Finsupp.single sv (y s0), ?_⟩
    rw [← Finsupp.smul_single_one, map_smul, hact]
    ext t
    have ht : t = s0 := Subtype.ext (Finset.card_eq_zero.mp t.2.2)
    subst ht
    simp
  have hrank0 :
      Module.finrank 𝕜
          (LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 0)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim0]
  have hdim1 : Module.finrank 𝕜 (AugChain K.toPreAbstractSimplicialComplex 𝕜 1) =
      simplexCount K.toPreAbstractSimplicialComplex 0 := by
    have : Fintype (K.RealizationCell 0) :=
      Fintype.ofEquiv _ (realizationCellEquivAugFace K 0).symm
    rw [finrank_augChain, Fintype.card_congr (realizationCellEquivAugFace K 0).symm,
      ← Nat.card_eq_fintype_card, card_realizationCell_eq_simplexCount]
  have hker :
      Module.finrank 𝕜
          ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).cycles 1) + 1 =
        simplexCount K.toPreAbstractSimplicialComplex 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (augBoundary K.toPreAbstractSimplicialComplex 𝕜 0)
    rw [hrank0, hdim1] at hrn
    change Module.finrank 𝕜
      (LinearMap.ker (augBoundary K.toPreAbstractSimplicialComplex 𝕜 0)) + 1 = _
    omega
  have hbdry :
      Module.finrank 𝕜
          ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).boundaries 1) =
        Module.finrank 𝕜
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 0)) := by
    have hcomm := augBoundary_intertwines K 𝕜 0
    have hmap :
        Submodule.map (e 0).toLinearMap
            (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 0)) =
          LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 1) := by
      rw [← LinearMap.range_comp, ← hcomm,
        LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (e 1))]
    change Module.finrank 𝕜
      (LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 1)) = _
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hle :
      Module.finrank 𝕜
          ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).boundaries 1) ≤
        Module.finrank 𝕜
          ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).cycles 1) :=
    Submodule.finrank_mono
      ((augChainComplex K.toPreAbstractSimplicialComplex 𝕜).boundaries_le_cycles 1)
  omega

/-- A vertex `v` is a cone apex of `K` if `{v} ∈ K` and `insert v s ∈ K` for every `s ∈ K`. -/
@[expose] def IsConeApex (K : PreAbstractSimplicialComplex V) (v : V) : Prop :=
  {v} ∈ K ∧ ∀ s ∈ K, insert v s ∈ K

/-- **Cone Acyclicity**: every cone has zero reduced homology in all degrees (`m : ℕ`). -/
theorem reducedBettiNumber_eq_zero_of_isCone {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : IsConeApex K v) (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber K 𝕜 m = 0 := by
  classical
  have hinsert : ∀ {r : ℕ} (s : AugFace K r), v ∉ s.1 →
      (insert v s.1 = ∅ ∨ insert v s.1 ∈ K) ∧ (insert v s.1).card = r + 1 := by
    intro r s hns
    refine ⟨Or.inr ?_, by rw [Finset.card_insert_of_notMem hns, s.2.2]⟩
    rcases s.2.1 with h0 | hsK
    · rw [h0]; simpa using hv.1
    · exact hv.2 s.1 hsK
  let coneCell : ∀ {r : ℕ}, AugFace K r → AugChain K 𝕜 (r + 1) := fun s =>
    if h : v ∉ s.1 then
      posSign 𝕜 (insert v s.1) v • Finsupp.single ⟨insert v s.1, hinsert s h⟩ (1 : 𝕜)
    else 0
  let hmap : ∀ r : ℕ, AugChain K 𝕜 r →ₗ[𝕜] AugChain K 𝕜 (r + 1) := fun r =>
    Finsupp.linearCombination 𝕜 (coneCell (r := r))
  have hhom : ∀ {r : ℕ} (s : AugFace K r),
      (augBoundary K 𝕜 r) (hmap r (Finsupp.single s 1)) +
        (match r, s with
          | 0, _ => 0
          | k + 1, s' => hmap k (augBoundary K 𝕜 k (Finsupp.single s' 1))) =
        Finsupp.single s 1 := by
    intro r s
    have hmap_single : ∀ {j : ℕ} (u : AugFace K j) (c : 𝕜),
        hmap j (Finsupp.single u c) = c • coneCell u := fun u c => by
      simp [hmap]
    rw [hmap_single, one_smul]
    by_cases hvs : v ∈ s.1
    · have hcz : coneCell s = 0 := by simp [coneCell, hvs]
      rw [hcz, map_zero, zero_add]
      cases r with
      | zero =>
        exfalso
        have h0 : s.1 = ∅ := Finset.card_eq_zero.mp s.2.2
        rw [h0] at hvs
        exact Finset.notMem_empty v hvs
      | succ k =>
        dsimp only
        rw [augBoundary_single, one_smul]
        unfold augBoundaryCell
        rw [map_sum]
        rw [Finset.sum_eq_single ⟨v, hvs⟩]
        · rw [map_smul, hmap_single, one_smul]
          have hnv : v ∉ (augErase s hvs).1 := Finset.notMem_erase v s.1
          simp only [coneCell, hnv, not_false_eq_true, ↓reduceDIte, smul_smul]
          have hins_eq : (⟨insert v (augErase s hvs).1, hinsert (augErase s hvs) hnv⟩ :
              AugFace K (k + 1)) = s := Subtype.ext (Finset.insert_erase hvs)
          rw [hins_eq, show (augErase s hvs).1 = s.1.erase v from rfl, Finset.insert_erase hvs]
          have hsq : posSign 𝕜 s.1 v * posSign 𝕜 s.1 v = 1 := by
            unfold posSign
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hsq, one_smul]
        · intro a _ hne
          rw [map_smul, hmap_single, one_smul]
          have hmem : v ∈ (augErase s a.2).1 :=
            Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hvs⟩
          simp [coneCell, hmem]
        · intro hnot
          exact (hnot (Finset.mem_attach _ _)).elim
    · have hcs : coneCell s =
          posSign 𝕜 (insert v s.1) v • Finsupp.single ⟨insert v s.1, hinsert s hvs⟩ (1 : 𝕜) := by
        simp [coneCell, hvs]
      rw [hcs, map_smul, augBoundary_single, one_smul]
      let sv : AugFace K (r + 1) := ⟨insert v s.1, hinsert s hvs⟩
      have hterm_v :
          posSign 𝕜 sv.1 v •
            (posSign 𝕜 sv.1 v •
              Finsupp.single (augErase sv (Finset.mem_insert_self v s.1)) (1 : 𝕜)) =
            Finsupp.single s 1 := by
        rw [smul_smul]
        have hsq : posSign 𝕜 sv.1 v * posSign 𝕜 sv.1 v = 1 := by
          unfold posSign
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have her : augErase sv (Finset.mem_insert_self v s.1) = s :=
          Subtype.ext (Finset.erase_insert hvs)
        rw [hsq, one_smul, her]
      cases r with
      | zero =>
        dsimp only
        rw [add_zero]
        have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp s.2.2
        have hcell : augBoundaryCell K 𝕜 sv =
            posSign 𝕜 sv.1 v •
              Finsupp.single (augErase sv (Finset.mem_insert_self v s.1)) (1 : 𝕜) := by
          unfold augBoundaryCell
          rw [Finset.sum_eq_single ⟨v, Finset.mem_insert_self v s.1⟩]
          · intro b _ hne
            exfalso
            have hb : b.1 ∈ insert v s.1 := b.2
            rw [hs0, Finset.mem_insert] at hb
            exact hb.elim (fun h => hne (Subtype.ext h)) (fun h => Finset.notMem_empty _ h)
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        change posSign 𝕜 sv.1 v • augBoundaryCell K 𝕜 sv = Finsupp.single s 1
        rw [hcell]
        exact hterm_v
      | succ k =>
        dsimp only
        rw [augBoundary_single, one_smul]
        change posSign 𝕜 sv.1 v • augBoundaryCell K 𝕜 sv + hmap k (augBoundaryCell K 𝕜 s) =
          Finsupp.single s 1
        unfold augBoundaryCell
        rw [Finset.smul_sum, map_sum]
        have hsplit :
            ∑ a ∈ sv.1.attach,
                posSign 𝕜 sv.1 v •
                  (posSign 𝕜 sv.1 a.1 • Finsupp.single (augErase sv a.2) (1 : 𝕜)) =
              Finsupp.single s 1 +
                ∑ a ∈ s.1.attach,
                  posSign 𝕜 sv.1 v •
                    (posSign 𝕜 sv.1 a.1 •
                      Finsupp.single (augErase sv (Finset.mem_insert_of_mem a.2)) (1 : 𝕜)) := by
          rw [← Finset.add_sum_erase _ _
            (Finset.mem_attach sv.1 ⟨v, Finset.mem_insert_self v s.1⟩)]
          refine congrArg₂ (· + ·) hterm_v ?_
          symm
          refine Finset.sum_bij
              (fun a _ => (⟨a.1, Finset.mem_insert_of_mem a.2⟩ : {x // x ∈ sv.1}))
              (fun a _ => Finset.mem_erase.mpr
                ⟨fun h => by
                  have hav : a.1 = v := congrArg (Subtype.val : {x // x ∈ sv.1} → V) h
                  exact hvs (hav ▸ a.2),
                  Finset.mem_attach _ _⟩)
              (fun a₁ _ a₂ _ h =>
                Subtype.ext (congrArg (Subtype.val : {x // x ∈ sv.1} → V) h))
              (fun b hb => by
                have hne : b.1 ≠ v := fun h =>
                  (Finset.mem_erase.mp hb).1 (Subtype.ext h)
                have hbs : b.1 ∈ s.1 := (Finset.mem_insert.mp b.2).resolve_left hne
                exact ⟨⟨b.1, hbs⟩, Finset.mem_attach _ _, rfl⟩)
              (fun _ _ => rfl)
        rw [hsplit, add_assoc]
        suffices hcancel :
            ∑ a ∈ s.1.attach,
                posSign 𝕜 sv.1 v •
                  (posSign 𝕜 sv.1 a.1 •
                    Finsupp.single (augErase sv (Finset.mem_insert_of_mem a.2)) (1 : 𝕜)) +
              ∑ a ∈ s.1.attach,
                hmap k (posSign 𝕜 s.1 a.1 • Finsupp.single (augErase s a.2) 1) = 0 by
          rw [hcancel, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul, hmap_single, one_smul]
        have hna : v ∉ (augErase s a.2).1 := fun h => hvs (Finset.erase_subset _ _ h)
        simp only [coneCell, hna, not_false_eq_true, ↓reduceDIte, smul_smul]
        have hne_av : a.1 ≠ v := fun h => hvs (h ▸ a.2)
        have hface_eq :
            (⟨insert v (augErase s a.2).1, hinsert (augErase s a.2) hna⟩ : AugFace K (k + 1)) =
              augErase sv (Finset.mem_insert_of_mem a.2) := by
          apply Subtype.ext
          change insert v (s.1.erase a.1) = (insert v s.1).erase a.1
          rw [Finset.erase_insert_of_ne hne_av.symm]
        rw [hface_eq, ← add_smul, show (augErase s a.2).1 = s.1.erase a.1 from rfl]
        have hsign :
            posSign 𝕜 sv.1 v * posSign 𝕜 sv.1 a.1 +
              posSign 𝕜 s.1 a.1 * posSign 𝕜 (insert v (s.1.erase a.1)) v = 0 := by
          rcases lt_or_gt_of_ne hne_av with hlt | hgt
          · have h1 : sv.1.filter (· < a.1) = s.1.filter (· < a.1) := by
              ext x
              simp only [sv, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxa⟩ =>
                  ⟨hx.resolve_left (fun h => lt_asymm hlt (h ▸ hxa)), hxa⟩,
                fun ⟨hx, hxa⟩ => ⟨Or.inr hx, hxa⟩⟩
            have h2 : insert a.1 ((insert v (s.1.erase a.1)).filter (· < v)) =
                sv.1.filter (· < v) := by
              ext x
              simp only [sv, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro (hxa | ⟨hxv_mem | ⟨_, hxs⟩, hxv⟩)
                · exact ⟨Or.inr (hxa ▸ a.2), hxa ▸ hlt⟩
                · exact absurd (hxv_mem ▸ hxv) (lt_irrefl v)
                · exact ⟨Or.inr hxs, hxv⟩
              · rintro ⟨hxv_mem | hxs, hxv⟩
                · exact absurd (hxv_mem ▸ hxv) (lt_irrefl v)
                · by_cases hxa : x = a.1
                  · exact Or.inl hxa
                  · exact Or.inr ⟨Or.inr ⟨hxa, hxs⟩, hxv⟩
            have ha_not : a.1 ∉ (insert v (s.1.erase a.1)).filter (· < v) := by
              simp [hne_av]
            have hcard : (sv.1.filter (· < v)).card =
                ((insert v (s.1.erase a.1)).filter (· < v)).card + 1 := by
              rw [← h2, Finset.card_insert_of_notMem ha_not]
            unfold posSign
            rw [h1, hcard, pow_succ]
            ring
          · have h1 : sv.1.filter (· < a.1) = insert v (s.1.filter (· < a.1)) := by
              ext x
              simp only [sv, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxa⟩ => hx.imp id (fun h => ⟨h, hxa⟩),
                fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hgt⟩)
                  (fun ⟨h, hxa⟩ => ⟨Or.inr h, hxa⟩)⟩
            have hv_not : v ∉ s.1.filter (· < a.1) := fun h => hvs (Finset.mem_filter.mp h).1
            have hcard : (sv.1.filter (· < a.1)).card = (s.1.filter (· < a.1)).card + 1 := by
              rw [h1, Finset.card_insert_of_notMem hv_not]
            have h2 : (insert v (s.1.erase a.1)).filter (· < v) = sv.1.filter (· < v) := by
              ext x
              simp only [sv, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hxv_mem | ⟨_, hxs⟩, hxv⟩
                · exact absurd (hxv_mem ▸ hxv) (lt_irrefl v)
                · exact ⟨Or.inr hxs, hxv⟩
              · rintro ⟨hxv_mem | hxs, hxv⟩
                · exact absurd (hxv_mem ▸ hxv) (lt_irrefl v)
                · exact ⟨Or.inr ⟨ne_of_lt (lt_trans hxv hgt), hxs⟩, hxv⟩
            unfold posSign
            rw [h2, hcard, pow_succ]
            ring
        rw [hsign, zero_smul]
  rw [reducedBettiNumber, FiniteChainComplex.betti_eq_zero_iff]
  intro x
  refine Quotient.inductionOn' x fun z => ?_
  rw [Submodule.Quotient.mk''_eq_mk, Submodule.Quotient.mk_eq_zero,
    FiniteChainComplex.mem_boundariesInCycles_iff]
  refine ⟨hmap m z.1, ?_⟩
  have hlin : ∀ u : AugChain K 𝕜 m,
      (augBoundary K 𝕜 m) (hmap m u) +
        (match m, u with
          | 0, _ => 0
          | k + 1, u' => hmap k (augBoundary K 𝕜 k u')) = u := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero =>
      cases m <;> simp
    | add u₁ u₂ ih₁ ih₂ =>
      cases m with
      | zero =>
        simp only [map_add, add_zero] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]
      | succ k =>
        simp only [map_add] at ih₁ ih₂ ⊢
        calc (augBoundary K 𝕜 (k + 1) (hmap (k + 1) u₁) +
                augBoundary K 𝕜 (k + 1) (hmap (k + 1) u₂)) +
              (hmap k (augBoundary K 𝕜 k u₁) + hmap k (augBoundary K 𝕜 k u₂))
            = (augBoundary K 𝕜 (k + 1) (hmap (k + 1) u₁) + hmap k (augBoundary K 𝕜 k u₁)) +
                (augBoundary K 𝕜 (k + 1) (hmap (k + 1) u₂) + hmap k (augBoundary K 𝕜 k u₂)) := by
              abel
          _ = u₁ + u₂ := by rw [ih₁, ih₂]
    | single s c =>
      rw [← Finsupp.smul_single_one]
      cases m with
      | zero =>
        simpa only [map_smul, add_zero] using congrArg (c • ·) (hhom s)
      | succ k =>
        simpa only [map_smul, smul_add] using congrArg (c • ·) (hhom s)
  have hz := hlin z.1
  cases m with
  | zero =>
    dsimp only at hz
    simpa only [add_zero] using hz
  | succ k =>
    dsimp only at hz
    have hdz : augBoundary K 𝕜 k z.1 = 0 := z.2
    rw [hdz, map_zero, add_zero] at hz
    exact hz

/-- The chain map induced by an inclusion of subcomplexes `K ≤ L`. -/
@[expose] noncomputable def augInclusionMap {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Field 𝕜] :
    FiniteChainComplex.ChainMap (augChainComplex K 𝕜) (augChainComplex L 𝕜) where
  f := augInclusionLinear hKL 𝕜
  comm := augInclusionLinear_comm hKL 𝕜

/-- **Algebraic Mayer-Vietoris short exact sequence** for any two subcomplexes `A, B`:
`0 → C̃_*(A ⊓ B) → C̃_*(A) ⊕ C̃_*(B) → C̃_*(A ⊔ B) → 0`. -/
noncomputable def mayerVietorisSeq (A B : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Field 𝕜] :
    FiniteChainComplex.ShortExactChainSeq
      (augChainComplex (A ⊓ B) 𝕜)
      ((augChainComplex A 𝕜).prod (augChainComplex B 𝕜))
      (augChainComplex (A ⊔ B) 𝕜) where
  i :=
    { f := fun m => LinearMap.prod
        (augInclusionLinear inf_le_left 𝕜 m)
        (-(augInclusionLinear inf_le_right 𝕜 m))
      comm := fun m => LinearMap.ext fun x => Prod.ext
        (augInclusionLinear_comm_apply inf_le_left 𝕜 m x)
        (by
          change augBoundary B 𝕜 m (-(augInclusionLinear inf_le_right 𝕜 (m + 1) x)) =
            -(augInclusionLinear inf_le_right 𝕜 m (augBoundary (A ⊓ B) 𝕜 m x))
          rw [map_neg, augInclusionLinear_comm_apply inf_le_right 𝕜 m x]) }
  p :=
    { f := fun m => LinearMap.coprod
        (augInclusionLinear le_sup_left 𝕜 m)
        (augInclusionLinear le_sup_right 𝕜 m)
      comm := fun m => LinearMap.ext fun ⟨a, b⟩ => by
        change augBoundary (A ⊔ B) 𝕜 m
            (augInclusionLinear le_sup_left 𝕜 (m + 1) a +
              augInclusionLinear le_sup_right 𝕜 (m + 1) b) =
          augInclusionLinear le_sup_left 𝕜 m (augBoundary A 𝕜 m a) +
            augInclusionLinear le_sup_right 𝕜 m (augBoundary B 𝕜 m b)
        rw [map_add, augInclusionLinear_comm_apply le_sup_left 𝕜 m a,
          augInclusionLinear_comm_apply le_sup_right 𝕜 m b] }
  hinj := fun m x y hxy =>
    augInclusionLinear_injective inf_le_left 𝕜 m (congrArg Prod.fst hxy)
  hsurj := fun m z => by
    classical
    change ∃ p : AugChain A 𝕜 m × AugChain B 𝕜 m,
      augInclusionLinear le_sup_left 𝕜 m p.1 + augInclusionLinear le_sup_right 𝕜 m p.2 = z
    induction z using Finsupp.induction_linear with
    | zero => exact ⟨(0, 0), by simp⟩
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨p₁, hp₁⟩ := ih₁
      obtain ⟨p₂, hp₂⟩ := ih₂
      exact ⟨p₁ + p₂, by simp only [Prod.fst_add, Prod.snd_add, map_add]; rw [← hp₁, ← hp₂]; abel⟩
    | single s c =>
      rcases s.2.1 with h0 | hAB
      · refine ⟨(Finsupp.single ⟨s.1, Or.inl h0, s.2.2⟩ c, 0), ?_⟩
        simp [augInclusionLinear_single]
      · rcases hAB with hA | hB
        · refine ⟨(Finsupp.single ⟨s.1, Or.inr hA, s.2.2⟩ c, 0), ?_⟩
          simp [augInclusionLinear_single]
        · refine ⟨(0, Finsupp.single ⟨s.1, Or.inr hB, s.2.2⟩ c), ?_⟩
          simp [augInclusionLinear_single]
  hexact := fun m => by
    classical
    ext ⟨a, b⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coprod_apply,
      LinearMap.prod_apply]
    constructor
    · rintro ⟨x, hEq⟩
      cases hEq
      ext t
      simp only [Finsupp.add_apply, Finsupp.zero_apply]
      by_cases htA : t.1 = ∅ ∨ t.1 ∈ A
      · rw [augInclusionLinear_apply_of_mem le_sup_left 𝕜 _ t htA]
        by_cases htB : t.1 = ∅ ∨ t.1 ∈ B
        · rw [augInclusionLinear_apply_of_mem le_sup_right 𝕜 _ t htB,
            LinearMap.neg_apply, Finsupp.neg_apply]
          have htAB : t.1 = ∅ ∨ t.1 ∈ A ⊓ B := by
            rcases htA with h0 | hA
            · exact Or.inl h0
            · rcases htB with h0 | hB
              · exact Or.inl h0
              · exact Or.inr ⟨hA, hB⟩
          rw [augInclusionLinear_apply_of_mem inf_le_left 𝕜 x _ htAB,
            augInclusionLinear_apply_of_mem inf_le_right 𝕜 x _ htAB]
          ring
        · rw [augInclusionLinear_apply_of_notMem le_sup_right 𝕜 _ t htB]
          have hnt : ¬(t.1 = ∅ ∨ t.1 ∈ A ⊓ B) := fun h => htB (h.imp id (fun h' => h'.2))
          rw [augInclusionLinear_apply_of_notMem inf_le_left 𝕜 x _ hnt]
          ring
      · rw [augInclusionLinear_apply_of_notMem le_sup_left 𝕜 _ t htA]
        have hnt : ¬(t.1 = ∅ ∨ t.1 ∈ A ⊓ B) := fun h => htA (h.imp id (fun h' => h'.1))
        by_cases htB : t.1 = ∅ ∨ t.1 ∈ B
        · rw [augInclusionLinear_apply_of_mem le_sup_right 𝕜 _ t htB,
            LinearMap.neg_apply, Finsupp.neg_apply,
            augInclusionLinear_apply_of_notMem inf_le_right 𝕜 x _ hnt]
          ring
        · rw [augInclusionLinear_apply_of_notMem le_sup_right 𝕜 _ t htB]
          ring
    · intro hker
      let x : AugChain (A ⊓ B) 𝕜 m :=
        Finsupp.equivFunOnFinite.symm fun s => a ⟨s.1, s.2.1.imp id (fun h => h.1), s.2.2⟩
      refine ⟨x, Prod.ext ?_ ?_⟩
      · ext s
        change augInclusionLinear inf_le_left 𝕜 m x s = a s
        by_cases hAB : s.1 = ∅ ∨ s.1 ∈ A ⊓ B
        · rw [augInclusionLinear_apply_of_mem inf_le_left 𝕜 x s hAB]
          rfl
        · rw [augInclusionLinear_apply_of_notMem inf_le_left 𝕜 x s hAB]
          have hntB : ¬(s.1 = ∅ ∨ s.1 ∈ B) := by
            intro hB
            apply hAB
            rcases s.2.1 with h0 | hA
            · exact Or.inl h0
            · rcases hB with h0 | hB'
              · exact Or.inl h0
              · exact Or.inr ⟨hA, hB'⟩
          have ht := DFunLike.congr_fun hker
            ⟨s.1, s.2.1.imp id (fun h => Or.inl h), s.2.2⟩
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at ht
          rw [augInclusionLinear_apply_of_mem le_sup_left 𝕜 a _ s.2.1,
            augInclusionLinear_apply_of_notMem le_sup_right 𝕜 b _ hntB, add_zero] at ht
          exact ht.symm
      · ext s
        change (-augInclusionLinear inf_le_right 𝕜 m) x s = b s
        rw [LinearMap.neg_apply, Finsupp.neg_apply]
        by_cases hAB : s.1 = ∅ ∨ s.1 ∈ A ⊓ B
        · rw [augInclusionLinear_apply_of_mem inf_le_right 𝕜 x s hAB]
          have hA : s.1 = ∅ ∨ s.1 ∈ A := hAB.imp id (fun h => h.1)
          have ht := DFunLike.congr_fun hker
            ⟨s.1, s.2.1.imp id (fun h => Or.inr h), s.2.2⟩
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at ht
          rw [augInclusionLinear_apply_of_mem le_sup_left 𝕜 a _ hA,
            augInclusionLinear_apply_of_mem le_sup_right 𝕜 b _ s.2.1] at ht
          change -a ⟨s.1, hA, s.2.2⟩ = b s
          exact neg_eq_iff_add_eq_zero.mpr ht
        · rw [augInclusionLinear_apply_of_notMem inf_le_right 𝕜 x s hAB, neg_zero]
          have hntA : ¬(s.1 = ∅ ∨ s.1 ∈ A) := by
            intro hA
            apply hAB
            rcases s.2.1 with h0 | hB
            · exact Or.inl h0
            · rcases hA with h0 | hA'
              · exact Or.inl h0
              · exact Or.inr ⟨hA', hB⟩
          have ht := DFunLike.congr_fun hker
            ⟨s.1, s.2.1.imp id (fun h => Or.inr h), s.2.2⟩
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at ht
          rw [augInclusionLinear_apply_of_notMem le_sup_left 𝕜 a _ hntA,
            augInclusionLinear_apply_of_mem le_sup_right 𝕜 b _ s.2.1, zero_add] at ht
          exact ht.symm

/-- Mayer-Vietoris suspension isomorphism: if `A` and `B` are both acyclic in degrees `m` and
`m + 1`, then `β̃_m(A ⊔ B) = β̃_{m-1}(A ⊓ B)`. -/
theorem reducedBettiNumber_sup_eq_of_acyclic {A B : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Field 𝕜] (m : ℕ)
    (hA₁ : reducedBettiNumber A 𝕜 (m + 1) = 0) (hA₀ : reducedBettiNumber A 𝕜 m = 0)
    (hB₁ : reducedBettiNumber B 𝕜 (m + 1) = 0) (hB₀ : reducedBettiNumber B 𝕜 m = 0) :
    reducedBettiNumber (A ⊔ B) 𝕜 (m + 1) = reducedBettiNumber (A ⊓ B) 𝕜 m := by
  have hmid₁ : ((augChainComplex A 𝕜).prod (augChainComplex B 𝕜)).betti (m + 1) = 0 := by
    rw [FiniteChainComplex.betti_prod]
    exact Nat.add_eq_zero_iff.mpr ⟨hA₁, hB₁⟩
  have hmid₀ : ((augChainComplex A 𝕜).prod (augChainComplex B 𝕜)).betti m = 0 := by
    rw [FiniteChainComplex.betti_prod]
    exact Nat.add_eq_zero_iff.mpr ⟨hA₀, hB₀⟩
  exact (mayerVietorisSeq A B 𝕜).betti_succ_eq_of_acyclic_mid m hmid₁ hmid₀

/-- Mayer-Vietoris splitting when `B` is acyclic and `A ⊓ B` factors through an acyclic
subcomplex `C ≤ A`: `β̃_m(A ⊔ B) = β̃_m(A) + β̃_{m-1}(A ⊓ B)`. -/
theorem reducedBettiNumber_sup_eq_add_of_acyclic_factor
    {A B C : PreAbstractSimplicialComplex V} (𝕜 : Type*) [Field 𝕜] (m : ℕ)
    (hB₁ : reducedBettiNumber B 𝕜 (m + 1) = 0) (hB₀ : reducedBettiNumber B 𝕜 m = 0)
    (hAB_C : A ⊓ B ≤ C) (hCA : C ≤ A)
    (hC₁ : reducedBettiNumber C 𝕜 (m + 1) = 0) (hC₀ : reducedBettiNumber C 𝕜 m = 0) :
    reducedBettiNumber (A ⊔ B) 𝕜 (m + 1) =
      reducedBettiNumber A 𝕜 (m + 1) + reducedBettiNumber (A ⊓ B) 𝕜 m := by
  let S := mayerVietorisSeq A B 𝕜
  have hi_zero : ∀ r, reducedBettiNumber B 𝕜 r = 0 → reducedBettiNumber C 𝕜 r = 0 →
      S.i.mapH r = 0 := by
    intro r hBr hCr
    refine LinearMap.ext fun x => Quotient.inductionOn' x fun z => ?_
    rw [Submodule.Quotient.mk''_eq_mk, FiniteChainComplex.ChainMap.mapH_mk,
      LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    have hzC : (augInclusionMap hAB_C 𝕜).mapH r (Submodule.Quotient.mk z) = 0 :=
      (FiniteChainComplex.betti_eq_zero_iff _ r).mp hCr _
    rw [FiniteChainComplex.ChainMap.mapH_mk, Submodule.Quotient.mk_eq_zero] at hzC
    obtain ⟨wC, hwC⟩ := hzC
    have hzB : (augInclusionMap inf_le_right 𝕜).mapH r (Submodule.Quotient.mk z) = 0 :=
      (FiniteChainComplex.betti_eq_zero_iff _ r).mp hBr _
    rw [FiniteChainComplex.ChainMap.mapH_mk, Submodule.Quotient.mk_eq_zero] at hzB
    obtain ⟨wB, hwB⟩ := hzB
    refine ⟨(augInclusionLinear hCA 𝕜 (r + 1) wC, -wB), ?_⟩
    apply Prod.ext
    · change augBoundary A 𝕜 r (augInclusionLinear hCA 𝕜 (r + 1) wC) =
        augInclusionLinear inf_le_left 𝕜 r z.1
      rw [augInclusionLinear_comm_apply hCA 𝕜 r wC]
      have hwC' : augBoundary C 𝕜 r wC = augInclusionLinear hAB_C 𝕜 r z.1 := hwC
      rw [hwC']
      ext t
      by_cases hC : t.1 = ∅ ∨ t.1 ∈ C
      · rw [augInclusionLinear_apply_of_mem hCA 𝕜 _ t hC]
        by_cases hAB : t.1 = ∅ ∨ t.1 ∈ A ⊓ B
        · rw [augInclusionLinear_apply_of_mem hAB_C 𝕜 z.1 _ hAB,
            augInclusionLinear_apply_of_mem inf_le_left 𝕜 z.1 t hAB]
        · rw [augInclusionLinear_apply_of_notMem hAB_C 𝕜 z.1 _ hAB,
            augInclusionLinear_apply_of_notMem inf_le_left 𝕜 z.1 t hAB]
      · have hnt : ¬(t.1 = ∅ ∨ t.1 ∈ A ⊓ B) := fun h => hC (h.imp id (fun h' => hAB_C h'))
        rw [augInclusionLinear_apply_of_notMem hCA 𝕜 _ t hC,
          augInclusionLinear_apply_of_notMem inf_le_left 𝕜 z.1 t hnt]
    · change augBoundary B 𝕜 r (-wB) = -(augInclusionLinear inf_le_right 𝕜 r z.1)
      have hwB' : augBoundary B 𝕜 r wB = augInclusionLinear inf_le_right 𝕜 r z.1 := hwB
      rw [map_neg, hwB']
  have hres := S.betti_succ_eq_add_of_zero_induced m (hi_zero (m + 1) hB₁ hC₁) (hi_zero m hB₀ hC₀)
  rw [FiniteChainComplex.betti_prod] at hres
  change reducedBettiNumber (A ⊔ B) 𝕜 (m + 1) =
    reducedBettiNumber A 𝕜 (m + 1) + reducedBettiNumber B 𝕜 (m + 1) +
      reducedBettiNumber (A ⊓ B) 𝕜 m at hres
  rw [hB₁, add_zero] at hres
  exact hres

/-- Mayer-Vietoris subadditivity when `B` is acyclic:
`β̃_m(A ⊔ B) ≤ β̃_m(A) + β̃_{m-1}(A ⊓ B)`. -/
theorem reducedBettiNumber_sup_le_add_of_acyclic_right
    {A B : PreAbstractSimplicialComplex V} (𝕜 : Type*) [Field 𝕜] (m : ℕ)
    (hB₁ : reducedBettiNumber B 𝕜 (m + 1) = 0) :
    reducedBettiNumber (A ⊔ B) 𝕜 (m + 1) ≤
      reducedBettiNumber A 𝕜 (m + 1) + reducedBettiNumber (A ⊓ B) 𝕜 m := by
  have hle := (mayerVietorisSeq A B 𝕜).betti_succ_le_add m
  rw [FiniteChainComplex.betti_prod] at hle
  change reducedBettiNumber (A ⊔ B) 𝕜 (m + 1) ≤
    reducedBettiNumber A 𝕜 (m + 1) + reducedBettiNumber B 𝕜 (m + 1) +
      reducedBettiNumber (A ⊓ B) 𝕜 m at hle
  rw [hB₁, add_zero] at hle
  exact hle

/-- Disjoint-union Mayer-Vietoris formula for degrees `m + 2`: when `A ⊓ B = ⊥`,
`β̃_{m+1}(A ⊔ B) = β̃_{m+1}(A) + β̃_{m+1}(B)`. -/
theorem reducedBettiNumber_sup_of_inf_bot_succ {A B : PreAbstractSimplicialComplex V}
    (hAB : A ⊓ B = ⊥) (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber (A ⊔ B) 𝕜 (m + 2) =
      reducedBettiNumber A 𝕜 (m + 2) + reducedBettiNumber B 𝕜 (m + 2) := by
  let S := mayerVietorisSeq A B 𝕜
  have hA1 : reducedBettiNumber (A ⊓ B) 𝕜 (m + 2) = 0 := by
    rw [hAB]; exact reducedBettiNumber_bot_succ 𝕜 (m + 1)
  have hA0 : reducedBettiNumber (A ⊓ B) 𝕜 (m + 1) = 0 := by
    rw [hAB]; exact reducedBettiNumber_bot_succ 𝕜 m
  have hi2 : S.i.mapH (m + 2) = 0 := LinearMap.ext fun x => by
    have hx : x = 0 := (FiniteChainComplex.betti_eq_zero_iff _ (m + 2)).mp hA1 x
    rw [hx, map_zero, LinearMap.zero_apply]
  have hi1 : S.i.mapH (m + 1) = 0 := LinearMap.ext fun x => by
    have hx : x = 0 := (FiniteChainComplex.betti_eq_zero_iff _ (m + 1)).mp hA0 x
    rw [hx, map_zero, LinearMap.zero_apply]
  have hres := S.betti_succ_eq_add_of_zero_induced (m + 1) hi2 hi1
  rw [FiniteChainComplex.betti_prod] at hres
  change reducedBettiNumber (A ⊔ B) 𝕜 (m + 2) =
    reducedBettiNumber A 𝕜 (m + 2) + reducedBettiNumber B 𝕜 (m + 2) +
      reducedBettiNumber (A ⊓ B) 𝕜 (m + 1) at hres
  rw [hA0, add_zero] at hres
  exact hres

/-- Degree-`0` disjoint-union formula: when `A ⊓ B = ⊥` and `β̃_{-1}(A) = β̃_{-1}(B) = 0`,
`β̃_0(A ⊔ B) = β̃_0(A) + β̃_0(B) + 1`. -/
theorem reducedBettiNumber_sup_of_inf_bot_one {A B : PreAbstractSimplicialComplex V}
    (hAB : A ⊓ B = ⊥) (𝕜 : Type*) [Field 𝕜]
    (hA0 : reducedBettiNumber A 𝕜 0 = 0) (hB0 : reducedBettiNumber B 𝕜 0 = 0) :
    reducedBettiNumber (A ⊔ B) 𝕜 1 =
      reducedBettiNumber A 𝕜 1 + reducedBettiNumber B 𝕜 1 + 1 := by
  let S := mayerVietorisSeq A B 𝕜
  have hI1 : reducedBettiNumber (A ⊓ B) 𝕜 1 = 0 := by
    rw [hAB]; exact reducedBettiNumber_bot_succ 𝕜 0
  have hI0 : reducedBettiNumber (A ⊓ B) 𝕜 0 = 1 := by
    rw [hAB]; exact reducedBettiNumber_bot_zero 𝕜
  have hi1 : S.i.mapH 1 = 0 := LinearMap.ext fun x => by
    have hx : x = 0 := (FiniteChainComplex.betti_eq_zero_iff _ 1).mp hI1 x
    rw [hx, map_zero, LinearMap.zero_apply]
  have hi0 : S.i.mapH 0 = 0 := LinearMap.ext fun x => by
    have hmid0 : ((augChainComplex A 𝕜).prod (augChainComplex B 𝕜)).betti 0 = 0 := by
      rw [FiniteChainComplex.betti_prod]
      change reducedBettiNumber A 𝕜 0 + reducedBettiNumber B 𝕜 0 = 0
      omega
    exact (FiniteChainComplex.betti_eq_zero_iff _ 0).mp hmid0 _
  have hres := S.betti_succ_eq_add_of_zero_induced 0 hi1 hi0
  rw [FiniteChainComplex.betti_prod] at hres
  change reducedBettiNumber (A ⊔ B) 𝕜 1 =
    reducedBettiNumber A 𝕜 1 + reducedBettiNumber B 𝕜 1 +
      reducedBettiNumber (A ⊓ B) 𝕜 0 at hres
  rw [hI0] at hres
  exact hres

end FiniteHomology

/-- Complete graphs have trivial homology: `β_0(Cl(⊤)) = 1` and `β_k(Cl(⊤)) = 0` for `k ≥ 1`. -/
theorem simplicialBettiNumber_cliqueComplex_top {V : Type*} [Finite V] [LinearOrder V] [Nonempty V]
    (𝕜 : Type*) [Field 𝕜] (k : ℕ) :
    simplicialBettiNumber (cliqueComplex (⊤ : SimpleGraph V)) 𝕜 k = if k = 0 then 1 else 0 := by
  have := Fintype.ofFinite V
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcone : IsConeApex (cliqueComplex (⊤ : SimpleGraph V)).toPreAbstractSimplicialComplex v :=
    ⟨(cliqueComplex (⊤ : SimpleGraph V)).singleton_mem v, fun s _ => by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, cliqueComplex_top]
      exact Finset.insert_nonempty v s⟩
  cases k with
  | zero =>
    simp only [↓reduceIte]
    rw [← reducedBettiNumber_one_add_one, reducedBettiNumber_eq_zero_of_isCone hcone 𝕜 1]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber,
      reducedBettiNumber_eq_zero_of_isCone hcone 𝕜 (m + 2)]

end Papers.arxiv_2209_14286
