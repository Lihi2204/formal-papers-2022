module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.BinarySplit

import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Affine Geometry $AG(3, 2)$, Acketa's Theorem, and Complete Classification

This module completes the classification of connected binary split matroids on at least two
elements from Section 5.2 of Bérczi, Király, Schwarcz, Yamaguchi, and Yokoi,
*"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`):

1. **The binary affine geometry $AG(3, 2)$ (`affineGeomZMod2`)**: homogeneous representation on
   `Fin 3 → ZMod 2`, ground-set size `8`, binarity, rank `4`, self-duality
   (`affineGeomZMod2✶ = affineGeomZMod2`), sparse-paving property, connectivity, and
   elementary-split membership.
2. **Acketa's theorem for connected binary paving matroids of rank and corank at least `3`**
   (`isPaving_binary_connected_rk_three_corank_three_classification`): every finite connected
   binary paving matroid with `3 ≤ M.rank` and `3 ≤ M✶.rank` is isomorphic to $M(K_4)$, $F_7$,
   $F_7^*$, or $AG(3, 2)$.
3. **Non-paving hypergraph classification and complete list**
   (`isIso_parallelExtUnif_of_not_isPaving`, `connected_binary_elementarySplit_iff`): every
   finite connected binary elementary split matroid on at least `2` elements belongs to one of the
   three families (a), (b), or (c), and conversely every matroid in (a), (b), or (c) is a
   connected binary elementary split matroid.

## Main declarations

- **Affine geometry $AG(3, 2)$**: `affineGeomZMod2Vec`, `affineGeomZMod2`,
  `affineGeomZMod2_ground`, `affineGeomZMod2_ncard_ground`, `isBinary_affineGeomZMod2`,
  `affineGeomZMod2_rank`, `affineGeomZMod2_dual_eq`, `affineGeomZMod2_dual_rank`,
  `affineGeomZMod2_connected`, `isPaving_affineGeomZMod2`, `isSparsePaving_affineGeomZMod2`,
  `isElementarySplit_affineGeomZMod2`.
- **Acketa's theorem**:
  `isPaving_binary_connected_rk_three_corank_three_classification`,
  `connected_isBinary_isPaving_rk_three_corank_three_iff`,
  `connected_isBinary_isSparsePaving_rk_three_corank_three_iff`.
- **Complete classification**: `isIso_parallelExtUnif_of_not_isPaving`,
  `connected_binary_elementarySplit_iff`.

## Source correspondence

In `split.tex`:  (`affineGeomZMod2`,
`isPaving_binary_connected_rk_three_corank_three_classification`,
`connected_isBinary_isPaving_rk_three_corank_three_iff`,
`connected_isBinary_isSparsePaving_rk_three_corank_three_iff`) and
(`isIso_parallelExtUnif_of_not_isPaving`, `connected_binary_elementarySplit_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Submodule Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. The Affine Geometry $AG(3, 2)$ (`affineGeomZMod2`) -/

section AffineGeomZMod2

/-- The homogeneous coordinates `(1, v)` in `Unit ⊕ Fin 3 → ZMod 2` representing $AG(3, 2)$. -/
def affineGeomZMod2Vec (v : Fin 3 → ZMod 2) : Unit ⊕ Fin 3 → ZMod 2 :=
  Sum.elim (fun _ : Unit ↦ (1 : ZMod 2)) v

/-- The rank-`4` binary affine geometry $AG(3, 2)$ on `Fin 3 → ZMod 2`. -/
def affineGeomZMod2 : Matroid (Fin 3 → ZMod 2) :=
  vectorMatroid (ZMod 2) affineGeomZMod2Vec univ

/-- The ground set of `affineGeomZMod2` is `Set.univ`. -/
@[simp, grind =]
lemma affineGeomZMod2_ground : affineGeomZMod2.E = univ := rfl

/-- $AG(3, 2)$ has `8` elements. -/
theorem affineGeomZMod2_ncard_ground : affineGeomZMod2.E.ncard = 8 := by
  rw [affineGeomZMod2_ground, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  norm_num

/-- $AG(3, 2)$ is binary. -/
theorem isBinary_affineGeomZMod2 : affineGeomZMod2.IsBinary :=
  isBinary_iff.mpr (vectorMatroid_isRepresentableOver (ZMod 2) affineGeomZMod2Vec univ)

/-- Explicit enumeration of the `8` vectors in `Fin 3 → ZMod 2`. -/
private def ag32Pt : Fin 8 → (Fin 3 → ZMod 2) :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
    ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

private lemma ag32Pt_surjective : Surjective ag32Pt := by
  intro v
  have hv : ∀ a b c : ZMod 2, ∃ i : Fin 8, ag32Pt i = ![a, b, c] := by decide
  obtain ⟨i, hi⟩ := hv (v 0) (v 1) (v 2)
  refine ⟨i, funext fun j ↦ ?_⟩
  rw [hi]; fin_cases j <;> rfl

/-- Four-tuple independence criterion for `affineGeomZMod2`: four distinct points in
`Fin 3 → ZMod 2` are affinely independent iff their sum is nonzero. -/
private lemma affineGeomZMod2_indep_four_iff {a b c d : Fin 3 → ZMod 2}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    affineGeomZMod2.Indep {a, b, c, d} ↔ a + b + c + d ≠ 0 := by
  rw [affineGeomZMod2, vectorMatroid_indep_iff, and_iff_right (subset_univ _),
    linearIndependent_quad_iff hab hac had hbc hbd hcd]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h111 : (1 : ZMod 2) + 1 + 1 ≠ 0 := by decide
  have hchar : ∀ x y : Fin 3 → ZMod 2, x + y = 0 → x = y := fun x y h ↦ by
    ext j; have hj := congr_fun h j; simp only [Pi.add_apply, Pi.zero_apply] at hj
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (x j) (y j) hj
  refine ⟨fun hlin hsum0 ↦ ?_, fun hne0 u₀ u₁ u₂ u₃ h0 ↦ ?_⟩
  · have h1 := hlin 1 1 1 1 (by
      ext (⟨⟩ | j)
      · simp only [Pi.add_apply, Pi.smul_apply, affineGeomZMod2Vec, Sum.elim_inl,
          smul_eq_mul, mul_one, Pi.zero_apply]
        rfl
      · simp only [Pi.add_apply, Pi.smul_apply, affineGeomZMod2Vec, Sum.elim_inr,
          smul_eq_mul, one_mul, Pi.zero_apply]
        exact congr_fun hsum0 j)
    exact one_ne_zero h1.1
  · have h0_unit := congr_fun h0 (Sum.inl ())
    simp only [Pi.add_apply, Pi.smul_apply, affineGeomZMod2Vec, Sum.elim_inl,
      smul_eq_mul, mul_one, Pi.zero_apply] at h0_unit
    have h0_vec : u₀ • a + u₁ • b + u₂ • c + u₃ • d = 0 := by
      ext j; simpa [affineGeomZMod2Vec] using congr_fun h0 (Sum.inr j)
    rcases hz2 u₀ with rfl | rfl <;> rcases hz2 u₁ with rfl | rfl <;>
      rcases hz2 u₂ with rfl | rfl <;> rcases hz2 u₃ with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at h0_unit h0_vec
    all_goals try exact absurd h0_unit h111
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact (hcd (hchar c d h0_vec)).elim
    · exact (hbd (hchar b d h0_vec)).elim
    · exact (hbc (hchar b c h0_vec)).elim
    · exact (had (hchar a d h0_vec)).elim
    · exact (hac (hchar a c h0_vec)).elim
    · exact (hab (hchar a b h0_vec)).elim
    · exact (hne0 h0_vec).elim

/-- $AG(3, 2)$ has rank `4`. -/
theorem affineGeomZMod2_rank : affineGeomZMod2.rank = 4 := by
  refine le_antisymm ?_ ?_
  · have h1 := vectorMatroid_rank_eq_finrank (ZMod 2) affineGeomZMod2Vec univ
    change affineGeomZMod2.rank = _ at h1
    have hle := Submodule.finrank_le (Submodule.span (ZMod 2) (affineGeomZMod2Vec '' univ))
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one] at hle
    omega
  · let B4 : Set (Fin 3 → ZMod 2) := {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
    have hB4_card : B4.ncard = 4 := by
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
        ncard_pair (by decide)]
    have hB4_ind : affineGeomZMod2.Indep B4 :=
      (affineGeomZMod2_indep_four_iff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).mpr (by decide)
    have hle := affineGeomZMod2.rk_le_rank B4
    rwa [hB4_ind.rk_eq_ncard, hB4_card] at hle

/-- $AG(3, 2)$ is self-dual: `affineGeomZMod2✶ = affineGeomZMod2`. -/
theorem affineGeomZMod2_dual_eq : affineGeomZMod2✶ = affineGeomZMod2 := by
  classical
  have hsum_all : (∑ x : Fin 3 → ZMod 2, x) = 0 := by decide
  refine ext_isBase rfl fun B _ ↦ ?_
  rw [dual_isBase_iff (subset_univ B), affineGeomZMod2_ground]
  have hbase_iff : ∀ X : Set (Fin 3 → ZMod 2),
      affineGeomZMod2.IsBase X ↔ X.ncard = 4 ∧ affineGeomZMod2.Indep X := fun X ↦
    ⟨fun hB ↦ ⟨affineGeomZMod2_rank ▸ hB.ncard_eq_rank, hB.indep⟩,
     fun ⟨hc, hI⟩ ↦ hI.isBase_of_eRk_ge (Set.toFinite X)
       (by rw [← cast_rk_eq (affineGeomZMod2.isRkFinite_set X), hI.rk_eq_ncard, hc,
         ← affineGeomZMod2.cast_rank_eq, affineGeomZMod2_rank])⟩
  rw [hbase_iff, hbase_iff]
  have hcard_iff : (univ \ B).ncard = 4 ↔ B.ncard = 4 := by
    have := ncard_sdiff_add_ncard_of_subset (subset_univ B) (Set.toFinite univ)
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    omega
  rw [hcard_iff]
  refine and_congr_right fun hB4 ↦ ?_
  have hex4 : ∀ X : Set (Fin 3 → ZMod 2), X.ncard = 4 →
      ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ X = {a, b, c, d} := by
    intro X hX4
    obtain ⟨a, X₁, haX₁, rfl, hX₁_3⟩ := (ncard_eq_succ (Set.toFinite X)).mp hX4
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := ncard_eq_three.mp hX₁_3
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at haX₁
    exact ⟨a, b, c, d, haX₁.1, haX₁.2.1, haX₁.2.2, hbc, hbd, hcd, rfl⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hBeq⟩ := hex4 B hB4
  obtain ⟨a', b', c', d', hab', hac', had', hbc', hbd', hcd', hBceq⟩ :=
    hex4 (univ \ B) (hcard_iff.mpr hB4)
  rw [hBceq, hBeq,
    affineGeomZMod2_indep_four_iff hab' hac' had' hbc' hbd' hcd',
    affineGeomZMod2_indep_four_iff hab hac had hbc hbd hcd]
  let S₁ : Finset (Fin 3 → ZMod 2) := {a, b, c, d}
  let S₂ : Finset (Fin 3 → ZMod 2) := {a', b', c', d'}
  have hS₁ : (S₁ : Set (Fin 3 → ZMod 2)) = B := by simp [S₁, hBeq]
  have hS₂ : (S₂ : Set (Fin 3 → ZMod 2)) = univ \ B := by simp [S₂, hBceq]
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_coe.mp (by rw [hS₁, hS₂]; exact disjoint_sdiff_right)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_univ, hS₁, hS₂,
      union_sdiff_cancel (subset_univ B)]
  have hsum_eq : (∑ x ∈ S₁, x) + (∑ x ∈ S₂, x) = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hsum_all]
  have hs1 : ∑ x ∈ S₁, x = a + b + c + d := by
    simp only [S₁]; rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton, ← add_assoc, ← add_assoc]
  have hs2 : ∑ x ∈ S₂, x = a' + b' + c' + d' := by
    simp only [S₂]; rw [Finset.sum_insert (by simp [hab', hac', had']),
      Finset.sum_insert (by simp [hbc', hbd']), Finset.sum_insert (by simp [hcd']),
      Finset.sum_singleton, ← add_assoc, ← add_assoc]
  rw [hs1, hs2] at hsum_eq
  have heq_sums : a' + b' + c' + d' = a + b + c + d := by
    have := congr_arg ((a + b + c + d) + ·) hsum_eq
    rw [← add_assoc, add_zero] at this
    have h0 : (a + b + c + d) + (a + b + c + d) = 0 := by
      ext i; exact CharTwo.add_self_eq_zero ((a + b + c + d) i)
    rwa [h0, zero_add] at this
  rw [heq_sums]

/-- $AG(3, 2)^*$ has rank `4`. -/
theorem affineGeomZMod2_dual_rank : affineGeomZMod2✶.rank = 4 := by
  rw [affineGeomZMod2_dual_eq, affineGeomZMod2_rank]

/-- $AG(3, 2)$ is paving. -/
theorem isPaving_affineGeomZMod2 : affineGeomZMod2.IsPaving := by
  have h1 : ∀ i : Fin 8, affineGeomZMod2Vec (ag32Pt i) ≠ 0 := by decide
  have h2 : ∀ i₀ i₁ : Fin 8, ag32Pt i₀ ≠ ag32Pt i₁ → ∀ u v : ZMod 2,
      u • affineGeomZMod2Vec (ag32Pt i₀) + v • affineGeomZMod2Vec (ag32Pt i₁) = 0 →
      u = 0 ∧ v = 0 := by decide
  have h3 : ∀ i₀ i₁ i₂ : Fin 8,
      ag32Pt i₀ ≠ ag32Pt i₁ → ag32Pt i₀ ≠ ag32Pt i₂ → ag32Pt i₁ ≠ ag32Pt i₂ →
      ∀ u v w : ZMod 2,
        u • affineGeomZMod2Vec (ag32Pt i₀) + v • affineGeomZMod2Vec (ag32Pt i₁) +
        w • affineGeomZMod2Vec (ag32Pt i₂) = 0 → u = 0 ∧ v = 0 ∧ w = 0 := by decide
  rw [isPaving_iff_forall_indep]; intro I _ hlt
  rw [← affineGeomZMod2.cast_rank_eq, affineGeomZMod2_rank,
    ← (Set.toFinite I).cast_ncard_eq] at hlt
  have hle3 : I.ncard ≤ 3 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  rw [affineGeomZMod2, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  rcases (by omega : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2 ∨ I.ncard = 3) with
    hc0 | hc1 | hc2 | hc3
  · rw [(ncard_eq_zero (Set.toFinite I)).mp hc0]; exact linearIndependent_empty_type
  · obtain ⟨a, rfl⟩ := ncard_eq_one.mp hc1
    obtain ⟨ia, rfl⟩ := ag32Pt_surjective a; exact LinearIndepOn.singleton (h1 ia)
  · obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp hc2
    obtain ⟨ia, rfl⟩ := ag32Pt_surjective a; obtain ⟨ib, rfl⟩ := ag32Pt_surjective b
    exact (linearIndependent_pair_iff hab).mpr (h2 ia ib hab)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.mp hc3
    obtain ⟨ia, rfl⟩ := ag32Pt_surjective a; obtain ⟨ib, rfl⟩ := ag32Pt_surjective b
    obtain ⟨ic, rfl⟩ := ag32Pt_surjective c
    exact (linearIndependent_triple_iff hab hac hbc).mpr (h3 ia ib ic hab hac hbc)

/-- $AG(3, 2)$ is sparse paving. -/
theorem isSparsePaving_affineGeomZMod2 : IsSparsePaving affineGeomZMod2 :=
  ⟨isPaving_affineGeomZMod2, by rw [affineGeomZMod2_dual_eq]; exact isPaving_affineGeomZMod2⟩

/-- $AG(3, 2)$ is connected. -/
theorem affineGeomZMod2_connected : affineGeomZMod2.Connected := by
  have hrel0 : ∀ v : Fin 3 → ZMod 2, affineGeomZMod2.CircuitRel 0 v := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0; exact circuitRel_refl (mem_univ 0)
    · have hex_u : ∃ u : Fin 3 → ZMod 2, u ≠ 0 ∧ u ≠ v := by
        by_contra hno; push Not at hno
        have hsub : (univ : Set (Fin 3 → ZMod 2)) ⊆ {0, v} := fun x _ ↦ by
          by_cases hx0 : x = 0; · exact mem_insert_iff.mpr (Or.inl hx0)
          · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (hno x hx0))
        have hle := ncard_le_ncard hsub ((finite_singleton v).insert 0)
        rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
          Fintype.card_fin] at hle
        have := ncard_insert_le (0 : Fin 3 → ZMod 2) {v}; rw [ncard_singleton] at this; omega
      obtain ⟨u, hu0, huv⟩ := hex_u
      have hchar2 : ∀ x : Fin 3 → ZMod 2, x + x = 0 := fun x ↦ by
        ext i; change x i + x i = 0; exact CharTwo.add_self_eq_zero (x i)
      have h_ne : u + v ≠ 0 ∧ u + v ≠ u ∧ u + v ≠ v := by
        refine ⟨fun h ↦ huv ?_, fun h ↦ hv0 ?_, fun h ↦ hu0 ?_⟩
        · have h1 := congr_arg (· + v) h; rwa [add_assoc, hchar2, add_zero, zero_add] at h1
        · have h1 := congr_arg (u + ·) h; rwa [← add_assoc, hchar2, zero_add] at h1
        · have h1 := congr_arg (· + v) h; rwa [add_assoc, hchar2, add_zero] at h1
      let C : Set (Fin 3 → ZMod 2) := {0, u, v, u + v}
      have hCcirc : affineGeomZMod2.IsCircuit C := by
        rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, affineGeomZMod2_ground,
          and_iff_left (subset_univ C)]
        refine ⟨fun hI ↦ ?_, fun y hy ↦ ?_⟩
        · rw [affineGeomZMod2_indep_four_iff (Ne.symm hu0) (Ne.symm hv0) h_ne.1.symm
            huv h_ne.2.1.symm h_ne.2.2.symm] at hI
          refine hI ?_
          ext i; simp only [Pi.add_apply, Pi.zero_apply]
          calc 0 + u i + v i + (u i + v i)
              = (u i + u i) + (v i + v i) := by ring
            _ = 0 := by simp [CharTwo.add_self_eq_zero]
        · have hdiff3 : (C \ {y}).ncard = 3 := by
            have hC4 : C.ncard = 4 := by
              rw [ncard_insert_of_notMem (by simp [Ne.symm hu0, Ne.symm hv0, h_ne.1.symm]),
                ncard_insert_of_notMem (by simp [huv, h_ne.2.1.symm]),
                ncard_pair h_ne.2.2.symm]
            have := ncard_sdiff_singleton_add_one hy (Set.toFinite C); omega
          exact isPaving_affineGeomZMod2.indep_of_ncard_lt_rank (subset_univ _) (Set.toFinite _)
            (by rw [affineGeomZMod2_rank]; omega)
      exact hCcirc.circuitRel (by simp [C]) (by simp [C])
  exact connected_of_forall_circuitRel fun a _ b _ ↦ (hrel0 a).symm.trans (hrel0 b)

/-- $AG(3, 2)$ is elementary split. -/
theorem isElementarySplit_affineGeomZMod2 : IsElementarySplit affineGeomZMod2 :=
  isPaving_isElementarySplit isPaving_affineGeomZMod2

end AffineGeomZMod2

/-! ### 2. Acketa's Theorem and Complete Classification of Connected Binary Split Matroids -/

section AcketaAndClassification

/-! #### 2.1 Binary Projective Coordinates and Weight Bounds -/

private def zmod2Weight {r : ℕ} (v : Fin r → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ v i ≠ 0).card

private lemma zmod2Weight_eq_sum {r : ℕ} (v : Fin r → ZMod 2) :
    zmod2Weight v = ∑ i : Fin r, if v i ≠ 0 then 1 else 0 := by
  rw [zmod2Weight, Finset.card_filter]

private lemma zmod2Weight_triple_sum_le {r : ℕ} (x y z : Fin r → ZMod 2) :
    zmod2Weight x + zmod2Weight y + zmod2Weight z +
      zmod2Weight (x + y) + zmod2Weight (x + z) + zmod2Weight (y + z) +
      zmod2Weight (x + y + z) ≤ 4 * r := by
  simp_rw [zmod2Weight_eq_sum, ← Finset.sum_add_distrib]
  have hcoord : ∀ a b c : ZMod 2,
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if c ≠ 0 then 1 else 0) +
        (if a + b ≠ 0 then 1 else 0) + (if a + c ≠ 0 then 1 else 0) +
        (if b + c ≠ 0 then 1 else 0) + (if a + b + c ≠ 0 then 1 else 0) ≤ 4 := by
    decide
  calc ∑ i : Fin r, ((if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) +
        (if z i ≠ 0 then 1 else 0) + (if (x + y) i ≠ 0 then 1 else 0) +
        (if (x + z) i ≠ 0 then 1 else 0) + (if (y + z) i ≠ 0 then 1 else 0) +
        (if (x + y + z) i ≠ 0 then 1 else 0))
      ≤ ∑ _i : Fin r, 4 := Finset.sum_le_sum fun i _ ↦ hcoord (x i) (y i) (z i)
    _ = 4 * r := by simp [Nat.mul_comm]

private lemma zmod2Weight_four_add_eq {x y : Fin 4 → ZMod 2} (hx : zmod2Weight x = 4) :
    zmod2Weight (x + y) + zmod2Weight y = 4 := by
  have hx1 : ∀ i : Fin 4, x i = 1 := by
    intro i
    have hcard : (Finset.univ.filter fun j : Fin 4 ↦ x j ≠ 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [zmod2Weight] using hx)
    have hmem : i ∈ Finset.univ.filter fun j : Fin 4 ↦ x j ≠ 0 := by
      rw [hcard]; exact Finset.mem_univ i
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (x i) (Finset.mem_filter.mp hmem).2
  simp_rw [zmod2Weight_eq_sum, ← Finset.sum_add_distrib]
  have hcoord : ∀ b : ZMod 2,
      (if (1 : ZMod 2) + b ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) = 1 := by decide
  calc ∑ i : Fin 4, ((if (x + y) i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0))
      = ∑ i : Fin 4, 1 := Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.add_apply, hx1 i]; exact hcoord (y i)
    _ = 4 := by simp

private def v3_4 : Fin 4 → (Fin 4 → ZMod 2) :=
  ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]

private lemma zmod2Weight_three_exists_v3_4 {u : Fin 4 → ZMod 2} (hu : zmod2Weight u = 3) :
    ∃ j : Fin 4, u = v3_4 j := by
  have hdec : ∀ a b c d : ZMod 2,
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (if c ≠ 0 then 1 else 0) + (if d ≠ 0 then 1 else 0) = 3 →
      ∃ j : Fin 4, ![a, b, c, d] = v3_4 j := by decide
  rw [zmod2Weight_eq_sum, Fin.sum_univ_four] at hu
  obtain ⟨j, hj⟩ := hdec (u 0) (u 1) (u 2) (u 3) hu
  refine ⟨j, funext fun k ↦ ?_⟩
  have hk := congr_fun hj k; fin_cases k <;> exact hk

private lemma simple_of_isPaving_three_le_rank {α : Type*} {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) (hr : 3 ≤ M.rank) : M.Simple :=
  simple_iff_loopless_and_forall_pair_indep.mpr
    ⟨loopless_iff_forall_isNonloop.mpr fun e he ↦ indep_singleton.mp
        (hP.indep_of_ncard_lt_rank (singleton_subset_iff.mpr he) (finite_singleton e)
          (by rw [ncard_singleton]; omega)),
      fun e f he hf ↦ hP.indep_of_ncard_lt_rank (pair_subset he hf)
        ((finite_singleton f).insert e)
        ((ncard_insert_le e {f}).trans_lt (by rw [ncard_singleton]; omega))⟩

/-- Given a base `B` of a paving restriction `N ≤r projGeomMatroid (ZMod 2) (Fin r → ZMod 2)`
of rank `r`, constructs a basis enumeration `eB : Fin r ≃ B` and a linear automorphism `φ`
mapping `(eB i).1.rep` to `Pi.single i 1`, yielding the Hamming-weight lower bound
`r ≤ A.card + zmod2Weight (∑ q ∈ A, φ q.rep)` for every nonempty finite `A ⊆ N.E \ B`. -/
private lemma exists_paving_coord_basis {r : ℕ} (hr_pos : 0 < r)
    {N : Matroid (ℙ (ZMod 2) (Fin r → ZMod 2))} [N.Finite]
    (hNle : N ≤r projGeomMatroid (ZMod 2) (Fin r → ZMod 2)) (hNP : N.IsPaving)
    (hNrk : N.rank = r) {B : Set (ℙ (ZMod 2) (Fin r → ZMod 2))} (hB : N.IsBase B) :
    ∃ (eB : Fin r ≃ B) (φ : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)),
      (∀ i : Fin r, φ (eB i).1.rep = Pi.single i 1) ∧
      ∀ (A : Finset (ℙ (ZMod 2) (Fin r → ZMod 2))),
        (A : Set (ℙ (ZMod 2) (Fin r → ZMod 2))) ⊆ N.E \ B → A.Nonempty →
        r ≤ A.card + zmod2Weight (∑ q ∈ A, φ q.rep) := by
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have : Finite B := hB.finite.to_subtype
  have hBcard : B.ncard = r := hB.ncard_eq_rank.trans hNrk
  let eB : Fin r ≃ B := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hBcard])).symm
  have hBli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (eB i).1.rep) :=
    (linearIndependent_equiv (f := fun x : B ↦ x.1.rep) eB).mpr
      (projGeomMatroid_indep_iff.mp (hB.indep.of_isRestriction hNle))
  let bas : Module.Basis (Fin r) (ZMod 2) (Fin r → ZMod 2) :=
    basisOfLinearIndependentOfCardEqFinrank hBli (by rw [Module.finrank_pi, Fintype.card_fin])
  let φ : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    bas.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin r))
  have hφ_basis : ∀ i : Fin r, φ (eB i).1.rep = Pi.single i 1 := by
    intro i
    have hbi : (eB i).1.rep = bas i := by
      dsimp only [bas]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    ext j; rw [hbi]
    simp [φ, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  refine ⟨eB, φ, hφ_basis, fun A hAsub hAne ↦ ?_⟩
  let u : Fin r → ZMod 2 := ∑ q ∈ A, φ q.rep
  let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ u i ≠ 0
  let D : Set (ℙ (ZMod 2) (Fin r → ZMod 2)) :=
    (A : Set _) ∪ ((fun i : Fin r ↦ (eB i).1) '' {i : Fin r | u i ≠ 0})
  have hDsub : D ⊆ N.E := union_subset (hAsub.trans sdiff_subset)
    (by rintro _ ⟨i, _, rfl⟩; exact hB.subset_ground (eB i).2)
  have hdisj : Disjoint (A : Set _) ((fun i : Fin r ↦ (eB i).1) '' {i : Fin r | u i ≠ 0}) :=
    disjoint_left.mpr fun q hqA ⟨i, _, hEq⟩ ↦ (hAsub hqA).2 (hEq ▸ (eB i).2)
  have hS_eq : ({i : Fin r | u i ≠ 0} : Set (Fin r)) = (S : Set (Fin r)) := by
    ext i; simp [S]
  have hdisj' : Disjoint (A : Set _) ((fun i : Fin r ↦ (eB i).1) '' (S : Set (Fin r))) := by
    rwa [← hS_eq]
  have hinj_eB : Injective (fun i : Fin r ↦ (eB i).1) := Subtype.val_injective.comp eB.injective
  have hDcard : D.ncard = A.card + zmod2Weight u := by
    dsimp only [D]
    rw [hS_eq, ncard_union_eq hdisj' (Finset.finite_toSet A) ((Finset.finite_toSet S).image _),
      ncard_coe_finset, ncard_image_of_injective _ hinj_eB, ncard_coe_finset]
    rfl
  by_contra hlt
  have hDcard' : D.ncard = A.card + zmod2Weight (∑ q ∈ A, φ q.rep) := hDcard
  have hDind : N.Indep D := hNP.indep_of_ncard_lt_rank hDsub (N.ground_finite.subset hDsub)
    (by rw [hNrk]; omega)
  have hDli : LinearIndependent (ZMod 2) (fun x : D ↦ φ x.1.rep) := by
    have hli0 := projGeomMatroid_indep_iff.mp (hDind.of_isRestriction hNle)
    have hcomp : (fun x : D ↦ φ x.1.rep) = φ.toLinearMap ∘ (fun x : D ↦ x.1.rep) := rfl
    rw [hcomp, LinearMap.linearIndependent_iff φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)]
    exact hli0
  let sA : Finset D := A.attach.map
    ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩,
      fun _ _ h ↦ by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
  let sB : Finset D := S.attach.map
    ⟨fun x ↦ ⟨(eB x.1).1, Or.inr ⟨x.1, (Finset.mem_filter.mp x.2).2, rfl⟩⟩,
      fun _ _ h ↦ by
        dsimp only at h; exact Subtype.ext (eB.injective (Subtype.ext (Subtype.mk.inj h)))⟩
  have hdisj_s : Disjoint sA sB := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨⟨q, hqA⟩, _, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨⟨i, _⟩, _, hEq⟩
    exact (hAsub hqA).2 ((Subtype.mk.inj hEq : (eB i).1 = q) ▸ (eB i).2)
  have hu_expand : u = ∑ i ∈ S, Pi.single i (1 : ZMod 2) := by
    ext j; rw [Finset.sum_apply]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun h ↦ (h hj).elim), Pi.single_eq_same]
      exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (u j) (Finset.mem_filter.mp hj).2
    · have huj : u j = 0 := by
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [huj, eq_comm]
      exact Finset.sum_eq_zero fun i hi ↦
        Pi.single_eq_of_ne (fun hEq ↦ hj (by rw [hEq]; exact hi)) _
  have hsum0 : ∑ x ∈ sA ∪ sB, (1 : ZMod 2) • φ x.1.rep = 0 := by
    rw [Finset.sum_union hdisj_s]
    have hsumA : ∑ x ∈ sA, (1 : ZMod 2) • φ x.1.rep = u := by
      simp only [sA, Finset.sum_map, one_smul]
      exact Finset.sum_attach A (fun x ↦ φ x.rep)
    have hsumB : ∑ x ∈ sB, (1 : ZMod 2) • φ x.1.rep = u := by
      simp only [sB, Finset.sum_map, one_smul]
      calc ∑ x ∈ S.attach, φ (eB x.1).1.rep =
            ∑ x ∈ S.attach, Pi.single x.1 (1 : ZMod 2) :=
          Finset.sum_congr rfl fun x _ ↦ hφ_basis x.1
        _ = ∑ i ∈ S, Pi.single i (1 : ZMod 2) :=
          Finset.sum_attach S (fun i ↦ Pi.single i (1 : ZMod 2))
        _ = u := hu_expand.symm
    rw [hsumA, hsumB]; ext j; exact CharTwo.add_self_eq_zero (u j)
  obtain ⟨q₀, hq₀A⟩ := hAne
  have hq₀_mem : (⟨q₀, Or.inl hq₀A⟩ : D) ∈ sA ∪ sB :=
    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨q₀, hq₀A⟩, Finset.mem_attach _ _, rfl⟩)
  exact one_ne_zero (linearIndependent_iff'.mp hDli (sA ∪ sB) (fun _ ↦ 1) hsum0 _ hq₀_mem)

/-! #### 2.2 Rank Bounds and Cases for Acketa's Theorem -/

/-- Every connected binary paving matroid of rank and corank at least `3` has rank at most `4`. -/
private lemma rank_le_four_of_isPaving_isBinary_connected {α : Type*} {M : Matroid α}
    [M.Finite] (hP : M.IsPaving) (hbin : M.IsBinary)
    (hr : 3 ≤ M.rank) (hcr : 3 ≤ M✶.rank) : M.rank ≤ 4 := by
  classical
  by_contra hgt
  have hr5 : 5 ≤ M.rank := by omega
  set r := M.rank
  obtain ⟨N, hNle, ⟨eIso⟩⟩ := exists_isRestriction_iso_projGeomMatroid_of_simple
    (K := ZMod 2) hbin (simple_of_isPaving_three_le_rank hP hr) le_rfl
  have hNfin : N.Finite := ⟨(projGeomMatroid (ZMod 2) (Fin r → ZMod 2)).set_finite N.E hNle.subset⟩
  have hNP : N.IsPaving := hP.iso eIso
  have hNrk : N.rank = r := eIso.rank_eq.symm
  have hNcard : r + 3 ≤ N.E.ncard := by
    have hcard_eq : M.E.ncard = N.E.ncard := congrArg ENat.toNat (encard_congr eIso.toEquiv)
    have hsum := M.rank_add_dual_rank; omega
  obtain ⟨B, hB⟩ := N.exists_isBase
  have hBcard : B.ncard = r := hB.ncard_eq_rank.trans hNrk
  have hcompl_ge3 : 3 ≤ (N.E \ B).ncard := by
    have hsum := ncard_sdiff_add_ncard_of_subset hB.subset_ground N.ground_finite; omega
  have h3_enc : (3 : ℕ∞) ≤ (N.E \ B).encard := by
    rw [← N.ground_finite.sdiff.cast_ncard_eq]; exact Nat.cast_le.mpr hcompl_ge3
  obtain ⟨T, hTsub, hTenc⟩ := exists_subset_encard_eq h3_enc
  have hT3 : T.ncard = 3 := by
    have hcast := (N.ground_finite.sdiff.subset hTsub).cast_ncard_eq
    rw [hTenc] at hcast; exact Nat.cast_injective hcast
  obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, rfl⟩ := ncard_eq_three.mp hT3
  obtain ⟨_, φ, _, hwt⟩ := exists_paving_coord_basis (by omega : 0 < r) hNle hNP hNrk hB
  have hp1_sub : (({p₁} : Finset _) : Set _) ⊆ N.E \ B := by
    rw [Finset.coe_singleton]; exact singleton_subset_iff.mpr (hTsub (mem_insert _ _))
  have hp2_sub : (({p₂} : Finset _) : Set _) ⊆ N.E \ B := by
    rw [Finset.coe_singleton]
    exact singleton_subset_iff.mpr (hTsub (mem_insert_of_mem _ (mem_insert _ _)))
  have hp3_sub : (({p₃} : Finset _) : Set _) ⊆ N.E \ B := by
    rw [Finset.coe_singleton]
    exact singleton_subset_iff.mpr
      (hTsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
  have hw1 := hwt {p₁} hp1_sub ⟨p₁, Finset.mem_singleton_self p₁⟩
  have hw2 := hwt {p₂} hp2_sub ⟨p₂, Finset.mem_singleton_self p₂⟩
  have hw3 := hwt {p₃} hp3_sub ⟨p₃, Finset.mem_singleton_self p₃⟩
  have hw12 := hwt {p₁, p₂} (by
    rw [Finset.coe_pair]; exact pair_subset (hTsub (mem_insert _ _))
      (hTsub (mem_insert_of_mem _ (mem_insert _ _)))) ⟨p₁, by simp⟩
  have hw13 := hwt {p₁, p₃} (by
    rw [Finset.coe_pair]; exact pair_subset (hTsub (mem_insert _ _))
      (hTsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))) ⟨p₁, by simp⟩
  have hw23 := hwt {p₂, p₃} (by
    rw [Finset.coe_pair]; exact pair_subset (hTsub (mem_insert_of_mem _ (mem_insert _ _)))
      (hTsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))) ⟨p₂, by simp⟩
  let P23 : Finset (ℙ (ZMod 2) (Fin r → ZMod 2)) := {p₂, p₃}
  have hw123 := hwt (insert p₁ P23) (by
    dsimp only [P23]; rw [Finset.coe_insert, Finset.coe_pair]; exact hTsub) ⟨p₁, by simp⟩
  simp only [Finset.card_singleton, Finset.sum_singleton] at hw1 hw2 hw3
  rw [Finset.card_pair hp12, Finset.sum_pair hp12] at hw12
  rw [Finset.card_pair hp13, Finset.sum_pair hp13] at hw13
  rw [Finset.card_pair hp23, Finset.sum_pair hp23] at hw23
  have hc123 : (insert p₁ P23).card = 3 := by
    dsimp only [P23]
    rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]), Finset.card_pair hp23]
  have hs123 : ∑ q ∈ insert p₁ P23, φ q.rep = φ p₁.rep + φ p₂.rep + φ p₃.rep := by
    dsimp only [P23]
    rw [Finset.sum_insert (by simp [hp12, hp13]), Finset.sum_pair hp23, add_assoc]
  rw [hc123, hs123] at hw123
  have hsum_le := zmod2Weight_triple_sum_le (φ p₁.rep) (φ p₂.rep) (φ p₃.rep)
  omega

/-- Deleting any point of `fanoMatroid` yields a matroid isomorphic to `fanoMatroid ＼ {6}`. -/
private lemma fanoMatroid_delete_isIso_delete_six (p : Fin 7) :
    (fanoMatroid ＼ {p}).IsIso (fanoMatroid ＼ {(6 : Fin 7)}) := by
  have hall_nz : ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∃ j : Fin 7, fanoVec j = v := by decide
  have hne : ∀ i : Fin 7, fanoVec i ≠ 0 := by decide
  have hinj : Injective fanoVec := by decide
  have hex_mat : ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2),
      A * A = 1 ∧ A.mulVec (fanoVec p) = fanoVec 6 := by
    fin_cases p
    · exact ⟨![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]], by decide, by decide⟩
    · exact ⟨![![1, 1, 0], ![0, 1, 0], ![0, 1, 1]], by decide, by decide⟩
    · exact ⟨![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]], by decide, by decide⟩
    · exact ⟨![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]], by decide, by decide⟩
    · exact ⟨![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by decide, by decide⟩
    · exact ⟨![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨A, hAA, hAp6⟩ := hex_mat
  let φ : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := A.mulVec, invFun := A.mulVec
      left_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
      right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add A, map_smul' := Matrix.mulVec_smul A }
  choose σ hσ using fun i : Fin 7 ↦
    hall_nz (φ (fanoVec i)) (by rw [map_ne_zero_iff φ φ.injective]; exact hne i)
  have hσ_inj : Injective σ := fun i j hij ↦
    hinj (φ.injective ((hσ i).symm.trans ((congrArg fanoVec hij).trans (hσ j))))
  let ePerm : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hePerm_p : ePerm p = 6 := hinj ((hσ p).trans hAp6)
  let f : (fanoMatroid ＼ {p}).E ≃ (fanoMatroid ＼ {(6 : Fin 7)}).E :=
    { toFun := fun x ↦ ⟨ePerm x.1, by
        have hx : x.1 ∈ univ \ {p} := by simpa [delete_ground, fanoMatroid_ground] using x.2
        rw [mem_sdiff, mem_singleton_iff] at hx
        rw [delete_ground, fanoMatroid_ground]
        exact ⟨mem_univ _, fun h6 ↦ hx.2 (ePerm.injective (h6.trans hePerm_p.symm))⟩⟩
      invFun := fun y ↦ ⟨ePerm.symm y.1, by
        have hy : y.1 ∈ univ \ {(6 : Fin 7)} := by
          simpa [delete_ground, fanoMatroid_ground] using y.2
        rw [mem_sdiff, mem_singleton_iff] at hy
        rw [delete_ground, fanoMatroid_ground]
        exact ⟨mem_univ _, fun hp ↦ hy.2 ((ePerm.symm_apply_eq.mp hp).trans hePerm_p)⟩⟩
      left_inv := fun x ↦ Subtype.ext (ePerm.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ePerm.apply_symm_apply y.1) }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub1 : ((↑) '' I : Set (Fin 7)) ⊆ (fanoMatroid ＼ {p}).E := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hsub2 : ((↑) '' (f '' I) : Set (Fin 7)) ⊆ (fanoMatroid ＼ {(6 : Fin 7)}).E := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hsub1' : ((↑) '' I : Set (Fin 7)) ⊆ univ \ {p} := by
    simpa [delete_ground, fanoMatroid_ground] using hsub1
  have hsub2' : ((↑) '' (f '' I) : Set (Fin 7)) ⊆ univ \ {(6 : Fin 7)} := by
    simpa [delete_ground, fanoMatroid_ground] using hsub2
  rw [delete_indep_iff, delete_indep_iff,
    and_iff_left (disjoint_sdiff_left.mono_left hsub1'),
    and_iff_left (disjoint_sdiff_left.mono_left hsub2'),
    fanoMatroid_indep_iff, fanoMatroid_indep_iff]
  let g : ↑((↑) '' I : Set (Fin 7)) ≃ ↑((↑) '' (f '' I) : Set (Fin 7)) :=
    { toFun := fun x ↦ ⟨(f ⟨x.1, hsub1 x.2⟩).1, by
        rcases x.2 with ⟨z, hzI, hzx⟩
        have hEq : (f ⟨x.1, hsub1 x.2⟩).1 = (f z).1 :=
          congrArg (fun u : (fanoMatroid ＼ {p}).E ↦ (f u).1) (Subtype.ext hzx.symm)
        rw [hEq]; exact ⟨f z, ⟨z, hzI, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(f.symm ⟨y.1, hsub2 y.2⟩).1, by
        rcases y.2 with ⟨_, ⟨z, hzI, rfl⟩, hy⟩
        have hEq : (f.symm ⟨y.1, hsub2 y.2⟩).1 = (f.symm (f z)).1 :=
          congrArg (fun u : (fanoMatroid ＼ {(6 : Fin 7)}).E ↦ (f.symm u).1) (Subtype.ext hy.symm)
        rw [hEq, f.symm_apply_apply]; exact ⟨z, hzI, rfl⟩⟩
      left_inv := fun x ↦ by
        refine Subtype.ext ?_; dsimp only
        exact congrArg Subtype.val (f.symm_apply_apply ⟨x.1, hsub1 x.2⟩)
      right_inv := fun y ↦ by
        refine Subtype.ext ?_; dsimp only
        exact congrArg Subtype.val (f.apply_symm_apply ⟨y.1, hsub2 y.2⟩) }
  have hcomp : (fun y : ↑((↑) '' (f '' I) : Set (Fin 7)) ↦ fanoVec y.1) ∘ g =
      φ.toLinearMap ∘ (fun x : ↑((↑) '' I : Set (Fin 7)) ↦ fanoVec x.1) :=
    funext fun x ↦ hσ x.1
  rw [← linearIndependent_equiv g, hcomp,
    LinearMap.linearIndependent_iff φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)]

/-- Rank-`3` case of Acketa's theorem: `M` is isomorphic to `matroidK4` or `fanoMatroid`. -/
private lemma rank_three_classification_of_isPaving_isBinary_connected {α : Type*} {M : Matroid α}
    [M.Finite] (hP : M.IsPaving) (hbin : M.IsBinary)
    (hr3 : M.rank = 3) (hcr : 3 ≤ M✶.rank) :
    M.IsIso matroidK4 ∨ M.IsIso fanoMatroid := by
  obtain ⟨N, hNle, hMN⟩ := exists_isRestriction_iso_projGeomMatroid_of_simple
    (K := ZMod 2) hbin (simple_of_isPaving_three_le_rank hP (by omega)) (by omega : M.rank ≤ 3)
  obtain ⟨D, -, rfl⟩ := hNle.exists_eq_delete
  let eF : fanoMatroid.Iso (projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)) :=
    (projGeomMatroid_fin_three_eq_projPlaneMatroid (ZMod 2)) ▸ fanoMatroidIsoProjPlane
  let S : Set (Fin 7) := eF.symm.image ((projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2) ＼ D).E)
  have hSsub : S ⊆ fanoMatroid.E := eF.symm.image_subset_ground _
  have hS_iso : (fanoMatroid ↾ S).Iso (projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2) ＼ D) :=
    (eF.symm.restrict hNle.subset).symm
  have hM_iso_S : M.IsIso (fanoMatroid ↾ S) := hMN.trans ⟨hS_iso.symm⟩
  obtain ⟨eMS⟩ := id hM_iso_S
  have hScard_eq : S.ncard = M.E.ncard := by
    have h1 := congrArg ENat.toNat (encard_congr eMS.toEquiv)
    rw [restrict_ground_eq] at h1; exact h1.symm
  have hScard_ge6 : 6 ≤ S.ncard := by have := M.rank_add_dual_rank; omega
  have hScard_le7 : S.ncard ≤ 7 :=
    (ncard_le_ncard hSsub fanoMatroid.ground_finite).trans_eq fanoMatroid_ncard_ground
  rcases (by omega : S.ncard = 7 ∨ S.ncard = 6) with h7 | h6
  · right
    have hSuniv : S = fanoMatroid.E := eq_of_subset_of_ncard_le hSsub
      (by rw [fanoMatroid_ncard_ground, h7]) fanoMatroid.ground_finite
    rw [hSuniv, restrict_ground_eq_self] at hM_iso_S; exact hM_iso_S
  · left
    have hcompl1 : (fanoMatroid.E \ S).ncard = 1 := by
      have hsum := ncard_sdiff_add_ncard_of_subset hSsub fanoMatroid.ground_finite
      rw [fanoMatroid_ncard_ground] at hsum; omega
    obtain ⟨p, hp_eq⟩ := ncard_eq_one.mp hcompl1
    have hSeq : S = fanoMatroid.E \ {p} := by rw [← hp_eq, sdiff_sdiff_cancel_left hSsub]
    rw [hSeq, ← delete_eq_restrict] at hM_iso_S
    exact hM_iso_S.trans
      ((fanoMatroid_delete_isIso_delete_six p).trans matroidK4_isIso_fanoMatroid_delete_six.symm)

/-- Deleting `![1, 1, 1]` from `affineGeomZMod2` yields a matroid isomorphic to `fanoMatroid✶`. -/
private lemma affineGeomZMod2_delete_one_isIso_fanoMatroid_dual :
    (affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)}).IsIso fanoMatroid✶ := by
  let gVec : Fin 7 → (Fin 3 → ZMod 2) :=
    ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hg_ne1 : ∀ i : Fin 7, gVec i ≠ ![1, 1, 1] := by decide
  have hg_inj : Injective gVec := by decide
  have h4_dec : ∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ((∑ i ∈ (Finset.univ \ ({a, b, c, d} : Finset (Fin 7))), fanoVec i) ≠ 0 ↔
        gVec a + gVec b + gVec c + gVec d ≠ 0) := by decide
  classical
  have hg_surj : ∀ v : Fin 3 → ZMod 2, v ≠ ![1, 1, 1] → ∃ i : Fin 7, gVec i = v := by
    intro v hv
    have hdec : ∀ a b c : ZMod 2, ![a, b, c] ≠ ![1, 1, 1] → ∃ i : Fin 7, gVec i = ![a, b, c] := by
      decide
    have hne' : ![v 0, v 1, v 2] ≠ ![1, 1, 1] := fun hEq ↦ hv (funext fun j ↦ by
      have hj := congr_fun hEq j; fin_cases j <;> exact hj)
    obtain ⟨i, hi⟩ := hdec (v 0) (v 1) (v 2) hne'
    refine ⟨i, funext fun j ↦ ?_⟩
    have hj := congr_fun hi j; fin_cases j <;> exact hj
  let f : (affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)}).E ≃ fanoMatroid✶.E :=
    { toFun := fun y ↦ ⟨(hg_surj y.1 (by
        have hy : y.1 ∈ univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)} := by
          simpa [delete_ground, affineGeomZMod2_ground] using y.2
        exact hy.2)).choose, mem_univ _⟩
      invFun := fun i ↦ ⟨gVec i.1, by
        rw [delete_ground, affineGeomZMod2_ground, mem_sdiff, mem_singleton_iff]
        exact ⟨mem_univ _, hg_ne1 i.1⟩⟩
      left_inv := fun y ↦ Subtype.ext (hg_surj y.1 (by
        have hy : y.1 ∈ univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)} := by
          simpa [delete_ground, affineGeomZMod2_ground] using y.2
        exact hy.2)).choose_spec
      right_inv := fun i ↦ Subtype.ext (hg_inj (hg_surj (gVec i.1) (hg_ne1 i.1)).choose_spec) }
  have h3_ind_iff : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      (fanoMatroid.Indep {x, y, z} ↔ fanoVec x + fanoVec y + fanoVec z ≠ 0) := by
    intro x y z hxy hxz hyz
    rw [fanoMatroid_indep_iff, linearIndependent_triple_iff hxy hxz hyz]
    have hdec3 : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        ((∀ u v w : ZMod 2, u • fanoVec i + v • fanoVec j + w • fanoVec k = 0 →
          u = 0 ∧ v = 0 ∧ w = 0) ↔ fanoVec i + fanoVec j + fanoVec k ≠ 0) := by decide
    exact hdec3 x y z hxy hxz hyz
  have hrk2 : (affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)}).rank = 4 := by
    rw [← rk_ground, delete_ground, affineGeomZMod2_ground, delete_rk_eq,
      show (univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)}) \ {![1, 1, 1]} = univ \ {![1, 1, 1]} by
        tauto_set]
    have hB4 : ({(0 : Fin 3 → ZMod 2), Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} :
        Set (Fin 3 → ZMod 2)) ⊆ univ \ {![1, 1, 1]} := by
      rintro v (rfl | rfl | rfl | rfl) <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, mem_sdiff, mem_univ,
          mem_singleton_iff, true_and] <;> decide
    have hB4_ind : affineGeomZMod2.Indep {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} :=
      (affineGeomZMod2_indep_four_iff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).mpr (by decide)
    have hB4_card : ({(0 : Fin 3 → ZMod 2), Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} :
        Set (Fin 3 → ZMod 2)).ncard = 4 := by
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
        ncard_pair (by decide)]
    refine le_antisymm (affineGeomZMod2_rank ▸ affineGeomZMod2.rk_le_rank _) ?_
    calc 4 = ({(0 : Fin 3 → ZMod 2), Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} :
            Set (Fin 3 → ZMod 2)).ncard := hB4_card.symm
      _ = affineGeomZMod2.rk {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} :=
            hB4_ind.rk_eq_ncard.symm
      _ ≤ affineGeomZMod2.rk (univ \ {![1, 1, 1]}) := affineGeomZMod2.rk_mono hB4
  refine ⟨(Iso.ofForallIndep f.symm fun (I : Set fanoMatroid✶.E) ↦ ?_).symm⟩
  set S : Set (Fin 7) := Subtype.val '' I
  have himg : ((↑) '' (f.symm '' I) : Set (Fin 3 → ZMod 2)) = gVec '' S := by
    ext v; simp only [S, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
    · rintro ⟨i, ⟨x, hxI, hxi⟩, rfl⟩
      exact ⟨f.symm x, ⟨x, hxI, rfl⟩, by rw [← hxi]; rfl⟩
  rw [himg]
  have hScard_eq : (gVec '' S).ncard = S.ncard := ncard_image_of_injective S hg_inj
  have hgS_sub : gVec '' S ⊆ (affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)}).E := by
    rintro _ ⟨i, _, rfl⟩
    rw [delete_ground, affineGeomZMod2_ground, mem_sdiff, mem_singleton_iff]
    exact ⟨mem_univ _, hg_ne1 i⟩
  by_cases hlt4 : S.ncard < 4
  · exact iff_of_true
      (isPaving_fanoMatroid_dual.indep_of_ncard_lt_rank (subset_univ S) (Set.toFinite S)
        (by rw [fanoMatroid_dual_rank]; exact hlt4))
      ((isPaving_affineGeomZMod2.delete _).indep_of_ncard_lt_rank hgS_sub (Set.toFinite _)
        (by rw [hrk2, hScard_eq]; exact hlt4))
  · by_cases hgt4 : 4 < S.ncard
    · refine iff_of_false (fun hI ↦ ?_) (fun hI ↦ ?_)
      · have hle := fanoMatroid✶.rk_le_rank S
        rw [hI.rk_eq_ncard, fanoMatroid_dual_rank] at hle; omega
      · have hle := (affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)}).rk_le_rank (gVec '' S)
        rw [hI.rk_eq_ncard, hrk2, hScard_eq] at hle; omega
    · have hS4 : S.ncard = 4 := by omega
      obtain ⟨a, S₁, haS₁, hSeq, hS₁_3⟩ := (ncard_eq_succ (Set.toFinite S)).mp hS4
      obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := ncard_eq_three.mp hS₁_3
      rw [← hSeq]
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at haS₁
      let T : Finset (Fin 7) := Finset.univ \ ({a, b, c, d} : Finset (Fin 7))
      have hT_coe : (T : Set (Fin 7)) = univ \ {a, b, c, d} := by
        ext i; simp [T]
      have h4 : ({a, b, c, d} : Set (Fin 7)).ncard = 4 := by rw [hSeq, hS4]
      have hTcard : T.card = 3 := by
        rw [← ncard_coe_finset, hT_coe]
        have hsum := ncard_sdiff_add_ncard_of_subset (subset_univ ({a, b, c, d} : Set (Fin 7)))
          (Set.toFinite univ)
        rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, h4] at hsum; omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hTcard
      have hcompl_eq : (univ \ ({a, b, c, d} : Set (Fin 7))) = {x, y, z} := by
        rw [← hT_coe, hTeq]; simp
      have hsumT : (∑ i ∈ T, fanoVec i) = fanoVec x + fanoVec y + fanoVec z := by
        rw [hTeq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]
      have hdisj1 :
          Disjoint ({gVec a, gVec b, gVec c, gVec d} : Set (Fin 3 → ZMod 2)) {![1, 1, 1]} :=
        disjoint_singleton_right.mpr (by
          simp only [mem_insert_iff, mem_singleton_iff]
          rintro (h | h | h | h) <;> exact hg_ne1 _ h.symm)
      rw [image_insert_eq, image_insert_eq, image_pair, delete_indep_iff, and_iff_left hdisj1,
        affineGeomZMod2_indep_four_iff (hg_inj.ne haS₁.1) (hg_inj.ne haS₁.2.1)
          (hg_inj.ne haS₁.2.2) (hg_inj.ne hbc) (hg_inj.ne hbd) (hg_inj.ne hcd)]
      change fanoMatroid.Coindep {a, b, c, d} ↔ _
      rw [coindep_iff_exists, fanoMatroid_ground, hcompl_eq,
        ← h4_dec a b c d haS₁.1 haS₁.2.1 haS₁.2.2 hbc hbd hcd, hsumT]
      refine ⟨fun ⟨B, hB, hBsub⟩ ↦ ?_, fun hsum ↦ ⟨{x, y, z}, ?_, Subset.rfl⟩⟩
      · have hBeq : B = {x, y, z} := eq_of_subset_of_ncard_le hBsub
          (by rw [hB.ncard_eq_rank, fanoMatroid_rank, ← hcompl_eq, ← hT_coe,
            ncard_coe_finset, hTcard]) (Set.toFinite _)
        exact (h3_ind_iff x y z hxy hxz hyz).mp (hBeq ▸ hB.indep)
      · have hind := (h3_ind_iff x y z hxy hxz hyz).mpr hsum
        refine hind.isBase_of_eRk_ge (Set.toFinite _) ?_
        rw [hind.eRk_eq_encard, ← (Set.toFinite _).cast_ncard_eq, ← hcompl_eq, ← hT_coe,
          ncard_coe_finset, hTcard, ← fanoMatroid.cast_rank_eq, fanoMatroid_rank]

/-- Transporting vector matroids over `ZMod 2` along a linear equivalence. -/
private lemma vectorMatroid_zmod2_isIso_of_linearEquiv
    {α β V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    {v : α → V} {S : Set α} (hv_inj : InjOn v S)
    {w : β → W} {T : Set β} (hw_inj : InjOn w T)
    (ψ : V ≃ₗ[ZMod 2] W) (hbij : ψ '' (v '' S) = w '' T) :
    (vectorMatroid (ZMod 2) v S).IsIso (vectorMatroid (ZMod 2) w T) := by
  classical
  have hex : ∀ x : S, ∃ y : T, w y.1 = ψ (v x.1) := fun x ↦ by
    obtain ⟨b, hbT, hwb⟩ := hbij.subset (mem_image_of_mem ψ (mem_image_of_mem v x.2))
    exact ⟨⟨b, hbT⟩, hwb⟩
  choose f hf using hex
  have hf_inj : Injective f := fun x₁ x₂ hEq ↦ Subtype.ext <| hv_inj x₁.2 x₂.2 <|
    ψ.injective ((hf x₁).symm.trans ((congrArg (fun y : T ↦ w y.1) hEq).trans (hf x₂)))
  have hf_surj : Surjective f := fun y ↦ by
    obtain ⟨_, ⟨a, haS, rfl⟩, hψ⟩ := hbij.symm.subset (mem_image_of_mem w y.2)
    exact ⟨⟨a, haS⟩, Subtype.ext (hw_inj (f ⟨a, haS⟩).2 y.2 ((hf ⟨a, haS⟩).trans hψ))⟩
  let e : (vectorMatroid (ZMod 2) v S).E ≃ (vectorMatroid (ZMod 2) w T).E :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨Iso.ofForallIndep e fun I ↦ ?_⟩
  have hIS : ((↑) '' I : Set α) ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hIT : ((↑) '' (e '' I) : Set β) ⊆ T := by rintro _ ⟨y, _, rfl⟩; exact y.2
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIS, and_iff_right hIT]
  let g : ↑((↑) '' I : Set α) ≃ ↑((↑) '' (e '' I) : Set β) :=
    { toFun := fun x ↦ ⟨(e ⟨x.1, hIS x.2⟩).1, by
        rcases x.2 with ⟨z, hzI, hzx⟩
        have hEq : (e ⟨x.1, hIS x.2⟩).1 = (e z).1 :=
          congrArg (fun u : (vectorMatroid (ZMod 2) v S).E ↦ (e u).1) (Subtype.ext hzx.symm)
        rw [hEq]; exact ⟨e z, ⟨z, hzI, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, hIT y.2⟩).1, by
        rcases y.2 with ⟨_, ⟨z, hzI, rfl⟩, hy⟩
        have hEq : (e.symm ⟨y.1, hIT y.2⟩).1 = (e.symm (e z)).1 :=
          congrArg (fun u : (vectorMatroid (ZMod 2) w T).E ↦ (e.symm u).1) (Subtype.ext hy.symm)
        rw [hEq, e.symm_apply_apply]; exact ⟨z, hzI, rfl⟩⟩
      left_inv := fun x ↦ by
        refine Subtype.ext ?_; dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, hIS x.2⟩)
      right_inv := fun y ↦ by
        refine Subtype.ext ?_; dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hIT y.2⟩) }
  have hcomp : (fun y : ↑((↑) '' (e '' I) : Set β) ↦ w y.1) ∘ g =
      ψ.toLinearMap ∘ (fun x : ↑((↑) '' I : Set α) ↦ v x.1) := funext fun x ↦ hf ⟨x.1, hIS x.2⟩
  rw [← linearIndependent_equiv g, hcomp,
    LinearMap.linearIndependent_iff ψ.toLinearMap (LinearMap.ker_eq_bot.mpr ψ.injective)]

/-- Rank-`4` case of Acketa's theorem: `M` is isomorphic to `fanoMatroid✶` or `affineGeomZMod2`. -/
private lemma rank_four_classification_of_isPaving_isBinary_connected {α : Type*} {M : Matroid α}
    [M.Finite] (hP : M.IsPaving) (hbin : M.IsBinary)
    (hr4 : M.rank = 4) (hcr : 3 ≤ M✶.rank) :
    M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2 := by
  classical
  obtain ⟨N, hNle, ⟨eIso⟩⟩ := exists_isRestriction_iso_projGeomMatroid_of_simple
    (K := ZMod 2) hbin (simple_of_isPaving_three_le_rank hP (by omega)) (by omega : M.rank ≤ 4)
  have hNfin : N.Finite := ⟨(projGeomMatroid (ZMod 2) (Fin 4 → ZMod 2)).set_finite N.E hNle.subset⟩
  have hNP : N.IsPaving := hP.iso eIso
  have hNrk : N.rank = 4 := eIso.rank_eq.symm.trans hr4
  have hNcard : 7 ≤ N.E.ncard := by
    have hcard_eq : M.E.ncard = N.E.ncard := congrArg ENat.toNat (encard_congr eIso.toEquiv)
    have hsum := M.rank_add_dual_rank; omega
  obtain ⟨B, hB⟩ := N.exists_isBase
  have hBcard : B.ncard = 4 := hB.ncard_eq_rank.trans hNrk
  have hcompl_ge3 : 3 ≤ (N.E \ B).ncard := by
    have hsum := ncard_sdiff_add_ncard_of_subset hB.subset_ground N.ground_finite; omega
  obtain ⟨eB, φ, hφ_basis, hwt⟩ := exists_paving_coord_basis (by decide : 0 < 4) hNle hNP hNrk hB
  let w : ℙ (ZMod 2) (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) := fun p ↦ φ p.rep
  have hw_inj : Injective w := fun p q hEq ↦ by
    have hrep : p.rep = q.rep := φ.injective hEq
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]; simp only [hrep]
  have hwt_three : ∀ p ∈ N.E \ B, zmod2Weight (w p) = 3 := by
    intro p hp
    have hge3 : 3 ≤ zmod2Weight (w p) := by
      have h1 := hwt {p} (by simp only [Finset.coe_singleton]; exact singleton_subset_iff.mpr hp)
        ⟨p, Finset.mem_singleton_self p⟩
      simp at h1; dsimp only [w]; omega
    have hle4 : zmod2Weight (w p) ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hne4 : zmod2Weight (w p) ≠ 4 := by
      intro h4
      obtain ⟨q, hq, hqp⟩ : ∃ q ∈ N.E \ B, q ≠ p := by
        by_contra hno; push Not at hno
        have := ncard_le_ncard (fun q hq ↦ mem_singleton_iff.mpr (hno q hq)) (finite_singleton p)
        rw [ncard_singleton] at this; omega
      have hge2 : 2 ≤ zmod2Weight (w p + w q) := by
        have h1 := hwt {p, q} (by rw [Finset.coe_pair]; exact pair_subset hp hq) ⟨p, by simp⟩
        rw [Finset.card_pair hqp.symm, Finset.sum_pair hqp.symm] at h1
        dsimp only [w]; omega
      have hq_ge3 : 3 ≤ zmod2Weight (w q) := by
        have h1 := hwt {q} (by simp only [Finset.coe_singleton]; exact singleton_subset_iff.mpr hq)
          ⟨q, Finset.mem_singleton_self q⟩
        simp at h1; dsimp only [w]; omega
      have hadd4 := zmod2Weight_four_add_eq (y := w q) h4; omega
    omega
  have hw_compl_sub : w '' (N.E \ B) ⊆ range v3_4 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, hj⟩ := zmod2Weight_three_exists_v3_4 (hwt_three p hp)
    exact ⟨j, hj.symm⟩
  have hv3_inj : Injective v3_4 := by decide
  have hv3_card : (range v3_4).ncard = 4 := by
    rw [ncard_range_of_injective hv3_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcompl_le4 : (N.E \ B).ncard ≤ 4 := by
    calc (N.E \ B).ncard = (w '' (N.E \ B)).ncard := (ncard_image_of_injective _ hw_inj).symm
      _ ≤ (range v3_4).ncard := ncard_le_ncard hw_compl_sub (Set.toFinite _)
      _ = 4 := hv3_card
  have hN_eq : N = vectorMatroid (ZMod 2) w N.E := by
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [vectorMatroid_indep_iff, and_iff_right hIE]
    have hI_pg : N.Indep I ↔ (projGeomMatroid (ZMod 2) (Fin 4 → ZMod 2)).Indep I :=
      ⟨fun h ↦ h.of_isRestriction hNle, fun h ↦ hNle.indep_iff.mpr ⟨h, hIE⟩⟩
    rw [hI_pg, projGeomMatroid_indep_iff]
    have hcomp : (fun x : I ↦ w x.1) = φ.toLinearMap ∘ (fun x : I ↦ x.1.rep) := rfl
    rw [hcomp, LinearMap.linearIndependent_iff φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)]
  have hB_img : w '' B = range (fun i : Fin 4 ↦ (Pi.single i (1 : ZMod 2) : Fin 4 → ZMod 2)) := by
    ext u; refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨(eB i).1, (eB i).2, hi ▸ hφ_basis i⟩⟩
    rintro ⟨p, hpB, rfl⟩
    obtain ⟨i, hi⟩ := eB.surjective ⟨p, hpB⟩
    exact ⟨i, ((congrArg (fun x : B ↦ φ x.1.rep) hi.symm).trans (hφ_basis i)).symm⟩
  let A_ag : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    ![![1, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  have hA_ag_inv : A_ag * A_ag = 1 := by decide
  let e4 : Unit ⊕ Fin 3 ≃ Fin 4 :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := fun i ↦ if h : i = 0 then Sum.inl () else Sum.inr (i.pred h)
      left_inv := fun | .inl () => rfl | .inr j => by simp
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let ψ_ag : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Unit ⊕ Fin 3 → ZMod 2) :=
    { toFun := fun u s ↦ A_ag.mulVec u (e4 s)
      invFun := fun y i ↦ A_ag.mulVec (fun k ↦ y (e4.symm k)) i
      left_inv := fun u ↦ by
        ext i; dsimp only
        have h1 : (fun k ↦ A_ag.mulVec u (e4 (e4.symm k))) = A_ag.mulVec u :=
          funext fun k ↦ by simp
        rw [h1]; exact congr_fun (by rw [Matrix.mulVec_mulVec, hA_ag_inv, Matrix.one_mulVec]) i
      right_inv := fun y ↦ by
        ext s; dsimp only
        have h1 : A_ag.mulVec (A_ag.mulVec fun k ↦ y (e4.symm k)) (e4 s) =
            (fun k ↦ y (e4.symm k)) (e4 s) := by
          rw [Matrix.mulVec_mulVec, hA_ag_inv, Matrix.one_mulVec]
        simpa using h1
      map_add' := fun u₁ u₂ ↦ by ext s; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext s; simp [Matrix.mulVec_smul] }
  have hψ_eval : ∀ u : Fin 4 → ZMod 2,
      ψ_ag u = Sum.elim (fun _ ↦ u 0 + u 1 + u 2 + u 3) (fun k ↦ u k.succ) := by
    intro u; ext (⟨⟩ | k)
    · simp [ψ_ag, A_ag, e4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · fin_cases k <;> simp [ψ_ag, A_ag, e4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hag_inj : Injective affineGeomZMod2Vec := fun u v h ↦
    funext fun j ↦ congr_fun h (Sum.inr j)
  have hψ_basis : ∀ i : Fin 4,
      ∃ x : Fin 3 → ZMod 2, x ≠ ![1, 1, 1] ∧ ψ_ag (Pi.single i 1) = affineGeomZMod2Vec x := by
    intro i; fin_cases i
    · exact ⟨![0, 0, 0], by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
    · exact ⟨![1, 0, 0], by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
    · exact ⟨![0, 1, 0], by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
    · exact ⟨![0, 0, 1], by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
  have hψ_v3 : ∀ j : Fin 4,
      ∃ x : Fin 3 → ZMod 2, (j ≠ 0 → x ≠ ![1, 1, 1]) ∧ ψ_ag (v3_4 j) = affineGeomZMod2Vec x := by
    intro j; fin_cases j
    · exact ⟨![1, 1, 1], fun h ↦ (h rfl).elim, by rw [hψ_eval]; ext s; revert s; decide⟩
    · exact ⟨![0, 1, 1], fun _ ↦ by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
    · exact ⟨![1, 0, 1], fun _ ↦ by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
    · exact ⟨![1, 1, 0], fun _ ↦ by decide, by rw [hψ_eval]; ext s; revert s; decide⟩
  rcases (by omega : (N.E \ B).ncard = 4 ∨ (N.E \ B).ncard = 3) with h4 | h3
  · right
    have hsub_ag : ψ_ag '' (w '' N.E) ⊆ affineGeomZMod2Vec '' univ := by
      rintro _ ⟨_, ⟨p, hpE, rfl⟩, rfl⟩
      by_cases hpB : p ∈ B
      · obtain ⟨i, hi⟩ := hB_img.subset ⟨p, hpB, rfl⟩
        obtain ⟨x, _, hx⟩ := hψ_basis i
        exact ⟨x, mem_univ _, hx.symm.trans (congrArg ψ_ag hi)⟩
      · obtain ⟨j, hj⟩ := hw_compl_sub ⟨p, ⟨hpE, hpB⟩, rfl⟩
        obtain ⟨x, _, hx⟩ := hψ_v3 j
        exact ⟨x, mem_univ _, hx.symm.trans (congrArg ψ_ag hj)⟩
    have hcard_ag : (affineGeomZMod2Vec '' univ).ncard ≤ (ψ_ag '' (w '' N.E)).ncard := by
      rw [image_univ, ncard_range_of_injective hag_inj,
        ncard_image_of_injective _ ψ_ag.injective, ncard_image_of_injective _ hw_inj,
        Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hsum := ncard_sdiff_add_ncard_of_subset hB.subset_ground N.ground_finite
      omega
    have hbij_ag : ψ_ag '' (w '' N.E) = affineGeomZMod2Vec '' univ :=
      eq_of_subset_of_ncard_le hsub_ag hcard_ag (Set.toFinite _)
    have hN_ag : N.IsIso affineGeomZMod2 := by
      rw [hN_eq]; change (vectorMatroid (ZMod 2) w N.E).IsIso
        (vectorMatroid (ZMod 2) affineGeomZMod2Vec univ)
      exact vectorMatroid_zmod2_isIso_of_linearEquiv hw_inj.injOn hag_inj.injOn ψ_ag hbij_ag
    obtain ⟨eNag⟩ := hN_ag; exact ⟨eIso.trans eNag⟩
  · left
    have hsdiff1 : (range v3_4 \ (w '' (N.E \ B))).ncard = 1 := by
      have hsum := ncard_sdiff_add_ncard_of_subset hw_compl_sub (Set.toFinite _)
      rw [hv3_card, ncard_image_of_injective _ hw_inj, h3] at hsum; omega
    obtain ⟨u₀, hu₀_eq⟩ := ncard_eq_one.mp hsdiff1
    obtain ⟨j₀, rfl⟩ := (hu₀_eq.symm.subset rfl).1
    have hcompl_eq : w '' (N.E \ B) = range v3_4 \ {v3_4 j₀} := by
      rw [← hu₀_eq, sdiff_sdiff_cancel_left hw_compl_sub]
    let π0 : Equiv.Perm (Fin 4) := Equiv.swap 0 j₀
    let ψ_swap : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      { toFun := fun u i ↦ u (π0 i), invFun := fun u i ↦ u (π0 i)
        left_inv := fun u ↦ funext fun i ↦ by simp [π0]
        right_inv := fun u ↦ funext fun i ↦ by simp [π0]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ψ_tot : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Unit ⊕ Fin 3 → ZMod 2) := ψ_swap.trans ψ_ag
    have hsub_f7d : ψ_tot '' (w '' N.E) ⊆
        affineGeomZMod2Vec '' (univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)}) := by
      rintro _ ⟨_, ⟨p, hpE, rfl⟩, rfl⟩
      dsimp only [ψ_tot, LinearEquiv.trans_apply]
      by_cases hpB : p ∈ B
      · obtain ⟨i, hi⟩ := hB_img.subset ⟨p, hpB, rfl⟩
        have hπi : ψ_swap (Pi.single i (1 : ZMod 2)) = Pi.single (π0 i) 1 := by
          ext k; simp [ψ_swap, Pi.single_apply, π0, Equiv.swap_apply_eq_iff]
        obtain ⟨x, hx_ne, hx⟩ := hψ_basis (π0 i)
        exact ⟨x, ⟨mem_univ _, hx_ne⟩,
          hx.symm.trans (congrArg ψ_ag (hπi.symm.trans (congrArg ψ_swap hi)))⟩
      · obtain ⟨⟨j, hj_eq⟩, hj_ne⟩ : w p ∈ range v3_4 \ {v3_4 j₀} :=
          hcompl_eq ▸ ⟨p, ⟨hpE, hpB⟩, rfl⟩
        have hj_ne' : j ≠ j₀ := fun h ↦ hj_ne (hj_eq ▸ congrArg v3_4 h)
        have hπv : ψ_swap (v3_4 j) = v3_4 (π0 j) := by
          fin_cases j₀ <;> fin_cases j <;>
            first | exact absurd rfl hj_ne' | (ext k; fin_cases k <;> decide)
        have hπj_ne0 : π0 j ≠ 0 := fun h0 ↦
          hj_ne' (π0.injective (h0.trans (by simp [π0])))
        obtain ⟨x, hx_ne, hx⟩ := hψ_v3 (π0 j)
        exact ⟨x, ⟨mem_univ _, hx_ne hπj_ne0⟩,
          hx.symm.trans (congrArg ψ_ag (hπv.symm.trans (congrArg ψ_swap hj_eq)))⟩
    have hcard_f7d : (affineGeomZMod2Vec '' (univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)})).ncard ≤
        (ψ_tot '' (w '' N.E)).ncard := by
      rw [ncard_image_of_injective _ hag_inj,
        ncard_image_of_injective _ ψ_tot.injective, ncard_image_of_injective _ hw_inj]
      have h1 := ncard_sdiff_add_ncard_of_subset (subset_univ ({![1, 1, 1]} : Set (Fin 3 → ZMod 2)))
        (Set.toFinite univ)
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        ncard_singleton] at h1
      have hsum := ncard_sdiff_add_ncard_of_subset hB.subset_ground N.ground_finite
      omega
    have hbij_f7d : ψ_tot '' (w '' N.E) =
        affineGeomZMod2Vec '' (univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)}) :=
      eq_of_subset_of_ncard_le hsub_f7d hcard_f7d (Set.toFinite _)
    have hdel_eq : affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)} =
        vectorMatroid (ZMod 2) affineGeomZMod2Vec (univ \ {(![1, 1, 1] : Fin 3 → ZMod 2)}) := by
      rw [affineGeomZMod2, vectorMatroid_delete]
    have hN_f7d : N.IsIso (affineGeomZMod2 ＼ {(![1, 1, 1] : Fin 3 → ZMod 2)}) := by
      rw [hN_eq, hdel_eq]
      exact vectorMatroid_zmod2_isIso_of_linearEquiv hw_inj.injOn hag_inj.injOn ψ_tot hbij_f7d
    obtain ⟨eNf7d⟩ := hN_f7d
    obtain ⟨eF7d⟩ := affineGeomZMod2_delete_one_isIso_fanoMatroid_dual
    exact ⟨(eIso.trans eNf7d).trans eF7d⟩

/-! #### 2.3 Acketa's Theorem and Complete Classification (Theorem 13) -/

/-- **Acketa's Theorem (1988)**: every finite binary paving matroid `M` with
`3 ≤ M.rank` and `3 ≤ M✶.rank` is isomorphic to $M(K_4)$, $F_7$, $F_7^*$, or $AG(3, 2)$ (in
particular, connectedness is implied). -/
theorem isPaving_binary_connected_rk_three_corank_three_classification
    {α : Type*} {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) (hbin : M.IsBinary) (hr : 3 ≤ M.rank) (hcr : 3 ≤ M✶.rank) :
    M.IsIso matroidK4 ∨ M.IsIso fanoMatroid ∨
      M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2 := by
  have hle4 : M.rank ≤ 4 := rank_le_four_of_isPaving_isBinary_connected hP hbin hr hcr
  rcases (by omega : M.rank = 3 ∨ M.rank = 4) with hr3 | hr4
  · rcases rank_three_classification_of_isPaving_isBinary_connected hP hbin hr3 hcr with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases rank_four_classification_of_isPaving_isBinary_connected hP hbin hr4 hcr with h3 | h4
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- Equivalence characterization of connected binary paving matroids of rank and corank at least `3`
(Family `(c)` in ). -/
theorem connected_isBinary_isPaving_rk_three_corank_three_iff
    {α : Type*} {M : Matroid α} [M.Finite] :
    (M.Connected ∧ M.IsBinary ∧ M.IsPaving ∧ 3 ≤ M.rank ∧ 3 ≤ M✶.rank) ↔
      (M.IsIso matroidK4 ∨ M.IsIso fanoMatroid ∨
        M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2) := by
  refine ⟨fun ⟨_, hbin, hP, hr, hcr⟩ ↦
      @isPaving_binary_connected_rk_three_corank_three_classification α M _ hP hbin hr hcr,
    fun h ↦ ?_⟩
  rcases h with hK4 | hF7 | hF7d | hAG
  · obtain ⟨e⟩ := hK4
    exact ⟨e.connected_iff.mpr matroidK4_connected, e.isBinary_iff.mpr isBinary_matroidK4,
      isPaving_matroidK4.iso e.symm,
      by rw [e.rank_eq, matroidK4_rank], by rw [e.dual.rank_eq, matroidK4_dual_rank]⟩
  · obtain ⟨e⟩ := hF7
    exact ⟨e.connected_iff.mpr fanoMatroid_connected, e.isBinary_iff.mpr isBinary_fanoMatroid,
      isPaving_fanoMatroid.iso e.symm,
      by rw [e.rank_eq, fanoMatroid_rank],
      by rw [e.dual.rank_eq, fanoMatroid_dual_rank]; decide⟩
  · obtain ⟨e⟩ := hF7d
    exact ⟨e.connected_iff.mpr fanoMatroid_connected.dual,
      e.isBinary_iff.mpr (isBinary_dual_iff.mpr isBinary_fanoMatroid),
      isPaving_fanoMatroid_dual.iso e.symm,
      by rw [e.rank_eq, fanoMatroid_dual_rank]; decide,
      by rw [e.dual.rank_eq, dual_dual, fanoMatroid_rank]⟩
  · obtain ⟨e⟩ := hAG
    exact ⟨e.connected_iff.mpr affineGeomZMod2_connected,
      e.isBinary_iff.mpr isBinary_affineGeomZMod2,
      isPaving_affineGeomZMod2.iso e.symm,
      by rw [e.rank_eq, affineGeomZMod2_rank]; decide,
      by rw [e.dual.rank_eq, affineGeomZMod2_dual_rank]; decide⟩

/-- Equivalence characterization of connected binary sparse-paving matroids of rank and corank at
least `3` (reflecting the `(sparse) paving` remark in ). -/
theorem connected_isBinary_isSparsePaving_rk_three_corank_three_iff
    {α : Type*} {M : Matroid α} [M.Finite] :
    (M.Connected ∧ M.IsBinary ∧ IsSparsePaving M ∧ 3 ≤ M.rank ∧ 3 ≤ M✶.rank) ↔
      (M.IsIso matroidK4 ∨ M.IsIso fanoMatroid ∨
        M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2) := by
  refine ⟨fun ⟨hconn, hbin, hSP, hr, hcr⟩ ↦
      connected_isBinary_isPaving_rk_three_corank_three_iff.mp ⟨hconn, hbin, hSP.1, hr, hcr⟩,
    fun h ↦ ?_⟩
  obtain ⟨hconn, hbin, _, hr, hcr⟩ := connected_isBinary_isPaving_rk_three_corank_three_iff.mpr h
  refine ⟨hconn, hbin, ?_, hr, hcr⟩
  rcases h with hK4 | hF7 | hF7d | hAG
  · exact (isIso_isSparsePaving_iff hK4).mpr isSparsePaving_matroidK4
  · exact (isIso_isSparsePaving_iff hF7).mpr isSparsePaving_fanoMatroid
  · exact (isIso_isSparsePaving_iff hF7d).mpr isSparsePaving_fanoMatroid_dual
  · exact (isIso_isSparsePaving_iff hAG).mpr isSparsePaving_affineGeomZMod2

/-- **Non-Paving Binary Split Classification**: every finite connected non-paving binary
elementary split matroid `M` with `3 ≤ M.rank` and `3 ≤ M✶.rank` is isomorphic to
`parallelExtUnif (M.rank + 1) k` for some `k ≥ 2` (hence belongs to Family `(a)`). -/
theorem isIso_parallelExtUnif_of_not_isPaving
    {α : Type*} {M : Matroid α} [M.Finite] [M.Connected]
    (hes : IsElementarySplit M) (hbin : M.IsBinary) (hnotP : ¬ M.IsPaving)
    (hr : 3 ≤ M.rank) (hcr : 3 ≤ M✶.rank) :
    ∃ r k : ℕ, 2 ≤ r ∧ M.IsIso (parallelExtUnif r k) := by
  classical
  set r := M.rank
  obtain ⟨q, H, rH, hnr, hMeq⟩ := hes.exists_nonRedundantSplitRep
  have hS : M.E.Finite := M.ground_finite
  have hM_indep : ∀ I, M.Indep I ↔ I ⊆ M.E ∧ I.ncard ≤ r ∧ ∀ j, (I ∩ H j).ncard ≤ rH j := by
    intro I
    have h := congr_arg (fun K : Matroid α ↦ K.Indep I) hMeq
    rw [h, elementarySplitOfHypergraph_indep_iff]
  have hex_i : ∃ i : Fin q, rH i ≤ r - 2 := by
    by_contra hall; push Not at hall
    refine hnotP (isPaving_iff_forall_indep.mpr fun I hIE hlt ↦ ?_)
    have hIfin : I.Finite := hS.subset hIE
    rw [← hIfin.cast_ncard_eq, ← M.cast_rank_eq] at hlt
    have hInc : I.ncard < r := Nat.cast_lt.mp hlt
    rw [hM_indep]
    refine ⟨hIE, hInc.le, fun j ↦ ?_⟩
    have hj := hall j
    have hle : (I ∩ H j).ncard ≤ I.ncard := ncard_le_ncard inter_subset_left hIfin
    omega
  obtain ⟨i, hi_le⟩ := hex_i
  set Hi := H i
  set ri := rH i
  set Ci := M.E \ Hi
  have hHi_sub : Hi ⊆ M.E := hnr.1.1 i
  have hpart : Ci.ncard + Hi.ncard = M.E.ncard := ncard_sdiff_add_ncard_of_subset hHi_sub hS
  have hE_sum : M.rank + M✶.rank = M.E.ncard := M.rank_add_dual_rank
  have hcon_iso : (M ／ Hi).IsIso (unif (r - ri) Ci.ncard) := by
    have h1 := elementarySplitOfHypergraph_contract_isIso_unif hS hnr i
    rw [← hMeq] at h1; exact h1
  have hrest_iso : (M ↾ Hi).IsIso (unif ri Hi.ncard) := by
    have h1 := elementarySplitOfHypergraph_restrict_isIso_unif hS hnr i
    rw [← hMeq] at h1; exact h1
  have hrk_Hi : M.rk Hi = ri := by
    obtain ⟨e_rest⟩ := hrest_iso
    calc M.rk Hi = (M ↾ Hi).rk Hi := (restrict_rk_eq M Subset.rfl).symm
      _ = (M ↾ Hi).rk (M ↾ Hi).E := rfl
      _ = (M ↾ Hi).rank := rk_ground (M ↾ Hi)
      _ = (unif ri Hi.ncard).rank := e_rest.rank_eq
      _ = ri := by
          rw [unif_rank_eq, min_eq_right (by have := hnr.2.2.2 i; dsimp only [Hi, ri]; omega)]
  have hCi_ge : r - ri + 1 ≤ Ci.ncard := by
    have h2i : r - ri ≤ Ci.ncard := by
      have := hnr.2.1 i; change r ≤ Ci.ncard + ri at this; omega
    by_contra hlt
    have hCi_eq : (M.E \ H i).ncard = r - rH i := by
      have h1 : Ci.ncard ≤ r - ri := by omega
      have h2 : r - ri ≤ Ci.ncard := h2i
      exact le_antisymm h1 h2
    have hsep : M.IsSeparator (H i) := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨hHi_sub, le_antisymm ?_ (M.rank_le_rk_add_rk_compl (H i))⟩
      have hCi_rk : M.rk (M.E \ H i) ≤ (M.E \ H i).ncard := rk_le_ncard hS.sdiff
      change M.rk Hi + M.rk (M.E \ H i) ≤ r
      omega
    rcases hsep.eq_empty_or_eq_ground with hemp | hgr
    · have h4i := hnr.2.2.2 i
      rw [hemp, ncard_empty] at h4i; omega
    · rw [hgr, Set.sdiff_self, ncard_empty] at hCi_eq; omega
  have hcon_minor : M.HasIsoMinor (unif (r - ri) Ci.ncard) := by
    have hm : M ／ Hi ≤m M := by
      have hcd := contract_delete_isMinor M Hi ∅
      rwa [delete_empty] at hcd
    exact hm.hasIsoMinor.trans hcon_iso.hasIsoMinor
  have hCi_le : Ci.ncard ≤ r - ri + 1 := by
    by_contra hgt
    have hu24 := (unif_hasIsoMinor_unif_two_four_iff (by omega : r - ri ≤ Ci.ncard)).mpr
      ⟨by omega, by omega⟩
    exact hbin.not_hasIsoMinor_unif_two_four (hcon_minor.trans hu24)
  have hCi_eq : Ci.ncard = r - ri + 1 := by omega
  have hHi_ge : ri + 2 ≤ Hi.ncard := by omega
  have hrest_minor : M.HasIsoMinor (unif ri Hi.ncard) := by
    have hm : M ↾ Hi ≤m M := by
      have hcd := contract_delete_isMinor M ∅ (M.E \ Hi)
      rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left hHi_sub] at hcd
    exact hm.hasIsoMinor.trans hrest_iso.hasIsoMinor
  have hri_le1 : ri ≤ 1 := by
    by_contra hgt
    have hu24 := (unif_hasIsoMinor_unif_two_four_iff (by omega : ri ≤ Hi.ncard)).mpr
      ⟨by omega, by omega⟩
    exact hbin.not_hasIsoMinor_unif_two_four (hrest_minor.trans hu24)
  have hri_ne0 : ri ≠ 0 := by
    intro h0
    obtain ⟨e, heHi⟩ := nonempty_of_ncard_ne_zero (by omega : Hi.ncard ≠ 0)
    have hloop : M.IsLoop e := by
      rw [← singleton_dep, dep_iff, singleton_subset_iff]
      refine ⟨fun hind ↦ ?_, hHi_sub heHi⟩
      have hle : M.rk {e} ≤ M.rk Hi := M.rk_mono (singleton_subset_iff.mpr heHi)
      rw [hind.rk_eq_ncard, ncard_singleton, hrk_Hi, h0] at hle; omega
    rw [hloop.eq_singleton_of_connected, ncard_singleton] at hE_sum; omega
  have hri1 : ri = 1 := by omega
  have hCi_r : Ci.ncard = r := by omega
  have hHi_cr : Hi.ncard = M✶.rank := by omega
  have hq1 : q = 1 := by
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ Fin.elim0 (hq0 ▸ i)
    by_contra hq_ne1
    have hq_ge2 : 2 ≤ q := by omega
    obtain ⟨j, hji⟩ : ∃ j : Fin q, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · refine ⟨⟨1, hq_ge2⟩, fun hEq ↦ ?_⟩
        have := congr_arg Fin.val hEq; simp at this; omega
      · refine ⟨⟨0, hq_pos⟩, fun hEq ↦ ?_⟩
        have := congr_arg Fin.val hEq; simp at this; omega
    have h1_ij := hnr.1.2.2 i j hji.symm
    have h3_j : rH j + 1 ≤ r := hnr.2.2.1 j
    have h4_j := hnr.2.2.2 j
    have hHj_sub : H j ⊆ M.E := hnr.1.1 j
    have hHj_part : (H j ∩ Hi).ncard + (H j ∩ Ci).ncard = (H j).ncard := by
      have hdj : Disjoint (H j ∩ Hi) (H j ∩ Ci) :=
        disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right disjoint_sdiff_right)
      have hu : (H j ∩ Hi) ∪ (H j ∩ Ci) = H j := by
        ext x; simp only [mem_union, mem_inter_iff, Ci, mem_sdiff]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ by
          by_cases hxi : x ∈ Hi <;> [exact Or.inl ⟨hx, hxi⟩; exact Or.inr ⟨hx, hHj_sub hx, hxi⟩]⟩
      rw [← ncard_union_eq hdj ((hS.subset hHj_sub).inter_of_left _)
        ((hS.subset hHj_sub).inter_of_left _), hu]
    have hHj_Ci_le : (H j ∩ Ci).ncard ≤ Ci.ncard := ncard_le_ncard inter_subset_right hS.sdiff
    have hCi_sub_Hj : Ci ⊆ H j := by
      have h1_ij' : (H j ∩ Hi).ncard + r ≤ ri + rH j := by
        dsimp only [Hi, ri]; rw [inter_comm]; exact h1_ij
      have heq_card : (H j ∩ Ci).ncard = Ci.ncard := by omega
      have heq_set : H j ∩ Ci = Ci :=
        eq_of_subset_of_ncard_le inter_subset_right heq_card.ge hS.sdiff
      exact heq_set ▸ inter_subset_left
    have h1_ij' : (H j ∩ Hi).ncard + r ≤ ri + rH j := by
      dsimp only [Hi, ri]; rw [inter_comm]; exact h1_ij
    have hHj_eq_Ci : H j = Ci :=
      (eq_of_subset_of_ncard_le hCi_sub_Hj (by omega : (H j).ncard ≤ Ci.ncard)
        (hS.subset hHj_sub)).symm
    have hrj_eq : rH j = r - 1 := by omega
    have hrk_Hj : M.rk (H j) = rH j := by
      have hrest_j := elementarySplitOfHypergraph_restrict_isIso_unif hS hnr j
      rw [← hMeq] at hrest_j
      obtain ⟨e_j⟩ := hrest_j
      calc M.rk (H j) = (M ↾ H j).rk (H j) := (restrict_rk_eq M Subset.rfl).symm
        _ = (M ↾ H j).rk (M ↾ H j).E := rfl
        _ = (M ↾ H j).rank := rk_ground (M ↾ H j)
        _ = (unif (rH j) (H j).ncard).rank := e_j.rank_eq
        _ = rH j := by rw [unif_rank_eq, min_eq_right (by omega)]
    have hsep : M.IsSeparator Hi := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨hHi_sub, ?_⟩
      change M.rk Hi + M.rk Ci = r
      rw [← hHj_eq_Ci, hrk_Hi, hrk_Hj, hri1, hrj_eq]; omega
    rcases hsep.eq_empty_or_eq_ground with hemp | hgr
    · rw [hemp, ncard_empty] at hHi_cr; omega
    · have hCi0 : Ci.ncard = 0 := by
        change (M.E \ Hi).ncard = 0; rw [hgr, Set.sdiff_self, ncard_empty]
      omega
  set k := Hi.ncard - 1
  refine ⟨r + 1, k, by omega, ?_⟩
  have hHifin : Hi.Finite := hS.subset hHi_sub
  have hCifin : Ci.Finite := hS.sdiff
  have : Finite Hi := hHifin.to_subtype
  have : Finite Ci := hCifin.to_subtype
  let e1 : Hi ≃ Fin (k + 1) :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; omega))
  let e2 : Ci ≃ Fin ((r + 1) - 1) :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; omega))
  let f : M.E ≃ (parallelExtUnif (r + 1) k).E :=
    { toFun := fun x ↦ ⟨if hx : x.1 ∈ Hi then Sum.inl (e1 ⟨x.1, hx⟩)
        else Sum.inr (e2 ⟨x.1, x.2, hx⟩), parallelExtUnif_ground (r + 1) k ▸ mem_univ _⟩
      invFun := fun
        | ⟨Sum.inl a, _⟩ => ⟨(e1.symm a).1, hHi_sub (e1.symm a).2⟩
        | ⟨Sum.inr b, _⟩ => ⟨(e2.symm b).1, (e2.symm b).2.1⟩
      left_inv := fun x ↦ by by_cases hx : x.1 ∈ Hi <;> simp [hx]
      right_inv := fun
        | ⟨Sum.inl a, _⟩ => by
            have hsub : (⟨(e1.symm a).1, (e1.symm a).2⟩ : Hi) = e1.symm a := Subtype.ext rfl
            simp [hsub, (e1.symm a).2]
        | ⟨Sum.inr b, _⟩ => by
            have hsub : (⟨(e2.symm b).1, (e2.symm b).2.1, (e2.symm b).2.2⟩ : Ci) = e2.symm b :=
              Subtype.ext rfl
            simp [hsub, (e2.symm b).2.2] }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  set S : Set α := ((↑) '' I : Set α)
  set J : Set (Fin (k + 1) ⊕ Fin ((r + 1) - 1)) :=
    ((↑) '' (f '' I) : Set (Fin (k + 1) ⊕ Fin ((r + 1) - 1)))
  have hSE : S ⊆ M.E := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hS_card : J.ncard = S.ncard := by
    rw [ncard_image_of_injective _ Subtype.val_injective,
      ncard_image_of_injective _ f.injective,
      ncard_image_of_injective _ Subtype.val_injective]
  have hpre_eq : Sum.inl ⁻¹' J = e1 '' {x : Hi | x.1 ∈ S} := by
    ext a
    simp only [mem_preimage, J, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hyI, rfl⟩, hval⟩
      by_cases hyHi : y.1 ∈ Hi
      · have hval' : (if hx : y.1 ∈ Hi then Sum.inl (e1 ⟨y.1, hx⟩)
            else Sum.inr (e2 ⟨y.1, y.2, hx⟩)) = Sum.inl a := hval
        rw [dite_eq_left_of_eq_true (eq_true hyHi)] at hval'
        exact ⟨⟨y.1, hyHi⟩, ⟨y, hyI, rfl⟩, Sum.inl.inj hval'⟩
      · have hval' : (if hx : y.1 ∈ Hi then Sum.inl (e1 ⟨y.1, hx⟩)
            else Sum.inr (e2 ⟨y.1, y.2, hx⟩)) = Sum.inl a := hval
        rw [dite_eq_right_of_eq_false (eq_false hyHi)] at hval'; cases hval'
    · rintro ⟨x, ⟨y, hyI, hyx⟩, rfl⟩
      have hyHi : y.1 ∈ Hi := hyx ▸ x.2
      refine ⟨f y, ⟨y, hyI, rfl⟩, ?_⟩
      change (if hx : y.1 ∈ Hi then Sum.inl (e1 ⟨y.1, hx⟩)
        else Sum.inr (e2 ⟨y.1, y.2, hx⟩)) = Sum.inl (e1 x)
      rw [dite_eq_left_of_eq_true (eq_true hyHi)]
      exact congrArg Sum.inl (congrArg e1 (Subtype.ext hyx))
  have hinter_eq : S ∩ Hi = Subtype.val '' {x : Hi | x.1 ∈ S} := by
    ext z; constructor
    · rintro ⟨hzS, hzHi⟩; exact ⟨⟨z, hzHi⟩, hzS, rfl⟩
    · rintro ⟨x, hxS, rfl⟩; exact ⟨hxS, x.2⟩
  have hpre_card : (Sum.inl ⁻¹' J).ncard = (S ∩ Hi).ncard := by
    rw [hpre_eq, hinter_eq, ncard_image_of_injective _ e1.injective,
      ncard_image_of_injective _ Subtype.val_injective]
  have hJ_enc : J.encard ≤ ((r + 1 - 1 : ℕ) : ℕ∞) ↔ S.ncard ≤ r := by
    rw [← (Set.toFinite J).cast_ncard_eq, Nat.cast_le, hS_card, Nat.add_sub_cancel]
  have hpre_enc : (Sum.inl ⁻¹' J).encard ≤ (1 : ℕ∞) ↔ (S ∩ Hi).ncard ≤ 1 := by
    have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [← (Set.toFinite (Sum.inl ⁻¹' J)).cast_ncard_eq, h1, Nat.cast_le, hpre_card]
  rw [hM_indep, and_iff_right hSE, parallelExtUnif_indep_iff, hJ_enc, hpre_enc]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by
    have hi := h i; change (S ∩ Hi).ncard ≤ ri at hi; omega,
    fun h j ↦ ?_⟩
  have hji : j = i := Fin.ext (by omega)
  subst hji; change (S ∩ Hi).ncard ≤ ri; omega

/-- **Complete Classification of Connected Binary Split Matroids (Theorem 13)**:
a finite matroid `M` on at least `2` elements is connected, binary, and elementary split if and
only if it belongs to one of the three families:
- `(a)` `parallelExtUnif r k` for some `r ≥ 2` and `k : ℕ`,
- `(b)` a loopless rank-`2` matroid with three parallel classes, or its dual, or
- `(c)` one of the four sporadic sparse paving matroids $M(K_4)$, $F_7$, $F_7^*$, or $AG(3, 2)$. -/
theorem connected_binary_elementarySplit_iff
    {α : Type*} {M : Matroid α} [M.Finite] (hcard : 2 ≤ M.E.ncard) :
    (M.Connected ∧ M.IsBinary ∧ IsElementarySplit M) ↔
      (∃ r k : ℕ, 2 ≤ r ∧ M.IsIso (parallelExtUnif r k)) ∨
      ((M.Loopless ∧ M.rank = 2 ∧ (parallelClasses M).ncard = 3) ∨
       (M✶.Loopless ∧ M✶.rank = 2 ∧ (parallelClasses M✶).ncard = 3)) ∨
      (M.IsIso matroidK4 ∨ M.IsIso fanoMatroid ∨
        M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2) := by
  constructor
  · rintro ⟨hconn, hbin, hes⟩
    have hsum : M.rank + M✶.rank = M.E.ncard := M.rank_add_dual_rank
    have hr_ne0 : M.rank ≠ 0 := by
      intro hr0
      obtain ⟨e, heE⟩ := nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
      have hloop : M.IsLoop e := by
        rw [← singleton_dep, dep_iff, singleton_subset_iff]
        refine ⟨fun hind ↦ ?_, heE⟩
        have hle := M.rk_le_rank {e}
        rw [hind.rk_eq_ncard, ncard_singleton, hr0] at hle; omega
      rw [hloop.eq_singleton_of_connected, ncard_singleton] at hcard; omega
    have hcr_ne0 : M✶.rank ≠ 0 := by
      intro hcr0
      obtain ⟨e, heE⟩ := nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
      have hcol : M.IsColoop e := by
        rw [← dual_isLoop_iff_isColoop, ← singleton_dep, dep_iff, dual_ground,
          singleton_subset_iff]
        refine ⟨fun hind ↦ ?_, heE⟩
        have hle := M✶.rk_le_rank {e}
        rw [hind.rk_eq_ncard, ncard_singleton, hcr0] at hle; omega
      rw [hcol.eq_singleton_of_connected, ncard_singleton] at hcard; omega
    by_cases hr1 : M.rank = 1
    · left
      have hll : ∀ e ∈ M.E, ¬ M.IsLoop e := fun e _ hloop ↦ by
        rw [hloop.eq_singleton_of_connected, ncard_singleton] at hcard; omega
      have hEq := eq_unifOn_of_loopless_rank_eq_one hll hr1
      have hIsoU : M.IsIso (unif 1 M.E.ncard) := by
        have hU : IsUniform M := by rw [isUniform_def, hr1]; conv_lhs => rw [hEq]
        simpa [hr1] using hU.isIso_unif
      exact ⟨2, M.E.ncard - 2, le_rfl, hIsoU.trans (unif_one_isIso_parallelExtUnif hcard)⟩
    · by_cases hcr1 : M✶.rank = 1
      · left
        have hcl : ∀ e ∈ M.E, ¬ M.IsColoop e := fun e _ hcol ↦ by
          rw [hcol.eq_singleton_of_connected, ncard_singleton] at hcard; omega
        have hEq := eq_unifOn_of_coloopless_rank_eq_sub_one hcl (by omega)
        have hIsoU : M.IsIso (unif (M.E.ncard - 1) M.E.ncard) := by
          have hr_eq : M.rank = M.E.ncard - 1 := by omega
          have hU : IsUniform M := by rw [isUniform_def]; exact hEq
          simpa [hr_eq] using hU.isIso_unif
        exact ⟨M.E.ncard, 0, hcard, hIsoU.trans (unif_sub_one_isIso_parallelExtUnif hcard)⟩
      · by_cases hr2 : M.rank = 2
        · exact Or.inr (Or.inl (Or.inl (connected_isBinary_rank_eq_two_iff.mp ⟨hconn, hbin, hr2⟩)))
        · by_cases hcr2 : M✶.rank = 2
          · exact Or.inr (Or.inl (Or.inr
              (connected_isBinary_dual_rank_eq_two_iff.mp ⟨hconn, hbin, hcr2⟩)))
          · by_cases hP : M.IsPaving
            · exact Or.inr (Or.inr
                (@isPaving_binary_connected_rk_three_corank_three_classification α M _
                  hP hbin (by omega) (by omega)))
            · exact Or.inl (@isIso_parallelExtUnif_of_not_isPaving α M _ hconn
                hes hbin hP (by omega) (by omega))
  · rintro (⟨r, k, hr, hIso⟩ | (h2 | h2d) | hc)
    · exact ⟨hIso.connected_iff.mpr (connected_parallelExtUnif hr k),
        hIso.isBinary_iff.mpr (isBinary_parallelExtUnif hr k),
        (isIso_isElementarySplit_iff hIso).mpr (isElementarySplit_parallelExtUnif r k)⟩
    · obtain ⟨hconn, hbin, hr2⟩ := connected_isBinary_rank_eq_two_iff.mpr h2
      have _ := h2.1
      exact ⟨hconn, hbin, isPaving_isElementarySplit (isPaving_of_loopless_rank_le_two (by omega))⟩
    · obtain ⟨hconn, hbin, hcr2⟩ := connected_isBinary_dual_rank_eq_two_iff.mpr h2d
      have _ := h2d.1
      have hes_dual : IsElementarySplit M✶ :=
        isPaving_isElementarySplit (isPaving_of_loopless_rank_le_two (M := M✶) (by omega))
      exact ⟨hconn, hbin, by simpa using hes_dual.dual⟩
    · obtain ⟨hconn, hbin, hP, _, _⟩ := connected_isBinary_isPaving_rk_three_corank_three_iff.mpr hc
      exact ⟨hconn, hbin, isPaving_isElementarySplit hP⟩

end AcketaAndClassification

end Papers.arxiv_2202_04371
