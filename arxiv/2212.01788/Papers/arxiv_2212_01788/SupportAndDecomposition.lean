module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Pieter Jacob Storm, "On the
   class of matrices with rows that weakly decrease cyclicly from the diagonal",
   arXiv:2212.01788 (v1), https://arxiv.org/abs/2212.01788, DOI:
   https://doi.org/10.1016/j.laa.2023.05.013. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01788.Basic

/-!
# Support of Solutions and Fundamental Solution Decomposition

This module formalizes Section 2.1 ("The support of solutions") and Section 2.2 ("The fundamental
solutions") of Wouter Kager and Pieter Jacob Storm, *On the class of matrices with rows that weakly
decrease cyclicly from the diagonal* (`LinAlg2.tex`,
arXiv:2212.01788v1):

1. **Support on closed SCCs**: any solution `x` to `Aᵀ *ᵥ x = fun _ ↦ lam`
   under condition `(C1)` vanishes on `(cyclicGapDigraph A).inessentialSet` (the union of open
   SCCs), proved via the row-difference matrix `M i j = A i j - A i ((finRotate n).symm j)` and
   Plemmons' Condition K33 (`isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive`).
2. **Strict positivity on a closed SCC**: any nonzero nonnegative
   solution `x` to `Aᵀ *ᵥ x = fun _ ↦ lam` is strictly positive on at least one closed (sink) SCC
   of `cyclicGapDigraph A`.
3. **Closed-SCC restriction and extension**:
   for any sink SCC `C`, restricting any solution `x` of `Aᵀ *ᵥ x = fun _ ↦ lam` to `C.finset`
   yields a constant image under `(submatrixOrder A C.finset)ᵀ`; conversely, any vector supported
   on `C.carrier` whose restriction satisfies `(submatrixOrder A C.finset)ᵀ *ᵥ [x]_C = const`
   solves `Aᵀ *ᵥ x = const` globally.
4. **Fundamental and null closed SCCs**: `Papers.arxiv_2212_01788.IsFundamentalClosedSCC`,
   `Papers.arxiv_2212_01788.IsNullClosedSCC`, `Papers.arxiv_2212_01788.IsFundamentalSolution`,
   and `Papers.arxiv_2212_01788.IsNullVectorFor`, including singularity of `[A]_{CC}` and
   existence of a nonzero null vector for null closed SCCs, and strict sign on `C.carrier` for
   nonpositive/nonnegative fundamental solutions.
5. **Structure of solutions**: characterization of all solutions to
   `Aᵀ *ᵥ x = fun _ ↦ lam` as linear combinations of signed fundamental solutions with
   coefficients summing to `lam` plus null vectors on null closed SCCs, together with the
   unsolvability corollary for `lam ≠ 0` when every closed SCC is null.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_01788`:

- `eq_zero_of_mem_inessentialSet`, `subvecOrder_inessentialSet_eq_zero`.
- `exists_isSink_forall_pos_of_nonneg_ne_zero`.
- `submatrixOrder_transpose_mulVec_const_of_isSink`, `transpose_mulVec_eq_const_of_submatrixOrder`.
- `IsFundamentalClosedSCC`, `isFundamentalClosedSCC_def`, `isFundamentalClosedSCC_iff`,
  `IsFundamentalClosedSCC.isSink`, `IsFundamentalClosedSCC.exists_fundamentalSolution`,
  `IsNullClosedSCC`, `isNullClosedSCC_def`, `isNullClosedSCC_iff`, `IsNullClosedSCC.isSink`,
  `IsNullClosedSCC.not_isFundamentalClosedSCC`, `IsFundamentalSolution`,
  `isFundamentalSolution_def`, `isFundamentalSolution_iff`, `IsFundamentalSolution.isSink`,
  `IsFundamentalSolution.isFundamentalClosedSCC`, `IsFundamentalSolution.transpose_mulVec_eq_one`,
  `IsNullVectorFor`, `isNullVectorFor_def`, `isNullVectorFor_iff`, `IsNullVectorFor.isSink`,
  `IsNullVectorFor.transpose_mulVec_eq_zero`, `isFundamentalClosedSCC_iff_exists_submatrix_mulVec`,
  `IsNullClosedSCC.submatrixOrder_det_eq_zero`, `IsNullClosedSCC.exists_ne_zero_nullVectorFor`,
  `IsFundamentalSolution.forall_pos_of_nonneg`, `IsFundamentalSolution.forall_neg_of_nonpos`.
- `transpose_mulVec_eq_const_iff_fundamental_add_null`,
  `not_exists_transpose_mulVec_eq_const_of_forall_null`.

## Source correspondence

- `LinAlg2.tex`:
  -  (lines 354--452):
    `Papers.arxiv_2212_01788.eq_zero_of_mem_inessentialSet`,
    `Papers.arxiv_2212_01788.subvecOrder_inessentialSet_eq_zero`.
  -  (lines 463--494):
    `Papers.arxiv_2212_01788.exists_isSink_forall_pos_of_nonneg_ne_zero`.
  -  (lines 505--535):
    `Papers.arxiv_2212_01788.submatrixOrder_transpose_mulVec_const_of_isSink`.
  -  (lines 537--562):
    `Papers.arxiv_2212_01788.transpose_mulVec_eq_const_of_submatrixOrder`.
  - Section 2.2 (lines 564--581): `Papers.arxiv_2212_01788.IsFundamentalClosedSCC`,
    `Papers.arxiv_2212_01788.IsNullClosedSCC`, `Papers.arxiv_2212_01788.IsFundamentalSolution`,
    `Papers.arxiv_2212_01788.IsNullVectorFor`,
    `Papers.arxiv_2212_01788.isFundamentalClosedSCC_iff_exists_submatrix_mulVec`,
    `Papers.arxiv_2212_01788.IsNullClosedSCC.submatrixOrder_det_eq_zero`,
    `Papers.arxiv_2212_01788.IsNullClosedSCC.exists_ne_zero_nullVectorFor`,
    `Papers.arxiv_2212_01788.IsFundamentalSolution.forall_pos_of_nonneg`,
    `Papers.arxiv_2212_01788.IsFundamentalSolution.forall_neg_of_nonpos`.
  -  (lines 582--641):
    `Papers.arxiv_2212_01788.transpose_mulVec_eq_const_iff_fundamental_add_null`,
    `Papers.arxiv_2212_01788.not_exists_transpose_mulVec_eq_const_of_forall_null`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_01788

open Matrix

/-! ### Private helpers for finite-set subvector extensions and cyclic runs -/

section Helpers

open Fin.NatCast

private lemma mem_carrier_iff_mem_finset {n : ℕ} {D : Digraph (Fin n)} {C : D.SCC} {v : Fin n} :
    v ∈ C.carrier ↔ v ∈ C.finset :=
  Digraph.SCC.mem_carrier.trans Digraph.SCC.mem_finset.symm

private noncomputable def extendByZero {n : ℕ} (s : Finset (Fin n)) (v : Fin s.card → ℝ) :
    Fin n → ℝ := by
  classical
  exact fun i ↦ if hi : i ∈ s then v ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

private lemma subvecOrder_extendByZero {n : ℕ} (s : Finset (Fin n)) (v : Fin s.card → ℝ) :
    subvecOrder (extendByZero s v) s = v := by
  classical
  ext a
  rw [subvecOrder_apply, extendByZero]
  have ha : s.orderEmbOfFin rfl a ∈ s := Finset.orderEmbOfFin_mem s rfl a
  split_ifs
  have hiso : (⟨s.orderEmbOfFin rfl a, ha⟩ : s) = s.orderIsoOfFin rfl a := rfl
  rw [hiso, OrderIso.symm_apply_apply]

private lemma extendByZero_eq_zero_of_notMem {n : ℕ} (s : Finset (Fin n)) (v : Fin s.card → ℝ)
    {i : Fin n} (hi : i ∉ s) : extendByZero s v i = 0 := by
  classical
  simp [extendByZero, hi]

private lemma add_natCast_sub_eq_of_lt {n : ℕ} [NeZero n] {a b : Fin n} (hab : a < b) :
    a + ((b.val - a.val : ℕ) : Fin n) = b := by
  have hlt : a.val < b.val := hab
  have hb : b.val < n := b.isLt
  have hmod : (b.val - a.val) % n = b.val - a.val := Nat.mod_eq_of_lt (by omega)
  apply Fin.ext
  rw [Fin.val_add, Fin.val_natCast, hmod, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma val_add_natCast_of_le {n : ℕ} [NeZero n] {a b : Fin n} (hab : a < b) {t : ℕ}
    (ht : t ≤ b.val - a.val) : (a + (t : Fin n)).val = a.val + t := by
  have hlt : a.val < b.val := hab
  have hb : b.val < n := b.isLt
  have hmod : t % n = t := Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, Fin.val_natCast, hmod, Nat.mod_eq_of_lt (by omega)]

private lemma add_cyclicStepDist_eq {n : ℕ} [NeZero n] (k i : Fin n) :
    k + ((cyclicStepDist k i : ℕ) : Fin n) = i := by
  have hcast : ((cyclicStepDist k i : ℕ) : Fin n) = i - k := by
    apply Fin.ext
    rw [Fin.val_natCast, cyclicStepDist_def, Nat.mod_eq_of_lt (i - k).isLt]
  rw [hcast, add_sub_cancel]

private lemma cyclicStepDist_add_natCast_right_eq {n : ℕ} [NeZero n] (k i : Fin n) {t : ℕ}
    (ht : t ≤ cyclicStepDist k i) :
    cyclicStepDist (k + (t : Fin n)) i = cyclicStepDist k i - t := by
  have hlt : cyclicStepDist k i < n := cyclicStepDist_lt k i
  have hle : (t : Fin n) ≤ i - k := by
    rw [Fin.le_iff_val_le_val, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), ← cyclicStepDist_def]
    exact ht
  rw [cyclicStepDist_def, cyclicStepDist_def, sub_add_eq_sub_sub, Fin.coe_sub_iff_le.mpr hle,
    Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

end Helpers

/-! ### 1. Support on closed SCCs -/

section Support

private lemma exists_adj_mem_notMem_of_subset_inessentialSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {U : Finset (Fin n)} (hU_ne : U.Nonempty)
    (hU_sub : ∀ u ∈ U, u ∈ (cyclicGapDigraph A).inessentialSet) :
    ∃ i₀ ∈ U, ∃ j₀ ∉ U, (cyclicGapDigraph A).Adj i₀ j₀ := by
  obtain ⟨u, hu⟩ := hU_ne
  obtain ⟨w, hw_ess, huw⟩ := (cyclicGapDigraph A).exists_path_to_essential u
  have hwU : w ∉ U := fun hwU ↦ (hU_sub w hwU) hw_ess
  have haux : ∀ {a : Fin n}, Relation.ReflTransGen (cyclicGapDigraph A).Adj a w → a ∈ U →
      ∃ i₀ ∈ U, ∃ j₀ ∉ U, (cyclicGapDigraph A).Adj i₀ j₀ := by
    intro a haw
    refine Relation.ReflTransGen.head_induction_on haw (fun ha ↦ (hwU ha).elim) ?_
    intro x y hxy _ ih hxU
    by_cases hyU : y ∈ U
    · exact ih hyU
    · exact ⟨x, hxU, y, hyU, hxy⟩
  exact haux huw hu

/-- Any solution `x` to `Aᵀ *ᵥ x = fun _ ↦ lam` under `(C1)` vanishes on every open-SCC vertex,
expressed as `subvecOrder x D = 0` for any `Finset` `D` matching `inessentialSet`. -/
theorem subvecOrder_inessentialSet_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (lam : ℝ) {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ lam) (D : Finset (Fin n))
    (hD : ∀ i, i ∈ D ↔ i ∈ (cyclicGapDigraph A).inessentialSet) :
    subvecOrder x D = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ A i j - A i ((finRotate n).symm j)
  have hM_mul : Mᵀ *ᵥ x = 0 := by
    ext j
    simp only [mulVec, dotProduct, transpose_apply, M, of_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply]
    have h1 : ∑ i : Fin n, A i j * x i = lam := by
      simpa [mulVec, dotProduct] using congrFun hx j
    have h2 : ∑ i : Fin n, A i ((finRotate n).symm j) * x i = lam := by
      simpa [mulVec, dotProduct] using congrFun hx ((finRotate n).symm j)
    rw [h1, h2, sub_self]
  have hM_row : ∀ i : Fin n, ∑ j : Fin n, M i j = 0 := fun i ↦ by
    simp only [M, of_apply, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate n).symm (fun j ↦ A i j), sub_self]
  have hM_off : ∀ i j : Fin n, i ≠ j → M i j ≤ 0 := fun i j hij ↦ by
    change A i j - A i ((finRotate n).symm j) ≤ 0
    exact sub_nonpos.mpr (isCyclicRowDecreasing_iff_finRotate_symm_le.mp hA i j hij.symm)
  have hM_lt_iff : ∀ i j : Fin n, M i j < 0 ↔ (cyclicGapDigraph A).Adj i j := fun i j ↦ by
    change A i j - A i ((finRotate n).symm j) < 0 ↔ (cyclicGapDigraph A).Adj i j
    rw [sub_lt_zero, cyclicGapDigraph_adj]
  have hM_ess_iness : ∀ i j : Fin n, i ∉ D → j ∈ D → M i j = 0 := fun i j hi hj ↦ by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hi_ess : i ∈ (cyclicGapDigraph A).essentialSet := by
      by_contra hnot
      exact hi ((hD i).mpr hnot)
    have hnadj : ¬ (cyclicGapDigraph A).Adj i j := fun hadj ↦
      (hD j).mp hj (Digraph.mem_essentialSet_of_adj hi_ess hadj)
    have hge : 0 ≤ M i j := not_lt.mp fun hlt ↦ hnadj ((hM_lt_iff i j).mp hlt)
    exact le_antisymm (hM_off i j hij) hge
  have hMD_mul : (submatrixOrder M D)ᵀ *ᵥ subvecOrder x D = 0 := by
    ext a
    let j : Fin n := D.orderEmbOfFin rfl a
    have hjD : j ∈ D := Finset.orderEmbOfFin_mem D rfl a
    simp only [mulVec, dotProduct, transpose_apply, submatrixOrder_apply, subvecOrder_apply,
      Pi.zero_apply]
    let e : Fin D.card ↪ Fin n := (D.orderEmbOfFin rfl).toEmbedding
    change (∑ b : Fin D.card, M (e b) j * x (e b)) = 0
    rw [← Finset.sum_map (Finset.univ : Finset (Fin D.card)) e (fun i ↦ M i j * x i),
      show Finset.univ.map e = D from Finset.map_orderEmbOfFin_univ D rfl]
    have hsub : ∑ i ∈ D, M i j * x i = ∑ i : Fin n, M i j * x i :=
      Finset.sum_subset (Finset.subset_univ D) fun i _ hi ↦ by
        rw [hM_ess_iness i j hi hjD, zero_mul]
    rw [hsub]
    simpa [mulVec, dotProduct] using congrFun hM_mul j
  have hM_diag_pos : ∀ i ∈ D, 0 < M i i := fun i hi ↦ by
    have hi_iness : i ∈ (cyclicGapDigraph A).inessentialSet := (hD i).mp hi
    rw [Digraph.mem_inessentialSet_iff,
      Digraph.isInessential_iff_exists_not_reflTransGen] at hi_iness
    obtain ⟨w, hiw, hwi⟩ := hi_iness
    obtain ⟨j, hij, -⟩ : ∃ j, (cyclicGapDigraph A).Adj i j ∧
        Relation.ReflTransGen (cyclicGapDigraph A).Adj j w := by
      rcases Relation.ReflTransGen.cases_head hiw with rfl | ⟨j, hij, hjw⟩
      · exact absurd .refl hwi
      · exact ⟨j, hij, hjw⟩
    have hne : j ≠ i := (hA.cyclicGapDigraph_isLoopless.ne_of_adj hij).symm
    have hMij : M i j < 0 := (hM_lt_iff i j).mpr hij
    have hrow := hM_row i
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ M i k) (Finset.mem_univ i)] at hrow
    have hsum_neg : ∑ k ∈ Finset.univ.erase i, M i k < 0 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ M i k) hj_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, M i k ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦
          hM_off i k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      linarith
    linarith
  have hind : ∀ (k : ℕ) (T : Finset (Fin n)), T ⊆ D → (D \ T).card = k →
      ∀ z : Fin n → ℝ, (∀ i ∈ T, 0 < z i ∧ z i < 1) → (∀ i ∉ T, z i = 1) →
      (∀ i ∈ T, 0 < ∑ j ∈ D, M i j * z j) →
      ∃ zf : Fin n → ℝ, (∀ i ∈ D, 0 < zf i) ∧ (∀ i ∈ D, 0 < ∑ j ∈ D, M i j * zf j) := by
    intro k
    induction k with
    | zero =>
      intro T hTD hk z hzT _ hsumT
      have hDT_empty : D \ T = ∅ := Finset.card_eq_zero.mp hk
      have hDT : D ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hDT_empty
      exact ⟨z, fun i hi ↦ (hzT i (hDT hi)).1, fun i hi ↦ hsumT i (hDT hi)⟩
    | succ k ih =>
      intro T hTD hk z hzT hzOut hsumT
      let U : Finset (Fin n) := D \ T
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by rw [hk]; exact Nat.succ_pos k)
      have hU_sub : ∀ u ∈ U, u ∈ (cyclicGapDigraph A).inessentialSet := fun u hu ↦
        (hD u).mp (Finset.sdiff_subset hu)
      obtain ⟨i₀, hi₀U, j₀, hj₀U, hij₀⟩ :=
        exists_adj_mem_notMem_of_subset_inessentialSet hU_ne hU_sub
      have hi₀D : i₀ ∈ D := (Finset.mem_sdiff.mp hi₀U).1
      have hi₀T : i₀ ∉ T := (Finset.mem_sdiff.mp hi₀U).2
      let S₀ : ℝ := ∑ j ∈ D, M i₀ j * z j
      have hS₀_pos : 0 < S₀ := by
        have hS₀_eq : S₀ = (-∑ j ∈ Dᶜ, M i₀ j) + ∑ j ∈ D, M i₀ j * (z j - 1) := by
          have hrow_split : ∑ j ∈ D, M i₀ j + ∑ j ∈ Dᶜ, M i₀ j = 0 := by
            rw [Finset.sum_add_sum_compl]; exact hM_row i₀
          have hD_eq : ∑ j ∈ D, M i₀ j = -∑ j ∈ Dᶜ, M i₀ j := eq_neg_of_add_eq_zero_left hrow_split
          rw [← hD_eq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have h1_nonneg : 0 ≤ -∑ j ∈ Dᶜ, M i₀ j := by
          rw [neg_nonneg]
          refine Finset.sum_nonpos fun j hj ↦ hM_off i₀ j fun heq ↦ ?_
          exact Finset.mem_compl.mp hj (heq ▸ hi₀D)
        have h2_nonneg : ∀ j ∈ D, 0 ≤ M i₀ j * (z j - 1) := fun j _ ↦ by
          by_cases hjT : j ∈ T
          · have hji₀ : j ≠ i₀ := fun heq ↦ hi₀T (heq ▸ hjT)
            exact mul_nonneg_of_nonpos_of_nonpos (hM_off i₀ j hji₀.symm)
              (sub_nonpos.mpr (hzT j hjT).2.le)
          · rw [hzOut j hjT, sub_self, mul_zero]
        rw [hS₀_eq]
        have hMij₀ : M i₀ j₀ < 0 := (hM_lt_iff i₀ j₀).mpr hij₀
        by_cases hj₀D : j₀ ∈ D
        · have hj₀T : j₀ ∈ T := by
            by_contra hnot
            exact hj₀U (Finset.mem_sdiff.mpr ⟨hj₀D, hnot⟩)
          have hji₀ : j₀ ≠ i₀ := fun heq ↦ hi₀T (heq ▸ hj₀T)
          have hterm_pos : 0 < M i₀ j₀ * (z j₀ - 1) :=
            mul_pos_of_neg_of_neg hMij₀ (sub_neg.mpr (hzT j₀ hj₀T).2)
          have h2_pos : 0 < ∑ j ∈ D, M i₀ j * (z j - 1) := by
            rw [← Finset.add_sum_erase D (fun j ↦ M i₀ j * (z j - 1)) hj₀D]
            have hrest : 0 ≤ ∑ j ∈ D.erase j₀, M i₀ j * (z j - 1) :=
              Finset.sum_nonneg fun j hj ↦ h2_nonneg j (Finset.mem_erase.mp hj).2
            linarith
          linarith
        · have hj₀Dc : j₀ ∈ Dᶜ := Finset.mem_compl.mpr hj₀D
          have hi₀j₀ : i₀ ≠ j₀ := fun heq ↦ hj₀D (heq ▸ hi₀D)
          have h1_pos : 0 < -∑ j ∈ Dᶜ, M i₀ j := by
            rw [neg_pos, ← Finset.add_sum_erase Dᶜ (fun j ↦ M i₀ j) hj₀Dc]
            have hrest : ∑ j ∈ Dᶜ.erase j₀, M i₀ j ≤ 0 := by
              refine Finset.sum_nonpos fun j hj ↦ hM_off i₀ j fun heq ↦ ?_
              exact Finset.mem_compl.mp (Finset.mem_erase.mp hj).2 (heq ▸ hi₀D)
            linarith
          have h2_sum_nonneg : 0 ≤ ∑ j ∈ D, M i₀ j * (z j - 1) :=
            Finset.sum_nonneg h2_nonneg
          linarith
      have hS₀_le : S₀ ≤ M i₀ i₀ := by
        have hz_nonneg : ∀ j, 0 ≤ z j := fun j ↦ by
          by_cases hjT : j ∈ T
          · exact (hzT j hjT).1.le
          · rw [hzOut j hjT]; exact zero_le_one
        have hsplit : S₀ = M i₀ i₀ * z i₀ + ∑ j ∈ D.erase i₀, M i₀ j * z j :=
          (Finset.add_sum_erase D (fun j ↦ M i₀ j * z j) hi₀D).symm
        rw [hsplit, hzOut i₀ hi₀T, mul_one]
        have hrest : ∑ j ∈ D.erase i₀, M i₀ j * z j ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦
            mul_nonpos_of_nonpos_of_nonneg (hM_off i₀ j (Finset.mem_erase.mp hj).1.symm)
              (hz_nonneg j)
        linarith
      have hMii_pos : 0 < M i₀ i₀ := hM_diag_pos i₀ hi₀D
      let z' : Fin n → ℝ := Function.update z i₀ (1 - S₀ / (2 * M i₀ i₀))
      have hz'i₀_pos : 0 < z' i₀ := by
        simp only [z', Function.update_self]
        have : S₀ / (2 * M i₀ i₀) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) zero_lt_two]
          linarith
        linarith
      have hz'i₀_lt : z' i₀ < 1 := by
        simp only [z', Function.update_self]
        have : 0 < S₀ / (2 * M i₀ i₀) := div_pos hS₀_pos (by linarith)
        linarith
      have hz'_le : ∀ j, z' j ≤ z j := fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; rw [hzOut j hi₀T]; exact hz'i₀_lt.le
        · simp [z', hj]
      refine ih (insert i₀ T) (Finset.insert_subset_iff.mpr ⟨hi₀D, hTD⟩) ?_ z' ?_ ?_ ?_
      · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hi₀U, hk]; omega
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · exact ⟨hz'i₀_pos, hz'i₀_lt⟩
        · have hne : i ≠ i₀ := fun heq ↦ hi₀T (heq ▸ hiT)
          simpa [z', hne] using hzT i hiT
      · intro i hi
        have hne : i ≠ i₀ := fun heq ↦ hi (heq ▸ Finset.mem_insert_self i₀ T)
        have hiT : i ∉ T := fun hiT ↦ hi (Finset.mem_insert_of_mem hiT)
        simp [z', hne, hzOut i hiT]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · have hsplit' : ∑ j ∈ D, M i j * z' j =
              M i i * z' i + ∑ j ∈ D.erase i, M i j * z' j :=
            (Finset.add_sum_erase D (fun j ↦ M i j * z' j) hi₀D).symm
          have hsplit : S₀ = M i i * z i + ∑ j ∈ D.erase i, M i j * z j :=
            (Finset.add_sum_erase D (fun j ↦ M i j * z j) hi₀D).symm
          have hcong : ∑ j ∈ D.erase i, M i j * z' j = ∑ j ∈ D.erase i, M i j * z j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [z', (Finset.mem_erase.mp hj).1]
          rw [hsplit', hcong]
          have heq_val : M i i * z' i + (S₀ - M i i * z i) = S₀ / 2 := by
            simp only [z', Function.update_self, hzOut i hi₀T, mul_one]
            field_simp [hMii_pos.ne']
            ring
          linarith
        · have hne : i ≠ i₀ := fun heq ↦ hi₀T (heq ▸ hiT)
          have hle_sum : ∑ j ∈ D, M i j * z j ≤ ∑ j ∈ D, M i j * z' j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hji₀ : j = i₀
            · subst hji₀; exact mul_le_mul_of_nonpos_left (hz'_le j) (hM_off i j hne)
            · simp [z', hji₀]
          exact lt_of_lt_of_le (hsumT i hiT) hle_sum
  obtain ⟨zf, hzf_pos, hzf_mul⟩ := hind D.card ∅ (Finset.empty_subset D)
    (by simp) (fun _ ↦ 1) (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ _ ↦ rfl)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hMD_zmat : (submatrixOrder M D).IsZMatrix := by
    rw [isZMatrix_iff]
    intro a b hab
    rw [submatrixOrder_apply]
    exact hM_off _ _ ((D.orderEmbOfFin rfl).injective.ne hab)
  have hMD_sp : IsSemiPositive (submatrixOrder M D) := by
    refine ⟨subvecOrder zf D, fun a ↦ hzf_pos _ (Finset.orderEmbOfFin_mem D rfl a), fun a ↦ ?_⟩
    simp only [mulVec, dotProduct, submatrixOrder_apply, subvecOrder_apply]
    let e : Fin D.card ↪ Fin n := (D.orderEmbOfFin rfl).toEmbedding
    change 0 < ∑ b : Fin D.card, M (e a) (e b) * zf (e b)
    rw [← Finset.sum_map (Finset.univ : Finset (Fin D.card)) e (fun j ↦ M (e a) j * zf j),
      show Finset.univ.map e = D from Finset.map_orderEmbOfFin_univ D rfl]
    exact hzf_mul (e a) (Finset.orderEmbOfFin_mem D rfl a)
  have hMD_mmat : (submatrixOrder M D).IsNonsingularMMatrix :=
    isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive hMD_zmat hMD_sp
  have hMDt_det : ((submatrixOrder M D)ᵀ).det ≠ 0 := by
    rw [det_transpose]
    exact hMD_mmat.det_ne_zero
  exact mulVec_injective_of_det_ne_zero hMDt_det (by simpa using hMD_mul)

/-- Any solution `x` to `Aᵀ *ᵥ x = fun _ ↦ lam` under `(C1)` vanishes at every vertex in
`(cyclicGapDigraph A).inessentialSet`. -/
theorem eq_zero_of_mem_inessentialSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (lam : ℝ) {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ lam) {i : Fin n}
    (hi : i ∈ (cyclicGapDigraph A).inessentialSet) : x i = 0 := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ (cyclicGapDigraph A).inessentialSet
  have hD : ∀ v, v ∈ D ↔ v ∈ (cyclicGapDigraph A).inessentialSet := fun v ↦ by simp [D]
  have hzero := subvecOrder_inessentialSet_eq_zero hA lam hx D hD
  have hiD : i ∈ D := (hD i).mpr hi
  have hi_range : i ∈ Set.range (D.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hiD
  obtain ⟨a, ha⟩ := Set.mem_range.mp hi_range
  have hval := congrFun hzero a
  simpa [subvecOrder_apply, ha] using hval

end Support

/-! ### 2. Strict positivity on a closed SCC -/

section ClassSupport

private lemma pos_of_adj_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {lam : ℝ} {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ lam) (hx0 : 0 ≤ x) {r j : Fin n} (hr : 0 < x r)
    (hadj : (cyclicGapDigraph A).Adj r j) : 0 < x j := by
  classical
  have : NeZero n := ⟨r.pos.ne'⟩
  by_contra hnot
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i
  have hrI : r ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
  obtain ⟨k, hkI, hk_min⟩ :=
    Finset.exists_min_image I (fun i ↦ cyclicStepDist i j) ⟨r, hrI⟩
  have hkx : 0 < x k := (Finset.mem_filter.mp hkI).2
  have hkj : k ≠ j := fun heq ↦ hnot (heq ▸ hkx)
  have hkj_pos : 0 < cyclicStepDist k j :=
    Nat.pos_of_ne_zero fun hz ↦ hkj ((cyclicStepDist_eq_zero_iff k j).mp hz)
  have hterm_le : ∀ i ∈ I, A i j * x i ≤ A i k * x i := fun i hiI ↦ by
    have hix : 0 < x i := (Finset.mem_filter.mp hiI).2
    have hadd : cyclicStepDist i k + cyclicStepDist k j = cyclicStepDist i j :=
      cyclicStepDist_add_eq_of_le i j k (hk_min i hiI)
    have hle : A i j ≤ A i k := hA i k j (by omega)
    exact mul_le_mul_of_nonneg_right hle hix.le
  have hrj : r ≠ j := fun heq ↦ hnot (heq ▸ hr)
  have hr_lt : A r j * x r < A r k * x r := by
    have hadd_r : cyclicStepDist r k + cyclicStepDist k j = cyclicStepDist r j :=
      cyclicStepDist_add_eq_of_le r j k (hk_min r hrI)
    have hsub1 : cyclicStepDist r (j - 1) + 1 = cyclicStepDist r j :=
      cyclicStepDist_sub_one_add_one hrj
    have hle_rk : cyclicStepDist r k ≤ cyclicStepDist r (j - 1) := by omega
    have hle_ark : A r (j - 1) ≤ A r k := hA r k (j - 1) hle_rk
    have hgap : A r j < A r (j - 1) := (cyclicGapDigraph_adj_sub_one A r j).mp hadj
    exact mul_lt_mul_of_pos_right (hgap.trans_le hle_ark) hr
  have hx_zero_notMem : ∀ i ∉ I, x i = 0 := fun i hi ↦ by
    have hle : x i ≤ 0 := not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    exact le_antisymm hle (hx0 i)
  have hsum_j : (Aᵀ *ᵥ x) j = ∑ i ∈ I, A i j * x i := by
    simp only [mulVec, dotProduct, transpose_apply]
    exact (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
      rw [hx_zero_notMem i hi, mul_zero]).symm
  have hsum_k : (Aᵀ *ᵥ x) k = ∑ i ∈ I, A i k * x i := by
    simp only [mulVec, dotProduct, transpose_apply]
    exact (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
      rw [hx_zero_notMem i hi, mul_zero]).symm
  have hlt_sum : (Aᵀ *ᵥ x) j < (Aᵀ *ᵥ x) k := by
    rw [hsum_j, hsum_k]
    exact Finset.sum_lt_sum hterm_le ⟨r, hrI, hr_lt⟩
  have hlam_j : (Aᵀ *ᵥ x) j = lam := congrFun hx j
  have hlam_k : (Aᵀ *ᵥ x) k = lam := congrFun hx k
  linarith

/-- Any nonzero nonnegative solution `x` to `Aᵀ *ᵥ x = fun _ ↦ lam` under `(C1)` is strictly
positive on at least one closed (sink) SCC of `cyclicGapDigraph A`. -/
theorem exists_isSink_forall_pos_of_nonneg_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {lam : ℝ} {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ lam) (hx0 : 0 ≤ x) (hne : x ≠ 0) :
    ∃ C : (cyclicGapDigraph A).SCC, C.IsSink ∧ ∀ i ∈ C.carrier, 0 < x i := by
  obtain ⟨r, hr_ne⟩ := Function.ne_iff.mp hne
  have hr_pos : 0 < x r := lt_of_le_of_ne (hx0 r) hr_ne.symm
  have hr_ess : r ∈ (cyclicGapDigraph A).essentialSet := by
    by_contra hr_not
    exact hr_pos.ne' (eq_zero_of_mem_inessentialSet hA lam hx hr_not)
  have hsink : ((cyclicGapDigraph A).toSCC r).IsSink :=
    (Digraph.isEssential_iff_isSink_toSCC _ r).mp hr_ess
  refine ⟨(cyclicGapDigraph A).toSCC r, hsink, fun i hi ↦ ?_⟩
  have hreach : Relation.ReflTransGen (cyclicGapDigraph A).Adj r i :=
    Digraph.SCC.reflTransGen_of_mem_carrier
      (Digraph.SCC.mem_carrier_self (cyclicGapDigraph A) r) hi
  clear hi
  induction hreach with
  | refl => exact hr_pos
  | tail _ hadj ih => exact pos_of_adj_of_pos hA hx hx0 ih hadj

end ClassSupport

/-! ### 3. Restriction to and extension from a closed SCC -/

section SubSolutionAndClassSolution

open Fin.NatCast

/-- For any closed (sink) SCC `C` of `cyclicGapDigraph A`, restricting a solution `x` of
`Aᵀ *ᵥ x = fun _ ↦ lam` to `C.finset` gives a constant vector under `(submatrixOrder A C.finset)ᵀ`.
-/
theorem submatrixOrder_transpose_mulVec_const_of_isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink)
    {lam : ℝ} {x : Fin n → ℝ} (hx : Aᵀ *ᵥ x = fun _ ↦ lam) :
    ∃ mu : ℝ, (submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ mu := by
  classical
  let f : Fin C.finset.card → ℝ := (submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset
  let v₀ : Fin C.finset.card := ⟨0, C.card_finset_pos⟩
  refine ⟨f v₀, funext fun i ↦ ?_⟩
  have hstep : ∀ (t : ℕ) (ht1 : t + 1 < C.finset.card),
      f ⟨t, Nat.lt_of_succ_lt ht1⟩ = f ⟨t + 1, ht1⟩ := by
    intro t ht1
    let ht : t < C.finset.card := Nat.lt_of_succ_lt ht1
    let e := C.finset.orderEmbOfFin rfl
    let u : Fin n := e ⟨t, ht⟩
    let w : Fin n := e ⟨t + 1, ht1⟩
    have : NeZero n := ⟨u.pos.ne'⟩
    have huw : u < w := e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self t))
    have huC : u ∈ C.carrier :=
      mem_carrier_iff_mem_finset.mpr (Finset.orderEmbOfFin_mem C.finset rfl ⟨t, ht⟩)
    have hwC : w ∈ C.carrier :=
      mem_carrier_iff_mem_finset.mpr (Finset.orderEmbOfFin_mem C.finset rfl ⟨t + 1, ht1⟩)
    let E : Finset (Fin n) := Finset.univ.filter fun q ↦ q ∈ (cyclicGapDigraph A).essentialSet
    let S : Finset (Fin n) := E.filter fun q ↦ q < w
    have hu_ess : u ∈ (cyclicGapDigraph A).essentialSet :=
      Digraph.SCC.carrier_subset_essentialSet_of_isSink hC huC
    have huS : u ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ess⟩, huw⟩
    let p : Fin n := S.max' ⟨u, huS⟩
    have hpS : p ∈ S := Finset.max'_mem S ⟨u, huS⟩
    have hp_ess : p ∈ (cyclicGapDigraph A).essentialSet :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
    have hpw : p < w := (Finset.mem_filter.mp hpS).2
    have hup : u ≤ p := Finset.le_max' S u huS
    have hno_C_between : ∀ q : Fin n, u < q → q < w → q ∉ C.carrier := fun q huq hqw hqC ↦ by
      have hq_fin : q ∈ C.finset := mem_carrier_iff_mem_finset.mp hqC
      have hq_range : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq_fin
      obtain ⟨idx, hidx⟩ := Set.mem_range.mp hq_range
      have h1 : (⟨t, ht⟩ : Fin C.finset.card) < idx :=
        e.strictMono.lt_iff_lt.mp (by simpa [u, hidx] using huq)
      have h2 : idx < (⟨t + 1, ht1⟩ : Fin C.finset.card) :=
        e.strictMono.lt_iff_lt.mp (by simpa [w, hidx] using hqw)
      have h1' : t < idx.val := h1
      have h2' : idx.val < t + 1 := h2
      omega
    have hno_ess_between : ∀ q : Fin n, p < q → q < w →
        q ∉ (cyclicGapDigraph A).essentialSet := fun q hpq hqw hq_ess ↦ by
      have hqS : q ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_ess⟩, hqw⟩
      have hle : q ≤ p := Finset.le_max' S q hqS
      exact (not_le_of_gt hpq) hle
    have hC_eq : ∀ j ∈ C.carrier, A j p = A j u := fun j hj ↦ by
      rcases eq_or_lt_of_le hup with heq | hlt
      · rw [heq]
      · rw [← add_natCast_sub_eq_of_lt hlt]
        refine eq_of_not_adj_step hA j u (p.val - u.val) fun k hk1 hks ↦ ?_
        have hval : (u + (k : Fin n)).val = u.val + k := val_add_natCast_of_le hlt hks
        have hu_lt : u < u + (k : Fin n) := Fin.lt_def.mpr (by rw [hval]; omega)
        have hle_p : u + (k : Fin n) ≤ p :=
          Fin.le_def.mpr (by rw [hval]; have : u.val < p.val := hlt; omega)
        have hq_notC : u + (k : Fin n) ∉ C.carrier :=
          hno_C_between (u + (k : Fin n)) hu_lt (lt_of_le_of_lt hle_p hpw)
        exact ⟨fun heq ↦ hq_notC (heq ▸ hj), fun hadj ↦ hq_notC (hC.mem_carrier_of_adj hj hadj)⟩
    have hess_eq : ∀ j ∈ (cyclicGapDigraph A).essentialSet, j ∉ C.carrier → A j w = A j p :=
      fun j hj_ess hj_notC ↦ by
        rw [← add_natCast_sub_eq_of_lt hpw]
        refine eq_of_not_adj_step hA j p (w.val - p.val) fun k hk1 hks ↦ ?_
        have hval : (p + (k : Fin n)).val = p.val + k := val_add_natCast_of_le hpw hks
        have hp_lt : p < p + (k : Fin n) := Fin.lt_def.mpr (by rw [hval]; omega)
        have hle_w : p + (k : Fin n) ≤ w :=
          Fin.le_def.mpr (by rw [hval]; have : p.val < w.val := hpw; omega)
        have hjsink : ((cyclicGapDigraph A).toSCC j).IsSink :=
          (Digraph.isEssential_iff_isSink_toSCC _ j).mp hj_ess
        rcases eq_or_lt_of_le hle_w with hq_eq_w | hq_lt_w
        · rw [hq_eq_w]
          have hw_ne_j : w ≠ j := fun heq ↦ hj_notC (heq ▸ hwC)
          refine ⟨hw_ne_j, fun hadj ↦ hj_notC ?_⟩
          have hw_in : w ∈ ((cyclicGapDigraph A).toSCC j).carrier :=
            hjsink.mem_carrier_of_adj (Digraph.SCC.mem_carrier_self _ j) hadj
          have h_scc_eq : (cyclicGapDigraph A).toSCC j = C := by
            have hw1 : (cyclicGapDigraph A).toSCC w = (cyclicGapDigraph A).toSCC j := hw_in
            have hw2 : (cyclicGapDigraph A).toSCC w = C := hwC
            exact hw1.symm.trans hw2
          rw [Digraph.SCC.mem_carrier]
          exact h_scc_eq
        · have hq_not_ess : p + (k : Fin n) ∉ (cyclicGapDigraph A).essentialSet :=
            hno_ess_between (p + (k : Fin n)) hp_lt hq_lt_w
          exact ⟨fun heq ↦ hq_not_ess (heq ▸ hj_ess),
            fun hadj ↦ hq_not_ess (Digraph.mem_essentialSet_of_adj hj_ess hadj)⟩
    have hf_eq : ∀ (idx : Fin C.finset.card),
        f idx = ∑ j ∈ C.finset, A j (e idx) * x j := fun idx ↦ by
      simp only [f, mulVec, dotProduct, transpose_apply, submatrixOrder_apply, subvecOrder_apply]
      let emb : Fin C.finset.card ↪ Fin n := e.toEmbedding
      change (∑ b : Fin C.finset.card, A (emb b) (e idx) * x (emb b)) =
        ∑ j ∈ C.finset, A j (e idx) * x j
      rw [← Finset.sum_map (Finset.univ : Finset (Fin C.finset.card)) emb
          (fun j ↦ A j (e idx) * x j),
        show Finset.univ.map emb = C.finset from Finset.map_orderEmbOfFin_univ C.finset rfl]
    have hdiff_zero : f ⟨t, ht⟩ - f ⟨t + 1, ht1⟩ = 0 := by
      rw [hf_eq ⟨t, ht⟩, hf_eq ⟨t + 1, ht1⟩, ← Finset.sum_sub_distrib]
      change (∑ j ∈ C.finset, (A j u * x j - A j w * x j)) = 0
      have hC_sum : ∑ j ∈ C.finset, (A j u * x j - A j w * x j) =
          ∑ j ∈ C.finset, (A j p - A j w) * x j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hC_eq j (mem_carrier_iff_mem_finset.mpr hj), sub_mul]
      rw [hC_sum]
      have hfull : ∑ j ∈ C.finset, (A j p - A j w) * x j =
          ∑ j : Fin n, (A j p - A j w) * x j := by
        refine Finset.sum_subset (Finset.subset_univ C.finset) fun j _ hj ↦ ?_
        have hj_notC : j ∉ C.carrier := fun h ↦ hj (mem_carrier_iff_mem_finset.mp h)
        by_cases hj_ess : j ∈ (cyclicGapDigraph A).essentialSet
        · rw [hess_eq j hj_ess hj_notC, sub_self, zero_mul]
        · have hj_iness : j ∈ (cyclicGapDigraph A).inessentialSet := by
            rw [Digraph.mem_inessentialSet_iff, Digraph.isInessential_iff]
            exact hj_ess
          rw [eq_zero_of_mem_inessentialSet hA lam hx hj_iness, mul_zero]
      rw [hfull]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have hp_val : ∑ j : Fin n, A j p * x j = lam := by
        simpa [mulVec, dotProduct] using congrFun hx p
      have hw_val : ∑ j : Fin n, A j w * x j = lam := by
        simpa [mulVec, dotProduct] using congrFun hx w
      rw [hp_val, hw_val, sub_self]
    exact sub_eq_zero.mp hdiff_zero
  have hind : ∀ (m : ℕ) (hm : m < C.finset.card), f ⟨m, hm⟩ = f v₀ := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have hm' : m < C.finset.card := Nat.lt_of_succ_lt hm
      exact (hstep m hm).symm.trans (ih hm')
  exact hind i.val i.isLt

/-- Conversely, if `C` is a sink SCC of `cyclicGapDigraph A`, `x` is supported on `C.carrier`,
and `(submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ lam`, then
`Aᵀ *ᵥ x = fun _ ↦ lam`. -/
theorem transpose_mulVec_eq_const_of_submatrixOrder {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink)
    {lam : ℝ} {x : Fin n → ℝ}
    (hxC : (submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ lam)
    (hxOut : ∀ i ∉ C.carrier, x i = 0) : Aᵀ *ᵥ x = fun _ ↦ lam := by
  classical
  have hxOut_fin : ∀ i ∉ C.finset, x i = 0 := fun i hi ↦
    hxOut i (fun h ↦ hi (mem_carrier_iff_mem_finset.mp h))
  have hsub := transpose_mulVec_submatrixOrder_subvecOrder A C.finset hxOut_fin
  rw [hxC] at hsub
  have h_inC : ∀ k ∈ C.carrier, (Aᵀ *ᵥ x) k = lam := fun k hk ↦ by
    have hk_fin : k ∈ C.finset := mem_carrier_iff_mem_finset.mp hk
    have hk_range : k ∈ Set.range (C.finset.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hk_fin
    obtain ⟨a, ha⟩ := Set.mem_range.mp hk_range
    have hval := congrFun hsub a
    simpa [subvecOrder_apply, ha] using hval.symm
  ext i
  by_cases hi : i ∈ C.carrier
  · exact h_inC i hi
  · have : NeZero n := ⟨i.pos.ne'⟩
    obtain ⟨k, hk_fin, hk_min⟩ :=
      Finset.exists_min_image C.finset (fun k ↦ cyclicStepDist k i) C.finset_nonempty
    have hkC : k ∈ C.carrier := mem_carrier_iff_mem_finset.mpr hk_fin
    have hki : k ≠ i := fun heq ↦ hi (heq ▸ hkC)
    let s : ℕ := cyclicStepDist k i
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hz ↦ hki ((cyclicStepDist_eq_zero_iff k i).mp hz)
    have hs_lt : s < n := cyclicStepDist_lt k i
    have hnotC : ∀ t : ℕ, 1 ≤ t → t ≤ s → k + (t : Fin n) ∉ C.carrier := fun t ht1 hts hqC ↦ by
      have hq_fin : k + (t : Fin n) ∈ C.finset := mem_carrier_iff_mem_finset.mp hqC
      have hmin : s ≤ cyclicStepDist (k + (t : Fin n)) i := hk_min (k + (t : Fin n)) hq_fin
      rw [cyclicStepDist_add_natCast_right_eq k i hts] at hmin
      change s ≤ s - t at hmin
      omega
    have hA_eq : ∀ j ∈ C.carrier, A j i = A j k := fun j hj ↦ by
      rw [← add_cyclicStepDist_eq k i]
      refine eq_of_not_adj_step hA j k s fun t ht1 hts ↦ ?_
      have hq_notC := hnotC t ht1 hts
      exact ⟨fun heq ↦ hq_notC (heq ▸ hj), fun hadj ↦ hq_notC (hC.mem_carrier_of_adj hj hadj)⟩
    have hsum_i : (Aᵀ *ᵥ x) i = ∑ j ∈ C.finset, A j i * x j := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact (Finset.sum_subset (Finset.subset_univ C.finset) fun j _ hj ↦ by
        rw [hxOut_fin j hj, mul_zero]).symm
    have hsum_k : (Aᵀ *ᵥ x) k = ∑ j ∈ C.finset, A j k * x j := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact (Finset.sum_subset (Finset.subset_univ C.finset) fun j _ hj ↦ by
        rw [hxOut_fin j hj, mul_zero]).symm
    rw [hsum_i, Finset.sum_congr rfl fun j hj ↦ by
      rw [hA_eq j (mem_carrier_iff_mem_finset.mpr hj)]]
    rw [← hsum_k]
    exact h_inC k hkC

end SubSolutionAndClassSolution

/-! ### 4. Fundamental and null closed SCCs -/

section FundamentalAndNull

/-- A strongly connected component `C` of `cyclicGapDigraph A` is a **fundamental closed SCC** if
it is a sink component and the reduced system `(submatrixOrder A C.finset)ᵀ *ᵥ [x]_C = 1` admits
a solution `x` supported on `C.carrier`. -/
def IsFundamentalClosedSCC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) : Prop :=
  C.IsSink ∧ ∃ x : Fin n → ℝ,
    ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1) ∧
    ∀ i ∉ C.carrier, x i = 0

/-- Definitional expansion of `IsFundamentalClosedSCC`. -/
theorem isFundamentalClosedSCC_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) :
    IsFundamentalClosedSCC A C ↔
      C.IsSink ∧ ∃ x : Fin n → ℝ,
        ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1) ∧
        ∀ i ∉ C.carrier, x i = 0 := Iff.rfl

/-- Characterization of `IsFundamentalClosedSCC`. -/
@[grind =]
theorem isFundamentalClosedSCC_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} :
    IsFundamentalClosedSCC A C ↔
      C.IsSink ∧ ∃ x : Fin n → ℝ,
        ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1) ∧
        ∀ i ∉ C.carrier, x i = 0 := Iff.rfl

/-- A strongly connected component `C` of `cyclicGapDigraph A` is a **null closed SCC** if it is
a sink component that is not fundamental. -/
def IsNullClosedSCC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) : Prop :=
  C.IsSink ∧ ¬ IsFundamentalClosedSCC A C

/-- Definitional expansion of `IsNullClosedSCC`. -/
theorem isNullClosedSCC_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) :
    IsNullClosedSCC A C ↔ C.IsSink ∧ ¬ IsFundamentalClosedSCC A C := Iff.rfl

/-- Characterization of `IsNullClosedSCC`. -/
@[grind =]
theorem isNullClosedSCC_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} :
    IsNullClosedSCC A C ↔ C.IsSink ∧ ¬ IsFundamentalClosedSCC A C := Iff.rfl

/-- A vector `x : Fin n → ℝ` is a **fundamental solution** for `C` to `Aᵀ *ᵥ x = 1` if `C` is a
sink SCC, `(submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1`, and `x` vanishes
outside `C.carrier`. -/
def IsFundamentalSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) (x : Fin n → ℝ) : Prop :=
  C.IsSink ∧
    ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1) ∧
    ∀ i ∉ C.carrier, x i = 0

/-- Definitional expansion of `IsFundamentalSolution`. -/
theorem isFundamentalSolution_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) (x : Fin n → ℝ) :
    IsFundamentalSolution A C x ↔
      C.IsSink ∧
        ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1) ∧
        ∀ i ∉ C.carrier, x i = 0 := Iff.rfl

/-- Characterization of `IsFundamentalSolution`. -/
@[grind =]
theorem isFundamentalSolution_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ} :
    IsFundamentalSolution A C x ↔
      C.IsSink ∧
        ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder x C.finset = fun _ ↦ 1) ∧
        ∀ i ∉ C.carrier, x i = 0 := Iff.rfl

/-- A vector `y : Fin n → ℝ` is a **null vector** for `C` if `C` is a sink SCC,
`subvecOrder y C.finset ∈ ker (submatrixOrder A C.finset)ᵀ`, and `y` vanishes outside `C.carrier`.
-/
def IsNullVectorFor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) (y : Fin n → ℝ) : Prop :=
  C.IsSink ∧
    ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder y C.finset = 0) ∧
    ∀ i ∉ C.carrier, y i = 0

/-- Definitional expansion of `IsNullVectorFor`. -/
theorem isNullVectorFor_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : (cyclicGapDigraph A).SCC) (y : Fin n → ℝ) :
    IsNullVectorFor A C y ↔
      C.IsSink ∧
        ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder y C.finset = 0) ∧
        ∀ i ∉ C.carrier, y i = 0 := Iff.rfl

/-- Characterization of `IsNullVectorFor`. -/
@[grind =]
theorem isNullVectorFor_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {y : Fin n → ℝ} :
    IsNullVectorFor A C y ↔
      C.IsSink ∧
        ((submatrixOrder A C.finset)ᵀ *ᵥ subvecOrder y C.finset = 0) ∧
        ∀ i ∉ C.carrier, y i = 0 := Iff.rfl

/-- Every fundamental closed SCC is a sink SCC. -/
theorem IsFundamentalClosedSCC.isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} (hC : IsFundamentalClosedSCC A C) : C.IsSink := hC.1

/-- Every fundamental closed SCC admits a fundamental solution. -/
theorem IsFundamentalClosedSCC.exists_fundamentalSolution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} (hC : IsFundamentalClosedSCC A C) :
    ∃ x : Fin n → ℝ, IsFundamentalSolution A C x :=
  let ⟨x, hxC, hxOut⟩ := hC.2
  ⟨x, hC.1, hxC, hxOut⟩

/-- Every null closed SCC is a sink SCC. -/
theorem IsNullClosedSCC.isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} (hC : IsNullClosedSCC A C) : C.IsSink := hC.1

/-- A null closed SCC is not a fundamental closed SCC. -/
theorem IsNullClosedSCC.not_isFundamentalClosedSCC {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} (hC : IsNullClosedSCC A C) : ¬ IsFundamentalClosedSCC A C :=
  hC.2

/-- A fundamental solution for `C` witnesses that `C` is a sink SCC. -/
theorem IsFundamentalSolution.isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ} (hx : IsFundamentalSolution A C x) :
    C.IsSink := hx.1

/-- If `x` is a fundamental solution for `C`, then `C` is a fundamental closed SCC. -/
theorem IsFundamentalSolution.isFundamentalClosedSCC {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ} (hx : IsFundamentalSolution A C x) :
    IsFundamentalClosedSCC A C :=
  ⟨hx.1, x, hx.2.1, hx.2.2⟩

/-- Every fundamental solution `x` for `C` solves `Aᵀ *ᵥ x = fun _ ↦ 1` under `(C1)`. -/
theorem IsFundamentalSolution.transpose_mulVec_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ}
    (hx : IsFundamentalSolution A C x) : Aᵀ *ᵥ x = fun _ ↦ 1 :=
  transpose_mulVec_eq_const_of_submatrixOrder hA C hx.1 hx.2.1 hx.2.2

/-- A null vector for `C` witnesses that `C` is a sink SCC. -/
theorem IsNullVectorFor.isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {y : Fin n → ℝ} (hy : IsNullVectorFor A C y) :
    C.IsSink := hy.1

/-- Every null vector `y` for `C` lies in `ker Aᵀ` (`Aᵀ *ᵥ y = 0`) under `(C1)`. -/
theorem IsNullVectorFor.transpose_mulVec_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {C : (cyclicGapDigraph A).SCC} {y : Fin n → ℝ}
    (hy : IsNullVectorFor A C y) : Aᵀ *ᵥ y = 0 :=
  transpose_mulVec_eq_const_of_submatrixOrder hA C hy.1 hy.2.1 hy.2.2

/-- A closed SCC `C` is fundamental iff `(submatrixOrder A C.finset)ᵀ *ᵥ y = fun _ ↦ 1` has a
solution `y : Fin C.finset.card → ℝ`. -/
theorem isFundamentalClosedSCC_iff_exists_submatrix_mulVec {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : (cyclicGapDigraph A).SCC} :
    IsFundamentalClosedSCC A C ↔
      C.IsSink ∧ ∃ y : Fin C.finset.card → ℝ, (submatrixOrder A C.finset)ᵀ *ᵥ y = fun _ ↦ 1 := by
  constructor
  · rintro ⟨hC, x, hxC, _⟩
    exact ⟨hC, subvecOrder x C.finset, hxC⟩
  · rintro ⟨hC, y, hy⟩
    refine ⟨hC, extendByZero C.finset y, ?_, fun i hi ↦ ?_⟩
    · rwa [subvecOrder_extendByZero]
    · exact extendByZero_eq_zero_of_notMem C.finset y (by rwa [Digraph.SCC.mem_finset])

/-- For any null closed SCC `C`, the principal submatrix `submatrixOrder A C.finset` is singular.
-/
theorem IsNullClosedSCC.submatrixOrder_det_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} (hC : IsNullClosedSCC A C) :
    (submatrixOrder A C.finset).det = 0 := by
  by_contra hne
  have hdetT : ((submatrixOrder A C.finset)ᵀ).det ≠ 0 := by rwa [det_transpose]
  let y : Fin C.finset.card → ℝ := ((submatrixOrder A C.finset)ᵀ)⁻¹ *ᵥ (fun _ ↦ 1)
  have hy : (submatrixOrder A C.finset)ᵀ *ᵥ y = fun _ ↦ 1 := by
    simp [y, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetT)]
  exact hC.2 (isFundamentalClosedSCC_iff_exists_submatrix_mulVec.mpr ⟨hC.1, y, hy⟩)

/-- Every null closed SCC admits a nonzero null vector. -/
theorem IsNullClosedSCC.exists_ne_zero_nullVectorFor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} (hC : IsNullClosedSCC A C) :
    ∃ y : Fin n → ℝ, y ≠ 0 ∧ IsNullVectorFor A C y := by
  have hdetT : ((submatrixOrder A C.finset)ᵀ).det = 0 := by
    rw [det_transpose]; exact hC.submatrixOrder_det_eq_zero
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_mulVec_eq_zero_iff.mpr hdetT
  let y : Fin n → ℝ := extendByZero C.finset v
  refine ⟨y, ?_, hC.1, ?_, fun i hi ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
    refine Function.ne_iff.mpr ⟨C.finset.orderEmbOfFin rfl a, ?_⟩
    have hsub : y (C.finset.orderEmbOfFin rfl a) = v a := by
      rw [← subvecOrder_apply y C.finset a, subvecOrder_extendByZero]
    rw [hsub]
    exact ha
  · rwa [subvecOrder_extendByZero]
  · exact extendByZero_eq_zero_of_notMem C.finset v (by rwa [Digraph.SCC.mem_finset])

/-- A nonnegative fundamental solution for `C` is strictly positive throughout `C.carrier`. -/
theorem IsFundamentalSolution.forall_pos_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ}
    (hx : IsFundamentalSolution A C x) (hx0 : 0 ≤ x) : ∀ i ∈ C.carrier, 0 < x i := by
  have hsol := hx.transpose_mulVec_eq_one hA
  have hne : x ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀, _⟩ := C.carrier_nonempty
    have hval := congrFun hsol i₀
    rw [h0, mulVec_zero, Pi.zero_apply] at hval
    exact zero_ne_one hval
  obtain ⟨C', _, hC'_pos⟩ := exists_isSink_forall_pos_of_nonneg_ne_zero hA hsol hx0 hne
  obtain ⟨i₀, hi₀⟩ := C'.carrier_nonempty
  have hi₀_ne : x i₀ ≠ 0 := (hC'_pos i₀ hi₀).ne'
  have hi₀C : i₀ ∈ C.carrier := by
    by_contra hnot
    exact hi₀_ne (hx.2.2 i₀ hnot)
  have hCC' : C = C' := by
    have h1 : (cyclicGapDigraph A).toSCC i₀ = C := hi₀C
    have h2 : (cyclicGapDigraph A).toSCC i₀ = C' := hi₀
    exact h1.symm.trans h2
  rw [hCC']
  exact hC'_pos

/-- A nonpositive fundamental solution for `C` is strictly negative throughout `C.carrier`. -/
theorem IsFundamentalSolution.forall_neg_of_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ}
    (hx : IsFundamentalSolution A C x) (hx0 : x ≤ 0) : ∀ i ∈ C.carrier, x i < 0 := by
  have hsol : Aᵀ *ᵥ (-x) = fun _ ↦ (-1 : ℝ) := by
    rw [mulVec_neg, hx.transpose_mulVec_eq_one hA]
    rfl
  have hnx0 : 0 ≤ -x := fun i ↦ neg_nonneg.mpr (hx0 i)
  have hne : -x ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀, _⟩ := C.carrier_nonempty
    have hval := congrFun hsol i₀
    rw [h0, mulVec_zero, Pi.zero_apply] at hval
    linarith
  obtain ⟨C', _, hC'_pos⟩ := exists_isSink_forall_pos_of_nonneg_ne_zero hA hsol hnx0 hne
  obtain ⟨i₀, hi₀⟩ := C'.carrier_nonempty
  have hi₀_ne : x i₀ ≠ 0 := fun h0 ↦ by
    have hpos := hC'_pos i₀ hi₀
    rw [Pi.neg_apply, h0, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  have hi₀C : i₀ ∈ C.carrier := by
    by_contra hnot
    exact hi₀_ne (hx.2.2 i₀ hnot)
  have hCC' : C = C' := by
    have h1 : (cyclicGapDigraph A).toSCC i₀ = C := hi₀C
    have h2 : (cyclicGapDigraph A).toSCC i₀ = C' := hi₀
    exact h1.symm.trans h2
  rw [hCC']
  intro i hi
  exact neg_pos.mp (hC'_pos i hi)

end FundamentalAndNull

/-! ### 5. Decomposition of all solutions -/

section SolutionsDecomposition

/-- **Fundamental solution decomposition theorem**: suppose `A` satisfies `(C1)` and the closed
(sink) SCCs of `cyclicGapDigraph A` are partitioned via `e` into `k` fundamental closed SCCs (with
chosen signed fundamental solutions `x₀ i`) and `l` null closed SCCs. Then `Aᵀ *ᵥ x = fun _ ↦ lam`
if and only if `x` is a sum `(∑ i, α i • x₀ i) + ∑ j, y j` where `∑ i, α i = lam` and each `y j`
is a null vector for the `j`-th null closed SCC. -/
theorem transpose_mulVec_eq_const_iff_fundamental_add_null {n k l : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (e : Fin k ⊕ Fin l ≃ {C : (cyclicGapDigraph A).SCC // C.IsSink})
    (hNull : ∀ j : Fin l, IsNullClosedSCC A (e (Sum.inr j)).1)
    (x₀ : Fin k → Fin n → ℝ)
    (hx₀ : ∀ i : Fin k, IsFundamentalSolution A (e (Sum.inl i)).1 (x₀ i) ∧
      (x₀ i ≤ 0 ∨ 0 ≤ x₀ i))
    (lam : ℝ) (x : Fin n → ℝ) :
    Aᵀ *ᵥ x = (fun _ ↦ lam) ↔
      ∃ (α : Fin k → ℝ) (y : Fin l → Fin n → ℝ),
        (∑ i : Fin k, α i = lam) ∧
        (∀ j : Fin l, IsNullVectorFor A (e (Sum.inr j)).1 (y j)) ∧
        x = (∑ i : Fin k, α i • x₀ i) + ∑ j : Fin l, y j := by
  classical
  constructor
  · intro hx
    let Cf : Fin k → (cyclicGapDigraph A).SCC := fun i ↦ (e (Sum.inl i)).1
    let Cn : Fin l → (cyclicGapDigraph A).SCC := fun j ↦ (e (Sum.inr j)).1
    let yi : Fin k → Fin n → ℝ := fun i r ↦ if r ∈ (Cf i).carrier then x r else 0
    let y : Fin l → Fin n → ℝ := fun j r ↦ if r ∈ (Cn j).carrier then x r else 0
    have hx_decomp : x = (∑ i : Fin k, yi i) + ∑ j : Fin l, y j := by
      ext r
      simp only [Pi.add_apply, Finset.sum_apply]
      by_cases hr : r ∈ (cyclicGapDigraph A).inessentialSet
      · rw [eq_zero_of_mem_inessentialSet hA lam hx hr]
        have hCf_zero : ∀ i : Fin k, yi i r = 0 := fun i ↦ by
          have hr_not : r ∉ (Cf i).carrier := fun hmem ↦
            hr (Digraph.SCC.carrier_subset_essentialSet_of_isSink (e (Sum.inl i)).2 hmem)
          dsimp only [yi]
          split_ifs
          rfl
        have hCn_zero : ∀ j : Fin l, y j r = 0 := fun j ↦ by
          have hr_not : r ∉ (Cn j).carrier := fun hmem ↦
            hr (Digraph.SCC.carrier_subset_essentialSet_of_isSink (e (Sum.inr j)).2 hmem)
          dsimp only [y]
          split_ifs
          rfl
        simp [hCf_zero, hCn_zero]
      · have hr_ess : r ∈ (cyclicGapDigraph A).essentialSet := by
          by_contra hnot
          exact hr hnot
        let S : {C : (cyclicGapDigraph A).SCC // C.IsSink} :=
          ⟨(cyclicGapDigraph A).toSCC r, (Digraph.isEssential_iff_isSink_toSCC _ r).mp hr_ess⟩
        have hmem_iff : ∀ q : Fin k ⊕ Fin l, r ∈ (e q).1.carrier ↔ q = e.symm S := fun q ↦ by
          rw [Digraph.SCC.mem_carrier]
          constructor
          · intro hq
            apply e.injective
            rw [e.apply_symm_apply]
            exact Subtype.ext hq.symm
          · intro hq
            rw [hq, e.apply_symm_apply]
        cases hp : e.symm S with
        | inl i₀ =>
          have h1 : (∑ i : Fin k, yi i r) = x r := by
            rw [Finset.sum_eq_single i₀]
            · have hr_mem : r ∈ (Cf i₀).carrier := (hmem_iff (Sum.inl i₀)).mpr hp.symm
              dsimp only [yi]
              split_ifs
              rfl
            · intro i _ hne
              have hnot : r ∉ (Cf i).carrier := by
                rw [show Cf i = (e (Sum.inl i)).1 from rfl, hmem_iff (Sum.inl i), hp]
                intro heq; exact hne (Sum.inl.inj heq)
              dsimp only [yi]
              split_ifs
              rfl
            · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
          have h2 : (∑ j : Fin l, y j r) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : r ∉ (Cn j).carrier := by
              rw [show Cn j = (e (Sum.inr j)).1 from rfl, hmem_iff (Sum.inr j), hp]
              intro heq; cases heq
            dsimp only [y]
            split_ifs
            rfl
          rw [h1, h2, add_zero]
        | inr j₀ =>
          have h1 : (∑ i : Fin k, yi i r) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hnot : r ∉ (Cf i).carrier := by
              rw [show Cf i = (e (Sum.inl i)).1 from rfl, hmem_iff (Sum.inl i), hp]
              intro heq; cases heq
            dsimp only [yi]
            split_ifs
            rfl
          have h2 : (∑ j : Fin l, y j r) = x r := by
            rw [Finset.sum_eq_single j₀]
            · have hr_mem : r ∈ (Cn j₀).carrier := (hmem_iff (Sum.inr j₀)).mpr hp.symm
              dsimp only [y]
              split_ifs
              rfl
            · intro j _ hne
              have hnot : r ∉ (Cn j).carrier := by
                rw [show Cn j = (e (Sum.inr j)).1 from rfl, hmem_iff (Sum.inr j), hp]
                intro heq; exact hne (Sum.inr.inj heq)
              dsimp only [y]
              split_ifs
              rfl
            · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
          rw [h1, h2, zero_add]
    have hy_null : ∀ j : Fin l, IsNullVectorFor A (Cn j) (y j) := fun j ↦ by
      have hy_sub : subvecOrder (y j) (Cn j).finset = subvecOrder x (Cn j).finset := by
        ext a
        have ha : (Cn j).finset.orderEmbOfFin rfl a ∈ (Cn j).carrier :=
          mem_carrier_iff_mem_finset.mpr (Finset.orderEmbOfFin_mem (Cn j).finset rfl a)
        rw [subvecOrder_apply, subvecOrder_apply]
        dsimp only [y]
        split_ifs
        rfl
      obtain ⟨mu, hmu⟩ := submatrixOrder_transpose_mulVec_const_of_isSink hA (Cn j) (hNull j).1 hx
      have hmu0 : mu = 0 := by
        by_contra hne
        have hfund : IsFundamentalClosedSCC A (Cn j) := by
          refine isFundamentalClosedSCC_iff_exists_submatrix_mulVec.mpr ⟨(hNull j).1, ?_⟩
          refine ⟨mu⁻¹ • subvecOrder x (Cn j).finset, ?_⟩
          rw [mulVec_smul, hmu]
          ext a
          simp [hne]
        exact (hNull j).2 hfund
      refine ⟨(hNull j).1, ?_, fun r hr ↦ by dsimp only [y]; split_ifs; rfl⟩
      rw [hy_sub, hmu, hmu0]
      rfl
    let α : Fin k → ℝ := fun i ↦
      if x₀ i ≤ 0 then
        (Cf i).finset.sup' (Cf i).finset_nonempty fun r ↦ yi i r / x₀ i r
      else
        (Cf i).finset.inf' (Cf i).finset_nonempty fun r ↦ yi i r / x₀ i r
    have hdiff_nonneg : ∀ (i : Fin k) (r : Fin n), 0 ≤ yi i r - α i * x₀ i r := fun i r ↦ by
      by_cases hr : r ∈ (Cf i).carrier
      · have hr_fin : r ∈ (Cf i).finset := mem_carrier_iff_mem_finset.mp hr
        by_cases hle : x₀ i ≤ 0
        · have hx_neg : x₀ i r < 0 := (hx₀ i).1.forall_neg_of_nonpos hA hle r hr
          have hα_ge : yi i r / x₀ i r ≤ α i := by
            simp only [α, hle, ↓reduceIte]
            exact Finset.le_sup' (fun r' ↦ yi i r' / x₀ i r') hr_fin
          have hmul : α i * x₀ i r ≤ yi i r := (div_le_iff_of_neg hx_neg).mp hα_ge
          linarith
        · have hge : 0 ≤ x₀ i := (hx₀ i).2.resolve_left hle
          have hx_pos : 0 < x₀ i r := (hx₀ i).1.forall_pos_of_nonneg hA hge r hr
          have hα_le : α i ≤ yi i r / x₀ i r := by
            simp only [α, hle, ↓reduceIte]
            exact Finset.inf'_le (fun r' ↦ yi i r' / x₀ i r') hr_fin
          have hmul : α i * x₀ i r ≤ yi i r := (le_div_iff₀ hx_pos).mp hα_le
          linarith
      · have hyi0 : yi i r = 0 := by dsimp only [yi]; split_ifs; rfl
        have hx₀0 : x₀ i r = 0 := (hx₀ i).1.2.2 r hr
        rw [hyi0, hx₀0, mul_zero, sub_self]
    have hdiff_attains : ∀ i : Fin k, ∃ r₀ ∈ (Cf i).carrier, yi i r₀ - α i * x₀ i r₀ = 0 :=
      fun i ↦ by
        by_cases hle : x₀ i ≤ 0
        · obtain ⟨r₀, hr₀_fin, hr₀_eq⟩ :=
            Finset.exists_mem_eq_sup' (Cf i).finset_nonempty (fun r ↦ yi i r / x₀ i r)
          have hr₀ : r₀ ∈ (Cf i).carrier := mem_carrier_iff_mem_finset.mpr hr₀_fin
          have hx_ne : x₀ i r₀ ≠ 0 := ((hx₀ i).1.forall_neg_of_nonpos hA hle r₀ hr₀).ne
          have hα_eq : α i = yi i r₀ / x₀ i r₀ := by
            simp only [α, hle, ↓reduceIte]
            exact hr₀_eq
          refine ⟨r₀, hr₀, ?_⟩
          rw [hα_eq, div_mul_cancel₀ _ hx_ne, sub_self]
        · have hge : 0 ≤ x₀ i := (hx₀ i).2.resolve_left hle
          obtain ⟨r₀, hr₀_fin, hr₀_eq⟩ :=
            Finset.exists_mem_eq_inf' (Cf i).finset_nonempty (fun r ↦ yi i r / x₀ i r)
          have hr₀ : r₀ ∈ (Cf i).carrier := mem_carrier_iff_mem_finset.mpr hr₀_fin
          have hx_ne : x₀ i r₀ ≠ 0 := ((hx₀ i).1.forall_pos_of_nonneg hA hge r₀ hr₀).ne'
          have hα_eq : α i = yi i r₀ / x₀ i r₀ := by
            simp only [α, hle, ↓reduceIte]
            exact hr₀_eq
          refine ⟨r₀, hr₀, ?_⟩
          rw [hα_eq, div_mul_cancel₀ _ hx_ne, sub_self]
    let z : Fin n → ℝ := ∑ i : Fin k, (yi i - α i • x₀ i)
    have hz0 : 0 ≤ z := fun r ↦ by
      simp only [z, Pi.zero_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i _ ↦ hdiff_nonneg i r
    have hAz : Aᵀ *ᵥ z = fun _ ↦ (lam - ∑ i : Fin k, α i) := by
      have h_yi_sum : Aᵀ *ᵥ (∑ i : Fin k, yi i) = fun _ ↦ lam := by
        have hy_sum_zero : ∑ j : Fin l, Aᵀ *ᵥ y j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ (hy_null j).transpose_mulVec_eq_zero hA
        have hx_split : ∑ i : Fin k, yi i = x - ∑ j : Fin l, y j :=
          eq_sub_of_add_eq hx_decomp.symm
        rw [hx_split, mulVec_sub, hx, mulVec_sum, hy_sum_zero, sub_zero]
      have h_x₀_sum : Aᵀ *ᵥ (∑ i : Fin k, α i • x₀ i) = fun _ ↦ ∑ i : Fin k, α i := by
        rw [mulVec_sum]
        ext r
        simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : (Aᵀ *ᵥ x₀ i) r = 1 := congrFun ((hx₀ i).1.transpose_mulVec_eq_one hA) r
        rw [h1, mul_one]
      have hz_eq : z = (∑ i : Fin k, yi i) - ∑ i : Fin k, α i • x₀ i := by
        simp only [z, Finset.sum_sub_distrib]
      rw [hz_eq, mulVec_sub, h_yi_sum, h_x₀_sum]
      rfl
    have hz_eq_zero : z = 0 := by
      by_contra hzne
      obtain ⟨C, hCsink, hCpos⟩ := exists_isSink_forall_pos_of_nonneg_ne_zero hA hAz hz0 hzne
      cases hp : e.symm ⟨C, hCsink⟩ with
      | inl i₀ =>
        have hC_eq : Cf i₀ = C := by
          have := congrArg (fun u ↦ (e u).1) hp
          simpa [Cf] using this.symm
        obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hdiff_attains i₀
        have hr₀_C : r₀ ∈ C.carrier := hC_eq ▸ hr₀_mem
        have hz_r₀ : z r₀ = 0 := by
          simp only [z, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hii₀ : i = i₀
          · subst hii₀; exact hr₀_eq
          · have hne_scc : Cf i ≠ Cf i₀ := fun heq ↦ by
              have hsub : e (Sum.inl i) = e (Sum.inl i₀) := Subtype.ext heq
              exact hii₀ (Sum.inl.inj (e.injective hsub))
            have hr₀_not : r₀ ∉ (Cf i).carrier := fun hmem ↦
              Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne_scc) hmem hr₀_mem
            have hyi0 : yi i r₀ = 0 := by dsimp only [yi]; split_ifs; rfl
            have hx₀0 : x₀ i r₀ = 0 := (hx₀ i).1.2.2 r₀ hr₀_not
            rw [hyi0, hx₀0, mul_zero, sub_self]
        exact (hCpos r₀ hr₀_C).ne' hz_r₀
      | inr j₀ =>
        have hC_eq : Cn j₀ = C := by
          have := congrArg (fun u ↦ (e u).1) hp
          simpa [Cn] using this.symm
        obtain ⟨r₀, hr₀_C⟩ := C.carrier_nonempty
        have hz_r₀ : z r₀ = 0 := by
          simp only [z, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne_scc : Cf i ≠ C := fun heq ↦ by
            have hsub : e (Sum.inl i) = e (Sum.inr j₀) := Subtype.ext (heq.trans hC_eq.symm)
            cases e.injective hsub
          have hr₀_not : r₀ ∉ (Cf i).carrier := fun hmem ↦
            Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne_scc) hmem hr₀_C
          have hyi0 : yi i r₀ = 0 := by dsimp only [yi]; split_ifs; rfl
          have hx₀0 : x₀ i r₀ = 0 := (hx₀ i).1.2.2 r₀ hr₀_not
          rw [hyi0, hx₀0, mul_zero, sub_self]
        exact (hCpos r₀ hr₀_C).ne' hz_r₀
    have hsum_α : ∑ i : Fin k, α i = lam := by
      have h0 : Aᵀ *ᵥ z = 0 := by rw [hz_eq_zero, mulVec_zero]
      have hval := congrFun (hAz.symm.trans h0) (0 : Fin n)
      rw [Pi.zero_apply] at hval
      linarith
    have hx_eq : x = (∑ i : Fin k, α i • x₀ i) + ∑ j : Fin l, y j := by
      have hz_sub : (∑ i : Fin k, yi i) - ∑ i : Fin k, α i • x₀ i = 0 := by
        simpa [z, Finset.sum_sub_distrib] using hz_eq_zero
      rw [hx_decomp, sub_eq_zero.mp hz_sub]
    exact ⟨α, y, hsum_α, hy_null, hx_eq⟩
  · rintro ⟨α, y, hsum, hy, rfl⟩
    rw [mulVec_add, mulVec_sum, mulVec_sum]
    ext r
    simp only [Pi.add_apply, Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ i : Fin k, α i * (Aᵀ *ᵥ x₀ i) r) = ∑ i : Fin k, α i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun ((hx₀ i).1.transpose_mulVec_eq_one hA) r, mul_one]
    have h2 : (∑ j : Fin l, (Aᵀ *ᵥ y j) r) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(hy j).transpose_mulVec_eq_zero hA, Pi.zero_apply]
    rw [h1, h2, add_zero, hsum]

/-- If every closed (sink) SCC of `cyclicGapDigraph A` is null under `(C1)` and `lam ≠ 0`, then
`Aᵀ *ᵥ x = fun _ ↦ lam` has no solution. -/
theorem not_exists_transpose_mulVec_eq_const_of_forall_null {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAllNull : ∀ C : (cyclicGapDigraph A).SCC, C.IsSink → IsNullClosedSCC A C)
    {lam : ℝ} (hlam : lam ≠ 0) : ¬ ∃ x : Fin n → ℝ, Aᵀ *ᵥ x = fun _ ↦ lam := by
  classical
  rintro ⟨x, hx⟩
  let _ : Fintype (cyclicGapDigraph A).SCC := Fintype.ofFinite _
  let l : ℕ := Fintype.card {C : (cyclicGapDigraph A).SCC // C.IsSink}
  let e : Fin 0 ⊕ Fin l ≃ {C : (cyclicGapDigraph A).SCC // C.IsSink} :=
    (Equiv.emptySum (Fin 0) (Fin l)).trans
      (Fintype.equivFin {C : (cyclicGapDigraph A).SCC // C.IsSink}).symm
  have hNull : ∀ j : Fin l, IsNullClosedSCC A (e (Sum.inr j)).1 := fun j ↦
    hAllNull _ (e (Sum.inr j)).2
  let x₀ : Fin 0 → Fin n → ℝ := Fin.elim0
  have hx₀ : ∀ i : Fin 0, IsFundamentalSolution A (e (Sum.inl i)).1 (x₀ i) ∧
      (x₀ i ≤ 0 ∨ 0 ≤ x₀ i) := fun i ↦ Fin.elim0 i
  obtain ⟨α, _, hsum, _, _⟩ :=
    (transpose_mulVec_eq_const_iff_fundamental_add_null hA e hNull x₀ hx₀ lam x).mp hx
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact hlam hsum.symm

end SolutionsDecomposition

end Papers.arxiv_2212_01788
