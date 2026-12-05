module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", lipics-ccc-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_38.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Properties of Relative Rank and Full Rank of Nisan–Wigderson Polynomials

This module proves Claims 7 and 8 of Kush and Saraf (LIPIcs CCC 2022) under standard Lean axioms:
imbalance bound, sub-additivity, multiplicativity under disjoint set-multilinear products, and
exact evaluation of the relative rank of the Nisan–Wigderson polynomials `NW_{n, d}` for balanced
and odd-degree symmetric words.
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

private theorem relrk_eq {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) :
    relrk w f = ((partialDerivMatrix w f).rank : ℝ) / (2 : ℝ) ^ (wordAbsSum w / 2) :=
  rfl

private theorem wordAbsSum_eq {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) :
    wordAbsSum w = ∑ i : S, |w.val i| :=
  rfl

private theorem restrictWord_val_eq {n d : ℕ} {S T : Finset (Fin d)} (w : WordSpec n S)
    (hT : T ⊆ S) (i : T) : (restrictWord w hT).val i = w.val ⟨i.1, hT i.2⟩ :=
  rfl

private theorem combineMon_eq {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S)
    (m₁ : PosMon w) (m₂ : NegMon w) :
    combineMon w m₁ m₂ =
      smMonomial S fun i : S =>
        if h : 0 < w.val i then
          (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
        else
          (m₂ ⟨i, (mem_negIdx_iff w i).mpr (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1 :=
  rfl

private theorem signSum_eq {d : ℕ} (σ : Fin d → Bool) (T : Finset (Fin d)) :
    signSum σ T = ∑ j ∈ T, signVal (σ j) :=
  rfl

private theorem nwPoly_eq {F K : Type*} [CommSemiring F] [Field K] {n d : ℕ}
    (e : Fin n ≃ K) (hd : d ≤ n) :
    nwPoly (F := F) e hd =
      ∑ c : Fin ((d + 1) / 2) → Fin n,
        ∏ j : Fin d,
          MvPolynomial.X
            (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j) :=
  rfl

section MatrixRankHelpers

private theorem rank_le_card_rows {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    (M : Matrix α β F) : M.rank ≤ Fintype.card α := by
  calc
    M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank F (α → F) := Submodule.finrank_le _
    _ = Fintype.card α := by simp

private theorem rank_le_card_cols {F α β : Type*} [Field F] [Fintype β]
    (M : Matrix α β F) : M.rank ≤ Fintype.card β := by
  calc
    M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank F (β → F) := LinearMap.finrank_range_le _
    _ = Fintype.card β := by simp

private theorem rank_smul_le_rank {F α β : Type*} [Field F] [Fintype β]
    (c : F) (M : Matrix α β F) : (c • M).rank ≤ M.rank := by
  refine Submodule.finrank_mono ?_
  rintro y ⟨x, rfl⟩
  refine ⟨c • x, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

private theorem rank_add_le_rank {F α β : Type*} [Field F] [Fintype β]
    (A B : Matrix α β F) : (A + B).rank ≤ A.rank + B.rank := by
  let U : Submodule F (α → F) := LinearMap.range A.mulVecLin
  let V : Submodule F (α → F) := LinearMap.range B.mulVecLin
  have hsub : LinearMap.range (A + B).mulVecLin ≤ U ⊔ V := by
    rintro y ⟨x, rfl⟩
    have hmul : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    rw [hmul]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup : Module.finrank F ↥(U ⊔ V) ≤ A.rank + B.rank := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    change Module.finrank F ↥(U ⊔ V) + Module.finrank F ↥(U ⊓ V) = A.rank + B.rank at h
    omega
  exact (Submodule.finrank_mono hsub).trans hsup

private theorem rank_reindex_eq {F α β α' β' : Type*} [Field F]
    [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β F) :
    (M.reindex e₁ e₂).rank = M.rank := by
  classical
  let eL : (α → F) ≃ₗ[F] (α' → F) := LinearEquiv.funCongrLeft F F e₁.symm
  let eR : (β → F) ≃ₗ[F] (β' → F) := LinearEquiv.funCongrLeft F F e₂.symm
  have hcomp : (M.reindex e₁ e₂).mulVecLin.comp eR.toLinearMap =
      eL.toLinearMap.comp M.mulVecLin := by
    ext v i'
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, eL, eR,
      LinearEquiv.funCongrLeft_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₂.symm _ _ fun j' => rfl
  have hrange : LinearMap.range (M.reindex e₁ e₂).mulVecLin =
      (LinearMap.range M.mulVecLin).map eL.toLinearMap := by
    rw [← LinearMap.range_comp]
    rw [← hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eR)]
  change Module.finrank F (LinearMap.range (M.reindex e₁ e₂).mulVecLin) =
    Module.finrank F (LinearMap.range M.mulVecLin)
  rw [hrange]
  exact LinearEquiv.finrank_map_eq eL _

private theorem linearIndependent_prodMul {F α₁ α₂ ι₁ ι₂ : Type*} [Field F]
    [Finite ι₁] [Finite ι₂]
    (u : ι₁ → α₁ → F) (w : ι₂ → α₂ → F)
    (hu : LinearIndependent F u) (hw : LinearIndependent F w) :
    LinearIndependent F (fun (rs : ι₁ × ι₂) (p : α₁ × α₂) => u rs.1 p.1 * w rs.2 p.2) := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hstep1 : ∀ (i₁ : α₁) (s : ι₂), (∑ r : ι₁, c (r, s) * u r i₁) = 0 := by
    intro i₁
    refine Fintype.linearIndependent_iff.mp hw
      (fun s => ∑ r : ι₁, c (r, s) * u r i₁) ?_
    ext i₂
    have hci := congrFun hc (i₁, i₂)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type] at hci ⊢
    rw [Finset.sum_comm] at hci
    simpa [Finset.sum_mul, mul_assoc] using hci
  intro ⟨r, s⟩
  refine Fintype.linearIndependent_iff.mp hu (fun r' => c (r', s)) ?_ r
  ext i₁
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hstep1 i₁ s

private theorem rank_prodMul_eq {F α₁ β₁ α₂ β₂ : Type*} [Field F]
    [Fintype β₁] [Fintype β₂]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) :
    (Matrix.of fun (p : α₁ × α₂) (q : β₁ × β₂) => A p.1 q.1 * B p.2 q.2).rank =
      A.rank * B.rank := by
  classical
  let K : Matrix (α₁ × α₂) (β₁ × β₂) F :=
    Matrix.of fun p q => A p.1 q.1 * B p.2 q.2
  let bA := Module.finBasis F (LinearMap.range A.mulVecLin)
  let bB := Module.finBasis F (LinearMap.range B.mulVecLin)
  let v : Fin A.rank × Fin B.rank → (α₁ × α₂ → F) :=
    fun rs p => (bA rs.1 : α₁ → F) p.1 * (bB rs.2 : α₂ → F) p.2
  have hv_li : LinearIndependent F v :=
    linearIndependent_prodMul
      (fun r => (bA r : α₁ → F)) (fun s => (bB s : α₂ → F))
      (bA.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))
      (bB.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))
  have hspan_dim : Module.finrank F (Submodule.span F (Set.range v)) = A.rank * B.rank := by
    rw [finrank_span_eq_card hv_li]
    simp
  have hle : K.rank ≤ A.rank * B.rank := by
    have hsub : LinearMap.range K.mulVecLin ≤ Submodule.span F (Set.range v) := by
      rintro y ⟨w, rfl⟩
      have hw : w = ∑ q : β₁ × β₂, w q • Pi.single q (1 : F) := by
        ext q
        simp [Pi.single_apply]
      have hlin : K.mulVecLin w = ∑ q : β₁ × β₂, w q • K.mulVecLin (Pi.single q (1 : F)) := by
        conv_lhs => rw [hw]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => map_smul _ _ _
      rw [hlin]
      refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
      let xA : LinearMap.range A.mulVecLin := ⟨A.mulVecLin (Pi.single q.1 1), ⟨_, rfl⟩⟩
      let xB : LinearMap.range B.mulVecLin := ⟨B.mulVecLin (Pi.single q.2 1), ⟨_, rfl⟩⟩
      have hreprA : ∑ r : Fin A.rank, bA.repr xA r • (bA r : α₁ → F) = xA.1 := by
        have h := congrArg (Submodule.subtype (LinearMap.range A.mulVecLin)) (bA.sum_repr xA)
        simp only [map_sum, map_smul, Submodule.coe_subtype] at h
        exact h
      have hreprB : ∑ s : Fin B.rank, bB.repr xB s • (bB s : α₂ → F) = xB.1 := by
        have h := congrArg (Submodule.subtype (LinearMap.range B.mulVecLin)) (bB.sum_repr xB)
        simp only [map_sum, map_smul, Submodule.coe_subtype] at h
        exact h
      have hcol : K.mulVecLin (Pi.single q (1 : F)) =
          ∑ rs : Fin A.rank × Fin B.rank, (bA.repr xA rs.1 * bB.repr xB rs.2) • v rs := by
        ext ⟨i₁, i₂⟩
        have hA1 : A i₁ q.1 = xA.1 i₁ := by
          simp [xA, Matrix.mulVec, dotProduct, Pi.single_apply]
        have hB1 : B i₂ q.2 = xB.1 i₂ := by
          simp [xB, Matrix.mulVec, dotProduct, Pi.single_apply]
        have hLHS : K.mulVecLin (Pi.single q (1 : F)) (i₁, i₂) = A i₁ q.1 * B i₂ q.2 := by
          simp [K, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hLHS, hA1, hB1, ← hreprA, ← hreprB]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hcol]
      exact Submodule.sum_mem _ fun rs _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨rs, rfl⟩)
    have : Module.Finite F (Submodule.span F (Set.range v)) :=
      Module.Finite.span_of_finite F (Set.finite_range v)
    calc
      K.rank = Module.finrank F (LinearMap.range K.mulVecLin) := rfl
      _ ≤ Module.finrank F (Submodule.span F (Set.range v)) := Submodule.finrank_mono hsub
      _ = A.rank * B.rank := hspan_dim
  have hge : A.rank * B.rank ≤ K.rank := by
    have hpreA : ∀ r : Fin A.rank, ∃ u : β₁ → F, A.mulVecLin u = (bA r : α₁ → F) :=
      fun r => (bA r).2
    have hpreB : ∀ s : Fin B.rank, ∃ w : β₂ → F, B.mulVecLin w = (bB s : α₂ → F) :=
      fun s => (bB s).2
    choose u hu using hpreA
    choose w hw using hpreB
    have hsub : Submodule.span F (Set.range v) ≤ LinearMap.range K.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨r, s⟩, rfl⟩
      refine ⟨fun q => u r q.1 * w s q.2, ?_⟩
      ext ⟨i₁, i₂⟩
      change (∑ q : β₁ × β₂, A i₁ q.1 * B i₂ q.2 * (u r q.1 * w s q.2)) =
        (bA r : α₁ → F) i₁ * (bB s : α₂ → F) i₂
      rw [← hu r, ← hw s]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => by ring
    calc
      A.rank * B.rank = Module.finrank F (Submodule.span F (Set.range v)) := hspan_dim.symm
      _ ≤ Module.finrank F (LinearMap.range K.mulVecLin) := Submodule.finrank_mono hsub
      _ = K.rank := rfl
  exact le_antisymm hle hge

private theorem rank_indicator_surjective {F α β : Type*} [Field F] [Fintype β]
    [DecidableEq β] (ψ : α → β) (hψ : Function.Surjective ψ) :
    (Matrix.of fun a b => if ψ a = b then (1 : F) else 0).rank = Fintype.card β := by
  let M : Matrix α β F := Matrix.of fun a b => if ψ a = b then (1 : F) else 0
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    ext b
    obtain ⟨a, ha⟩ := hψ b
    have h0 : M.mulVecLin v a = 0 := congrFun (LinearMap.mem_ker.mp hv) a
    simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ha,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  change Module.finrank F (LinearMap.range M.mulVecLin) = Fintype.card β
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

end MatrixRankHelpers

section BasicAndImbalance

/-- Relative rank is always non-negative. -/
theorem relrk_nonneg {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) :
    0 ≤ relrk w f := by
  rw [relrk_eq]
  positivity

/-- The zero polynomial has relative rank `0`. -/
theorem relrk_zero {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) :
    relrk w (0 : MvPolynomial (Fin n × Fin d) F) = 0 := by
  have hM : partialDerivMatrix w (0 : MvPolynomial (Fin n × Fin d) F) = 0 := by
    ext m₁ m₂
    simp [partialDerivMatrix_apply]
  rw [relrk_eq]
  rw [hM, Matrix.rank_zero]
  simp

/-- Scalar multiplication cannot increase relative rank. -/
theorem relrk_smul_le {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (c : F) (f : MvPolynomial (Fin n × Fin d) F) :
    relrk w (c • f) ≤ relrk w f := by
  have hM : partialDerivMatrix w (c • f) = c • partialDerivMatrix w f := by
    ext m₁ m₂
    simp [partialDerivMatrix_apply]
  rw [relrk_eq, relrk_eq, hM]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast rank_smul_le_rank c (partialDerivMatrix w f)

/-- Claim 7(1) (Imbalance): for any word `w` on `S` and polynomial `f`,
`relrk_w(f) ≤ 2^{-|w_S| / 2}`. -/
theorem relrk_le_imbalance {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) :
    relrk w f ≤ (2 : ℝ) ^ (-|wordSum w| / 2) := by
  have hpos_sum : (∑ i ∈ posIdx w, |w.val i|) = ∑ i ∈ posIdx w, w.val i :=
    Finset.sum_congr rfl fun i hi => abs_of_pos ((mem_posIdx_iff w i).mp hi)
  have hneg_sum : (∑ i ∈ negIdx w, |w.val i|) = -(∑ i ∈ negIdx w, w.val i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_neg ((mem_negIdx_iff w i).mp hi)
  have htot_abs :
      (∑ i ∈ posIdx w, |w.val i|) + (∑ i ∈ negIdx w, |w.val i|) = wordAbsSum w := by
    rw [← Finset.sum_union (disjoint_posIdx_negIdx w), posIdx_union_negIdx]
    rfl
  have htot_val :
      (∑ i ∈ posIdx w, w.val i) + (∑ i ∈ negIdx w, w.val i) = wordSum w := by
    rw [← Finset.sum_union (disjoint_posIdx_negIdx w), posIdx_union_negIdx]
    rfl
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hrow : relrk w f ≤ (2 : ℝ) ^ (wordSum w / 2) := by
    rw [relrk_eq]
    have hr : ((partialDerivMatrix w f).rank : ℝ) ≤ (Fintype.card (PosMon w) : ℝ) := by
      exact_mod_cast rank_le_card_rows (partialDerivMatrix w f)
    calc
      ((partialDerivMatrix w f).rank : ℝ) / (2 : ℝ) ^ (wordAbsSum w / 2)
          ≤ (Fintype.card (PosMon w) : ℝ) / (2 : ℝ) ^ (wordAbsSum w / 2) :=
              div_le_div_of_nonneg_right hr (by positivity)
      _ = (2 : ℝ) ^ ((∑ i ∈ posIdx w, |w.val i|) - wordAbsSum w / 2) := by
              rw [card_posMon, ← Real.rpow_sub h2pos]
      _ = (2 : ℝ) ^ (wordSum w / 2) := by
              congr 1
              linarith
  have hcol : relrk w f ≤ (2 : ℝ) ^ (-wordSum w / 2) := by
    rw [relrk_eq]
    have hr : ((partialDerivMatrix w f).rank : ℝ) ≤ (Fintype.card (NegMon w) : ℝ) := by
      exact_mod_cast rank_le_card_cols (partialDerivMatrix w f)
    calc
      ((partialDerivMatrix w f).rank : ℝ) / (2 : ℝ) ^ (wordAbsSum w / 2)
          ≤ (Fintype.card (NegMon w) : ℝ) / (2 : ℝ) ^ (wordAbsSum w / 2) :=
              div_le_div_of_nonneg_right hr (by positivity)
      _ = (2 : ℝ) ^ ((∑ i ∈ negIdx w, |w.val i|) - wordAbsSum w / 2) := by
              rw [card_negMon, ← Real.rpow_sub h2pos]
      _ = (2 : ℝ) ^ (-wordSum w / 2) := by
              congr 1
              linarith
  rcases le_total 0 (wordSum w) with h | h
  · rw [abs_of_nonneg h]
    exact hcol
  · rw [abs_of_nonpos h, neg_neg]
    exact hrow

/-- Relative rank is always at most `1`. -/
theorem relrk_le_one {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) :
    relrk w f ≤ 1 := by
  calc
    relrk w f ≤ (2 : ℝ) ^ (-|wordSum w| / 2) := relrk_le_imbalance w f
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have habs : 0 ≤ |wordSum w| := abs_nonneg _
      linarith
    _ = 1 := by simp

end BasicAndImbalance

section SubAdditivity

/-- Claim 7(2) (Sub-additivity): `relrk_w(f + g) ≤ relrk_w(f) + relrk_w(g)`. -/
theorem relrk_add_le {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f g : MvPolynomial (Fin n × Fin d) F) :
    relrk w (f + g) ≤ relrk w f + relrk w g := by
  have hM : partialDerivMatrix w (f + g) = partialDerivMatrix w f + partialDerivMatrix w g := by
    ext m₁ m₂
    simp [partialDerivMatrix_apply]
  rw [relrk_eq, relrk_eq, relrk_eq, hM, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast rank_add_le_rank (partialDerivMatrix w f) (partialDerivMatrix w g)

/-- Sub-additivity of relative rank over finite sums. -/
theorem relrk_sum_le {F ι : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (I : Finset ι) (f : ι → MvPolynomial (Fin n × Fin d) F) :
    relrk w (∑ i ∈ I, f i) ≤ ∑ i ∈ I, relrk w (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [relrk_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (relrk_add_le w (f a) (∑ i ∈ s, f i)).trans (by linarith)

end SubAdditivity

section Multiplicativity

/-- Proof irrelevance for `restrictWord` inside `relrk`. -/
theorem relrk_restrictWord_congr {F : Type*} [Field F] {n d : ℕ} {S T : Finset (Fin d)}
    (w : WordSpec n S) (hT₁ hT₂ : T ⊆ S) (f : MvPolynomial (Fin n × Fin d) F) :
    relrk (restrictWord w hT₁) f = relrk (restrictWord w hT₂) f :=
  rfl

/-- Restricting a symmetric word `symWord` to a subset yields the corresponding `symWord`. -/
theorem relrk_restrictWord_symWord_eq {F : Type*} [Field F] (k : ℕ) (hk : 1 ≤ k) {d : ℕ}
    {S T : Finset (Fin d)} (hT : T ⊆ S) (σ : Fin d → Bool)
    (f : MvPolynomial (Fin (2 ^ k) × Fin d) F) :
    relrk (restrictWord (symWord k hk S fun j => σ j.1) hT) f =
      relrk (symWord k hk T fun j => σ j.1) f :=
  rfl

private def unionSubtypeEquiv {d : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T) :
    (↥S ⊕ ↥T) ≃ ↥(S ∪ T) where
  toFun
    | Sum.inl i => ⟨i.1, Finset.mem_union_left T i.2⟩
    | Sum.inr j => ⟨j.1, Finset.mem_union_right S j.2⟩
  invFun x :=
    if hx : x.1 ∈ S then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr j => by
        have hj : j.1 ∉ S := Finset.disjoint_right.mp hST j.2
        simp [hj]
  right_inv x := by
    by_cases hx : x.1 ∈ S <;> simp [hx]

private theorem wordAbsSum_union {n d : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T)
    (w : WordSpec n (S ∪ T)) :
    wordAbsSum w =
      wordAbsSum (restrictWord w Finset.subset_union_left) +
        wordAbsSum (restrictWord w Finset.subset_union_right) := by
  rw [wordAbsSum_eq]
  rw [← Fintype.sum_equiv (unionSubtypeEquiv hST)
    (fun z => |w.val (unionSubtypeEquiv hST z)|) (fun i => |w.val i|) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  rfl

private noncomputable def posMonUnionEquiv {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T)) :
    PosMon w ≃
      PosMon (restrictWord w Finset.subset_union_left) ×
        PosMon (restrictWord w Finset.subset_union_right) where
  toFun m :=
    (fun i => m ⟨⟨i.1.1, Finset.mem_union_left T i.1.2⟩,
        (mem_posIdx_iff w _).mpr ((mem_posIdx_iff _ i.1).mp i.2)⟩,
     fun j => m ⟨⟨j.1.1, Finset.mem_union_right S j.1.2⟩,
        (mem_posIdx_iff w _).mpr ((mem_posIdx_iff _ j.1).mp j.2)⟩)
  invFun p k :=
    if hk : k.1.1 ∈ S then
      p.1 ⟨⟨k.1.1, hk⟩, (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩
    else
      p.2 ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk⟩,
        (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩
  left_inv m := by
    funext k
    by_cases hk : k.1.1 ∈ S <;> simp [hk]
  right_inv p := by
    rcases p with ⟨mS, mT⟩
    ext i
    · simp [i.1.2]
    · have hj : i.1.1 ∉ S := Finset.disjoint_right.mp hST i.1.2
      simp [hj]

private noncomputable def negMonUnionEquiv {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T)) :
    NegMon w ≃
      NegMon (restrictWord w Finset.subset_union_left) ×
        NegMon (restrictWord w Finset.subset_union_right) where
  toFun m :=
    (fun i => m ⟨⟨i.1.1, Finset.mem_union_left T i.1.2⟩,
        (mem_negIdx_iff w _).mpr ((mem_negIdx_iff _ i.1).mp i.2)⟩,
     fun j => m ⟨⟨j.1.1, Finset.mem_union_right S j.1.2⟩,
        (mem_negIdx_iff w _).mpr ((mem_negIdx_iff _ j.1).mp j.2)⟩)
  invFun p k :=
    if hk : k.1.1 ∈ S then
      p.1 ⟨⟨k.1.1, hk⟩, (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩
    else
      p.2 ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk⟩,
        (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩
  left_inv m := by
    funext k
    by_cases hk : k.1.1 ∈ S <;> simp [hk]
  right_inv p := by
    rcases p with ⟨mS, mT⟩
    ext i
    · simp [i.1.2]
    · have hj : i.1.1 ∉ S := Finset.disjoint_right.mp hST i.1.2
      simp [hj]

private theorem posMonUnionEquiv_symm_val_of_mem {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T))
    (m₁S : PosMon (restrictWord w Finset.subset_union_left))
    (m₁T : PosMon (restrictWord w Finset.subset_union_right))
    (k : posIdx w) (hk : k.1.1 ∈ S) :
    ((posMonUnionEquiv hST w).symm (m₁S, m₁T) k).1 =
      (m₁S ⟨⟨k.1.1, hk⟩, (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩).1 := by
  refine congrArg Subtype.val ?_
  have h : (if hk' : k.1.1 ∈ S then
      (m₁S ⟨⟨k.1.1, hk'⟩, (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))
    else
      (m₁T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk'⟩,
        (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))) =
      m₁S ⟨⟨k.1.1, hk⟩, (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩ :=
    dite_eq_left hk
  exact h

private theorem posMonUnionEquiv_symm_val_of_notMem {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T))
    (m₁S : PosMon (restrictWord w Finset.subset_union_left))
    (m₁T : PosMon (restrictWord w Finset.subset_union_right))
    (k : posIdx w) (hk : k.1.1 ∉ S) :
    ((posMonUnionEquiv hST w).symm (m₁S, m₁T) k).1 =
      (m₁T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk⟩,
        (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩).1 := by
  refine congrArg Subtype.val ?_
  have h : (if hk' : k.1.1 ∈ S then
      (m₁S ⟨⟨k.1.1, hk'⟩, (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))
    else
      (m₁T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk'⟩,
        (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))) =
      m₁T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk⟩,
        (mem_posIdx_iff _ _).mpr ((mem_posIdx_iff w k.1).mp k.2)⟩ :=
    dite_eq_right hk
  exact h

private theorem negMonUnionEquiv_symm_val_of_mem {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T))
    (m₂S : NegMon (restrictWord w Finset.subset_union_left))
    (m₂T : NegMon (restrictWord w Finset.subset_union_right))
    (k : negIdx w) (hk : k.1.1 ∈ S) :
    ((negMonUnionEquiv hST w).symm (m₂S, m₂T) k).1 =
      (m₂S ⟨⟨k.1.1, hk⟩, (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩).1 := by
  refine congrArg Subtype.val ?_
  have h : (if hk' : k.1.1 ∈ S then
      (m₂S ⟨⟨k.1.1, hk'⟩, (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))
    else
      (m₂T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk'⟩,
        (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))) =
      m₂S ⟨⟨k.1.1, hk⟩, (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩ :=
    dite_eq_left hk
  exact h

private theorem negMonUnionEquiv_symm_val_of_notMem {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T))
    (m₂S : NegMon (restrictWord w Finset.subset_union_left))
    (m₂T : NegMon (restrictWord w Finset.subset_union_right))
    (k : negIdx w) (hk : k.1.1 ∉ S) :
    ((negMonUnionEquiv hST w).symm (m₂S, m₂T) k).1 =
      (m₂T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk⟩,
        (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩).1 := by
  refine congrArg Subtype.val ?_
  have h : (if hk' : k.1.1 ∈ S then
      (m₂S ⟨⟨k.1.1, hk'⟩, (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))
    else
      (m₂T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk'⟩,
        (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩ : ↥(w.sub k.1))) =
      m₂T ⟨⟨k.1.1, (Finset.mem_union.mp k.1.2).resolve_left hk⟩,
        (mem_negIdx_iff _ _).mpr ((mem_negIdx_iff w k.1).mp k.2)⟩ :=
    dite_eq_right hk
  exact h

private theorem combineMon_union {n d : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T)
    (w : WordSpec n (S ∪ T))
    (m₁S : PosMon (restrictWord w Finset.subset_union_left))
    (m₁T : PosMon (restrictWord w Finset.subset_union_right))
    (m₂S : NegMon (restrictWord w Finset.subset_union_left))
    (m₂T : NegMon (restrictWord w Finset.subset_union_right)) :
    combineMon w ((posMonUnionEquiv hST w).symm (m₁S, m₁T))
      ((negMonUnionEquiv hST w).symm (m₂S, m₂T)) =
      combineMon (restrictWord w Finset.subset_union_left) m₁S m₂S +
        combineMon (restrictWord w Finset.subset_union_right) m₁T m₂T := by
  classical
  rw [combineMon_eq, combineMon_eq, combineMon_eq, smMonomial_add_disjoint hST]
  congr 1
  funext i
  by_cases hi : i.1 ∈ S
  · simp only [hi, ↓reduceDIte]
    by_cases hw : 0 < w.val i
    · simp only [hw, ↓reduceDIte, restrictWord_val_eq]
      exact posMonUnionEquiv_symm_val_of_mem hST w m₁S m₁T _ hi
    · simp only [hw, ↓reduceDIte, restrictWord_val_eq]
      exact negMonUnionEquiv_symm_val_of_mem hST w m₂S m₂T _ hi
  · simp only [hi, ↓reduceDIte]
    by_cases hw : 0 < w.val i
    · simp only [hw, ↓reduceDIte, restrictWord_val_eq]
      exact posMonUnionEquiv_symm_val_of_notMem hST w m₁S m₁T _ hi
    · simp only [hw, ↓reduceDIte, restrictWord_val_eq]
      exact negMonUnionEquiv_symm_val_of_notMem hST w m₂S m₂T _ hi

private theorem eq_sum_smMonomial {F : Type*} [CommSemiring F] {n d : ℕ}
    {U : Finset (Fin d)} {P : MvPolynomial (Fin n × Fin d) F}
    (hP : IsSetMultilinear U P) :
    P = ∑ a' : U → Fin n,
      MvPolynomial.monomial (smMonomial U a') (P.coeff (smMonomial U a')) := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∃ a' : U → Fin n, m = smMonomial U a'
  · rcases hm with ⟨a', rfl⟩
    rw [Finset.sum_eq_single a']
    · simp
    · intro b' _ hne
      have : smMonomial U b' ≠ smMonomial U a' := fun h => hne (smMonomial_injective U h)
      simp [this]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · have h0 : P.coeff m = 0 := by
      by_contra hc
      exact hm (exists_smMonomial_of_mem_support hP (MvPolynomial.mem_support_iff.mpr hc))
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun b' _ => ?_
    have : smMonomial U b' ≠ m := fun h => hm ⟨b', h.symm⟩
    simp [this]

private theorem coeff_mul_smMonomial_add {F : Type*} [CommSemiring F] {n d : ℕ}
    {S T : Finset (Fin d)} (hST : Disjoint S T)
    {f g : MvPolynomial (Fin n × Fin d) F}
    (hf : IsSetMultilinear S f) (hg : IsSetMultilinear T g)
    (a : S → Fin n) (b : T → Fin n) :
    (f * g).coeff (smMonomial S a + smMonomial T b) =
      f.coeff (smMonomial S a) * g.coeff (smMonomial T b) := by
  classical
  have hfg : f * g =
      ∑ a' : S → Fin n, ∑ b' : T → Fin n,
        MvPolynomial.monomial (smMonomial S a' + smMonomial T b')
          (f.coeff (smMonomial S a') * g.coeff (smMonomial T b')) := by
    conv_lhs => rw [eq_sum_smMonomial hf, eq_sum_smMonomial hg]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  have hinj : ∀ (a' : S → Fin n) (b' : T → Fin n),
      smMonomial S a' + smMonomial T b' = smMonomial S a + smMonomial T b →
        a' = a ∧ b' = b := by
    intro a' b' hsum
    rw [smMonomial_add_disjoint hST, smMonomial_add_disjoint hST] at hsum
    have hfn := smMonomial_injective (S ∪ T) hsum
    refine ⟨?_, ?_⟩
    · funext i
      have hi := congrFun hfn ⟨i.1, Finset.mem_union_left T i.2⟩
      simpa [i.2] using hi
    · funext j
      have hj : j.1 ∉ S := Finset.disjoint_right.mp hST j.2
      have hje := congrFun hfn ⟨j.1, Finset.mem_union_right S j.2⟩
      simpa [hj] using hje
  rw [hfg, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single a]
  · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
    · simp [MvPolynomial.coeff_monomial]
    · intro b' _ hne
      rw [MvPolynomial.coeff_monomial]
      have hno : smMonomial S a + smMonomial T b' ≠ smMonomial S a + smMonomial T b :=
        fun h => hne (hinj a b' h).2
      simp [hno]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ hne
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [MvPolynomial.coeff_monomial]
    have hno : smMonomial S a' + smMonomial T b' ≠ smMonomial S a + smMonomial T b :=
      fun h => hne (hinj a' b' h).1
    simp [hno]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Claim 7(3) (Multiplicativity): if `f` and `g` are set-multilinear on disjoint sets `S` and `T`,
then `relrk_w(f * g) = relrk_{w|_S}(f) * relrk_{w|_T}(g)`. -/
theorem relrk_mul {F : Type*} [Field F] {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T))
    {f g : MvPolynomial (Fin n × Fin d) F}
    (hf : IsSetMultilinear S f) (hg : IsSetMultilinear T g) :
    relrk w (f * g) =
      relrk (restrictWord w Finset.subset_union_left) f *
        relrk (restrictWord w Finset.subset_union_right) g := by
  let wS := restrictWord w Finset.subset_union_left
  let wT := restrictWord w Finset.subset_union_right
  have hmat :
      (partialDerivMatrix w (f * g)).reindex (posMonUnionEquiv hST w) (negMonUnionEquiv hST w) =
        Matrix.of fun (p : PosMon wS × PosMon wT) (q : NegMon wS × NegMon wT) =>
          partialDerivMatrix wS f p.1 q.1 * partialDerivMatrix wT g p.2 q.2 := by
    ext ⟨m₁S, m₁T⟩ ⟨m₂S, m₂T⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, partialDerivMatrix_apply,
      Matrix.of_apply]
    rw [combineMon_union hST w m₁S m₁T m₂S m₂T]
    exact coeff_mul_smMonomial_add hST hf hg _ _
  have hrank :
      (partialDerivMatrix w (f * g)).rank =
        (partialDerivMatrix wS f).rank * (partialDerivMatrix wT g).rank := by
    rw [← rank_reindex_eq (posMonUnionEquiv hST w) (negMonUnionEquiv hST w), hmat]
    exact rank_prodMul_eq (partialDerivMatrix wS f) (partialDerivMatrix wT g)
  rw [relrk_eq, relrk_eq, relrk_eq]
  rw [hrank, Nat.cast_mul, wordAbsSum_union hST w, add_div,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_div_mul_comm]

/-- Multiplying by a set-multilinear polynomial on a disjoint variable set cannot increase relative
rank. -/
theorem relrk_mul_le_left {F : Type*} [Field F] {n d : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) (w : WordSpec n (S ∪ T))
    {f g : MvPolynomial (Fin n × Fin d) F}
    (hf : IsSetMultilinear S f) (hg : IsSetMultilinear T g) :
    relrk w (f * g) ≤ relrk (restrictWord w Finset.subset_union_left) f := by
  rw [relrk_mul hST w hf hg]
  exact mul_le_of_le_one_right (relrk_nonneg _ f) (relrk_le_one _ g)

private theorem relrk_one_empty {F : Type*} [Field F] {n d : ℕ}
    (w : WordSpec n (∅ : Finset (Fin d))) :
    relrk w (1 : MvPolynomial (Fin n × Fin d) F) = 1 := by
  have hpos_empty : posIdx w = ∅ := by
    ext i
    exact absurd i.2 (Finset.notMem_empty _)
  have hneg_empty : negIdx w = ∅ := by
    ext i
    exact absurd i.2 (Finset.notMem_empty _)
  have hcardN : Fintype.card (NegMon w) = 1 := by
    have hR : (Fintype.card (NegMon w) : ℝ) = 1 := by
      rw [card_negMon, hneg_empty]
      simp
    exact_mod_cast hR
  have hcardP : Fintype.card (PosMon w) = 1 := by
    have hR : (Fintype.card (PosMon w) : ℝ) = 1 := by
      rw [card_posMon, hpos_empty]
      simp
    exact_mod_cast hR
  have : Subsingleton (PosMon w) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Subsingleton (NegMon w) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Nonempty (PosMon w) := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (NegMon w) := Fintype.card_pos_iff.mp (by omega)
  let ψ : PosMon w → NegMon w := fun _ => Classical.arbitrary (NegMon w)
  have hψ : Function.Surjective ψ := fun b =>
    ⟨Classical.arbitrary (PosMon w), Subsingleton.elim _ b⟩
  have hM : partialDerivMatrix w (1 : MvPolynomial (Fin n × Fin d) F) =
      Matrix.of fun a b => if ψ a = b then (1 : F) else 0 := by
    ext m₁ m₂
    simp only [partialDerivMatrix_apply, Matrix.of_apply, Subsingleton.elim (ψ m₁) m₂, ↓reduceIte]
    have hcomb : combineMon w m₁ m₂ = 0 := by
      ext ⟨i, j⟩
      rw [combineMon_eq, smMonomial_apply]
      simp
    rw [hcomb, MvPolynomial.coeff_one]
    simp
  have hrank : (partialDerivMatrix w (1 : MvPolynomial (Fin n × Fin d) F)).rank = 1 := by
    classical
    rw [hM, rank_indicator_surjective ψ hψ, hcardN]
  have habs : wordAbsSum w = 0 := by
    rw [wordAbsSum_eq]
    simp
  rw [relrk_eq]
  rw [hrank, habs]
  simp

private theorem biUnion_fin_succ {α : Type*} [DecidableEq α] {t : ℕ}
    (part : Fin (t + 1) → Finset α) :
    Finset.univ.biUnion part =
      (Finset.univ.biUnion fun i : Fin t => part i.castSucc) ∪ part (Fin.last t) := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases (motive := fun i => j ∈ part i → _)
      (fun h => Or.inr h) (fun k hk => Or.inl ⟨k, hk⟩) i hi
  · rintro (⟨k, hk⟩ | h)
    · exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last t, h⟩

private theorem isSetMultilinear_prod_fin {F : Type*} [CommSemiring F] {n d t : ℕ}
    (part : Fin t → Finset (Fin d)) (hdisj : Set.PairwiseDisjoint Set.univ part)
    (f : Fin t → MvPolynomial (Fin n × Fin d) F)
    (hf : ∀ i : Fin t, IsSetMultilinear (part i) (f i)) :
    IsSetMultilinear (Finset.univ.biUnion part) (∏ i : Fin t, f i) := by
  induction t with
  | zero =>
    simpa using isSetMultilinear_one (F := F) (n := n) (d := d)
  | succ t ih =>
    rw [Fin.prod_univ_castSucc, biUnion_fin_succ]
    have hdisj_sub : Set.PairwiseDisjoint Set.univ (fun i : Fin t => part i.castSucc) :=
      fun a _ b _ hab => hdisj (Set.mem_univ _) (Set.mem_univ _)
        ((Fin.castSucc_injective t).ne hab)
    have hdisj_last : Disjoint (Finset.univ.biUnion fun i : Fin t => part i.castSucc)
        (part (Fin.last t)) := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      exact hdisj (Set.mem_univ _) (Set.mem_univ _) (Fin.castSucc_lt_last i).ne
    exact isSetMultilinear_mul hdisj_last
      (ih (fun i => part i.castSucc) hdisj_sub (fun i => f i.castSucc) (fun i => hf i.castSucc))
      (hf (Fin.last t))

private theorem relrk_eq_of_set_eq {F : Type*} [Field F] {n d : ℕ} {S T : Finset (Fin d)}
    (hST : S = T) (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) :
    relrk w f = relrk (restrictWord w (by rw [hST])) f := by
  subst hST
  rfl

/-- Multiplicativity of relative rank across an arbitrary finite disjoint partition of `S`. -/
theorem relrk_prod_fin {F : Type*} [Field F] {n d t : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (part : Fin t → Finset (Fin d))
    (hdisj : Set.PairwiseDisjoint Set.univ part)
    (hcover : Finset.univ.biUnion part = S)
    (f : Fin t → MvPolynomial (Fin n × Fin d) F)
    (hf : ∀ i : Fin t, IsSetMultilinear (part i) (f i)) :
    relrk w (∏ i : Fin t, f i) =
      ∏ i : Fin t,
        relrk (restrictWord w (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i)))
          (f i) := by
  subst hcover
  induction t with
  | zero =>
    have hempty : (Finset.univ.biUnion part : Finset (Fin d)) = ∅ := by simp
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, relrk_eq_of_set_eq hempty w 1]
    exact relrk_one_empty _
  | succ t ih =>
    let part' : Fin t → Finset (Fin d) := fun i => part i.castSucc
    let S' : Finset (Fin d) := Finset.univ.biUnion part'
    let T : Finset (Fin d) := part (Fin.last t)
    have hbi : (Finset.univ.biUnion part : Finset (Fin d)) = S' ∪ T := biUnion_fin_succ part
    have hdisj' : Set.PairwiseDisjoint Set.univ part' :=
      fun a _ b _ hab =>
        hdisj (Set.mem_univ _) (Set.mem_univ _) ((Fin.castSucc_injective t).ne hab)
    have hdisj_last : Disjoint S' T := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      exact hdisj (Set.mem_univ _) (Set.mem_univ _) (Fin.castSucc_lt_last i).ne
    have hS' : IsSetMultilinear S' (∏ i : Fin t, f i.castSucc) :=
      isSetMultilinear_prod_fin part' hdisj' (fun i => f i.castSucc) (fun i => hf i.castSucc)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    rw [relrk_eq_of_set_eq hbi w _]
    rw [relrk_mul hdisj_last _ hS' (hf (Fin.last t))]
    rw [ih part' hdisj' (fun i => f i.castSucc) (fun i => hf i.castSucc)
      (restrictWord (restrictWord w (by rw [hbi])) Finset.subset_union_left)]
    rfl

end Multiplicativity

section NisanWigdersonRank

private theorem polyOfCoeffs_of_degree_lt {K : Type*} [Field K] {n m : ℕ}
    (e : Fin n ≃ K) (P : Polynomial K) (hdeg : P.degree < (m : WithBot ℕ)) :
    polyOfCoeffs (e ∘ fun r : Fin m => e.symm (P.coeff r.1)) = P := by
  ext r
  rw [coeff_polyOfCoeffs]
  by_cases hr : r < m
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    exact (Polynomial.degree_lt_iff_coeff_zero P m).mp hdeg r (not_lt.mp hr) |>.symm

private theorem eq_zero_of_degree_lt_card_eval_zero {K α : Type*} [Field K]
    (s : Finset α) (pt : α → K) (hpt : Function.Injective pt)
    (Q : Polynomial K) (hdeg : Q.degree < (s.card : WithBot ℕ))
    (heval : ∀ j ∈ s, Q.eval (pt j) = 0) : Q = 0 := by
  classical
  by_contra hQ
  have hsub : s.image pt ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact heval j hj
  have hcard1 : s.card ≤ Q.roots.card := by
    calc
      s.card = (s.image pt).card := (Finset.card_image_of_injective s hpt).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
  have hcard2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  have hlt : Q.natDegree < s.card := by
    rw [Polynomial.degree_eq_natDegree hQ] at hdeg
    exact_mod_cast hdeg
  omega

private theorem signSum_eq_card_pos_sub_neg {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool) :
    signSum σ Finset.univ =
      ((posIdx (symWord k hk Finset.univ fun j => σ j.1)).card : ℤ) -
        ((negIdx (symWord k hk Finset.univ fun j => σ j.1)).card : ℤ) := by
  let w := symWord k hk Finset.univ fun j => σ j.1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_iff : ∀ j : ↥(Finset.univ : Finset (Fin d)), j ∈ posIdx w ↔ σ j.1 = true := by
    intro j
    rw [mem_posIdx_iff]
    change 0 < (if σ j.1 then (k : ℝ) else -(k : ℝ)) ↔ σ j.1 = true
    cases h : σ j.1
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
      linarith
    · simp [hkpos]
  have hneg_iff : ∀ j : ↥(Finset.univ : Finset (Fin d)), j ∈ negIdx w ↔ σ j.1 = false := by
    intro j
    rw [mem_negIdx_iff]
    change (if σ j.1 then (k : ℝ) else -(k : ℝ)) < 0 ↔ σ j.1 = false
    cases h : σ j.1
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
      linarith
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
      linarith
  have hsum : signSum σ Finset.univ =
      ∑ j : ↥(Finset.univ : Finset (Fin d)), signVal (σ j.1) := by
    rw [signSum_eq]
    exact (Finset.sum_coe_sort (Finset.univ : Finset (Fin d)) (fun j => signVal (σ j))).symm
  rw [hsum, ← posIdx_union_negIdx w, Finset.sum_union (disjoint_posIdx_negIdx w)]
  have h1 : (∑ j ∈ posIdx w, signVal (σ j.1)) = ((posIdx w).card : ℤ) := by
    have : ∀ j ∈ posIdx w, signVal (σ j.1) = (1 : ℤ) := fun j hj => by
      rw [(hpos_iff j).mp hj, signVal_true]
    rw [Finset.sum_congr rfl this]
    simp
  have h2 : (∑ j ∈ negIdx w, signVal (σ j.1)) = -((negIdx w).card : ℤ) := by
    have : ∀ j ∈ negIdx w, signVal (σ j.1) = (-1 : ℤ) := fun j hj => by
      rw [(hneg_iff j).mp hj, signVal_false]
    rw [Finset.sum_congr rfl this]
    simp
  rw [h1, h2]
  ring

private theorem card_pos_add_neg_symWord {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool) :
    (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card +
      (negIdx (symWord k hk Finset.univ fun j => σ j.1)).card = d := by
  let w := symWord k hk Finset.univ fun j => σ j.1
  rw [← Finset.card_union_of_disjoint (disjoint_posIdx_negIdx w), posIdx_union_negIdx]
  simp

/-- Full-rank theorem for the partial derivative matrix of `NW_{2^k, d}` whenever the symmetric word
has exactly `⌈d / 2⌉ = (d + 1) / 2` positive coordinates. -/
theorem partialDerivMatrix_nwPoly_rank_eq {F K : Type*} [Field F] [Field K] {k d : ℕ}
    (hk : 1 ≤ k) (e : Fin (2 ^ k) ≃ K) (hd : d ≤ 2 ^ k)
    (σ : Fin d → Bool)
    (hpos : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card = (d + 1) / 2) :
    (partialDerivMatrix (symWord k hk Finset.univ fun j => σ j.1)
      (nwPoly (F := F) e hd)).rank =
        Fintype.card (NegMon (symWord k hk Finset.univ fun j => σ j.1)) := by
  classical
  let w := symWord k hk Finset.univ fun j => σ j.1
  let m : ℕ := (d + 1) / 2
  let pt : ↥(Finset.univ : Finset (Fin d)) → K :=
    fun j => e ⟨j.1.1, lt_of_lt_of_le j.1.2 hd⟩
  have hpt : Function.Injective pt := by
    intro j₁ j₂ h
    have hf : (⟨j₁.1.1, lt_of_lt_of_le j₁.1.2 hd⟩ : Fin (2 ^ k)) =
        ⟨j₂.1.1, lt_of_lt_of_le j₂.1.2 hd⟩ := e.injective h
    exact Subtype.ext (Fin.ext (congrArg (fun x : Fin (2 ^ k) => x.val) hf))
  let evalFin : (Fin m → Fin (2 ^ k)) → ↥(Finset.univ : Finset (Fin d)) → Fin (2 ^ k) :=
    fun c j => e.symm ((polyOfCoeffs (e ∘ c)).eval (pt j))
  let polyOfPos : PosMon w → Polynomial K := fun m₁ =>
    Lagrange.interpolate (posIdx w) pt
      (fun j => if hj : j ∈ posIdx w then e (m₁ ⟨j, hj⟩).1 else 0)
  have hdeg_pos : ∀ m₁ : PosMon w, (polyOfPos m₁).degree < (m : WithBot ℕ) := by
    intro m₁
    have hpos' : (posIdx w).card = m := hpos
    have hlt := Lagrange.degree_interpolate_lt (s := posIdx w) (v := pt)
      (r := fun j => if hj : j ∈ posIdx w then e (m₁ ⟨j, hj⟩).1 else 0)
      (hpt.injOn (s := (posIdx w : Set _)))
    rw [hpos'] at hlt
    exact hlt
  let cOfPos : PosMon w → (Fin m → Fin (2 ^ k)) :=
    fun m₁ r => e.symm ((polyOfPos m₁).coeff r.1)
  have hpoly_cOfPos : ∀ m₁ : PosMon w, polyOfCoeffs (e ∘ cOfPos m₁) = polyOfPos m₁ :=
    fun m₁ => polyOfCoeffs_of_degree_lt e (polyOfPos m₁) (hdeg_pos m₁)
  have heval_cOfPos : ∀ (m₁ : PosMon w) (j : posIdx w), evalFin (cOfPos m₁) j.1 = (m₁ j).1 := by
    intro m₁ j
    simp only [evalFin, hpoly_cOfPos]
    rw [Lagrange.eval_interpolate_at_node _ hpt.injOn j.2]
    simp [j.2]
  have huniq : ∀ (m₁ : PosMon w) (c : Fin m → Fin (2 ^ k)),
      (∀ j : posIdx w, evalFin c j.1 = (m₁ j).1) → c = cOfPos m₁ := by
    intro m₁ c hc
    have hQ0 : polyOfCoeffs (e ∘ c) - polyOfCoeffs (e ∘ cOfPos m₁) = 0 := by
      refine eq_zero_of_degree_lt_card_eval_zero (posIdx w) pt hpt _ ?_ ?_
      · rw [hpos]
        exact (Polynomial.degree_sub_le _ _).trans_lt
          (max_lt (degree_polyOfCoeffs_lt _) (degree_polyOfCoeffs_lt _))
      · intro j hj
        rw [Polynomial.eval_sub, sub_eq_zero]
        have h1 := congrArg e (hc ⟨j, hj⟩)
        have h2 := congrArg e (heval_cOfPos m₁ ⟨j, hj⟩)
        simpa [evalFin] using h1.trans h2.symm
    have hpeq : polyOfCoeffs (e ∘ c) = polyOfCoeffs (e ∘ cOfPos m₁) := sub_eq_zero.mp hQ0
    have hfeq : e ∘ c = e ∘ cOfPos m₁ := polyOfCoeffs_injective hpeq
    funext r
    exact e.injective (congrFun hfeq r)
  let ψ : PosMon w → NegMon w :=
    fun m₁ j => ⟨evalFin (cOfPos m₁) j.1, Finset.mem_univ _⟩
  have hψ_surj : Function.Surjective ψ := by
    intro m₂
    let P₂ : Polynomial K :=
      Lagrange.interpolate (negIdx w) pt
        (fun j => if hj : j ∈ negIdx w then e (m₂ ⟨j, hj⟩).1 else 0)
    have hneg_le : (negIdx w).card ≤ m := by
      have htot := card_pos_add_neg_symWord hk σ
      change (posIdx w).card + (negIdx w).card = d at htot
      change (posIdx w).card = m at hpos
      omega
    have hdeg2 : P₂.degree < (m : WithBot ℕ) :=
      (Lagrange.degree_interpolate_lt (s := negIdx w) (v := pt)
        (r := fun j => if hj : j ∈ negIdx w then e (m₂ ⟨j, hj⟩).1 else 0)
        (hpt.injOn (s := (negIdx w : Set _)))).trans_le (by exact_mod_cast hneg_le)
    let c₂ : Fin m → Fin (2 ^ k) := fun r => e.symm (P₂.coeff r.1)
    have hpoly2 : polyOfCoeffs (e ∘ c₂) = P₂ := polyOfCoeffs_of_degree_lt e P₂ hdeg2
    let m₁ : PosMon w := fun j => ⟨evalFin c₂ j.1, Finset.mem_univ _⟩
    have hc_eq : c₂ = cOfPos m₁ := huniq m₁ c₂ fun j => rfl
    refine ⟨m₁, ?_⟩
    funext j
    apply Subtype.ext
    simp only [ψ, ← hc_eq, evalFin, hpoly2]
    rw [Lagrange.eval_interpolate_at_node _ hpt.injOn j.2]
    simp [j.2]
  have hnw_mon : ∀ c : Fin m → Fin (2 ^ k),
      (∏ j : Fin d,
        MvPolynomial.X (R := F)
          (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)) =
      MvPolynomial.monomial (smMonomial Finset.univ (evalFin c)) 1 := by
    intro c
    rw [← prod_X_eq_monomial_smMonomial]
    exact (Finset.prod_coe_sort Finset.univ
      (fun j : Fin d =>
        MvPolynomial.X (R := F)
          (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j))).symm
  have hM : partialDerivMatrix w (nwPoly (F := F) e hd) =
      Matrix.of fun m₁ m₂ => if ψ m₁ = m₂ then (1 : F) else 0 := by
    ext m₁ m₂
    simp only [partialDerivMatrix_apply, Matrix.of_apply]
    rw [nwPoly_eq]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ c : Fin m → Fin (2 ^ k),
        (∏ j : Fin d,
          MvPolynomial.X (R := F)
            (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)).coeff
            (combineMon w m₁ m₂) =
        if smMonomial Finset.univ (evalFin c) = combineMon w m₁ m₂ then (1 : F) else 0 := by
      intro c
      rw [hnw_mon c, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl fun c _ => hterm c]
    have hmatch : ∀ c : Fin m → Fin (2 ^ k),
        (smMonomial Finset.univ (evalFin c) = combineMon w m₁ m₂) ↔
          (c = cOfPos m₁ ∧ ψ m₁ = m₂) := by
      intro c
      constructor
      · intro heq
        have hfn := smMonomial_injective Finset.univ heq
        have hcpos : ∀ j : posIdx w, evalFin c j.1 = (m₁ j).1 := by
          intro j
          have hj := congrFun hfn j.1
          have hwpos : 0 < w.val j.1 := (mem_posIdx_iff w j.1).mp j.2
          simpa [hwpos] using hj
        have hceq : c = cOfPos m₁ := huniq m₁ c hcpos
        refine ⟨hceq, ?_⟩
        funext j
        apply Subtype.ext
        have hj := congrFun hfn j.1
        have hwneg : ¬ 0 < w.val j.1 := not_lt.mpr (le_of_lt ((mem_negIdx_iff w j.1).mp j.2))
        simpa [ψ, hceq, hwneg] using hj
      · rintro ⟨rfl, rfl⟩
        rw [combineMon_eq]
        congr 1
        funext j
        by_cases hj : 0 < w.val j
        · simp only [hj, ↓reduceDIte]
          exact heval_cOfPos m₁ ⟨j, (mem_posIdx_iff w j).mpr hj⟩
        · simp only [hj, ↓reduceDIte]
          rfl
    split_ifs with hψeq
    · rw [Finset.sum_eq_single (cOfPos m₁)]
      · simp [(hmatch (cOfPos m₁)).mpr ⟨rfl, hψeq⟩]
      · intro c _ hne
        have hno : smMonomial Finset.univ (evalFin c) ≠ combineMon w m₁ m₂ :=
          fun h => hne ((hmatch c).mp h).1
        simp [hno]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · refine Finset.sum_eq_zero fun c _ => ?_
      have hno : smMonomial Finset.univ (evalFin c) ≠ combineMon w m₁ m₂ :=
        fun h => hψeq ((hmatch c).mp h).2
      simp [hno]
  rw [hM]
  exact rank_indicator_surjective ψ hψ_surj

private theorem relrk_nwPoly_of_card_pos {F K : Type*} [Field F] [Field K] {k d : ℕ}
    (hk : 1 ≤ k) (e : Fin (2 ^ k) ≃ K) (hd : d ≤ 2 ^ k) (σ : Fin d → Bool)
    (hpos : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card = (d + 1) / 2) :
    relrk (symWord k hk Finset.univ fun j => σ j.1) (nwPoly (F := F) e hd) =
      (2 : ℝ) ^ ((((negIdx (symWord k hk Finset.univ fun j => σ j.1)).card : ℝ) * (k : ℝ)) -
        ((d : ℝ) * (k : ℝ)) / 2) := by
  let w := symWord k hk Finset.univ fun j => σ j.1
  rw [relrk_eq]
  rw [partialDerivMatrix_nwPoly_rank_eq hk e hd σ hpos, card_negMon]
  have hneg_abs : (∑ i ∈ negIdx w, |w.val i|) = ((negIdx w).card : ℝ) * (k : ℝ) := by
    have hconst : ∀ i ∈ negIdx w, |w.val i| = (k : ℝ) := by
      intro i _
      change |if σ i.1 then (k : ℝ) else -(k : ℝ)| = (k : ℝ)
      split_ifs
      · exact abs_of_nonneg (Nat.cast_nonneg k)
      · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [Finset.sum_congr rfl hconst]
    simp
  rw [hneg_abs, symWord_wordAbsSum]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]

/-- Claim 8: for `n = 2 ^ k`, `d ≤ n`, and balanced `w ∈ {k, -k}^d` (`w_{[d]} = 0`),
`relrk_w(NW_{n, d}) = 1`. -/
theorem relrk_nwPoly_eq_one {F K : Type*} [Field F] [Field K] {k d : ℕ}
    (hk : 1 ≤ k) (e : Fin (2 ^ k) ≃ K) (hd : d ≤ 2 ^ k)
    (σ : Fin d → Bool) (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    relrk (symWord k hk Finset.univ fun j => σ j.1) (nwPoly (F := F) e hd) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsignR : (signSum σ Finset.univ : ℝ) = 0 := by
    rw [symWord_wordSum_eq_mul_signSum] at hbal
    exact (mul_eq_zero.mp hbal).resolve_left hk0
  have hsign : signSum σ Finset.univ = 0 := by exact_mod_cast hsignR
  have hdiff := signSum_eq_card_pos_sub_neg hk σ
  have htot := card_pos_add_neg_symWord hk σ
  have hpos : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card = (d + 1) / 2 := by omega
  have hneg : 2 * (negIdx (symWord k hk Finset.univ fun j => σ j.1)).card = d := by omega
  rw [relrk_nwPoly_of_card_pos hk e hd σ hpos]
  have hnegR : 2 * ((negIdx (symWord k hk Finset.univ fun j => σ j.1)).card : ℝ) = (d : ℝ) := by
    exact_mod_cast hneg
  have hexp :
      ((negIdx (symWord k hk Finset.univ fun j => σ j.1)).card : ℝ) * (k : ℝ) -
        (d : ℝ) * (k : ℝ) / 2 = 0 := by
    nlinarith
  rw [hexp, Real.rpow_zero]

/-- Odd-`d` counterpart of Claim 8: for odd `d ≤ 2 ^ k` and `signSum σ Finset.univ = 1`,
`relrk_w(NW_{2^k, d}) = 2 ^ (-k / 2)`. -/
theorem relrk_nwPoly_of_odd {F K : Type*} [Field F] [Field K] {k d : ℕ}
    (hk : 1 ≤ k) (e : Fin (2 ^ k) ≃ K) (hd : d ≤ 2 ^ k) (hodd : Odd d)
    (σ : Fin d → Bool) (hs : signSum σ Finset.univ = 1) :
    relrk (symWord k hk Finset.univ fun j => σ j.1) (nwPoly (F := F) e hd) =
      (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  rcases hodd with ⟨m, rfl⟩
  have hdiff := signSum_eq_card_pos_sub_neg hk σ
  have htot := card_pos_add_neg_symWord hk σ
  have hpos : (posIdx (symWord k hk Finset.univ fun j => σ j.1)).card = (2 * m + 1 + 1) / 2 := by
    omega
  have hneg : (negIdx (symWord k hk Finset.univ fun j => σ j.1)).card = m := by omega
  rw [relrk_nwPoly_of_card_pos hk e hd σ hpos, hneg]
  congr 1
  push_cast
  ring

/-- Claim 8 specialized to `nwPolyTwoPow`. -/
theorem relrk_nwPolyTwoPow_eq_one {F : Type*} [Field F] {k d : ℕ}
    (hk : 1 ≤ k) (hd : d ≤ 2 ^ k)
    (σ : Fin d → Bool) (hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0) :
    relrk (symWord k hk Finset.univ fun j => σ j.1) (nwPolyTwoPow F k d hk hd) = 1 :=
  relrk_nwPoly_eq_one hk (galoisEquiv k hk) hd σ hbal

/-- Odd-`d` counterpart of Claim 8 specialized to `nwPolyTwoPow`. -/
theorem relrk_nwPolyTwoPow_of_odd {F : Type*} [Field F] {k d : ℕ}
    (hk : 1 ≤ k) (hd : d ≤ 2 ^ k) (hodd : Odd d)
    (σ : Fin d → Bool) (hs : signSum σ Finset.univ = 1) :
    relrk (symWord k hk Finset.univ fun j => σ j.1) (nwPolyTwoPow F k d hk hd) =
      (2 : ℝ) ^ (-(k : ℝ) / 2) :=
  relrk_nwPoly_of_odd hk (galoisEquiv k hk) hd hodd σ hs

end NisanWigdersonRank

end Papers.lipics_ccc_2022_38
