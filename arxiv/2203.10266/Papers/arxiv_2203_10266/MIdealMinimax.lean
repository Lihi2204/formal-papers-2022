module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "An approximation problem in
   the space of bounded operators", arXiv:2203.10266, https://arxiv.org/abs/2203.10266. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.Normed.MStructure
public import PaperLib.Analysis.Normed.MStructureExtreme
public import PaperLib.Analysis.NormedSpace.MultiSmooth
public import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2203_10266.Defs

import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry
import PaperLib.Analysis.Normed.MIdealDistance
import PaperLib.Analysis.Normed.MIdealLifting
import PaperLib.Analysis.NormedSpace.CompactOperatorDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2203_10266.L1Property

/-!
# M-Ideal Minimax Theorem, Best-Approximation and Reflexive Corollaries, and Equivalence

This module formalizes the $M$-ideal minimax theorem and its corollaries for Arpita Mal,
*An approximation problem in the space of bounded operators*:

## Main declarations

- `thm_gen`, `thm_gen_of_clm`, `thm_gen_extreme`, and `thm_gen_clm_extreme`: for an $L^1$-predual
  $M$-ideal `Z ≤ Y` and a compact finite-order multi-smooth operator `T` with
  `T ⊥_B rangeSubspace X Z`, establishes global-to-local distance equality, bidual norm attainment
  `x₀Star2 ∈ (bidualOp T).normAttainmentSet ∩ E_{X**}` with
  `bidualOp T x₀Star2 ⊥_B Z.doubleOrthogonal`, bidual operator orthogonality, and the four-way
  bidual-to-operator distance chain (subsume the source's smooth-dual extreme-point clause without
  requiring `IsSmoothNorm (StrongDual ℝ X)`).
- `cor_bestApprox_mIdeal` and `cor_bestApprox_mIdeal_extreme`: best approximation distance formulas
  for compact `T : X →L[ℝ] Y` admitting a best approximation
  `S ∈ metricProjSet (rangeSubspace X Z) T` with `T - S` multi-smooth of finite order (established
  without assuming compactness of `S` or smoothness of `StrongDual ℝ X`).
- `cor_reflexive_mIdeal` and `cor_reflexive_mIdeal_of_clm`: attainment at a point
  `x₀ ∈ T.normAttainmentSet` and orthogonality into `Z` and `Z.doubleOrthogonal` when `X` is
  reflexive.
- `tfae_birkhoffOrthogonal_mIdeal` and `tfae_birkhoffOrthogonal_mIdeal_extreme`: full `List.TFAE`
  equivalence between operator orthogonality, bidual norm-attaining (and extreme-point)
  orthogonality, and bidual operator orthogonality.

## Source correspondence

Read against `main.tex` (`arXiv:2203.10266v1`):
* Theorem 2.2 (`main.tex:141-205`): `thm_gen`, `thm_gen_of_clm`, `thm_gen_extreme`,
  `thm_gen_clm_extreme`.
* Unlabelled Corollary 2.3 (`main.tex:207-221`): `cor_bestApprox_mIdeal`,
  `cor_bestApprox_mIdeal_extreme`.
* Unlabelled Corollary 2.4 (`main.tex:226-237`): `cor_reflexive_mIdeal`,
  `cor_reflexive_mIdeal_of_clm`.
* Remark 2.8, $M$-ideal case (`main.tex:253-256`): `tfae_birkhoffOrthogonal_mIdeal`,
  `tfae_birkhoffOrthogonal_mIdeal_extreme`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_10266

/-! ### Auxiliary linear-independence surjectivity and $M$-ideal minimax core -/

section Helpers

private lemma exists_eval_eq_one_and_forall_ne_eq_zero_of_linearIndependent
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} {g : Fin m → StrongDual ℝ Z} (hli : LinearIndependent ℝ g) (k₀ : Fin m) :
    ∃ z₀ : Z, ∀ k : Fin m, g k z₀ = if k = k₀ then 1 else 0 := by
  let Φ : Z →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z k ↦ g k z
      map_add' := fun z₁ z₂ ↦ by
        ext k
        simp
      map_smul' := fun c z ↦ by
        ext k
        simp }
  have hsurj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    have hnot : ¬ (∀ v : Fin m → ℝ, v ∈ LinearMap.range Φ) := fun h ↦
      hne (eq_top_iff.mpr fun v _ ↦ h v)
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have hclosed : IsClosed (LinearMap.range Φ : Set (Fin m → ℝ)) :=
      Submodule.isClosed_of_finiteDimensional _
    obtain ⟨ψ, u, hlt, huv⟩ :=
      geometric_hahn_banach_closed_point (LinearMap.range Φ).convex hclosed hv
    have hu_pos : 0 < u := by
      simpa using hlt 0 (LinearMap.range Φ).zero_mem
    have hker : ∀ w ∈ LinearMap.range Φ, ψ w = 0 := by
      intro w hw
      by_contra hψw
      have hmem : (u / ψ w) • w ∈ LinearMap.range Φ :=
        (LinearMap.range Φ).smul_mem (u / ψ w) hw
      have hlt' := hlt ((u / ψ w) • w) hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hψw] at hlt'
      exact lt_irrefl u hlt'
    have hψv_pos : 0 < ψ v := hu_pos.trans huv
    let c : Fin m → ℝ := fun k ↦ ψ (Pi.single k (1 : ℝ))
    have hdecomp : ∀ x : Fin m → ℝ, x = ∑ k : Fin m, x k • Pi.single k (1 : ℝ) := by
      intro x
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum_zero : ∑ k : Fin m, c k • g k = 0 := by
      ext z
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, zero_apply]
      have hψΦ : ψ (Φ z) = 0 := hker (Φ z) ⟨z, rfl⟩
      conv_lhs at hψΦ => rw [hdecomp (Φ z), map_sum]
      simp only [map_smul, smul_eq_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk] at hψΦ
      simpa [c, mul_comm] using hψΦ
    have hc_zero : ∀ k : Fin m, c k = 0 := fun k ↦
      (Fintype.linearIndependent_iff.mp hli) c hsum_zero k
    have hψv_zero : ψ v = 0 := by
      conv_lhs => rw [hdecomp v, map_sum]
      simp [c, hc_zero]
    linarith
  have hp_mem : Pi.single k₀ (1 : ℝ) ∈ LinearMap.range Φ := hsurj ▸ Submodule.mem_top
  obtain ⟨z₀, hz₀⟩ := hp_mem
  refine ⟨z₀, fun k ↦ ?_⟩
  have hk := congrFun hz₀ k
  simpa [Φ, Pi.single_apply, eq_comm] using hk

private lemma exists_orthogonal_extremePoint_of_isFiniteMultiSmooth
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    ∃ (x₀Star2 : StrongDual ℝ (StrongDual ℝ X)) (y₀Star : StrongDual ℝ Y),
      x₀Star2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ ∧
      y₀Star ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ∧
      y₀Star ∈ Z.orthogonalBilin (topDualPairing ℝ Y).flip ∧
      x₀Star2 (y₀Star.comp T_K.1) = ‖T_K.1‖ := by
  classical
  have hT1_ne : T_K.1 ≠ 0 := fun h0 ↦ hT.ne_zero (Subtype.ext h0)
  have hT1_pos : 0 < ‖T_K.1‖ := norm_pos_iff.mpr hT1_ne
  let K_Z : Submodule ℝ ↥(compactOperator (RingHom.id ℝ) X Y) :=
    (rangeSubspace X Z).comap (compactOperator (RingHom.id ℝ) X Y).subtypeL.toLinearMap
  have hperp_K : IsBirkhoffOrthogonalSubspace T_K K_Z :=
    isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le.mpr fun A hA ↦
      (isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le.mp hperp) A.1 hA
  obtain ⟨f₀, hf₀_ns, hf₀_zero⟩ :=
    (isBirkhoffOrthogonalSubspace_iff_exists_normingState hT.ne_zero).mp hperp_K
  obtain ⟨h, w, xStar2, yStar, hh_pos, hw_pos, _, hxStar2, hyStar, hval, hsum⟩ :=
    hT.exists_pos_sum_compactOperatorDualTensor hf₀_ns
  have hex_ann : ∃ i₀ : Fin h, yStar i₀ ∈ Z.orthogonalBilin (topDualPairing ℝ Y).flip := by
    by_contra hall
    push Not at hall
    have h_lift : ∀ i : Fin h,
        ∃ zStar ∈ (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ,
          hM.dualLift zStar = yStar i := by
      intro i
      rcases hM.extremePoints_dual_closedBall_subset (hyStar i) with h_im | h_orth
      · exact h_im
      · exact absurd h_orth.1.2 (hall i)
    let zStar : Fin h → StrongDual ℝ Z := fun i ↦ (h_lift i).choose
    have hzStar_ext : ∀ i, zStar i ∈ (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ :=
      fun i ↦ (h_lift i).choose_spec.1
    have hzStar_lift : ∀ i, hM.dualLift (zStar i) = yStar i :=
      fun i ↦ (h_lift i).choose_spec.2
    have hZ_nt : Nontrivial Z := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      let i0 : Fin h := ⟨0, hh_pos⟩
      have hz0 : zStar i0 = 0 := ContinuousLinearMap.ext fun z ↦ by
        rw [Subsingleton.elim z 0, map_zero, zero_apply]
      have hy0 : yStar i0 = 0 := by rw [← hzStar_lift i0, hz0, hM.dualLift.map_zero]
      have h0val := hval i0
      rw [hy0, ContinuousLinearMap.zero_comp, map_zero] at h0val
      linarith
    have hL1_Z : HasL1Property (StrongDual ℝ Z) := hasL1Property_strongDual_of_isL1Predual hL1
    let s : Setoid (Fin h) :=
      { r := fun i j ↦ zStar i = zStar j ∨ zStar i = -zStar j
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := by
              rintro i j (hij | hij)
              · exact Or.inl hij.symm
              · exact Or.inr (neg_eq_iff_eq_neg.mp hij.symm)
            trans := by
              rintro i j k (hij | hij) (hjk | hjk)
              · exact Or.inl (hij.trans hjk)
              · exact Or.inr (hij.trans hjk)
              · exact Or.inr (hij.trans (congrArg Neg.neg hjk))
              · exact Or.inl (by rw [hij, hjk, neg_neg]) } }
    let m : ℕ := Fintype.card (Quotient s)
    have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨Quotient.mk s ⟨0, hh_pos⟩⟩
    let eQ : Quotient s ≃ Fin m := Fintype.equivFin (Quotient s)
    let rep : Fin m → Fin h := fun k ↦ (eQ.symm k).out
    let g : Fin m → StrongDual ℝ Z := fun k ↦ zStar (rep k)
    have hg_ext : ∀ k, g k ∈ (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ :=
      fun k ↦ hzStar_ext (rep k)
    have hg_neq : ∀ k l : Fin m, k ≠ l → g k ≠ g l ∧ g k ≠ -g l := by
      intro k l hkl
      refine ⟨fun heq ↦ hkl ?_, fun heq ↦ hkl ?_⟩
      · have hmk : Quotient.mk s (rep k) = Quotient.mk s (rep l) :=
          Quotient.sound (Or.inl heq)
        rw [Quotient.out_eq, Quotient.out_eq] at hmk
        exact eQ.symm.injective hmk
      · have hmk : Quotient.mk s (rep k) = Quotient.mk s (rep l) :=
          Quotient.sound (Or.inr heq)
        rw [Quotient.out_eq, Quotient.out_eq] at hmk
        exact eQ.symm.injective hmk
    have hli : LinearIndependent ℝ g := (hasL1Property_iff.mp hL1_Z) m g hg_ext hg_neq
    let classOf : Fin h → Fin m := fun i ↦ eQ (Quotient.mk s i)
    have hzStar_or : ∀ i : Fin h, zStar i = g (classOf i) ∨ zStar i = -g (classOf i) := by
      intro i
      have hmk : Quotient.mk s (rep (classOf i)) = Quotient.mk s i := by
        dsimp only [rep, classOf]
        rw [Quotient.out_eq, eQ.symm_apply_apply]
      rcases Quotient.exact hmk with heq | heq
      · exact Or.inl heq.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp heq.symm)
    let ε : Fin h → ℝ := fun i ↦ if zStar i = g (classOf i) then 1 else -1
    have hzStar_sign : ∀ i : Fin h, zStar i = ε i • g (classOf i) := by
      intro i
      dsimp only [ε]
      split_ifs with heq
      · simpa using heq
      · rcases hzStar_or i with h1 | h2
        · exact absurd h1 heq
        · rw [neg_one_smul ℝ]
          exact h2
    have hyStar_sign : ∀ i : Fin h, yStar i = ε i • hM.dualLift (g (classOf i)) := fun i ↦ by
      rw [← hzStar_lift i, hzStar_sign i, map_smul]
    let k₀ : Fin m := ⟨0, hm_pos⟩
    let u₀ : StrongDual ℝ (StrongDual ℝ X) :=
      ∑ i ∈ Finset.univ.filter (fun i ↦ classOf i = k₀), (w i * ε i) • xStar2 i
    have hrep_mem : rep k₀ ∈ Finset.univ.filter (fun i ↦ classOf i = k₀) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [classOf, rep]
      rw [Quotient.out_eq, eQ.apply_symm_apply]
    have hw_sum_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ classOf i = k₀), w i :=
      lt_of_lt_of_le (hw_pos (rep k₀))
        (Finset.single_le_sum (fun i _ ↦ (hw_pos i).le) hrep_mem)
    have hu₀_eval :
        u₀ ((hM.dualLift (g k₀)).comp T_K.1) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ classOf i = k₀), w i) * ‖T_K.1‖ := by
      simp only [u₀, sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hci : classOf i = k₀ := (Finset.mem_filter.mp hi).2
      have hyi : yStar i = ε i • hM.dualLift (g k₀) := by rw [hyStar_sign i, hci]
      have hcomp : ε i • ((hM.dualLift (g k₀)).comp T_K.1) = (yStar i).comp T_K.1 := by
        rw [hyi, ContinuousLinearMap.smul_comp]
      calc (w i * ε i) * xStar2 i ((hM.dualLift (g k₀)).comp T_K.1)
          = w i * (ε i * xStar2 i ((hM.dualLift (g k₀)).comp T_K.1)) := by ring
        _ = w i * xStar2 i (ε i • ((hM.dualLift (g k₀)).comp T_K.1)) := by
            rw [map_smul, smul_eq_mul]
        _ = w i * xStar2 i ((yStar i).comp T_K.1) := by rw [hcomp]
        _ = w i * ‖T_K.1‖ := by rw [hval i]
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have hval0 : u₀ ((hM.dualLift (g k₀)).comp T_K.1) = 0 := by rw [h0]; rfl
      rw [hu₀_eval] at hval0
      have hpos : 0 < (∑ i ∈ Finset.univ.filter (fun i ↦ classOf i = k₀), w i) * ‖T_K.1‖ :=
        mul_pos hw_sum_pos hT1_pos
      linarith
    have hex_xStar : ∃ xStar : StrongDual ℝ X, u₀ xStar ≠ 0 := by
      by_contra hall_x
      push Not at hall_x
      exact hu₀_ne (ContinuousLinearMap.ext hall_x)
    obtain ⟨xStar, hxStar⟩ := hex_xStar
    obtain ⟨z₀, hz₀⟩ := exists_eval_eq_one_and_forall_ne_eq_zero_of_linearIndependent hli k₀
    let A : ↥(compactOperator (RingHom.id ℝ) X Y) :=
      ⟨xStar.smulRight (z₀ : Y), ContinuousLinearMap.isCompactOperator_smulRight xStar (z₀ : Y)⟩
    have hA_mem : A ∈ K_Z := smulRight_mem_rangeSubspace xStar z₀.2
    have hf₀A : f₀ A = 0 := hf₀_zero A hA_mem
    have hf₀A_eq : f₀ A = u₀ xStar := by
      rw [← hsum]
      simp only [sum_apply, smul_apply, smul_eq_mul,
        A, ContinuousLinearMap.compactOperatorDualTensor_apply_smulRight]
      have hterm : ∀ i : Fin h,
          w i * (yStar i (z₀ : Y) * xStar2 i xStar) =
            if classOf i = k₀ then (w i * ε i) * xStar2 i xStar else 0 := by
        intro i
        rw [hyStar_sign i]
        simp only [smul_apply, smul_eq_mul, hM.dualLift_apply_coe, hz₀]
        by_cases hci : classOf i = k₀
        · simp [hci]
          ring
        · simp [hci]
      simp_rw [hterm, ← Finset.sum_filter]
      simp [u₀]
    rw [hf₀A] at hf₀A_eq
    exact hxStar hf₀A_eq.symm
  obtain ⟨i₀, hi₀_ann⟩ := hex_ann
  exact ⟨xStar2 i₀, yStar i₀, hxStar2 i₀, hyStar i₀, hi₀_ann, hval i₀⟩

private theorem thm_gen_aux
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
    IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
    ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal ∧
      Metric.infDist (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  have hT1_ne : T_K.1 ≠ 0 := fun h0 ↦ hT.ne_zero (Subtype.ext h0)
  have hT1_pos : 0 < ‖T_K.1‖ := norm_pos_iff.mpr hT1_ne
  obtain ⟨x₀Star2, y₀Star, hx₀_ext, hy₀_ext, hy₀_ann, hpair⟩ :=
    exists_orthogonal_extremePoint_of_isFiniteMultiSmooth hL1 hM T_K hT hperp
  have hx₀_le : ‖x₀Star2‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_ext.1
  have hy₀_le : ‖y₀Star‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_ext.1
  have hcomp_le : ‖y₀Star.comp T_K.1‖ ≤ ‖T_K.1‖ :=
    (y₀Star.opNorm_comp_le T_K.1).trans (mul_le_of_le_one_left (norm_nonneg T_K.1) hy₀_le)
  have hpair_le : ‖T_K.1‖ ≤ ‖x₀Star2‖ * ‖y₀Star.comp T_K.1‖ := by
    calc ‖T_K.1‖ = x₀Star2 (y₀Star.comp T_K.1) := hpair.symm
      _ ≤ ‖x₀Star2 (y₀Star.comp T_K.1)‖ := Real.le_norm_self _
      _ ≤ ‖x₀Star2‖ * ‖y₀Star.comp T_K.1‖ := x₀Star2.le_opNorm _
  have hcomp_eq : ‖y₀Star.comp T_K.1‖ = ‖T_K.1‖ := by
    refine le_antisymm hcomp_le ?_
    have hmul : ‖T_K.1‖ ≤ 1 * ‖y₀Star.comp T_K.1‖ :=
      hpair_le.trans (mul_le_mul_of_nonneg_right hx₀_le (norm_nonneg _))
    linarith
  have hx₀_norm : ‖x₀Star2‖ = 1 := by
    refine le_antisymm hx₀_le ?_
    rw [hcomp_eq] at hpair_le
    exact (le_mul_iff_one_le_left hT1_pos).mp hpair_le
  have hy₀_ann_fn : ∀ z ∈ Z, y₀Star z = 0 := Submodule.mem_orthogonalBilin.mp hy₀_ann
  have hnorm_comp_le_sup : ‖y₀Star.comp T_K.1‖ ≤ localApproxSup T_K.1 Z := by
    refine ContinuousLinearMap.opNorm_le_bound _ (localApproxSup_nonneg T_K.1 Z) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : X := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
          inv_mul_cancel₀ hxpos.ne']
      have hu_bound : ‖(y₀Star.comp T_K.1) u‖ ≤ Metric.infDist (T_K.1 u) (Z : Set Y) := by
        refine (Metric.le_infDist ⟨0, Z.zero_mem⟩).mpr fun z hz ↦ ?_
        have hyz : y₀Star z = 0 := hy₀_ann_fn z hz
        calc ‖(y₀Star.comp T_K.1) u‖ = ‖y₀Star (T_K.1 u - z)‖ := by
              simp [ContinuousLinearMap.comp_apply, map_sub, hyz]
          _ ≤ ‖y₀Star‖ * ‖T_K.1 u - z‖ := y₀Star.le_opNorm _
          _ ≤ 1 * ‖T_K.1 u - z‖ := mul_le_mul_of_nonneg_right hy₀_le (norm_nonneg _)
          _ = dist (T_K.1 u) z := by rw [one_mul, dist_eq_norm]
      have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
      calc ‖(y₀Star.comp T_K.1) x‖ = ‖x‖ * ‖(y₀Star.comp T_K.1) u‖ := by
            conv_lhs => rw [hxu, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hxpos.le]
        _ ≤ ‖x‖ * Metric.infDist (T_K.1 u) (Z : Set Y) :=
            mul_le_mul_of_nonneg_left hu_bound hxpos.le
        _ ≤ ‖x‖ * localApproxSup T_K.1 Z :=
            mul_le_mul_of_nonneg_left (infDist_apply_le_localApproxSup hu_norm) hxpos.le
        _ = localApproxSup T_K.1 Z * ‖x‖ := mul_comm _ _
  have hT_dist_norm : Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = ‖T_K.1‖ :=
    infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hperp
  have h_i : Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z :=
    le_antisymm
      (hT_dist_norm.symm ▸ hcomp_eq.symm ▸ hnorm_comp_le_sup)
      (localApproxSup_le_infDist_rangeSubspace T_K.1 Z)
  have h_sub_ge : ∀ u ∈ Z.doubleOrthogonal, ‖T_K.1‖ ≤ ‖bidualOp T_K.1 x₀Star2 - u‖ := by
    intro u hu
    have huy : u y₀Star = 0 := (Z.mem_doubleOrthogonal_iff u).mp hu y₀Star hy₀_ann_fn
    calc ‖T_K.1‖ = x₀Star2 (y₀Star.comp T_K.1) := hpair.symm
      _ = (bidualOp T_K.1 x₀Star2 - u) y₀Star := by
          simp [bidualOp_apply, huy]
      _ ≤ ‖(bidualOp T_K.1 x₀Star2 - u) y₀Star‖ := Real.le_norm_self _
      _ ≤ ‖bidualOp T_K.1 x₀Star2 - u‖ * ‖y₀Star‖ := (bidualOp T_K.1 x₀Star2 - u).le_opNorm _
      _ ≤ ‖bidualOp T_K.1 x₀Star2 - u‖ * 1 := mul_le_mul_of_nonneg_left hy₀_le (norm_nonneg _)
      _ = ‖bidualOp T_K.1 x₀Star2 - u‖ := mul_one _
  have hTx₀_ge : ‖T_K.1‖ ≤ ‖bidualOp T_K.1 x₀Star2‖ := by
    simpa using h_sub_ge 0 Z.doubleOrthogonal.zero_mem
  have hTx₀_le : ‖bidualOp T_K.1 x₀Star2‖ ≤ ‖T_K.1‖ := by
    calc ‖bidualOp T_K.1 x₀Star2‖ ≤ ‖bidualOp T_K.1‖ * ‖x₀Star2‖ := (bidualOp T_K.1).le_opNorm _
      _ = ‖T_K.1‖ := by rw [norm_bidualOp, hx₀_norm, mul_one]
  have hTx₀_norm : ‖bidualOp T_K.1 x₀Star2‖ = ‖bidualOp T_K.1‖ :=
    (le_antisymm hTx₀_le hTx₀_ge).trans (norm_bidualOp T_K.1).symm
  have hx₀_att : x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff (bidualOp T_K.1)).mpr ⟨hx₀_norm, hTx₀_norm⟩
  have hx₀_perp : IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal :=
    isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le.mpr fun u hu ↦ by
      rw [hTx₀_norm, norm_bidualOp]
      exact h_sub_ge u hu
  have h_iii : IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) :=
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hx₀_att hx₀_perp
  have h_bidual_dist :
      Metric.infDist (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        ‖T_K.1‖ :=
    (infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr h_iii).trans (norm_bidualOp T_K.1)
  have h_pt_dist :
      Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        ‖T_K.1‖ := by
    rw [infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hx₀_perp, hTx₀_norm, norm_bidualOp]
  have h_bidual_sup : localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal = ‖T_K.1‖ :=
    le_antisymm
      ((localApproxSup_le_infDist_rangeSubspace (bidualOp T_K.1) Z.doubleOrthogonal).trans_eq
        h_bidual_dist)
      (h_pt_dist ▸ infDist_apply_le_localApproxSup hx₀_norm)
  refine ⟨h_i, h_iii, x₀Star2, ⟨hx₀_att, hx₀_ext⟩, hx₀_perp, ?_, ?_, ?_⟩
  · exact h_bidual_dist.trans h_bidual_sup.symm
  · exact h_bidual_sup.trans h_pt_dist.symm
  · exact h_pt_dist.trans hT_dist_norm.symm

end Helpers

/-! ### $M$-ideal minimax theorem -/

section Theorem22

/-- For real normed spaces `X, Y`, an $L^1$-predual $M$-ideal `Z ≤ Y`, and a compact finite-order
multi-smooth operator `T_K` with `T_K.1 ⊥_B rangeSubspace X Z`, establishes the global-to-local
distance formula, bidual operator orthogonality, and a bidual norm-attaining vector `x₀Star2`
witnessing both `bidualOp T_K.1 x₀Star2 ⊥_B Z.doubleOrthogonal` and the full four-term
bidual-to-operator distance equality. -/
theorem thm_gen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
    IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
    ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet,
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal ∧
      Metric.infDist (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  obtain ⟨h_i, h_iii, x₀Star2, ⟨hx₀_att, _⟩, h_iv⟩ := thm_gen_aux hL1 hM T_K hT hperp
  exact ⟨h_i, h_iii, x₀Star2, hx₀_att, h_iv⟩

/-- Extreme-point refinement of `thm_gen`: the bidual witness `x₀Star2` can always be chosen in
`(bidualOp T_K.1).normAttainmentSet ∩ (Metric.closedBall 0 1).extremePoints ℝ` (without needing
smoothness of `StrongDual ℝ X`). -/
theorem thm_gen_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
    IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
    ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal ∧
      Metric.infDist (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
  thm_gen_aux hL1 hM T_K hT hperp

/-- Bounded-operator form of `thm_gen` for `T : X →L[ℝ] Y` satisfying `IsCompactOperator T` and
`NormedSpace.IsFiniteMultiSmooth T`. -/
theorem thm_gen_of_clm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T : X →L[ℝ] Y) (hT_comp : IsCompactOperator T)
    (hT_ms : NormedSpace.IsFiniteMultiSmooth T)
    (hperp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z)) :
    Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
    IsBirkhoffOrthogonalSubspace (bidualOp T)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
    ∃ x₀Star2 ∈ (bidualOp T).normAttainmentSet,
      IsBirkhoffOrthogonalSubspace (bidualOp T x₀Star2) Z.doubleOrthogonal ∧
      Metric.infDist (bidualOp T)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
  thm_gen hL1 hM ⟨T, hT_comp⟩ (hT_ms.compactOperatorSubtype hT_comp) hperp

/-- Bounded-operator extreme-point form of `thm_gen_extreme`. -/
theorem thm_gen_clm_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T : X →L[ℝ] Y) (hT_comp : IsCompactOperator T)
    (hT_ms : NormedSpace.IsFiniteMultiSmooth T)
    (hperp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z)) :
    Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
    IsBirkhoffOrthogonalSubspace (bidualOp T)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
    ∃ x₀Star2 ∈ (bidualOp T).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      IsBirkhoffOrthogonalSubspace (bidualOp T x₀Star2) Z.doubleOrthogonal ∧
      Metric.infDist (bidualOp T)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
  thm_gen_extreme hL1 hM ⟨T, hT_comp⟩
    (hT_ms.compactOperatorSubtype hT_comp) hperp

end Theorem22

/-! ### Best approximation to a compact operator out of `rangeSubspace X Z` -/

section Corollary23

private theorem cor_bestApprox_mIdeal_aux
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    {T S : X →L[ℝ] Y} (hT : IsCompactOperator T)
    (hS : S ∈ NormedSpace.metricProjSet (rangeSubspace X Z : Set (X →L[ℝ] Y)) T)
    (hTS : NormedSpace.IsFiniteMultiSmooth (T - S)) :
    Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
    ∃ x₀Star2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      Metric.infDist (bidualOp T)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  have hTS_ne : T - S ≠ 0 := hTS.ne_zero
  have _ : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hTS_ne (ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero])
  have hT_sub_dist : ‖T - S‖ = Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
    (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hS).2
  have h_ando : Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z := by
    rw [rangeSubspace_def, localApproxSup_def]
    exact hM.infDist_compactOperator_eq_iSup_infDist hL1 T hT
  have h_norm_eq_sup : ‖T - S‖ = localApproxSup T Z := hT_sub_dist.trans h_ando
  obtain ⟨x₀Star2, hx₀_extr, hx₀_att⟩ :=
    hM.exists_extremePoint_bidual_infDist_of_isCompactOperator T hT
  obtain ⟨h_eq1, h_eq2, h_eq3⟩ :=
    hM.iSup_bidual_infDist_doubleOrthogonal_eq (X := X) (𝕜 := ℝ) T
  have h_eq1' :
      Metric.infDist (bidualOp T)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        ‖(ContinuousLinearMap.precomp ℝ hM.lProjection :
            StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)).comp
          (bidualOp T)‖ := by
    simpa [rangeSubspace_def, bidualOp_def] using h_eq1
  have h_eq2' :
      ‖(ContinuousLinearMap.precomp ℝ hM.lProjection :
            StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)).comp
          (bidualOp T)‖ = localApproxSup (bidualOp T) Z.doubleOrthogonal := by
    simpa [localApproxSup_def, bidualOp_def] using h_eq2
  have h_eq3' :
      localApproxSup (bidualOp T) Z.doubleOrthogonal = localApproxSup T Z := by
    simpa [localApproxSup_def, bidualOp_def] using h_eq3
  have hx₀_att' :
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        ‖(ContinuousLinearMap.precomp ℝ hM.lProjection :
            StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)).comp
          (bidualOp T)‖ := by
    simpa [bidualOp_def] using hx₀_att
  have h_att_eq_norm :
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        ‖T - S‖ :=
    hx₀_att'.trans (h_eq2'.trans (h_eq3'.trans h_norm_eq_sup.symm))
  refine ⟨h_ando, x₀Star2, hx₀_extr, ?_, ?_, ?_⟩
  · exact h_eq1'.trans h_eq2'
  · exact h_eq2'.symm.trans hx₀_att'.symm
  · exact h_att_eq_norm.trans hT_sub_dist

/-- For a compact operator `T : X →L[ℝ] Y`, an $L^1$-predual $M$-ideal `Z ≤ Y`, and a best
approximation `S ∈ metricProjSet (rangeSubspace X Z) T` with `T - S` multi-smooth of finite order,
the minimax distance formula and unit-sphere bidual distance chain hold (without assuming
compactness of `S` or completeness of `X`). -/
theorem cor_bestApprox_mIdeal
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    {T S : X →L[ℝ] Y} (hT : IsCompactOperator T)
    (hS : S ∈ NormedSpace.metricProjSet (rangeSubspace X Z : Set (X →L[ℝ] Y)) T)
    (hTS : NormedSpace.IsFiniteMultiSmooth (T - S)) :
    Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
    ∃ x₀Star2 ∈ Metric.sphere (0 : StrongDual ℝ (StrongDual ℝ X)) 1,
      Metric.infDist (bidualOp T)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  have hTS_ne : T - S ≠ 0 := hTS.ne_zero
  have _ : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hTS_ne (ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero])
  have _ : Nontrivial (StrongDual ℝ X) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨f, hf1, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    exact ⟨⟨f, 0, fun h0 ↦ by simp [h0] at hf1⟩⟩
  have _ : Nontrivial (StrongDual ℝ (StrongDual ℝ X)) := by
    obtain ⟨f, hf⟩ := exists_ne (0 : StrongDual ℝ X)
    obtain ⟨Φ, hΦ1, _⟩ := exists_dual_vector ℝ f (norm_ne_zero_iff.mpr hf)
    exact ⟨⟨Φ, 0, fun h0 ↦ by simp [h0] at hΦ1⟩⟩
  obtain ⟨h_i, x₀Star2, hx₀_extr, h_ii⟩ := cor_bestApprox_mIdeal_aux hL1 hM hT hS hTS
  exact ⟨h_i, x₀Star2, extremePoints_closedBall_subset_sphere hx₀_extr, h_ii⟩

/-- Extreme-point refinement of `cor_bestApprox_mIdeal`: the bidual vector `x₀Star2` can always be
chosen in `(Metric.closedBall 0 1).extremePoints ℝ` (without needing smoothness of
`StrongDual ℝ X`). -/
theorem cor_bestApprox_mIdeal_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    {T S : X →L[ℝ] Y} (hT : IsCompactOperator T)
    (hS : S ∈ NormedSpace.metricProjSet (rangeSubspace X Z : Set (X →L[ℝ] Y)) T)
    (hTS : NormedSpace.IsFiniteMultiSmooth (T - S)) :
    Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
    ∃ x₀Star2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      Metric.infDist (bidualOp T)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
  cor_bestApprox_mIdeal_aux hL1 hM hT hS hTS

end Corollary23

/-! ### Reflexive domain attainment -/

section Corollary24

/-- Under the hypotheses of `thm_gen` together with reflexivity of `X`
(`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`), there exists
`x₀ ∈ T_K.1.normAttainmentSet` such that
`d(T_K.1, rangeSubspace X Z) = localApproxSup T_K.1 Z = d(T_K.1 x₀, Z)`,
`J_Y (T_K.1 x₀) ⊥_B Z.doubleOrthogonal`, `T_K.1 x₀ ⊥_B Z`, and
`(J_Y.comp T_K.1) ⊥_B rangeSubspace X Z.doubleOrthogonal`. -/
theorem cor_reflexive_mIdeal
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z))
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    ∃ x₀ ∈ T_K.1.normAttainmentSet,
      (Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
        localApproxSup T_K.1 Z = Metric.infDist (T_K.1 x₀) (Z : Set Y)) ∧
      (IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x₀))
          Z.doubleOrthogonal ∧
        IsBirkhoffOrthogonalSubspace (T_K.1 x₀) Z) ∧
      IsBirkhoffOrthogonalSubspace ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1)
        (rangeSubspace X Z.doubleOrthogonal) := by
  have hnorm_JY : ∀ y : Y, ‖NormedSpace.inclusionInDoubleDual ℝ Y y‖ = ‖y‖ :=
    fun y ↦ (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map y
  obtain ⟨h_i, _, x₀Star2, hx₀_att, hx₀_perp, _, _, h_pt_dist⟩ :=
    thm_gen hL1 hM T_K hT hperp
  obtain ⟨x₀, hx₀_eq⟩ := hX x₀Star2
  obtain ⟨hx₀Star2_norm, hx₀Star2_val⟩ :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff (bidualOp T_K.1)).mp hx₀_att
  have hx₀_norm : ‖x₀‖ = 1 := by
    calc ‖x₀‖ = ‖NormedSpace.inclusionInDoubleDual ℝ X x₀‖ :=
          ((NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x₀).symm
      _ = ‖x₀Star2‖ := by rw [hx₀_eq]
      _ = 1 := hx₀Star2_norm
  have hJY_eq :
      NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x₀) = bidualOp T_K.1 x₀Star2 := by
    rw [← hx₀_eq, bidualOp_inclusionInDoubleDual]
  have hTx₀_norm : ‖T_K.1 x₀‖ = ‖T_K.1‖ := by
    calc ‖T_K.1 x₀‖ = ‖NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x₀)‖ :=
          (hnorm_JY (T_K.1 x₀)).symm
      _ = ‖bidualOp T_K.1 x₀Star2‖ := by rw [hJY_eq]
      _ = ‖bidualOp T_K.1‖ := hx₀Star2_val
      _ = ‖T_K.1‖ := norm_bidualOp T_K.1
  have hx₀_mem_att : x₀ ∈ T_K.1.normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff T_K.1).mpr ⟨hx₀_norm, hTx₀_norm⟩
  have h_le_dist :
      Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ≤
        Metric.infDist (T_K.1 x₀) (Z : Set Y) := by
    refine (Metric.le_infDist ⟨0, Z.zero_mem⟩).mpr fun z hz ↦ ?_
    have hz_dd : NormedSpace.inclusionInDoubleDual ℝ Y z ∈ Z.doubleOrthogonal :=
      Z.inclusionInDoubleDual_mem_doubleOrthogonal hz
    calc Metric.infDist (bidualOp T_K.1 x₀Star2)
            (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y)))
        ≤ dist (bidualOp T_K.1 x₀Star2) (NormedSpace.inclusionInDoubleDual ℝ Y z) :=
            Metric.infDist_le_dist_of_mem hz_dd
      _ = ‖NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x₀ - z)‖ := by
            rw [← hJY_eq, dist_eq_norm, map_sub]
      _ = dist (T_K.1 x₀) z := by
            rw [hnorm_JY, dist_eq_norm]
  have h_sup_eq_apply : localApproxSup T_K.1 Z = Metric.infDist (T_K.1 x₀) (Z : Set Y) :=
    le_antisymm
      (h_i.symm.trans h_pt_dist.symm |>.trans_le h_le_dist)
      (infDist_apply_le_localApproxSup hx₀_norm)
  have hx₀_perp_Zdd :
      IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x₀))
        Z.doubleOrthogonal := by
    rwa [hJY_eq]
  have hx₀_perp_Z : IsBirkhoffOrthogonalSubspace (T_K.1 x₀) Z :=
    (isBirkhoffOrthogonalSubspace_apply_of_infDist_eq (mem_sphere_zero_iff_norm.mpr hx₀_norm)
      (h_i.trans h_sup_eq_apply) hperp).1
  have hcomp_norm : ‖(NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1‖ = ‖T_K.1‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_K.1) fun x ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hnorm_JY]
      exact T_K.1.le_opNorm x
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h := ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1).le_opNorm x
      rwa [ContinuousLinearMap.comp_apply, hnorm_JY] at h
  have hx₀_comp_att : x₀ ∈ ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1).normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff _).mpr ⟨hx₀_norm, by
      rw [ContinuousLinearMap.comp_apply, hnorm_JY, hTx₀_norm, hcomp_norm]⟩
  have h_iii : IsBirkhoffOrthogonalSubspace ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1)
      (rangeSubspace X Z.doubleOrthogonal) :=
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hx₀_comp_att
      hx₀_perp_Zdd
  exact ⟨x₀, hx₀_mem_att, ⟨h_i, h_sup_eq_apply⟩, ⟨hx₀_perp_Zdd, hx₀_perp_Z⟩, h_iii⟩

/-- Bounded-operator form of `cor_reflexive_mIdeal`. -/
theorem cor_reflexive_mIdeal_of_clm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T : X →L[ℝ] Y) (hT_comp : IsCompactOperator T)
    (hT_ms : NormedSpace.IsFiniteMultiSmooth T)
    (hperp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z))
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    ∃ x₀ ∈ T.normAttainmentSet,
      (Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
        localApproxSup T Z = Metric.infDist (T x₀) (Z : Set Y)) ∧
      (IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T x₀))
          Z.doubleOrthogonal ∧
        IsBirkhoffOrthogonalSubspace (T x₀) Z) ∧
      IsBirkhoffOrthogonalSubspace ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T)
        (rangeSubspace X Z.doubleOrthogonal) :=
  cor_reflexive_mIdeal hL1 hM ⟨T, hT_comp⟩ (hT_ms.compactOperatorSubtype hT_comp) hperp hX

end Corollary24

/-! ### Birkhoff--James orthogonality equivalence ($M$-ideal case) -/

section Remark28

/-- For real normed spaces `X, Y`, an $L^1$-predual $M$-ideal `Z ≤ Y`, and a compact finite-order
multi-smooth operator `T_K`, orthogonality `T_K.1 ⊥_B rangeSubspace X Z`, existence of
`x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet` with `bidualOp T_K.1 x₀Star2 ⊥_B Z.doubleOrthogonal`,
and `bidualOp T_K.1 ⊥_B rangeSubspace X^{**} Z.doubleOrthogonal` are equivalent. -/
theorem tfae_birkhoffOrthogonal_mIdeal
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K) :
    List.TFAE
      [IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z),
        ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet,
          IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal,
        IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal)] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨_, _, x₀Star2, hx₀_att, hx₀_perp, _⟩ := thm_gen hL1 hM T_K hT h1
    exact ⟨x₀Star2, hx₀_att, hx₀_perp⟩
  tfae_have 2 → 3 := fun ⟨x₀Star2, hx₀_att, hx₀_perp⟩ ↦
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hx₀_att hx₀_perp
  tfae_have 3 → 1 := fun h3 ↦
    isBirkhoffOrthogonalSubspace_of_bidualOp h3
  tfae_finish

/-- Extreme-point refinement of `tfae_birkhoffOrthogonal_mIdeal`: the middle condition restricts
`x₀Star2` to `(bidualOp T_K.1).normAttainmentSet ∩ (Metric.closedBall 0 1).extremePoints ℝ`
(without needing smoothness of `StrongDual ℝ X`). -/
theorem tfae_birkhoffOrthogonal_mIdeal_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z) (hM : Z.IsMIdeal)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K) :
    List.TFAE
      [IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z),
        ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
            (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
          IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal,
        IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal)] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨_, _, x₀Star2, hx₀_att, hx₀_perp, _⟩ :=
      thm_gen_extreme hL1 hM T_K hT h1
    exact ⟨x₀Star2, hx₀_att, hx₀_perp⟩
  tfae_have 2 → 3 := fun ⟨x₀Star2, hx₀_att, hx₀_perp⟩ ↦
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hx₀_att.1 hx₀_perp
  tfae_have 3 → 1 := fun h3 ↦
    isBirkhoffOrthogonalSubspace_of_bidualOp h3
  tfae_finish

end Remark28

end Papers.arxiv_2203_10266
