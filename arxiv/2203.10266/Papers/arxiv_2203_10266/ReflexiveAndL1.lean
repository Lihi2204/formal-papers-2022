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
public import PaperLib.Analysis.Normed.MStructureExtreme
public import PaperLib.Analysis.NormedSpace.CompactOperatorDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_10266.Defs
public import Papers.arxiv_2203_10266.L1Property

import PaperLib.Analysis.PolyhedralBanach.SequenceBall
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Minimax Distance Formulae for $L^1$-Property Biduals, Reflexive Domains, and $\ell_1^n$

This module formalizes the $L^1$-property bidual minimax theorem, the reflexive extreme-point
norm-attainment theorem, and the $\ell_1^n$ minimax and proximinality corollaries from Arpita Mal,
*An approximation problem in the space of bounded operators*:

## Main declarations

- `thm_propl1` and `thm_propl1_of_clm`: when `X**` has the $L^1$-property and `T` is a
  finite-order multi-smooth compact operator with `T ⊥_B rangeSubspace X Z`, the minimax distance
  formula holds, an extreme point `x₀** ∈ M_{T**} ∩ E_{X**}` satisfies `T** x₀** ⊥_B Z⊥⊥`,
  `T** ⊥_B rangeSubspace X** Z⊥⊥`, and all four bidual/primal distances coincide.
- `thm_propl1_dual_of_isL1Predual` and `thm_propl1_of_hasALNorm`: specializations to duals of
  $L^1$-preduals and abstract $L_1$-spaces.
- `tfae_birkhoffOrthogonal_l1Property`: `List.TFAE` equivalence between
  `T ⊥_B rangeSubspace X Z`, `∃ x₀** ∈ M_{T**} ∩ E_{X**}, T** x₀** ⊥_B Z⊥⊥`, and
  `T** ⊥_B rangeSubspace X** Z⊥⊥`.
- `thm_reflexive_independent_extreme` and `thm_reflexive_independent_extreme_of_clm`: for reflexive
  `X` when `M_T ∩ E_X = {± v_i}` with `v` linearly independent, the local approximation supremum is
  attained at an extreme point `x₀ ∈ M_T ∩ E_X` satisfying `T x₀ ⊥_B Z⊥⊥` and
  `T ⊥_B rangeSubspace X Z⊥⊥`.
- `cor_piLp_one_minimax`, `cor_piLp_one_minimax_of_isSmoothNorm`, `cor_piLp_one_isProximinal`, and
  `cor_piLp_one_isProximinal_of_isSmoothNorm`: minimax attainment and proximinality descent for
  bounded operators out of $\ell_1^n$.
- `witness_joint_piLp_one_euclidean`: non-vacuity joint witness on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`
  into `EuclideanSpace ℝ (Fin 2)` verified under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2203.10266v1`):
* Theorem 2.6 (`main.tex:244-249`): `thm_propl1`, `thm_propl1_of_clm`.
* Remark 2.7 (`main.tex:250-252`): `thm_propl1_dual_of_isL1Predual`,
  `thm_propl1_of_hasALNorm`.
* Remark 2.8, $L^1$-property case (`main.tex:253-256`):
  `tfae_birkhoffOrthogonal_l1Property`.
* Theorem 2.9 (`main.tex:261-289`): `thm_reflexive_independent_extreme`,
  `thm_reflexive_independent_extreme_of_clm`.
* Corollary 2.10 (`main.tex:292-305`): `cor_piLp_one_minimax`,
  `cor_piLp_one_minimax_of_isSmoothNorm`.
* Corollary 2.11 (`main.tex:307-313`): `cor_piLp_one_isProximinal`,
  `cor_piLp_one_isProximinal_of_isSmoothNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_10266

open scoped InnerProductSpace

/-! ### Helper lemmas for compact-operator norming states, sign-grouping, and separation -/

section Helpers

private lemma compactOperator_dualRestrict_mem_normingStates
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T_K : ↥(compactOperator (RingHom.id ℝ) X Y)} (hT : T_K ≠ 0)
    {f₀ : StrongDual ℝ (X →L[ℝ] Y)}
    (hf₀ : f₀ ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ (X →L[ℝ] Y) T_K.1) :
    (compactOperator (RingHom.id ℝ) X Y).dualRestrictL f₀ ∈
      PaperLib.BishopPhelpsBollobas.normingStates ℝ ↥(compactOperator (RingHom.id ℝ) X Y) T_K := by
  obtain ⟨hf₀_norm, hf₀_att⟩ := PaperLib.BishopPhelpsBollobas.mem_normingStates_iff.mp hf₀
  let K := compactOperator (RingHom.id ℝ) X Y
  have hle : ‖K.dualRestrictL f₀‖ ≤ 1 :=
    (K.norm_dualRestrictL_le f₀).trans_eq hf₀_norm
  have hTK_pos : 0 < ‖T_K‖ := norm_pos_iff.mpr hT
  have heval : K.dualRestrictL f₀ T_K = ‖T_K‖ := by
    simpa [K, Submodule.dualRestrictL_apply] using hf₀_att
  have hge : 1 ≤ ‖K.dualRestrictL f₀‖ := by
    have hle' : ‖T_K‖ ≤ ‖K.dualRestrictL f₀‖ * ‖T_K‖ := by
      calc
        ‖T_K‖ = K.dualRestrictL f₀ T_K := heval.symm
        _ ≤ |K.dualRestrictL f₀ T_K| := le_abs_self _
        _ = ‖K.dualRestrictL f₀ T_K‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖K.dualRestrictL f₀‖ * ‖T_K‖ := (K.dualRestrictL f₀).le_opNorm T_K
    exact le_of_mul_le_mul_right (by simpa using hle') hTK_pos
  exact PaperLib.BishopPhelpsBollobas.mem_normingStates_iff.mpr ⟨le_antisymm hle hge, heval⟩

private lemma group_extremePoints_modulo_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ} (hh : 0 < h) (x : Fin h → E)
    (hx_ext : ∀ i, x i ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ)
    (hL1 : HasL1Property E) :
    ∃ (m : ℕ) (g : Fin m → E) (cls : Fin h → Fin m) (ε : Fin h → ℝ),
      0 < m ∧ LinearIndependent ℝ g ∧
      (∀ a, g a ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) ∧
      (∀ i, x i = ε i • g (cls i)) ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ a, ∃ i, cls i = a) := by
  classical
  let R : Fin h → Fin h → Prop := fun i j ↦ x i = x j ∨ x i = -x j
  have hR_equiv : Equivalence R :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun hij ↦ hij.elim (fun h1 ↦ Or.inl h1.symm)
        (fun h1 ↦ Or.inr (neg_eq_iff_eq_neg.mp h1.symm))
      trans := fun hij hjk ↦ by
        rcases hij with h1 | h1 <;> rcases hjk with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (h1.trans (congrArg Neg.neg h2))
        · exact Or.inl (h1.trans (by rw [h2, neg_neg])) }
  let S : Setoid (Fin h) := ⟨R, hR_equiv⟩
  let Q := Quotient S
  let m : ℕ := Fintype.card Q
  have _ : Nonempty Q := ⟨Quotient.mk S ⟨0, hh⟩⟩
  have hm_pos : 0 < m := Fintype.card_pos
  let eQ : Fin m ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin m → Fin h := fun a ↦ Quotient.out (eQ a)
  let g : Fin m → E := fun a ↦ x (rep a)
  let cls : Fin h → Fin m := fun i ↦ eQ.symm (Quotient.mk S i)
  let ε : Fin h → ℝ := fun i ↦ if x i = g (cls i) then 1 else -1
  have hg_ext : ∀ a, g a ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ :=
    fun a ↦ hx_ext (rep a)
  have hg_neq : ∀ a b : Fin m, a ≠ b → g a ≠ g b ∧ g a ≠ -g b := by
    intro a b hab
    refine ⟨fun heq ↦ hab (eQ.injective ?_), fun heq ↦ hab (eQ.injective ?_)⟩
    · rw [← Quotient.out_eq (eQ a), ← Quotient.out_eq (eQ b)]
      exact Quotient.sound (Or.inl heq)
    · rw [← Quotient.out_eq (eQ a), ← Quotient.out_eq (eQ b)]
      exact Quotient.sound (Or.inr heq)
  have hg_li : LinearIndependent ℝ g := (hasL1Property_iff.mp hL1) m g hg_ext hg_neq
  have hcls_rep : ∀ i, x i = ε i • g (cls i) := by
    intro i
    have hq : Quotient.mk S i = Quotient.mk S (rep (cls i)) := by
      simp [rep, cls, Quotient.out_eq]
    have hrel : R i (rep (cls i)) := Quotient.exact hq
    dsimp only [ε]
    split_ifs with heq
    · simpa using heq
    · rcases hrel with h1 | h1
      · exact absurd h1 heq
      · simpa [g] using h1
  have hε_pm : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    dsimp only [ε]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcls_surj : ∀ a, ∃ i, cls i = a := fun a ↦ ⟨rep a, by simp [cls, rep, Quotient.out_eq]⟩
  exact ⟨m, g, cls, ε, hm_pos, hg_li, hg_ext, hcls_rep, hε_pm, hcls_surj⟩

private lemma exists_apply_eq_one_and_forall_ne_eq_zero_of_linearIndependent_strongDual
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {g : Fin m → StrongDual ℝ F} (hg : LinearIndependent ℝ g) (a₀ : Fin m) :
    ∃ x : F, g a₀ x = 1 ∧ ∀ a : Fin m, a ≠ a₀ → g a x = 0 := by
  let Φ : F →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x a ↦ g a x
      map_add' := fun x y ↦ by ext a; simp
      map_smul' := fun c x ↦ by ext a; simp }
  have hrange_top : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨u, hu⟩ : ∃ u : Fin m → ℝ, u ∉ LinearMap.range Φ := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun y _ ↦ hall y)
    have hclosed : IsClosed (LinearMap.range Φ : Set (Fin m → ℝ)) :=
      Submodule.isClosed_of_finiteDimensional (LinearMap.range Φ)
    obtain ⟨ψ, r, hR_lt, hr_lt⟩ :=
      geometric_hahn_banach_closed_point (LinearMap.range Φ).convex hclosed hu
    have hr_pos : 0 < r := by simpa using hR_lt 0 (LinearMap.range Φ).zero_mem
    have hR_zero : ∀ y ∈ LinearMap.range Φ, ψ y = 0 := by
      intro y hy
      by_contra hψy
      have hmem : (r / ψ y) • y ∈ LinearMap.range Φ :=
        (LinearMap.range Φ).smul_mem (r / ψ y) hy
      have hlt := hR_lt ((r / ψ y) • y) hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hψy] at hlt
      exact lt_irrefl r hlt
    let c : Fin m → ℝ := fun a ↦ ψ (Pi.single a 1)
    have hψ_eval : ∀ y : Fin m → ℝ, ψ y = ∑ a : Fin m, y a * c a := by
      intro y
      have hy_decomp : y = ∑ a : Fin m, y a • Pi.single a (1 : ℝ) := by
        ext b
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_decomp, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [c, smul_eq_mul]
    have hcomb : ∑ a : Fin m, c a • g a = 0 := by
      ext x
      have h0 : ψ (Φ x) = 0 := hR_zero (Φ x) ⟨x, rfl⟩
      rw [hψ_eval (Φ x)] at h0
      simpa [Φ, mul_comm] using h0
    have hc_zero : ∀ a : Fin m, c a = 0 := (Fintype.linearIndependent_iff.mp hg) c hcomb
    have hψu : ψ u = 0 := by
      rw [hψ_eval u]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hc_zero a]
    linarith
  have hsingle : Pi.single a₀ (1 : ℝ) ∈ LinearMap.range Φ := hrange_top ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := hsingle
  refine ⟨x, ?_, fun a ha ↦ ?_⟩
  · have h0 := congrFun hx a₀
    simpa [Φ] using h0
  · have ha' := congrFun hx a
    simpa [Φ, Pi.single_apply, ha] using ha'

private lemma opNorm_comp_le_localApproxSup_of_annihilates
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {yStar : StrongDual ℝ Y}
    (hyStar_norm : ‖yStar‖ ≤ 1) (hyStar_ann : ∀ z ∈ Z, yStar z = 0) :
    ‖yStar.comp T‖ ≤ localApproxSup T Z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (localApproxSup_nonneg T Z) fun x ↦ ?_
  by_cases hx0 : ‖x‖ = 0
  · have hle0 : ‖(yStar.comp T) x‖ ≤ ‖yStar.comp T‖ * ‖x‖ := (yStar.comp T).le_opNorm x
    rw [hx0, mul_zero] at hle0
    simpa [hx0] using hle0
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let u : X := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hdist_u : ‖(yStar.comp T) u‖ ≤ Metric.infDist (T u) (Z : Set Y) := by
      refine (Metric.le_infDist ⟨0, Z.zero_mem⟩).mpr fun z hz ↦ ?_
      calc
        ‖(yStar.comp T) u‖ = |yStar (T u)| := by simp [Real.norm_eq_abs]
        _ = |yStar (T u - z)| := by rw [map_sub, hyStar_ann z hz, sub_zero]
        _ = ‖yStar (T u - z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖yStar‖ * ‖T u - z‖ := yStar.le_opNorm _
        _ ≤ 1 * ‖T u - z‖ := mul_le_mul_of_nonneg_right hyStar_norm (norm_nonneg _)
        _ = dist (T u) z := by rw [one_mul, dist_eq_norm]
    have hle_u : ‖(yStar.comp T) u‖ ≤ localApproxSup T Z :=
      hdist_u.trans (infDist_apply_le_localApproxSup hu_norm)
    have hmul := mul_le_mul_of_nonneg_right hle_u hx_pos.le
    have hx_eq : ‖(yStar.comp T) u‖ * ‖x‖ = ‖(yStar.comp T) x‖ := by
      calc
        ‖(yStar.comp T) u‖ * ‖x‖ = ‖‖x‖⁻¹ • (yStar.comp T) x‖ * ‖x‖ := by
          simp [u]
        _ = (‖x‖⁻¹ * ‖(yStar.comp T) x‖) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        _ = ‖(yStar.comp T) x‖ := by
          rw [mul_assoc, mul_comm ‖(yStar.comp T) x‖, ← mul_assoc,
            inv_mul_cancel₀ hx_pos.ne', one_mul]
    rwa [hx_eq] at hmul

private lemma isBirkhoffOrthogonalSubspace_bidual_doubleOrthogonal_of_annihilates
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : T ≠ 0) {Z : Submodule ℝ Y}
    {xStar2 : StrongDual ℝ (StrongDual ℝ X)} (hxStar2_norm : ‖xStar2‖ ≤ 1)
    {yStar : StrongDual ℝ Y} (hyStar_norm : ‖yStar‖ ≤ 1)
    (hyStar_ann : ∀ z ∈ Z, yStar z = 0)
    (hatt : xStar2 (yStar.comp T) = ‖T‖) :
    IsBirkhoffOrthogonalSubspace (bidualOp T xStar2) Z.doubleOrthogonal ∧
      xStar2 ∈ (bidualOp T).normAttainmentSet ∧
      Metric.infDist (bidualOp T xStar2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) = ‖T‖ := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hnorm_le : ‖bidualOp T xStar2‖ ≤ ‖T‖ := by
    calc
      ‖bidualOp T xStar2‖ ≤ ‖bidualOp T‖ * ‖xStar2‖ := (bidualOp T).le_opNorm xStar2
      _ = ‖T‖ * ‖xStar2‖ := by rw [norm_bidualOp]
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hxStar2_norm (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hnorm_ge : ‖T‖ ≤ ‖bidualOp T xStar2‖ := by
    calc
      ‖T‖ = |xStar2 (yStar.comp T)| := by rw [hatt, abs_of_nonneg (norm_nonneg T)]
      _ = ‖bidualOp T xStar2 yStar‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖bidualOp T xStar2‖ * ‖yStar‖ := (bidualOp T xStar2).le_opNorm yStar
      _ ≤ ‖bidualOp T xStar2‖ * 1 := mul_le_mul_of_nonneg_left hyStar_norm (norm_nonneg _)
      _ = ‖bidualOp T xStar2‖ := mul_one _
  have hbx_norm : ‖bidualOp T xStar2‖ = ‖T‖ := le_antisymm hnorm_le hnorm_ge
  have hx_ge_one : 1 ≤ ‖xStar2‖ := by
    have hop : ‖T‖ ≤ ‖bidualOp T‖ * ‖xStar2‖ := by
      rw [← hbx_norm]
      exact (bidualOp T).le_opNorm xStar2
    rw [norm_bidualOp] at hop
    exact le_of_mul_le_mul_left (by simpa [mul_one] using hop) hT_pos
  have hx_norm : ‖xStar2‖ = 1 := le_antisymm hxStar2_norm hx_ge_one
  have hx_att : xStar2 ∈ (bidualOp T).normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff (bidualOp T)).mpr
      ⟨hx_norm, hbx_norm.trans (norm_bidualOp T).symm⟩
  have hinf_ge : ‖T‖ ≤ Metric.infDist (bidualOp T xStar2)
      (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) := by
    refine (Metric.le_infDist ⟨0, Z.doubleOrthogonal.zero_mem⟩).mpr fun u hu ↦ ?_
    have huy : u yStar = 0 := (Z.mem_doubleOrthogonal_iff u).mp hu yStar hyStar_ann
    calc
      ‖T‖ = |xStar2 (yStar.comp T)| := by rw [hatt, abs_of_nonneg (norm_nonneg T)]
      _ = |(bidualOp T xStar2 - u) yStar| := by simp [huy]
      _ = ‖(bidualOp T xStar2 - u) yStar‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖bidualOp T xStar2 - u‖ * ‖yStar‖ := (bidualOp T xStar2 - u).le_opNorm yStar
      _ ≤ ‖bidualOp T xStar2 - u‖ * 1 := mul_le_mul_of_nonneg_left hyStar_norm (norm_nonneg _)
      _ = dist (bidualOp T xStar2) u := by rw [mul_one, dist_eq_norm]
  have hinf_le : Metric.infDist (bidualOp T xStar2)
      (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ≤ ‖T‖ := by
    calc
      Metric.infDist (bidualOp T xStar2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y)))
          ≤ dist (bidualOp T xStar2) 0 := Metric.infDist_le_dist_of_mem Z.doubleOrthogonal.zero_mem
      _ = ‖bidualOp T xStar2‖ := dist_zero_right _
      _ = ‖T‖ := hbx_norm
  have hinf_eq : Metric.infDist (bidualOp T xStar2)
      (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) = ‖T‖ :=
    le_antisymm hinf_le hinf_ge
  have hperp : IsBirkhoffOrthogonalSubspace (bidualOp T xStar2) Z.doubleOrthogonal :=
    infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mp (hinf_eq.trans hbx_norm.symm)
  exact ⟨hperp, hx_att, hinf_eq⟩

private lemma norm_inclusionInDoubleDual
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map x

private lemma isBirkhoffOrthogonalSubspace_of_inclusionInDoubleDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {y : Y} {Z : Submodule ℝ Y}
    (h : IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y y)
      Z.doubleOrthogonal) :
    IsBirkhoffOrthogonalSubspace y Z := by
  rw [isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le] at h ⊢
  intro z hz
  have hz_mem : NormedSpace.inclusionInDoubleDual ℝ Y z ∈ Z.doubleOrthogonal :=
    Z.inclusionInDoubleDual_mem_doubleOrthogonal hz
  have hstep := h (NormedSpace.inclusionInDoubleDual ℝ Y z) hz_mem
  rw [← map_sub, norm_inclusionInDoubleDual, norm_inclusionInDoubleDual] at hstep
  exact hstep

private lemma mem_extremePoints_closedBall_linearIsometryEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {x : E} :
    e x ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ ↔
      x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  have himg_ball : (e : E → F) '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : F) 1 := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hu
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hy
  have himg_ext :
      (e : E → F) '' (Metric.closedBall (0 : E) 1).extremePoints ℝ =
        (Metric.closedBall (0 : F) 1).extremePoints ℝ := by
    rw [image_extremePoints, himg_ball]
  rw [← himg_ext]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ e.injective heq ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩

end Helpers

/-! ### Minimax distance formulae for $L^1$-property biduals -/

section L1PropertyMinimax

/-- If `X**` has the $L^1$-property and `T_K` is a finite-order multi-smooth compact operator from
`X` to `Y` that is Birkhoff--James orthogonal to `rangeSubspace X Z`, then the minimax distance
formula holds and some extreme norm-attaining vector `x₀** ∈ M_{T**} ∩ E_{X**}` satisfies
`T** x₀** ⊥_B Z⊥⊥`, `T** ⊥_B rangeSubspace X** Z⊥⊥`, and equality of all four global/local bidual
and primal distances.

Note: closedness of `Z` is not required for the proof; this statement holds for every
`Z : Submodule ℝ Y`. -/
theorem thm_propl1
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXL1 : HasL1Property (StrongDual ℝ (StrongDual ℝ X)))
    (Z : Submodule ℝ Y) (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
        (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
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
  classical
  have hTK_ne : T_K ≠ 0 := hT.ne_zero
  have hT1_ne : T_K.1 ≠ 0 := fun h0 ↦ hTK_ne (Subtype.ext h0)
  have hT1_pos : 0 < ‖T_K.1‖ := norm_pos_iff.mpr hT1_ne
  obtain ⟨f₀, hf₀_ns, hf₀_ann⟩ :=
    (isBirkhoffOrthogonalSubspace_iff_exists_normingState hT1_ne).mp hperp
  let f := (compactOperator (RingHom.id ℝ) X Y).dualRestrictL f₀
  have hf_ns := compactOperator_dualRestrict_mem_normingStates hTK_ne hf₀_ns
  obtain ⟨h, w, xStar2, yStar, hh_pos, hw_pos, _, hxStar2_ext, hyStar_ext, hatt, hsum⟩ :=
    hT.exists_pos_sum_compactOperatorDualTensor hf_ns
  obtain ⟨m, g, cls, ε, hm_pos, hg_li, hg_ext, hx_eq, hε_pm, hcls_surj⟩ :=
    group_extremePoints_modulo_neg hh_pos xStar2 hxStar2_ext hXL1
  let j₀ : Fin m := ⟨0, hm_pos⟩
  let s : Fin m → Finset (Fin h) := fun a ↦ Finset.univ.filter (fun i ↦ cls i = a)
  let vStar : Fin m → StrongDual ℝ Y := fun a ↦ ∑ i ∈ s a, (w i * ε i) • yStar i
  let W : Fin m → ℝ := fun a ↦ ∑ i ∈ s a, w i
  have hW_pos : 0 < W j₀ := by
    obtain ⟨i₀, hi₀⟩ := hcls_surj j₀
    have hi₀_mem : i₀ ∈ s j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
    exact (hw_pos i₀).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hw_pos i).le) hi₀_mem)
  have hε_sq : ∀ i : Fin h, ε i * ε i = 1 := fun i ↦ by
    rcases hε_pm i with h1 | h1 <;> norm_num [h1]
  have hε_abs : ∀ i : Fin h, |ε i| = 1 := fun i ↦ by
    rcases hε_pm i with h1 | h1 <;> norm_num [h1]
  have hvStar_norm_le : ‖vStar j₀‖ ≤ W j₀ := by
    calc
      ‖vStar j₀‖ ≤ ∑ i ∈ s j₀, ‖(w i * ε i) • yStar i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s j₀, (w i * |ε i|) * ‖yStar i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos i)]
      _ ≤ ∑ i ∈ s j₀, w i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hy_le : ‖yStar i‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hyStar_ext i).1
        rw [hε_abs i, mul_one]
        exact mul_le_of_le_one_right (hw_pos i).le hy_le
      _ = W j₀ := rfl
  have hvStar_eval : g j₀ ((vStar j₀).comp T_K.1) = W j₀ * ‖T_K.1‖ := by
    have hcomp : (vStar j₀).comp T_K.1 =
        ∑ i ∈ s j₀, (w i * ε i) • ((yStar i).comp T_K.1) := by
      ext x
      simp [vStar]
    rw [hcomp, map_sum]
    calc
      ∑ i ∈ s j₀, g j₀ ((w i * ε i) • ((yStar i).comp T_K.1))
          = ∑ i ∈ s j₀, w i * (ε i * (g j₀ ((yStar i).comp T_K.1))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_assoc]
      _ = ∑ i ∈ s j₀, w i * ‖T_K.1‖ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hcls_i : cls i = j₀ := (Finset.mem_filter.mp hi).2
        have hx_i : xStar2 i = ε i • g j₀ := hcls_i ▸ hx_eq i
        have hgx : ε i * g j₀ ((yStar i).comp T_K.1) = xStar2 i ((yStar i).comp T_K.1) := by
          rw [hx_i, smul_apply, smul_eq_mul]
        rw [hgx, hatt i]
      _ = W j₀ * ‖T_K.1‖ := (Finset.sum_mul _ _ _).symm
  have hg₀_le : ‖g j₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hg_ext j₀).1
  have hvStar_norm_ge : W j₀ ≤ ‖vStar j₀‖ := by
    have hle : W j₀ * ‖T_K.1‖ ≤ ‖vStar j₀‖ * ‖T_K.1‖ := by
      calc
        W j₀ * ‖T_K.1‖ = g j₀ ((vStar j₀).comp T_K.1) := hvStar_eval.symm
        _ ≤ |g j₀ ((vStar j₀).comp T_K.1)| := le_abs_self _
        _ = ‖g j₀ ((vStar j₀).comp T_K.1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g j₀‖ * ‖(vStar j₀).comp T_K.1‖ := (g j₀).le_opNorm _
        _ ≤ 1 * (‖vStar j₀‖ * ‖T_K.1‖) :=
          mul_le_mul hg₀_le ((vStar j₀).opNorm_comp_le T_K.1) (norm_nonneg _) zero_le_one
        _ = ‖vStar j₀‖ * ‖T_K.1‖ := one_mul _
    exact le_of_mul_le_mul_right hle hT1_pos
  have hvStar_norm : ‖vStar j₀‖ = W j₀ := le_antisymm hvStar_norm_le hvStar_norm_ge
  have hvStar_pos : 0 < ‖vStar j₀‖ := hvStar_norm.symm ▸ hW_pos
  obtain ⟨xStar, hxStar_one, hxStar_zero⟩ :=
    exists_apply_eq_one_and_forall_ne_eq_zero_of_linearIndependent_strongDual hg_li j₀
  have hvStar_ann : ∀ z ∈ Z, vStar j₀ z = 0 := by
    intro z hz
    let A : X →L[ℝ] Y := xStar.smulRight z
    let A_K : ↥(compactOperator (RingHom.id ℝ) X Y) :=
      ⟨A, ContinuousLinearMap.isCompactOperator_smulRight xStar z⟩
    have hfA_zero : f A_K = 0 := hf₀_ann A (smulRight_mem_rangeSubspace xStar hz)
    have hsum_eval : f A_K =
        ∑ i : Fin h, (w i * ε i * yStar i z) * g (cls i) xStar := by
      dsimp only [f]
      rw [← hsum, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        ContinuousLinearMap.compactOperatorDualTensor_apply_smulRight, hx_eq i,
        smul_apply, smul_eq_mul]
      ring
    have hfib : (∑ i : Fin h, (w i * ε i * yStar i z) * g (cls i) xStar) =
        ∑ a : Fin m, vStar a z * g a xStar := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (fun i _ ↦ Finset.mem_univ (cls i))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hv_eval : vStar a z = ∑ i ∈ s a, w i * ε i * yStar i z := by
        simp [vStar, smul_eq_mul]
      rw [hv_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hcollapse : ∑ a : Fin m, vStar a z * g a xStar = vStar j₀ z := by
      rw [Finset.sum_eq_single j₀
        (fun a _ ha ↦ by rw [hxStar_zero a ha, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)]
      rw [hxStar_one, mul_one]
    linarith [hfA_zero, hsum_eval, hfib, hcollapse]
  let yTilde : StrongDual ℝ Y := ‖vStar j₀‖⁻¹ • vStar j₀
  have hyTilde_norm : ‖yTilde‖ = 1 := by
    simp [yTilde, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvStar_pos.le),
      inv_mul_cancel₀ hvStar_pos.ne']
  have hyTilde_ann : ∀ z ∈ Z, yTilde z = 0 := fun z hz ↦ by
    simp [yTilde, hvStar_ann z hz]
  have hyTilde_att : g j₀ (yTilde.comp T_K.1) = ‖T_K.1‖ := by
    have hcomp : yTilde.comp T_K.1 = ‖vStar j₀‖⁻¹ • ((vStar j₀).comp T_K.1) := by
      ext x
      simp [yTilde]
    rw [hcomp, map_smul, smul_eq_mul, hvStar_eval, hvStar_norm, ← mul_assoc,
      inv_mul_cancel₀ hW_pos.ne', one_mul]
  have hT_dist : Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = ‖T_K.1‖ :=
    infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hperp
  have hlocal_eq :
      Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z := by
    have hle1 : ‖T_K.1‖ ≤ ‖yTilde.comp T_K.1‖ := by
      calc
        ‖T_K.1‖ = g j₀ (yTilde.comp T_K.1) := hyTilde_att.symm
        _ ≤ |g j₀ (yTilde.comp T_K.1)| := le_abs_self _
        _ = ‖g j₀ (yTilde.comp T_K.1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g j₀‖ * ‖yTilde.comp T_K.1‖ := (g j₀).le_opNorm _
        _ ≤ 1 * ‖yTilde.comp T_K.1‖ := mul_le_mul_of_nonneg_right hg₀_le (norm_nonneg _)
        _ = ‖yTilde.comp T_K.1‖ := one_mul _
    have hle2 : ‖yTilde.comp T_K.1‖ ≤ localApproxSup T_K.1 Z :=
      opNorm_comp_le_localApproxSup_of_annihilates hyTilde_norm.le hyTilde_ann
    have hle3 : localApproxSup T_K.1 Z ≤
        Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
      localApproxSup_le_infDist_rangeSubspace T_K.1 Z
    linarith
  obtain ⟨hperp_bidual, hx0_att, hinf_x0⟩ :=
    isBirkhoffOrthogonalSubspace_bidual_doubleOrthogonal_of_annihilates
      hT1_ne hg₀_le hyTilde_norm.le hyTilde_ann hyTilde_att
  have hperp_range : IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) :=
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hx0_att hperp_bidual
  have hinf_bidual_range :
      Metric.infDist (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) =
        ‖T_K.1‖ :=
    (infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hperp_range).trans (norm_bidualOp T_K.1)
  have hx0_norm : ‖g j₀‖ = 1 :=
    ((ContinuousLinearMap.mem_normAttainmentSet_iff (bidualOp T_K.1)).mp hx0_att).1
  have hsup_bidual :
      localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal = ‖T_K.1‖ := by
    have h1 : ‖T_K.1‖ ≤ localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal :=
      hinf_x0 ▸ infDist_apply_le_localApproxSup hx0_norm
    have h2 : localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal ≤ ‖T_K.1‖ :=
      hinf_bidual_range ▸ localApproxSup_le_infDist_rangeSubspace (bidualOp T_K.1) _
    exact le_antisymm h2 h1
  refine ⟨g j₀, ⟨hx0_att, hg_ext j₀⟩, hlocal_eq, hperp_bidual, hperp_range, ?_, ?_, ?_⟩
  · exact hinf_bidual_range.trans hsup_bidual.symm
  · exact hsup_bidual.trans hinf_x0.symm
  · exact hinf_x0.trans hT_dist.symm

/-- Bounded-operator form of `thm_propl1`, accepting `T : X →L[ℝ] Y` with
`hT_comp : IsCompactOperator T` and `hT_ms : NormedSpace.IsFiniteMultiSmooth T`. -/
theorem thm_propl1_of_clm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXL1 : HasL1Property (StrongDual ℝ (StrongDual ℝ X)))
    (Z : Submodule ℝ Y) {T : X →L[ℝ] Y}
    (hT_comp : IsCompactOperator T) (hT_ms : NormedSpace.IsFiniteMultiSmooth T)
    (hperp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z)) :
    ∃ x₀Star2 ∈ (bidualOp T).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T x₀Star2) Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T)
        (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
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
  thm_propl1 hXL1 Z ⟨T, hT_comp⟩
    (NormedSpace.IsFiniteMultiSmooth.compactOperatorSubtype hT_comp hT_ms) hperp

/-- Specialization of `thm_propl1` to `X = StrongDual ℝ W` where `W` is an $L^1$-predual Banach
space (`W**` is an $L^1$-predual, so `W***` has the $L^1$-property). -/
theorem thm_propl1_dual_of_isL1Predual
    {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hW : PaperLib.Analysis.Normed.L1Predual.IsL1Predual W)
    (Z : Submodule ℝ Y)
    (T_K : ↥(compactOperator (RingHom.id ℝ) (StrongDual ℝ W) Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace (StrongDual ℝ W) Z)) :
    ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ W))) 1).extremePoints
          ℝ,
      Metric.infDist T_K.1 (rangeSubspace (StrongDual ℝ W) Z : Set (StrongDual ℝ W →L[ℝ] Y)) =
        localApproxSup T_K.1 Z ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
        (rangeSubspace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ W))) Z.doubleOrthogonal) ∧
      Metric.infDist (bidualOp T_K.1)
          (rangeSubspace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ W))) Z.doubleOrthogonal :
            Set (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ W)) →L[ℝ]
              StrongDual ℝ (StrongDual ℝ Y))) =
        localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal ∧
      localApproxSup (bidualOp T_K.1) Z.doubleOrthogonal =
        Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) ∧
      Metric.infDist (bidualOp T_K.1 x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        Metric.infDist T_K.1 (rangeSubspace (StrongDual ℝ W) Z : Set (StrongDual ℝ W →L[ℝ] Y)) := by
  have hT1_ne : T_K.1 ≠ 0 := fun h0 ↦ hT.ne_zero (Subtype.ext h0)
  have _ : Nontrivial W := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hT1_ne
    ext f
    have hf0 : f = 0 := by ext w; simp [Subsingleton.elim w 0]
    simp [hf0]
  exact thm_propl1 (hasL1Property_bidual_strongDual_of_isL1Predual hW).2 Z T_K hT hperp

/-- Specialization of `thm_propl1` to an abstract $L_1$-space `X` (`X* ≃ₗᵢ C(K, ℝ)` is an
$L^1$-predual, so `X**` has the $L^1$-property). -/
theorem thm_propl1_of_hasALNorm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [HasALNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Z : Submodule ℝ Y)
    (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
        (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal) ∧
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
  have _ : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hT1_ne
    ext x
    simp [Subsingleton.elim x 0]
  exact thm_propl1 (hasL1Property_bidual_of_hasALNorm (X := X)).2 Z T_K hT hperp

/-- When `X**` has the $L^1$-property and `T_K` is a finite-order multi-smooth compact operator,
Birkhoff--James orthogonality of `T_K.1` to `rangeSubspace X Z` is equivalent to
`T** x₀** ⊥_B Z⊥⊥` for some `x₀** ∈ M_{T**} ∩ E_{X**}`, and to
`T** ⊥_B rangeSubspace X** Z⊥⊥`. -/
theorem tfae_birkhoffOrthogonal_l1Property
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXL1 : HasL1Property (StrongDual ℝ (StrongDual ℝ X)))
    (Z : Submodule ℝ Y) (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K) :
    List.TFAE
      [IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z),
       ∃ x₀Star2 ∈ (bidualOp T_K.1).normAttainmentSet ∩
         (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
         IsBirkhoffOrthogonalSubspace (bidualOp T_K.1 x₀Star2) Z.doubleOrthogonal,
       IsBirkhoffOrthogonalSubspace (bidualOp T_K.1)
         (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal)] := by
  tfae_have 1 → 2 := fun hperp ↦ by
    obtain ⟨x₀Star2, hx₀, _, hperp_x0, _⟩ := thm_propl1 hXL1 Z T_K hT hperp
    exact ⟨x₀Star2, hx₀, hperp_x0⟩
  tfae_have 2 → 3 := fun ⟨x₀Star2, hx₀, hperp_x0⟩ ↦
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hx₀.1 hperp_x0
  tfae_have 3 → 1 := fun hperp_bidual ↦
    isBirkhoffOrthogonalSubspace_of_bidualOp hperp_bidual
  tfae_finish

end L1PropertyMinimax

/-! ### Reflexive domains with linearly independent extreme norm-attaining set -/

section ReflexiveExtreme

/-- If `X` is a reflexive normed space, `T_K` is a finite-order multi-smooth compact operator whose
extreme norm-attainment set `M_{T} ∩ E_X` has the form `{± v_i : i : Fin m}` with `v` linearly
independent, and `T ⊥_B rangeSubspace X Z`, then there exists `x₀ ∈ M_T ∩ E_X` such that:
(i) `d(T, rangeSubspace X Z) = localApproxSup T Z = d(T x₀, Z)`,
(ii) `T x₀ ⊥_B Z⊥⊥` (and `T x₀ ⊥_B Z`), and
(iii) `T ⊥_B rangeSubspace X Z⊥⊥` (viewed inside `Y**`).

Note: closedness of `Z` is not required for the proof; this statement holds for every
`Z : Submodule ℝ Y`. -/
theorem thm_reflexive_independent_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (Z : Submodule ℝ Y) (T_K : ↥(compactOperator (RingHom.id ℝ) X Y))
    (hT : NormedSpace.IsFiniteMultiSmooth T_K)
    {m : ℕ} {v : Fin m → X} (hv_li : LinearIndependent ℝ v)
    (hv_ball : T_K.1.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ =
      {x | ∃ i : Fin m, x = v i ∨ x = -v i})
    (hperp : IsBirkhoffOrthogonalSubspace T_K.1 (rangeSubspace X Z)) :
    ∃ x₀ ∈ T_K.1.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T_K.1 Z ∧
      localApproxSup T_K.1 Z = Metric.infDist (T_K.1 x₀) (Z : Set Y) ∧
      IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x₀))
        Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (T_K.1 x₀) Z ∧
      IsBirkhoffOrthogonalSubspace ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1)
        (rangeSubspace X Z.doubleOrthogonal) := by
  classical
  have hTK_ne : T_K ≠ 0 := hT.ne_zero
  have hT1_ne : T_K.1 ≠ 0 := fun h0 ↦ hTK_ne (Subtype.ext h0)
  have hT1_pos : 0 < ‖T_K.1‖ := norm_pos_iff.mpr hT1_ne
  obtain ⟨f₀, hf₀_ns, hf₀_ann⟩ :=
    (isBirkhoffOrthogonalSubspace_iff_exists_normingState hT1_ne).mp hperp
  let f := (compactOperator (RingHom.id ℝ) X Y).dualRestrictL f₀
  have hf_ns := compactOperator_dualRestrict_mem_normingStates hTK_ne hf₀_ns
  obtain ⟨h, w, xStar2, yStar, hh_pos, hw_pos, _, hxStar2_ext, hyStar_ext, hatt, hsum⟩ :=
    hT.exists_pos_sum_compactOperatorDualTensor hf_ns
  let e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hX_refl
  have he_apply : ∀ u : X, e u = NormedSpace.inclusionInDoubleDual ℝ X u := fun u ↦
    congrFun (LinearIsometryEquiv.coe_ofSurjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hX_refl) u
  let x : Fin h → X := fun i ↦ e.symm (xStar2 i)
  have hx_dbl : ∀ i : Fin h, NormedSpace.inclusionInDoubleDual ℝ X (x i) = xStar2 i := fun i ↦ by
    rw [← he_apply (x i)]
    exact e.apply_symm_apply (xStar2 i)
  have hx_mem : ∀ i : Fin h,
      x i ∈ T_K.1.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    intro i
    have hxi_ext : x i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
      rw [← mem_extremePoints_closedBall_linearIsometryEquiv e, e.apply_symm_apply]
      exact hxStar2_ext i
    have hxi_le : ‖x i‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hxi_ext.1
    have hyi_le : ‖yStar i‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hyStar_ext i).1
    have hval : yStar i (T_K.1 (x i)) = ‖T_K.1‖ := by
      change NormedSpace.inclusionInDoubleDual ℝ X (x i) ((yStar i).comp T_K.1) = ‖T_K.1‖
      rw [hx_dbl i]
      exact hatt i
    have hTxi_ge : ‖T_K.1‖ ≤ ‖T_K.1 (x i)‖ := by
      calc
        ‖T_K.1‖ = yStar i (T_K.1 (x i)) := hval.symm
        _ ≤ |yStar i (T_K.1 (x i))| := le_abs_self _
        _ = ‖yStar i (T_K.1 (x i))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖yStar i‖ * ‖T_K.1 (x i)‖ := (yStar i).le_opNorm _
        _ ≤ 1 * ‖T_K.1 (x i)‖ := mul_le_mul_of_nonneg_right hyi_le (norm_nonneg _)
        _ = ‖T_K.1 (x i)‖ := one_mul _
    have hTxi_le : ‖T_K.1 (x i)‖ ≤ ‖T_K.1‖ :=
      (T_K.1.le_opNorm (x i)).trans (mul_le_of_le_one_right (norm_nonneg _) hxi_le)
    have hTxi_eq : ‖T_K.1 (x i)‖ = ‖T_K.1‖ := le_antisymm hTxi_le hTxi_ge
    have hxi_ge : 1 ≤ ‖x i‖ := by
      have hop := T_K.1.le_opNorm (x i)
      rw [hTxi_eq] at hop
      exact le_of_mul_le_mul_left (by simpa using hop) hT1_pos
    have hxi_att : x i ∈ T_K.1.normAttainmentSet :=
      (ContinuousLinearMap.mem_normAttainmentSet_iff T_K.1).mpr
        ⟨le_antisymm hxi_le hxi_ge, hTxi_eq⟩
    exact ⟨hxi_att, hxi_ext⟩
  have hmem_v : ∀ i : Fin h, ∃ j : Fin m, x i = v j ∨ x i = -v j := fun i ↦ by
    have hmem := hx_mem i
    rw [hv_ball] at hmem
    exact hmem
  let cls : Fin h → Fin m := fun i ↦ (hmem_v i).choose
  let ε : Fin h → ℝ := fun i ↦ if x i = v (cls i) then 1 else -1
  have hx_eq_v : ∀ i : Fin h, x i = ε i • v (cls i) := fun i ↦ by
    dsimp only [ε]
    split_ifs with h1
    · simpa using h1
    · rcases (hmem_v i).choose_spec with hpos | hneg
      · exact absurd hpos h1
      · simpa using hneg
  have hε_pm : ∀ i : Fin h, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    dsimp only [ε]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hε_abs : ∀ i : Fin h, |ε i| = 1 := fun i ↦ by
    rcases hε_pm i with h1 | h1 <;> norm_num [h1]
  let i₀ : Fin h := ⟨0, hh_pos⟩
  let j₀ : Fin m := cls i₀
  let s : Fin m → Finset (Fin h) := fun j ↦ Finset.univ.filter (fun i ↦ cls i = j)
  let vStar : Fin m → StrongDual ℝ Y := fun j ↦ ∑ i ∈ s j, (w i * ε i) • yStar i
  let W : Fin m → ℝ := fun j ↦ ∑ i ∈ s j, w i
  have hi₀_mem : i₀ ∈ s j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
  have hW_pos : 0 < W j₀ :=
    (hw_pos i₀).trans_le (Finset.single_le_sum (fun i _ ↦ (hw_pos i).le) hi₀_mem)
  have hv_mem : v j₀ ∈ T_K.1.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    rw [hv_ball]
    exact ⟨j₀, Or.inl rfl⟩
  have hv_norm : ‖v j₀‖ = 1 := ((ContinuousLinearMap.mem_normAttainmentSet_iff T_K.1).mp hv_mem.1).1
  have hTv_norm : ‖T_K.1 (v j₀)‖ = ‖T_K.1‖ :=
    ((ContinuousLinearMap.mem_normAttainmentSet_iff T_K.1).mp hv_mem.1).2
  have hvStar_norm_le : ‖vStar j₀‖ ≤ W j₀ := by
    calc
      ‖vStar j₀‖ ≤ ∑ i ∈ s j₀, ‖(w i * ε i) • yStar i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s j₀, (w i * |ε i|) * ‖yStar i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos i)]
      _ ≤ ∑ i ∈ s j₀, w i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hy_le : ‖yStar i‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hyStar_ext i).1
        rw [hε_abs i, mul_one]
        exact mul_le_of_le_one_right (hw_pos i).le hy_le
      _ = W j₀ := rfl
  have hvStar_eval : vStar j₀ (T_K.1 (v j₀)) = W j₀ * ‖T_K.1‖ := by
    simp only [vStar, sum_apply, smul_apply, smul_eq_mul]
    calc
      ∑ i ∈ s j₀, w i * ε i * yStar i (T_K.1 (v j₀))
          = ∑ i ∈ s j₀, w i * ‖T_K.1‖ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hcls_i : cls i = j₀ := (Finset.mem_filter.mp hi).2
        have hx_i : x i = ε i • v j₀ := hcls_i ▸ hx_eq_v i
        have hvi : v j₀ = ε i • x i := by
          rw [hx_i, smul_smul]
          rcases hε_pm i with h1 | h1 <;> simp [h1]
        have hy_x : yStar i (T_K.1 (x i)) = ‖T_K.1‖ := by
          change NormedSpace.inclusionInDoubleDual ℝ X (x i) ((yStar i).comp T_K.1) = ‖T_K.1‖
          rw [hx_dbl i]
          exact hatt i
        rw [hvi, map_smul, map_smul, smul_eq_mul, hy_x, mul_assoc]
        rcases hε_pm i with h1 | h1 <;> simp [h1]
      _ = W j₀ * ‖T_K.1‖ := (Finset.sum_mul _ _ _).symm
  have hvStar_norm_ge : W j₀ ≤ ‖vStar j₀‖ := by
    have hle : W j₀ * ‖T_K.1‖ ≤ ‖vStar j₀‖ * ‖T_K.1‖ := by
      calc
        W j₀ * ‖T_K.1‖ = vStar j₀ (T_K.1 (v j₀)) := hvStar_eval.symm
        _ ≤ |vStar j₀ (T_K.1 (v j₀))| := le_abs_self _
        _ = ‖vStar j₀ (T_K.1 (v j₀))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖vStar j₀‖ * ‖T_K.1 (v j₀)‖ := (vStar j₀).le_opNorm _
        _ = ‖vStar j₀‖ * ‖T_K.1‖ := by rw [hTv_norm]
    exact le_of_mul_le_mul_right hle hT1_pos
  have hvStar_norm : ‖vStar j₀‖ = W j₀ := le_antisymm hvStar_norm_le hvStar_norm_ge
  have hvStar_pos : 0 < ‖vStar j₀‖ := hvStar_norm.symm ▸ hW_pos
  obtain ⟨xStar, hxStar_one, hxStar_zero⟩ :=
    exists_strongDual_apply_eq_one_and_forall_ne_eq_zero hv_li j₀
  have hvStar_ann : ∀ z ∈ Z, vStar j₀ z = 0 := by
    intro z hz
    let A : X →L[ℝ] Y := xStar.smulRight z
    let A_K : ↥(compactOperator (RingHom.id ℝ) X Y) :=
      ⟨A, ContinuousLinearMap.isCompactOperator_smulRight xStar z⟩
    have hfA_zero : f A_K = 0 := hf₀_ann A (smulRight_mem_rangeSubspace xStar hz)
    have hsum_eval : f A_K =
        ∑ i : Fin h, (w i * ε i * yStar i z) * xStar (v (cls i)) := by
      dsimp only [f]
      rw [← hsum, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        ContinuousLinearMap.compactOperatorDualTensor_apply_smulRight, ← hx_dbl i,
        NormedSpace.dual_def, hx_eq_v i, map_smul, smul_eq_mul]
      ring
    have hfib : (∑ i : Fin h, (w i * ε i * yStar i z) * xStar (v (cls i))) =
        ∑ j : Fin m, vStar j z * xStar (v j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (fun i _ ↦ Finset.mem_univ (cls i))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv_eval : vStar j z = ∑ i ∈ s j, w i * ε i * yStar i z := by
        simp [vStar, smul_eq_mul]
      rw [hv_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hcollapse : ∑ j : Fin m, vStar j z * xStar (v j) = vStar j₀ z := by
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by rw [hxStar_zero j hj, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)]
      rw [hxStar_one, mul_one]
    linarith [hfA_zero, hsum_eval, hfib, hcollapse]
  let yTilde : StrongDual ℝ Y := ‖vStar j₀‖⁻¹ • vStar j₀
  have hyTilde_norm : ‖yTilde‖ = 1 := by
    simp [yTilde, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvStar_pos.le),
      inv_mul_cancel₀ hvStar_pos.ne']
  have hyTilde_ann : ∀ z ∈ Z, yTilde z = 0 := fun z hz ↦ by
    simp [yTilde, hvStar_ann z hz]
  have hyTilde_att : yTilde (T_K.1 (v j₀)) = ‖T_K.1‖ := by
    simp [yTilde, hvStar_eval, hvStar_norm, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne']
  let x₀Star2 : StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDual ℝ X (v j₀)
  have hx₀Star2_norm : ‖x₀Star2‖ ≤ 1 := by
    rw [show ‖x₀Star2‖ = ‖v j₀‖ from norm_inclusionInDoubleDual (v j₀), hv_norm]
  have hx₀Star2_att : x₀Star2 (yTilde.comp T_K.1) = ‖T_K.1‖ := hyTilde_att
  obtain ⟨hperp_dbl_x0, _, _⟩ :=
    isBirkhoffOrthogonalSubspace_bidual_doubleOrthogonal_of_annihilates
      hT1_ne hx₀Star2_norm hyTilde_norm.le hyTilde_ann hx₀Star2_att
  have hperp_incl_x0 : IsBirkhoffOrthogonalSubspace
      (NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 (v j₀))) Z.doubleOrthogonal := by
    simpa [x₀Star2, bidualOp_inclusionInDoubleDual] using hperp_dbl_x0
  have hperp_x0 : IsBirkhoffOrthogonalSubspace (T_K.1 (v j₀)) Z :=
    isBirkhoffOrthogonalSubspace_of_inclusionInDoubleDual hperp_incl_x0
  have hinf_x0 : Metric.infDist (T_K.1 (v j₀)) (Z : Set Y) = ‖T_K.1‖ :=
    (infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hperp_x0).trans hTv_norm
  have hT_dist : Metric.infDist T_K.1 (rangeSubspace X Z : Set (X →L[ℝ] Y)) = ‖T_K.1‖ :=
    infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hperp
  have hsup_eq : localApproxSup T_K.1 Z = ‖T_K.1‖ := by
    have h1 : ‖T_K.1‖ ≤ localApproxSup T_K.1 Z :=
      hinf_x0 ▸ infDist_apply_le_localApproxSup hv_norm
    have h2 : localApproxSup T_K.1 Z ≤ ‖T_K.1‖ :=
      hT_dist ▸ localApproxSup_le_infDist_rangeSubspace T_K.1 Z
    exact le_antisymm h2 h1
  let T_dbl : X →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    (NormedSpace.inclusionInDoubleDual ℝ Y).comp T_K.1
  have hT_dbl_norm : ‖T_dbl‖ = ‖T_K.1‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_K.1) fun x ↦ ?_
      change ‖NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 x)‖ ≤ ‖T_K.1‖ * ‖x‖
      rw [norm_inclusionInDoubleDual]
      exact T_K.1.le_opNorm x
    · refine T_K.1.opNorm_le_bound (norm_nonneg T_dbl) fun x ↦ ?_
      rw [← norm_inclusionInDoubleDual (T_K.1 x)]
      exact T_dbl.le_opNorm x
  have hv_att_dbl : v j₀ ∈ T_dbl.normAttainmentSet := by
    refine (ContinuousLinearMap.mem_normAttainmentSet_iff T_dbl).mpr ⟨hv_norm, ?_⟩
    change ‖NormedSpace.inclusionInDoubleDual ℝ Y (T_K.1 (v j₀))‖ = ‖T_dbl‖
    rw [norm_inclusionInDoubleDual, hTv_norm, hT_dbl_norm]
  have hperp_range_dbl :
      IsBirkhoffOrthogonalSubspace T_dbl (rangeSubspace X Z.doubleOrthogonal) :=
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hv_att_dbl hperp_incl_x0
  exact ⟨v j₀, hv_mem, hT_dist.trans hsup_eq.symm, hsup_eq.trans hinf_x0.symm,
    hperp_incl_x0, hperp_x0, hperp_range_dbl⟩

/-- Bounded-operator form of `thm_reflexive_independent_extreme`, accepting `T : X →L[ℝ] Y` with
`hT_comp : IsCompactOperator T` and `hT_ms : NormedSpace.IsFiniteMultiSmooth T`. -/
theorem thm_reflexive_independent_extreme_of_clm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (Z : Submodule ℝ Y) {T : X →L[ℝ] Y}
    (hT_comp : IsCompactOperator T) (hT_ms : NormedSpace.IsFiniteMultiSmooth T)
    {m : ℕ} {v : Fin m → X} (hv_li : LinearIndependent ℝ v)
    (hv_ball : T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ =
      {x | ∃ i : Fin m, x = v i ∨ x = -v i})
    (hperp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z)) :
    ∃ x₀ ∈ T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
      localApproxSup T Z = Metric.infDist (T x₀) (Z : Set Y) ∧
      IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T x₀))
        Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (T x₀) Z ∧
      IsBirkhoffOrthogonalSubspace ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T)
        (rangeSubspace X Z.doubleOrthogonal) :=
  thm_reflexive_independent_extreme hX_refl Z ⟨T, hT_comp⟩
    (NormedSpace.IsFiniteMultiSmooth.compactOperatorSubtype hT_comp hT_ms)
    hv_li hv_ball hperp

end ReflexiveExtreme

/-! ### Minimax attainment and proximinality descent on $\ell_1^n$ -/

section PiLpOneCorollaries

private lemma piLp_one_birkhoffOrthogonal_extreme
    {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : ∀ y : Y, y ≠ 0 → NormedSpace.IsFiniteMultiSmooth y)
    (Z : Submodule ℝ Y)
    {S : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y} (hS : S ≠ 0)
    (hperp : IsBirkhoffOrthogonalSubspace S (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z)) :
    ∃ x₀ ∈ S.normAttainmentSet ∩
        (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ,
      Metric.infDist S (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y)) = localApproxSup S Z ∧
      localApproxSup S Z = Metric.infDist (S x₀) (Z : Set Y) ∧
      IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (S x₀))
        Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace (S x₀) Z := by
  have hX_refl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hS_comp : IsCompactOperator S := isCompactOperator_of_locallyCompactSpace_rng S
  have hS_ms : NormedSpace.IsFiniteMultiSmooth S := isFiniteMultiSmooth_of_piLp_one hY hS
  obtain ⟨m, v, hv_li, _, hv_ball⟩ := normAttainmentSet_inter_extremePoints_piLp_one hS
  obtain ⟨x₀, hx₀, h1, h2, h3, h4, _⟩ :=
    thm_reflexive_independent_extreme_of_clm hX_refl Z hS_comp hS_ms hv_li hv_ball hperp
  exact ⟨x₀, hx₀, h1, h2, h3, h4⟩

/-- For `X = PiLp 1 (fun _ : Fin n ↦ ℝ)` and a real normed space `Y` whose nonzero vectors are
multi-smooth of finite order, if `T ∉ rangeSubspace X Z` admits a best approximation in
`rangeSubspace X Z`, then the minimax distance formula is attained at an extreme point
`x₀ ∈ E_X`; moreover, if `T ⊥_B rangeSubspace X Z`, then `T x₀ ⊥_B Z⊥⊥` for some
`x₀ ∈ M_T ∩ E_X`.

Note: closedness of `Z` is not required for the proof; this statement holds for every
`Z : Submodule ℝ Y`. -/
theorem cor_piLp_one_minimax
    {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : ∀ y : Y, y ≠ 0 → NormedSpace.IsFiniteMultiSmooth y)
    (Z : Submodule ℝ Y)
    {T : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y}
    (hT_notMem : T ∉ rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z)
    (hprox : (NormedSpace.metricProjSet
      (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y)) T).Nonempty) :
    (∃ x₀ ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ,
      Metric.infDist T (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y)) = localApproxSup T Z ∧
      localApproxSup T Z = Metric.infDist (T x₀) (Z : Set Y)) ∧
    (IsBirkhoffOrthogonalSubspace T (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z) →
      ∃ x₀ ∈ T.normAttainmentSet ∩
          (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ,
        IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T x₀))
          Z.doubleOrthogonal) := by
  let X := PiLp 1 (fun _ : Fin n ↦ ℝ)
  constructor
  · obtain ⟨S₀, hS₀⟩ := hprox
    have hS₀_mem : S₀ ∈ rangeSubspace X Z := (NormedSpace.mem_metricProjSet_iff.mp hS₀).1
    have hT₀_ne : T - S₀ ≠ 0 := fun h0 ↦
      hT_notMem ((sub_eq_zero.mp h0) ▸ hS₀_mem)
    have hT₀_perp : IsBirkhoffOrthogonalSubspace (T - S₀) (rangeSubspace X Z) :=
      (mem_metricProjSet_iff_sub_isBirkhoffOrthogonalSubspace hS₀_mem).mp hS₀
    obtain ⟨x₀, hx₀, hdist_eq, hsup_eq, _, _⟩ :=
      piLp_one_birkhoffOrthogonal_extreme hY Z hT₀_ne hT₀_perp
    have hinf_global :
        Metric.infDist (T - S₀) (rangeSubspace X Z : Set (X →L[ℝ] Y)) =
          Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
      infDist_sub_of_mem T hS₀_mem
    have hinf_local :
        Metric.infDist ((T - S₀) x₀) (Z : Set Y) = Metric.infDist (T x₀) (Z : Set Y) := by
      rw [sub_apply]
      exact infDist_sub_of_mem (T x₀) (mem_rangeSubspace_iff.mp hS₀_mem x₀)
    have hsup_inv : localApproxSup (T - S₀) Z = localApproxSup T Z := by
      simp only [localApproxSup_def]
      congr 1
      ext ⟨x, _⟩
      rw [sub_apply]
      exact infDist_sub_of_mem (T x) (mem_rangeSubspace_iff.mp hS₀_mem x)
    refine ⟨x₀, hx₀.2, ?_, ?_⟩
    · rw [← hinf_global, ← hsup_inv]
      exact hdist_eq
    · rw [← hsup_inv, ← hinf_local]
      exact hsup_eq
  · intro hperp
    have hT_ne : T ≠ 0 := fun h0 ↦ hT_notMem (h0 ▸ (rangeSubspace X Z).zero_mem)
    obtain ⟨x₀, hx₀, _, _, hperp_dbl, _⟩ :=
      piLp_one_birkhoffOrthogonal_extreme hY Z hT_ne hperp
    exact ⟨x₀, hx₀, hperp_dbl⟩

/-- Smooth-norm specialization of `cor_piLp_one_minimax`. -/
theorem cor_piLp_one_minimax_of_isSmoothNorm
    {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace.IsSmoothNorm Y]
    (Z : Submodule ℝ Y)
    {T : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y}
    (hT_notMem : T ∉ rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z)
    (hprox : (NormedSpace.metricProjSet
      (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y)) T).Nonempty) :
    (∃ x₀ ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ,
      Metric.infDist T (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y)) = localApproxSup T Z ∧
      localApproxSup T Z = Metric.infDist (T x₀) (Z : Set Y)) ∧
    (IsBirkhoffOrthogonalSubspace T (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z) →
      ∃ x₀ ∈ T.normAttainmentSet ∩
          (Metric.closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1).extremePoints ℝ,
        IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T x₀))
          Z.doubleOrthogonal) :=
  cor_piLp_one_minimax (fun _ hy ↦ (NormedSpace.IsSmoothNorm.isSmoothPoint hy).isFiniteMultiSmooth)
    Z hT_notMem hprox

/-- For `X = PiLp 1 (fun _ : Fin n ↦ ℝ)` (`[NeZero n]`, matching $n \ge 1$) and a real normed space
`Y` whose nonzero elements are multi-smooth of finite order, if `rangeSubspace X Z` is proximinal in
`X →L[ℝ] Y`, then `Z` is proximinal in `Y`.

Note: closedness of `Z` is not required as a hypothesis (and follows from proximinality of `Z`). -/
theorem cor_piLp_one_isProximinal
    {n : ℕ} [NeZero n] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : ∀ y : Y, y ≠ 0 → NormedSpace.IsFiniteMultiSmooth y)
    (Z : Submodule ℝ Y)
    (hprox : NormedSpace.IsProximinal
      (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y))) :
    NormedSpace.IsProximinal (Z : Set Y) := by
  let X := PiLp 1 (fun _ : Fin n ↦ ℝ)
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  let xStar : StrongDual ℝ X := ∑ i : Fin n, PiLp.proj (p := 1) (fun _ : Fin n ↦ ℝ) i
  have hxStar_basis : ∀ i : Fin n, xStar (PiLp.basisFun 1 ℝ (Fin n) i) = 1 := fun i ↦ by
    dsimp only [xStar]
    rw [sum_apply, Finset.sum_eq_single i]
    · change (PiLp.basisFun 1 ℝ (Fin n) i) i = 1
      rw [PiLp.basisFun_apply, PiLp.single_apply]
      simp
    · intro j _ hj
      change (PiLp.basisFun 1 ℝ (Fin n) i) j = 0
      rw [PiLp.basisFun_apply, PiLp.single_apply]
      split_ifs with h
      · exact False.elim (hj h)
      · rfl
    · intro h
      exact absurd (Finset.mem_univ i) h
  intro y
  by_cases hyZ : y ∈ Z
  · exact ⟨y, NormedSpace.self_mem_metricProjSet hyZ⟩
  · let T : X →L[ℝ] Y := xStar.smulRight y
    have hT_notMem : T ∉ rangeSubspace X Z := by
      intro hmem
      have h0 : T (PiLp.basisFun 1 ℝ (Fin n) 0) ∈ Z := mem_rangeSubspace_iff.mp hmem _
      have hval : xStar (PiLp.basisFun 1 ℝ (Fin n) 0) = 1 := hxStar_basis 0
      simp only [T, ContinuousLinearMap.smulRight_apply, hval, one_smul] at h0
      exact hyZ h0
    obtain ⟨S, hS⟩ := hprox T
    have hS_mem : S ∈ rangeSubspace X Z := (NormedSpace.mem_metricProjSet_iff.mp hS).1
    have hT₀_notMem : T - S ∉ rangeSubspace X Z := fun hmem ↦
      hT_notMem (by simpa using (rangeSubspace X Z).add_mem hmem hS_mem)
    have hT₀_perp : IsBirkhoffOrthogonalSubspace (T - S) (rangeSubspace X Z) :=
      (mem_metricProjSet_iff_sub_isBirkhoffOrthogonalSubspace hS_mem).mp hS
    have hT₀_ne : T - S ≠ 0 := fun h0 ↦ hT₀_notMem (h0 ▸ (rangeSubspace X Z).zero_mem)
    obtain ⟨x₀, hx₀, _, _, _, hperp_x0⟩ :=
      piLp_one_birkhoffOrthogonal_extreme hY Z hT₀_ne hT₀_perp
    obtain ⟨i₀, c, hc_norm, hx₀_eq⟩ :=
      NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mp hx₀.2
    have hxStar_x0 : xStar x₀ = c := by
      rw [hx₀_eq, map_smul, hxStar_basis i₀, smul_eq_mul, mul_one]
    have hc_abs : |c| = 1 := by simpa [Real.norm_eq_abs] using hc_norm
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, abs_zero] at hc_abs
      exact zero_ne_one hc_abs
    have hperp_scaled : IsBirkhoffOrthogonalSubspace (y - c⁻¹ • S x₀) Z := by
      rw [isBirkhoffOrthogonalSubspace_iff]
      intro z hz
      have hsub_eq : y - c⁻¹ • S x₀ = c⁻¹ • ((T - S) x₀) := by
        simp [T, sub_apply, hxStar_x0, smul_sub, smul_smul, inv_mul_cancel₀ hc_ne]
      rw [hsub_eq]
      rw [isBirkhoffOrthogonalSubspace_iff] at hperp_x0
      exact (hperp_x0 z hz).smul_left c⁻¹
    refine ⟨c⁻¹ • S x₀, ?_⟩
    exact (mem_metricProjSet_iff_sub_isBirkhoffOrthogonalSubspace
      (Z.smul_mem c⁻¹ (mem_rangeSubspace_iff.mp hS_mem x₀))).mpr hperp_scaled

/-- Smooth-norm specialization of `cor_piLp_one_isProximinal`. -/
theorem cor_piLp_one_isProximinal_of_isSmoothNorm
    {n : ℕ} [NeZero n] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace.IsSmoothNorm Y] (Z : Submodule ℝ Y)
    (hprox : NormedSpace.IsProximinal
      (rangeSubspace (PiLp 1 (fun _ : Fin n ↦ ℝ)) Z :
        Set (PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] Y))) :
    NormedSpace.IsProximinal (Z : Set Y) :=
  cor_piLp_one_isProximinal
    (fun _ hy ↦ (NormedSpace.IsSmoothNorm.isSmoothPoint hy).isFiniteMultiSmooth) Z hprox

end PiLpOneCorollaries

/-! ### Joint intended-domain non-vacuity witness (standard Lean axioms) -/

section NonVacuityWitness

/-- **Joint domain non-vacuity witness (verified under standard Lean axioms)**: on
`X = PiLp 1 (fun _ : Fin 2 ↦ ℝ)` and `Y = EuclideanSpace ℝ (Fin 2)` with proper nonzero closed
subspace `Z = span ℝ {e₀}` and rank-one operator `T = (PiLp.proj 1 _ 0).smulRight e₁`, all
hypotheses of `thm_reflexive_independent_extreme_of_clm`, `cor_piLp_one_minimax`, and
`cor_piLp_one_isProximinal` hold simultaneously and all their conclusions hold directly at
`u₀ = PiLp.basisFun 1 ℝ (Fin 2) 0`. -/
theorem witness_joint_piLp_one_euclidean :
    let X := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let Y := EuclideanSpace ℝ (Fin 2)
    let e₀ : Y := PiLp.basisFun 2 ℝ (Fin 2) 0
    let e₁ : Y := PiLp.basisFun 2 ℝ (Fin 2) 1
    let Z : Submodule ℝ Y := Submodule.span ℝ {e₀}
    let T : X →L[ℝ] Y := (PiLp.proj (p := 1) (fun _ : Fin 2 ↦ ℝ) 0).smulRight e₁
    let u₀ : X := PiLp.basisFun 1 ℝ (Fin 2) 0
    let v : Fin 1 → X := ![u₀]
    Z ≠ ⊥ ∧ Z ≠ ⊤ ∧ IsClosed (Z : Set Y) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
      IsCompactOperator T ∧
      NormedSpace.IsFiniteMultiSmooth T ∧
      LinearIndependent ℝ v ∧
      T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ =
        {x | ∃ i : Fin 1, x = v i ∨ x = -v i} ∧
      IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z) ∧
      NormedSpace.IsSmoothNorm Y ∧
      (∀ y : Y, y ≠ 0 → NormedSpace.IsFiniteMultiSmooth y) ∧
      T ∉ rangeSubspace X Z ∧
      (NormedSpace.metricProjSet (rangeSubspace X Z : Set (X →L[ℝ] Y)) T).Nonempty ∧
      NormedSpace.IsProximinal (rangeSubspace X Z : Set (X →L[ℝ] Y)) ∧
      u₀ ∈ T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ ∧
      Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
      localApproxSup T Z = Metric.infDist (T u₀) (Z : Set Y) ∧
      IsBirkhoffOrthogonalSubspace (NormedSpace.inclusionInDoubleDual ℝ Y (T u₀))
        Z.doubleOrthogonal ∧
      IsBirkhoffOrthogonalSubspace ((NormedSpace.inclusionInDoubleDual ℝ Y).comp T)
        (rangeSubspace X Z.doubleOrthogonal) ∧
      NormedSpace.IsProximinal (Z : Set Y) := by
  intro X Y e₀ e₁ Z T u₀ v
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀, Y]
    simp
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁, Y]
    simp
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀, X]
    simp
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hT_opNorm : ‖T‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖x 0 • e₁‖ ≤ 1 * ‖x‖
      rw [norm_smul, he₁_norm, mul_one, one_mul, Real.norm_eq_abs]
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (abs_nonneg (x 1))
    · have hop := T.le_opNorm u₀
      have hTu₀ : T u₀ = e₁ := by
        dsimp [T, u₀, X, Y]
        simp
      rw [hTu₀, he₁_norm, hu₀_norm, mul_one] at hop
      exact hop
  have hT_ne : T ≠ 0 := fun h0 ↦ by simp [h0] at hT_opNorm
  have he₁_notMem : e₁ ∉ Z := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun y : Y ↦ y 1) hc
    dsimp [e₀, e₁, Y] at h1
    simp at h1
  have hZ_ne_bot : Z ≠ ⊥ := fun hbot ↦ by
    have hmem : e₀ ∈ (⊥ : Submodule ℝ Y) := hbot ▸ Submodule.subset_span (Set.mem_singleton e₀)
    rw [Submodule.mem_bot] at hmem
    simp [hmem] at he₀_norm
  have hZ_ne_top : Z ≠ ⊤ := fun htop ↦ he₁_notMem (htop ▸ Submodule.mem_top)
  have hZ_closed : IsClosed (Z : Set Y) := Submodule.isClosed_of_finiteDimensional Z
  have hX_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hT_comp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_rng T
  have hY_smooth : NormedSpace.IsSmoothNorm Y := inferInstance
  have hY_ms : ∀ y : Y, y ≠ 0 → NormedSpace.IsFiniteMultiSmooth y :=
    fun _ hy ↦ (NormedSpace.IsSmoothNorm.isSmoothPoint hy).isFiniteMultiSmooth
  have hT_ms : NormedSpace.IsFiniteMultiSmooth T := isFiniteMultiSmooth_of_piLp_one hY_ms hT_ne
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.eq_zero i]
    have h0 : c 0 • u₀ = 0 := by simpa [v] using hc
    exact (smul_eq_zero.mp h0).resolve_right hu₀_ne
  have hu₀_mem : u₀ ∈ T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    refine ⟨(ContinuousLinearMap.mem_normAttainmentSet_iff T).mpr ⟨hu₀_norm, ?_⟩, ?_⟩
    · have hTu₀ : T u₀ = e₁ := by
        dsimp [T, u₀, X, Y]
        simp
      rw [hTu₀, he₁_norm, hT_opNorm]
    · rw [NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
      exact ⟨0, 1, by simp, by simp [u₀]⟩
  have hv_ball :
      T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ =
        {x | ∃ i : Fin 1, x = v i ∨ x = -v i} := by
    ext x
    constructor
    · rintro ⟨hx_att, _⟩
      obtain ⟨hx_norm, hTx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hx_att
      have hx0_abs : |x 0| = 1 := by
        have hTx_eq : T x = x 0 • e₁ := rfl
        rw [hTx_eq, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, hT_opNorm] at hTx_norm
        exact hTx_norm
      have hx1_zero : x 1 = 0 := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two] at hx_norm
        simp only [Real.norm_eq_abs, hx0_abs] at hx_norm
        exact abs_eq_zero.mp (by linarith)
      rcases (abs_eq zero_le_one).mp hx0_abs with hx0 | hx0
      · refine ⟨0, Or.inl (PiLp.ext fun i ↦ ?_)⟩
        fin_cases i
        · simp [v, u₀, X, hx0]
        · simp [v, u₀, X, hx1_zero]
      · refine ⟨0, Or.inr (PiLp.ext fun i ↦ ?_)⟩
        fin_cases i
        · simp [v, u₀, X, hx0]
        · simp [v, u₀, X, hx1_zero]
    · rintro ⟨i, rfl | rfl⟩
      · simpa [v, Fin.eq_zero i] using hu₀_mem
      · refine ⟨(ContinuousLinearMap.neg_mem_normAttainmentSet_iff T).mpr ?_, ?_⟩
        · simpa [v, Fin.eq_zero i] using hu₀_mem.1
        · rw [NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
          exact ⟨0, -1, by simp, by simp [v, u₀, Fin.eq_zero i]⟩
  have hTu₀_eq : T u₀ = e₁ := by
    dsimp [T, u₀, X, Y]
    simp
  have hTu₀_perp : IsBirkhoffOrthogonalSubspace (T u₀) Z := by
    rw [isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le]
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hsq : ‖T u₀‖ ^ 2 ≤ ‖T u₀ - c • e₀‖ ^ 2 := by
      rw [hTu₀_eq]
      dsimp [Y]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [e₀, e₁]
      simp only [PiLp.basisFun_apply, PiLp.single_apply, sq_abs]
      norm_num
      nlinarith [sq_nonneg c]
    nlinarith [norm_nonneg (T u₀), norm_nonneg (T u₀ - c • e₀)]
  have hT_perp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z) :=
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hu₀_mem.1 hTu₀_perp
  have hT_notMem : T ∉ rangeSubspace X Z := fun hmem ↦
    he₁_notMem (hTu₀_eq ▸ mem_rangeSubspace_iff.mp hmem u₀)
  have _ : FiniteDimensional ℝ (X →L[ℝ] Y) := inferInstance
  have hprox_op : NormedSpace.IsProximinal (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
    Submodule.isProximinal_of_finiteDimensional (rangeSubspace X Z)
  have hprox_Z : NormedSpace.IsProximinal (Z : Set Y) :=
    Submodule.isProximinal_of_finiteDimensional Z
  have hinf_Z : Metric.infDist (T u₀) (Z : Set Y) = 1 := by
    rw [infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hTu₀_perp, hTu₀_eq, he₁_norm]
  have hinf_op : Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = 1 := by
    rw [infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hT_perp, hT_opNorm]
  have hsup_eq : localApproxSup T Z = 1 := by
    have h1 : (1 : ℝ) ≤ localApproxSup T Z := hinf_Z ▸ infDist_apply_le_localApproxSup hu₀_norm
    have h2 : localApproxSup T Z ≤ 1 := hinf_op ▸ localApproxSup_le_infDist_rangeSubspace T Z
    exact le_antisymm h2 h1
  let f₁ : StrongDual ℝ Y := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 1
  have hf₁_norm : ‖f₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, show ‖f₁ y‖ = |y 1| from rfl]
    have hsq : |y 1| ^ 2 ≤ ‖y‖ ^ 2 := by
      dsimp [Y] at y ⊢
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      linarith [sq_nonneg (y 0)]
    nlinarith [abs_nonneg (y 1), norm_nonneg y]
  have hf₁_ann : ∀ z ∈ Z, f₁ z = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    dsimp [f₁, e₀, Y]
    simp
  have hTu₀_dbl_perp : IsBirkhoffOrthogonalSubspace
      (NormedSpace.inclusionInDoubleDual ℝ Y (T u₀)) Z.doubleOrthogonal := by
    rw [isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le]
    intro u hu
    have hu_f₁ : u f₁ = 0 := (Z.mem_doubleOrthogonal_iff u).mp hu f₁ hf₁_ann
    have hnorm_u0 : ‖NormedSpace.inclusionInDoubleDual ℝ Y (T u₀)‖ = 1 := by
      rw [norm_inclusionInDoubleDual, hTu₀_eq, he₁_norm]
    rw [hnorm_u0]
    calc
      (1 : ℝ) = |(NormedSpace.inclusionInDoubleDual ℝ Y (T u₀) - u) f₁| := by
        rw [sub_apply, NormedSpace.dual_def, hu_f₁, sub_zero, hTu₀_eq]
        dsimp [f₁, e₁, Y]
        simp
      _ = ‖(NormedSpace.inclusionInDoubleDual ℝ Y (T u₀) - u) f₁‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ Y (T u₀) - u‖ * ‖f₁‖ :=
        (NormedSpace.inclusionInDoubleDual ℝ Y (T u₀) - u).le_opNorm f₁
      _ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ Y (T u₀) - u‖ * 1 :=
        mul_le_mul_of_nonneg_left hf₁_norm (norm_nonneg _)
      _ = ‖NormedSpace.inclusionInDoubleDual ℝ Y (T u₀) - u‖ := mul_one _
  let T_dbl := (NormedSpace.inclusionInDoubleDual ℝ Y).comp T
  have hT_dbl_norm : ‖T_dbl‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖NormedSpace.inclusionInDoubleDual ℝ Y (T x)‖ ≤ 1 * ‖x‖
      rw [norm_inclusionInDoubleDual, ← hT_opNorm]
      exact T.le_opNorm x
    · have hop := T_dbl.le_opNorm u₀
      have hTu₀_dbl : T_dbl u₀ = NormedSpace.inclusionInDoubleDual ℝ Y e₁ := by
        simp [T_dbl, hTu₀_eq]
      rw [hTu₀_dbl, norm_inclusionInDoubleDual, he₁_norm, hu₀_norm, mul_one] at hop
      exact hop
  have hu₀_att_dbl : u₀ ∈ T_dbl.normAttainmentSet := by
    refine (ContinuousLinearMap.mem_normAttainmentSet_iff T_dbl).mpr ⟨hu₀_norm, ?_⟩
    change ‖NormedSpace.inclusionInDoubleDual ℝ Y (T u₀)‖ = ‖T_dbl‖
    rw [norm_inclusionInDoubleDual, hTu₀_eq, he₁_norm, hT_dbl_norm]
  have hT_dbl_perp : IsBirkhoffOrthogonalSubspace T_dbl (rangeSubspace X Z.doubleOrthogonal) :=
    isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet hu₀_att_dbl hTu₀_dbl_perp
  exact ⟨hZ_ne_bot, hZ_ne_top, hZ_closed, hX_refl, hT_comp, hT_ms, hv_li, hv_ball, hT_perp,
    hY_smooth, hY_ms, hT_notMem, hprox_op T, hprox_op, hu₀_mem, hinf_op.trans hsup_eq.symm,
    hsup_eq.trans hinf_Z.symm, hTu₀_dbl_perp, hT_dbl_perp, hprox_Z⟩

end NonVacuityWitness

end Papers.arxiv_2203_10266
