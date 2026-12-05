module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.MainTheorems

import Mathlib.Topology.Instances.Rat
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Quadrances, Generalized Parallelogram Identities, and the Jordan--von Neumann Theorem

This module formalizes Section 4 and Theorem 1.6 of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`):

1. **Proposition 4.1 (`\ref{prop-diag-rest}`, `\ref{eq-genpar}`)**:
   `isQuadrance_of_isHermitianForm` and `generalized_parallelogram_of_isHermitianForm`, showing
   that the diagonal restriction `x ↦ Q x x` of any Hermitian form `Q` is a quadrance satisfying
   the generalized parallelogram identity `q(x) + q(y) = \int_H q(x + h y)\,dh` for every compact
   subgroup `H ≤ Aˣ` leaving `q` invariant with `\mu_1(H) = 0`, together with the specialization
   to `H = Subgroup.closure {(-1 : Aˣ)}` (`classicalParallelogram_of_neg_one_subgroup`) and the
   direct algebraic proof of the classical parallelogram identity
   (`classicalParallelogram_of_isHermitianForm`).
2. **Proposition 4.2 (`\ref{prop-qgproperties}`, `\ref{eq-Qg}`, `\ref{item-hermitian}`)**:
   the polarized form `polarizeQuadrance` and its basic properties `polarizeQuadrance_diag`,
   `star_polarizeQuadrance`, `polarizeQuadrance_smul_unitary_left`,
   `polarizeQuadrance_zero_right`, and `polarizeQuadrance_zero_left`.
3. **Theorem 1.6 (`\ref{thm-jvn}`, `\ref{eq-classpar}`)**:
   `isHermitianForm_polarizeQuadrance`, `thm_jvn_iff`, `thm_jvn_unique`, and `thm_jvn`,
   characterizing diagonal restrictions of Hermitian forms on left modules over polarizable
   real `$*$-algebras` via the classical parallelogram identity.

## Main declarations

* `Papers.arxiv_2204_12014.isQuadrance_of_isHermitianForm`
* `Papers.arxiv_2204_12014.generalized_parallelogram_of_isHermitianForm`
* `Papers.arxiv_2204_12014.classicalParallelogram_of_isHermitianForm`
* `Papers.arxiv_2204_12014.classicalParallelogram_of_neg_one_subgroup`
* `Papers.arxiv_2204_12014.polarizeQuadrance`
* `Papers.arxiv_2204_12014.polarizeQuadrance_diag`
* `Papers.arxiv_2204_12014.star_polarizeQuadrance`
* `Papers.arxiv_2204_12014.polarizeQuadrance_smul_unitary_left`
* `Papers.arxiv_2204_12014.polarizeQuadrance_zero_right`
* `Papers.arxiv_2204_12014.polarizeQuadrance_zero_left`
* `Papers.arxiv_2204_12014.isHermitianForm_polarizeQuadrance`
* `Papers.arxiv_2204_12014.thm_jvn_iff`
* `Papers.arxiv_2204_12014.thm_jvn_unique`
* `Papers.arxiv_2204_12014.thm_jvn`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition `\label{prop-diag-rest}` / `\label{eq-genpar}` (lines 1145–1199):
    `isQuadrance_of_isHermitianForm`, `generalized_parallelogram_of_isHermitianForm`,
    `classicalParallelogram_of_neg_one_subgroup`, `classicalParallelogram_of_isHermitianForm`.
  - Proposition `\label{prop-qgproperties}` / `\label{eq-Qg}` / `\label{item-hermitian}`
    (lines 1206–1254): `polarizeQuadrance`, `polarizeQuadrance_diag`, `star_polarizeQuadrance`,
    `polarizeQuadrance_smul_unitary_left`, `polarizeQuadrance_zero_right`,
    `polarizeQuadrance_zero_left`.
  - Theorem `\label{thm-jvn}` / `\label{eq-classpar}` (lines 420–431, 1256–1308):
    `isHermitianForm_polarizeQuadrance`, `thm_jvn_iff`, `thm_jvn_unique`, `thm_jvn`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology

namespace Papers.arxiv_2204_12014

/-! ### 1. Quadrances arising from Hermitian forms (Proposition 4.1) -/

section DiagonalRestriction

/-- **Proposition 4.1 (`\ref{prop-diag-rest}`), part 1**: the diagonal restriction `x ↦ Q x x` of
any Hermitian form `Q : X → X → A` on a left `A`-module `X` is a quadrance. -/
theorem isQuadrance_of_isHermitianForm {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X] {Q : X → X → A} (hQ : IsHermitianForm Q) :
    IsQuadrance (fun x ↦ Q x x) where
  self_star x := (hQ.star_diag x).symm
  smul_conj α x := hQ.smul_diag α x
  continuous_linear_comb x y := by
    have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
    have _ : ContinuousStar A := continuousStar_of_isModuleTopology A
    have _ : ContinuousSMul ℝ A := IsModuleTopology.toContinuousSMul ℝ A
    have hAlg : Continuous (fun p : ℝ × A ↦ algebraMap ℝ A p.1) := by
      have heq : (fun p : ℝ × A ↦ algebraMap ℝ A p.1) = fun p : ℝ × A ↦ p.1 • (1 : A) := by
        funext p; rw [Algebra.algebraMap_eq_smul_one]
      rw [heq]
      exact continuous_fst.smul continuous_const
    have hfun : (fun p : ℝ × A ↦
          Q ((algebraMap ℝ A p.1) • x + p.2 • y) ((algebraMap ℝ A p.1) • x + p.2 • y)) =
        fun p : ℝ × A ↦
          (algebraMap ℝ A p.1 * Q x x * star (algebraMap ℝ A p.1) +
            algebraMap ℝ A p.1 * Q x y * star p.2) +
          (p.2 * Q y x * star (algebraMap ℝ A p.1) + p.2 * Q y y * star p.2) := by
      funext p
      rw [hQ.add_left, hQ.add_right, hQ.add_right, hQ.smul_diag, hQ.smul_diag,
        hQ.smul_left, hQ.smul_right, hQ.smul_left, hQ.smul_right, ← mul_assoc, ← mul_assoc]
    rw [hfun]
    have hc1 : Continuous
        (fun p : ℝ × A ↦ algebraMap ℝ A p.1 * Q x x * star (algebraMap ℝ A p.1)) :=
      (hAlg.mul continuous_const).mul (continuous_star.comp hAlg)
    have hc2 : Continuous (fun p : ℝ × A ↦ algebraMap ℝ A p.1 * Q x y * star p.2) :=
      (hAlg.mul continuous_const).mul (continuous_star.comp continuous_snd)
    have hc3 : Continuous (fun p : ℝ × A ↦ p.2 * Q y x * star (algebraMap ℝ A p.1)) :=
      (continuous_snd.mul continuous_const).mul (continuous_star.comp hAlg)
    have hc4 : Continuous (fun p : ℝ × A ↦ p.2 * Q y y * star p.2) :=
      (continuous_snd.mul continuous_const).mul (continuous_star.comp continuous_snd)
    exact (hc1.add hc2).add (hc3.add hc4)

/-- **Proposition 4.1 (`\ref{prop-diag-rest}`, `\ref{eq-genpar}`), part 2**: if `Q : X → X → A`
is a Hermitian form and `H ≤ Aˣ` is a compact subgroup leaving `x ↦ Q x x` invariant with
`unitMoment H 1 = 0`, then `Q x x + Q y y = \int_H Q(x + h y, x + h y)\,dh`. -/
theorem generalized_parallelogram_of_isHermitianForm {A X : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] [AddCommGroup X] [Module A X]
    {Q : X → X → A} (hQ : IsHermitianForm Q)
    (H : Subgroup Aˣ) [CompactSpace H]
    (hinv : ∀ (h : H) (x : X), Q (((h : Aˣ) : A) • x) (((h : Aˣ) : A) • x) = Q x x)
    (hmu1 : unitMoment H 1 = 0) (x y : X) :
    Q x x + Q y y =
      @haarIntegral H _ _ (by have _ := isTopologicalGroup_units A; infer_instance) _
        A _ _ _ (fun h : H ↦ Q (x + ((h : Aˣ) : A) • y) (x + ((h : Aˣ) : A) • y)) := by
  have _ : IsTopologicalGroup Aˣ := isTopologicalGroup_units A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousStar A := continuousStar_of_isModuleTopology A
  have hch : Continuous (fun h : H ↦ ((h : Aˣ) : A)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hcs : Continuous (fun h : H ↦ star ((h : Aˣ) : A)) := continuous_star.comp hch
  have hInt1 : haarIntegral H (fun h : H ↦ ((h : Aˣ) : A)) = 0 := by
    simpa [unitMoment_def] using hmu1
  have hexp : (fun h : H ↦ Q (x + ((h : Aˣ) : A) • y) (x + ((h : Aˣ) : A) • y)) =
      fun h : H ↦
        (Q x x + Q y y) + (Q x y * star ((h : Aˣ) : A) + ((h : Aˣ) : A) * Q y x) := by
    funext h
    rw [hQ.add_left, hQ.add_right, hQ.add_right, hinv h y, hQ.smul_right, hQ.smul_left]
    abel
  have hc0 : Continuous (fun _ : H ↦ Q x x + Q y y) := continuous_const
  have hc1 : Continuous (fun h : H ↦ Q x y * star ((h : Aˣ) : A)) := continuous_const.mul hcs
  have hc2 : Continuous (fun h : H ↦ ((h : Aˣ) : A) * Q y x) := hch.mul continuous_const
  have hc12 : Continuous (fun h : H ↦ Q x y * star ((h : Aˣ) : A) + ((h : Aˣ) : A) * Q y x) :=
    hc1.add hc2
  symm
  rw [hexp, haarIntegral_add hc0 hc12, haarIntegral_add hc1 hc2, haarIntegral_const]
  have h1 : haarIntegral H (fun h : H ↦ Q x y * star ((h : Aˣ) : A)) = 0 := by
    rw [← mul_haarIntegral (Q x y) hcs, ← star_haarIntegral hch, hInt1, star_zero, mul_zero]
  have h2 : haarIntegral H (fun h : H ↦ ((h : Aˣ) : A) * Q y x) = 0 := by
    rw [← haarIntegral_mul hch (Q y x), hInt1, zero_mul]
  rw [h1, h2, add_zero, add_zero]

/-- Direct algebraic verification of the classical parallelogram identity (`\ref{eq-classpar}`)
for the diagonal restriction `x ↦ Q x x` of any Hermitian form `Q`. -/
theorem classicalParallelogram_of_isHermitianForm {A X : Type*} [Ring A] [StarRing A]
    [AddCommGroup X] [Module A X] {Q : X → X → A} (hQ : IsHermitianForm Q) :
    ClassicalParallelogram (fun x ↦ Q x x) := by
  rw [classicalParallelogram_def]
  intro x y
  rw [hQ.add_left, hQ.add_right, hQ.add_right, hQ.sub_left, hQ.sub_right, hQ.sub_right]
  rw [two_mul]
  abel

private lemma mem_closure_neg_one_iff {A : Type*} [Ring A] (u : Aˣ) :
    u ∈ Subgroup.closure ({(-1 : Aˣ)} : Set Aˣ) ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    let S : Subgroup Aˣ :=
      { carrier := {v : Aˣ | v = 1 ∨ v = -1}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl) (rfl | rfl) <;> simp
        inv_mem' := by
          rintro a (rfl | rfl) <;> simp }
    have hle : Subgroup.closure ({(-1 : Aˣ)} : Set Aˣ) ≤ S :=
      (Subgroup.closure_le S).mpr (Set.singleton_subset_iff.mpr (Or.inr rfl))
    exact hle hu
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- **Proposition 4.1 remark (lines 1161–1165)**: specializing the generalized parallelogram
identity (`\ref{eq-genpar}`) to the subgroup `H = Subgroup.closure {(-1 : Aˣ)} ≤ Aˣ` yields the
classical parallelogram identity (`\ref{eq-classpar}`) for any Hermitian form `Q`. -/
theorem classicalParallelogram_of_neg_one_subgroup {A X : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] [AddCommGroup X] [Module A X]
    {Q : X → X → A} (hQ : IsHermitianForm Q) :
    ClassicalParallelogram (fun x ↦ Q x x) := by
  classical
  rw [classicalParallelogram_def]
  intro x y
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact Subsingleton.elim _ _
  · let H : Subgroup Aˣ := Subgroup.closure ({(-1 : Aˣ)} : Set Aˣ)
    have hneg_ne : (-1 : Aˣ) ≠ 1 := by
      intro heq
      have h1 : (-1 : A) = 1 := congrArg Units.val heq
      have h2 : (2 : ℝ) • (1 : A) = 0 := by
        rw [two_smul, ← add_eq_zero_iff_eq_neg.mpr h1.symm]
      have h10 : (1 : A) = 0 := by
        calc (1 : A) = (2 : ℝ)⁻¹ • ((2 : ℝ) • (1 : A)) := by
              rw [smul_smul]; norm_num
          _ = 0 := by rw [h2, smul_zero]
      exact one_ne_zero h10
    let e : Bool ≃ H :=
      { toFun := fun b ↦
          if b then ⟨-1, Subgroup.subset_closure (Set.mem_singleton _)⟩ else 1
        invFun := fun h ↦ decide (h.1 = (-1 : Aˣ))
        left_inv := fun b ↦ by cases b <;> simp [hneg_ne.symm]
        right_inv := fun h ↦ by
          rcases (mem_closure_neg_one_iff h.1).mp h.2 with h1 | h1
          · apply Subtype.ext
            simp [h1, hneg_ne.symm]
          · apply Subtype.ext
            simp [h1] }
    let _ : Fintype H := Fintype.ofEquiv Bool e
    have _ : CompactSpace H := Finite.compactSpace
    have _ : IsTopologicalGroup Aˣ := isTopologicalGroup_units A
    have _ : T2Space A := t2Space_of_isModuleTopology A
    have _ : T2Space Aˣ := Units.instT2Space
    have _ : T2Space H := inferInstance
    have hinv : ∀ (h : H) (z : X), Q (((h : Aˣ) : A) • z) (((h : Aˣ) : A) • z) = Q z z := by
      intro h z
      rcases (mem_closure_neg_one_iff h.1).mp h.2 with h1 | h1
      · rw [h1]; simp
      · rw [h1]; simp [hQ.neg_left, hQ.neg_right]
    have hmu1 : unitMoment H 1 = 0 :=
      unitMoment_one_eq_zero_of_neg_one_mem H (Subgroup.subset_closure (Set.mem_singleton _))
    have hgen := generalized_parallelogram_of_isHermitianForm hQ H hinv hmu1 x y
    rw [haarIntegral_fintype, Fintype.card_congr e.symm, Fintype.card_bool] at hgen
    have hsum : (∑ h : H, Q (x + ((h : Aˣ) : A) • y) (x + ((h : Aˣ) : A) • y)) =
        ∑ b : Bool, Q (x + (((e b : Aˣ) : A)) • y) (x + (((e b : Aˣ) : A)) • y) :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum, Fintype.sum_bool] at hgen
    have heval : Q x x + Q y y = (2 : ℝ)⁻¹ • (Q (x - y) (x - y) + Q (x + y) (x + y)) := by
      simpa [e, sub_eq_add_neg] using hgen
    have hmul2 := congrArg (fun a : A ↦ (2 : ℝ) • a) heval
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hmul2
    rw [add_comm (Q (x + y) (x + y)), ← hmul2, two_smul, two_mul]

end DiagonalRestriction

/-! ### 2. Polarization of quadrances (Proposition 4.2) -/

section PolarizeQuadrance

private lemma continuous_quadrance_param {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X] {G : Subgroup (unitary A)} {q : X → A} (hq : IsQuadrance q)
    (x y : X) :
    Continuous (fun p : ℝ × G ↦
      q ((algebraMap ℝ A p.1) • x + (p.2.1 : A) • y) * (p.2.1 : A)) := by
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have hcg : Continuous (fun p : ℝ × G ↦ (p.2.1 : A)) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd
  have hpair : Continuous (fun p : ℝ × G ↦ (p.1, (p.2.1 : A))) := continuous_fst.prodMk hcg
  exact ((hq.continuous_linear_comb x y).comp hpair).mul hcg

private lemma continuous_quadrance_integrand {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X] {G : Subgroup (unitary A)} {q : X → A} (hq : IsQuadrance q)
    (x y : X) :
    Continuous (fun g : G ↦ q (x + (g.1 : A) • y) * (g.1 : A)) := by
  have hc := (continuous_quadrance_param (G := G) hq x y).comp
    (continuous_const (y := (1 : ℝ)).prodMk continuous_id)
  simpa only [Function.comp_def, id_eq, map_one, one_smul] using hc

/-- **Equation `\ref{eq-Qg}`**: the polarized sesquilinear candidate `Q_G : X → X → A` associated
to a quadrance `q : X → A` and a compact unitary subgroup `G ≤ unitary A`, defined by
`Q_G(x, y) = \kappa \cdot \int_G q(x + g y) g\,dg`. -/
noncomputable def polarizeQuadrance {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    (G : Subgroup (unitary A)) [CompactSpace G] (q : X → A) (x y : X) : A :=
  let _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  polarizationConst A * haarIntegral G (fun g : G ↦ q (x + (g.1 : A) • y) * (g.1 : A))

/-- Definitional unfolding of `polarizeQuadrance`. -/
theorem polarizeQuadrance_def {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    (G : Subgroup (unitary A)) [CompactSpace G] (q : X → A) (x y : X) :
    polarizeQuadrance G q x y =
      polarizationConst A *
        @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance) _
          A _ _ _ (fun g : G ↦ q (x + (g.1 : A) • y) * (g.1 : A)) :=
  (rfl)

/-- **Proposition 4.2 (`\ref{prop-qgproperties}`), part (a)**: `Q_G(x, x) = q(x)`. -/
theorem polarizeQuadrance_diag {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (x : X) :
    polarizeQuadrance G q x x = q x := by
  have hA : IsPolarizable A := hG.isPolarizable
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  rcases (isPolarizing_iff G).mp hG with ⟨_, hspan, hint⟩
  have hgen : GeneratesStarAlgebra G := (generatesStarAlgebra_iff_span_eq_top G).mpr hspan
  have hcg : Continuous (fun g : G ↦ (g.1 : A)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hexp : (fun g : G ↦ q (x + (g.1 : A) • x) * (g.1 : A)) =
      fun g : G ↦
        (q x * (g.1 : A) + q x) + ((g.1 : A) * q x * (g.1 : A) + (g.1 : A) * q x) := by
    funext g
    have hsg : star (g.1 : A) * (g.1 : A) = 1 := mem_unitary_iff_star_mul_eq_one.mp g.1.2
    have hadd : x + (g.1 : A) • x = (1 + (g.1 : A)) • x := by rw [add_smul, one_smul]
    have hright : (1 + star (g.1 : A)) * (g.1 : A) = (g.1 : A) + 1 := by
      rw [add_mul, one_mul, hsg]
    rw [hadd, hq.smul_conj, star_add, star_one, mul_assoc ((1 + (g.1 : A)) * q x), hright]
    noncomm_ring
  have hc1 : Continuous (fun g : G ↦ q x * (g.1 : A)) := continuous_const.mul hcg
  have hc2 : Continuous (fun _ : G ↦ q x) := continuous_const
  have hc3 : Continuous (fun g : G ↦ (g.1 : A) * q x * (g.1 : A)) :=
    (hcg.mul continuous_const).mul hcg
  have hc4 : Continuous (fun g : G ↦ (g.1 : A) * q x) := hcg.mul continuous_const
  have hc12 : Continuous (fun g : G ↦ q x * (g.1 : A) + q x) := hc1.add hc2
  have hc34 : Continuous (fun g : G ↦ (g.1 : A) * q x * (g.1 : A) + (g.1 : A) * q x) :=
    hc3.add hc4
  rw [polarizeQuadrance_def, hexp, haarIntegral_add hc12 hc34,
    haarIntegral_add hc1 hc2, haarIntegral_add hc3 hc4]
  have h1 : haarIntegral G (fun g : G ↦ q x * (g.1 : A)) = 0 := by
    rw [← mul_haarIntegral (q x) hcg, hint, mul_zero]
  have h2 : haarIntegral G (fun _ : G ↦ q x) = q x := haarIntegral_const G (q x)
  have h3 : haarIntegral G (fun g : G ↦ (g.1 : A) * q x * (g.1 : A)) =
      q x * algebraSecondMoment A := by
    rw [haarIntegral_mul_self_mul_eq_star_mul_algebraSecondMoment hgen (q x), ← hq.self_star x]
  have h4 : haarIntegral G (fun g : G ↦ (g.1 : A) * q x) = 0 := by
    rw [← haarIntegral_mul hcg (q x), hint, zero_mul]
  rw [h1, h2, h3, h4, zero_add, add_zero]
  have hfac : q x + q x * algebraSecondMoment A = q x * (1 + algebraSecondMoment A) := by
    rw [mul_add, mul_one]
  rw [hfac, ← mul_assoc]
  have hcomm : q x * polarizationConst A = polarizationConst A * q x :=
    Subalgebra.mem_center_iff.mp (polarizationConst_mem_center hA) (q x)
  rw [← hcomm, mul_assoc, polarizationConst_mul_of_isPolarizable hA, mul_one]

/-- **Proposition 4.2 (`\ref{prop-qgproperties}`, `\ref{item-hermitian}`), part (b)**:
`star (Q_G(x, y)) = Q_G(y, x)`. -/
theorem star_polarizeQuadrance {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (x y : X) :
    star (polarizeQuadrance G q x y) = polarizeQuadrance G q y x := by
  have hA : IsPolarizable A := hG.isPolarizable
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have hc := continuous_quadrance_integrand (G := G) hq x y
  rw [polarizeQuadrance_def, polarizeQuadrance_def, star_mul, star_polarizationConst hA,
    Subalgebra.mem_center_iff.mp (polarizationConst_mem_center hA), star_haarIntegral hc]
  congr 1
  have hfun : (fun g : G ↦ star (q (x + (g.1 : A) • y) * (g.1 : A))) =
      fun g : G ↦ q (y + ((g⁻¹).1 : A) • x) * ((g⁻¹).1 : A) := by
    funext g
    have hsg : star (g.1 : A) * (g.1 : A) = 1 := mem_unitary_iff_star_mul_eq_one.mp g.1.2
    have hgs : (g.1 : A) * star (g.1 : A) = 1 := mem_unitary_iff_mul_star_eq_one.mp g.1.2
    have hinv : ((g⁻¹).1 : A) = star (g.1 : A) := by
      change ((g.1⁻¹ : unitary A) : A) = star (g.1 : A)
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    have hvec : y + ((g⁻¹).1 : A) • x = star (g.1 : A) • (x + (g.1 : A) • y) := by
      rw [smul_add, smul_smul, hsg, one_smul, add_comm, hinv]
    rw [star_mul, ← hq.self_star, hvec, hq.smul_conj, star_star, hinv, mul_assoc, hgs, mul_one]
  rw [hfun]
  exact haarIntegral_inv G (fun g : G ↦ q (y + (g.1 : A) • x) * (g.1 : A))

/-- **Proposition 4.2 (`\ref{prop-qgproperties}`), part (c)**: for all `h ∈ G`,
`Q_G(h x, y) = h * Q_G(x, y)`. -/
theorem polarizeQuadrance_smul_unitary_left {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) {h : unitary A} (hh : h ∈ G) (x y : X) :
    polarizeQuadrance G q ((h : A) • x) y = (h : A) * polarizeQuadrance G q x y := by
  have hA : IsPolarizable A := hG.isPolarizable
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  let hg : G := ⟨h, hh⟩
  have hfun : (fun g : G ↦ q ((h : A) • x + (g.1 : A) • y) * (g.1 : A)) =
      fun g : G ↦ (h : A) * (q (x + ((hg⁻¹ * g).1 : A) • y) * ((hg⁻¹ * g).1 : A)) := by
    funext g
    have hhs : (h : A) * star (h : A) = 1 := mem_unitary_iff_mul_star_eq_one.mp h.2
    have hinv : ((hg⁻¹ * g).1 : A) = star (h : A) * (g.1 : A) := by
      change ((h⁻¹ * g.1 : unitary A) : A) = star (h : A) * (g.1 : A)
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    have hvec : (h : A) • x + (g.1 : A) • y = (h : A) • (x + ((hg⁻¹ * g).1 : A) • y) := by
      rw [smul_add, smul_smul, hinv, ← mul_assoc, hhs, one_mul]
    rw [hvec, hq.smul_conj, hinv]
    simp only [mul_assoc]
  have hcShift : Continuous (fun g : G ↦ q (x + ((hg⁻¹ * g).1 : A) • y) * ((hg⁻¹ * g).1 : A)) :=
    (continuous_quadrance_integrand (G := G) hq x y).comp (continuous_const.mul continuous_id)
  rw [polarizeQuadrance_def, polarizeQuadrance_def, hfun, ← mul_haarIntegral (h : A) hcShift,
    haarIntegral_mul_left G hg⁻¹ (fun g : G ↦ q (x + (g.1 : A) • y) * (g.1 : A)), ← mul_assoc,
    ← Subalgebra.mem_center_iff.mp (polarizationConst_mem_center hA) (h : A), mul_assoc]

/-- **Proposition 4.2 (`\ref{prop-qgproperties}`), part (d)**: `Q_G(x, 0) = 0`. -/
theorem polarizeQuadrance_zero_right {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] (hG : IsPolarizing G) (q : X → A) (x : X) :
    polarizeQuadrance G q x 0 = 0 := by
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  rcases (isPolarizing_iff G).mp hG with ⟨_, _, hint⟩
  have hcg : Continuous (fun g : G ↦ (g.1 : A)) :=
    continuous_subtype_val.comp continuous_subtype_val
  rw [polarizeQuadrance_def]
  simp only [smul_zero, add_zero]
  rw [← mul_haarIntegral (q x) hcg, hint, mul_zero, mul_zero]

/-- Symmetry consequence of Proposition 4.2(b,d): `Q_G(0, y) = 0`. -/
theorem polarizeQuadrance_zero_left {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (y : X) :
    polarizeQuadrance G q 0 y = 0 := by
  rw [← star_star (polarizeQuadrance G q 0 y), star_polarizeQuadrance hq hG 0 y,
    polarizeQuadrance_zero_right hG q y, star_zero]

end PolarizeQuadrance

/-! ### 3. Generalization of the Jordan--von Neumann theorem (Theorem 1.6) -/

section JordanVonNeumann

private lemma continuous_haarIntegral_param {T G : Type*} [TopologicalSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V]
    {f : T → G → V} (hf : Continuous f.uncurry) :
    Continuous (fun t ↦ haarIntegral G (fun g ↦ f t g)) := by
  let b := Module.finBasis ℝ V
  let e := TauCeti.ModuleTopology.equivFunHomeomorph b
  rw [← e.comp_continuous_iff, continuous_pi_iff]
  intro i
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let φ : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  have hφ : Continuous φ := by
    have _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
    exact IsModuleTopology.continuous_of_linearMap φ
  have heq : (fun t : T ↦ (e ∘ fun t ↦ haarIntegral G (fun g ↦ f t g)) t i) =
      fun t : T ↦ ∫ g : G, φ (f t g) ∂TauCeti.haarProb G := by
    funext t
    have hft : Continuous (fun g : G ↦ f t g) := hf.comp (continuous_const.prodMk continuous_id)
    simp only [Function.comp_apply, e, TauCeti.ModuleTopology.equivFunHomeomorph_apply]
    change φ (haarIntegral G (fun g ↦ f t g)) = _
    rw [haarIntegral_apply_dual hft φ, haarIntegral_real_eq]
  rw [heq]
  exact TauCeti.continuous_integral_of_compact_support (TauCeti.haarProb G) isCompact_univ
    (hφ.comp hf) (fun _ _ _ ↦ Set.mem_univ _)

private lemma polarizeQuadrance_two_left {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (hpar : ClassicalParallelogram q) (x y : X) :
    polarizeQuadrance G q (x + x) y = (2 : ℝ) • polarizeQuadrance G q x y := by
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  rcases (isPolarizing_iff G).mp hG with ⟨_, _, hint⟩
  have hcg : Continuous (fun g : G ↦ (g.1 : A)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcxy := continuous_quadrance_integrand (G := G) hq x y
  have hexp : (fun g : G ↦ q ((x + x) + (g.1 : A) • y) * (g.1 : A)) =
      fun g : G ↦
        ((2 : ℝ) • (q x * (g.1 : A)) + (2 : ℝ) • (q (x + (g.1 : A) • y) * (g.1 : A))) -
          (g.1 : A) * q y := by
    funext g
    have hp := (classicalParallelogram_def q).mp hpar (x + (g.1 : A) • y) x
    have hsub : (x + (g.1 : A) • y) - x = (g.1 : A) • y := by abel
    have hadd : (x + (g.1 : A) • y) + x = (x + x) + (g.1 : A) • y := by abel
    rw [hsub, hadd] at hp
    have hq2 : q ((x + x) + (g.1 : A) • y) =
        2 * (q (x + (g.1 : A) • y) + q x) - q ((g.1 : A) • y) := eq_sub_of_add_eq hp
    have hsg : star (g.1 : A) * (g.1 : A) = 1 := mem_unitary_iff_star_mul_eq_one.mp g.1.2
    have hqy : q ((g.1 : A) • y) * (g.1 : A) = (g.1 : A) * q y := by
      rw [hq.smul_conj, mul_assoc, hsg, mul_one]
    rw [hq2, sub_mul, hqy, two_mul, add_mul, add_mul, two_smul, two_smul]
    abel
  have hc1 : Continuous (fun g : G ↦ (2 : ℝ) • (q x * (g.1 : A))) :=
    continuous_const.smul (continuous_const.mul hcg)
  have hc2 : Continuous (fun g : G ↦ (2 : ℝ) • (q (x + (g.1 : A) • y) * (g.1 : A))) :=
    continuous_const.smul hcxy
  have hc12 : Continuous (fun g : G ↦
      (2 : ℝ) • (q x * (g.1 : A)) + (2 : ℝ) • (q (x + (g.1 : A) • y) * (g.1 : A))) :=
    hc1.add hc2
  have hc3 : Continuous (fun g : G ↦ (g.1 : A) * q y) := hcg.mul continuous_const
  rw [polarizeQuadrance_def, polarizeQuadrance_def, hexp, haarIntegral_sub hc12 hc3,
    haarIntegral_add hc1 hc2, haarIntegral_smul, haarIntegral_smul]
  have h1 : haarIntegral G (fun g : G ↦ q x * (g.1 : A)) = 0 := by
    rw [← mul_haarIntegral (q x) hcg, hint, mul_zero]
  have h3 : haarIntegral G (fun g : G ↦ (g.1 : A) * q y) = 0 := by
    rw [← haarIntegral_mul hcg (q y), hint, zero_mul]
  rw [h1, h3, smul_zero, zero_add, sub_zero, mul_smul_comm]

private lemma polarizeQuadrance_two_right {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (hpar : ClassicalParallelogram q) (x y : X) :
    polarizeQuadrance G q x (y + y) = (2 : ℝ) • polarizeQuadrance G q x y := by
  rw [← star_polarizeQuadrance hq hG (y + y) x, polarizeQuadrance_two_left hq hG hpar y x,
    star_smul, star_trivial, star_polarizeQuadrance hq hG y x]

private lemma polarizeQuadrance_add_left {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (hpar : ClassicalParallelogram q) (x y z : X) :
    polarizeQuadrance G q (x + y) z =
      polarizeQuadrance G q x z + polarizeQuadrance G q y z := by
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  rcases (isPolarizing_iff G).mp hG with ⟨_, _, hint⟩
  have hcg : Continuous (fun g : G ↦ (g.1 : A)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcx := continuous_quadrance_integrand (G := G) hq x z
  have hcy := continuous_quadrance_integrand (G := G) hq y z
  have hcxy := continuous_quadrance_integrand (G := G) hq (x + y) (z + z)
  have hcdiff : Continuous (fun g : G ↦ q (x - y) * (g.1 : A)) := continuous_const.mul hcg
  have h2 : (2 : ℝ) • (polarizeQuadrance G q x z + polarizeQuadrance G q y z) =
      (2 : ℝ) • polarizeQuadrance G q (x + y) z := by
    rw [← polarizeQuadrance_two_right hq hG hpar (x + y) z, polarizeQuadrance_def,
      polarizeQuadrance_def, polarizeQuadrance_def, ← mul_add, ← mul_smul_comm]
    congr 1
    rw [← haarIntegral_add hcx hcy, ← haarIntegral_smul]
    have hfun : (fun g : G ↦
          (2 : ℝ) • (q (x + (g.1 : A) • z) * (g.1 : A) + q (y + (g.1 : A) • z) * (g.1 : A))) =
        fun g : G ↦
          q ((x + y) + (g.1 : A) • (z + z)) * (g.1 : A) + q (x - y) * (g.1 : A) := by
      funext g
      have hp := (classicalParallelogram_def q).mp hpar (x + (g.1 : A) • z) (y + (g.1 : A) • z)
      have hadd : (x + (g.1 : A) • z) + (y + (g.1 : A) • z) =
          (x + y) + (g.1 : A) • (z + z) := by
        rw [smul_add]; abel
      have hsub : (x + (g.1 : A) • z) - (y + (g.1 : A) • z) = x - y := by abel
      rw [hadd, hsub] at hp
      calc (2 : ℝ) • (q (x + (g.1 : A) • z) * (g.1 : A) + q (y + (g.1 : A) • z) * (g.1 : A))
          = (2 * (q (x + (g.1 : A) • z) + q (y + (g.1 : A) • z))) * (g.1 : A) := by
              rw [two_smul, two_mul, add_mul, add_mul]
        _ = (q ((x + y) + (g.1 : A) • (z + z)) + q (x - y)) * (g.1 : A) := by rw [← hp]
        _ = q ((x + y) + (g.1 : A) • (z + z)) * (g.1 : A) + q (x - y) * (g.1 : A) :=
              add_mul _ _ _
    rw [hfun, haarIntegral_add hcxy hcdiff, ← mul_haarIntegral (q (x - y)) hcg, hint,
      mul_zero, add_zero]
  exact (smul_right_injective A (by norm_num : (2 : ℝ) ≠ 0) h2).symm

private lemma polarizeQuadrance_rat_smul_left {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (hpar : ClassicalParallelogram q)
    (r : ℚ) (x y : X) :
    polarizeQuadrance G q ((algebraMap ℝ A (r : ℝ)) • x) y =
      (r : ℝ) • polarizeQuadrance G q x y := by
  let F : X →+ A :=
    { toFun := fun u ↦ polarizeQuadrance G q u y
      map_zero' := polarizeQuadrance_zero_left hq hG y
      map_add' := fun u v ↦ polarizeQuadrance_add_left hq hG hpar u v y }
  have hmul_den : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    have hq : (r.den : ℚ) * r = (r.num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num r
    exact_mod_cast hq
  let v : X := (algebraMap ℝ A (r : ℝ)) • x
  have hden_v : r.den • v = r.num • x := by
    calc r.den • v
        = ((r.den : ℕ) : A) • ((algebraMap ℝ A (r : ℝ)) • x) := by
            rw [Nat.cast_smul_eq_nsmul]
      _ = (algebraMap ℝ A ((r.den : ℝ) * (r : ℝ))) • x := by
            rw [smul_smul, map_mul, map_natCast]
      _ = (algebraMap ℝ A (r.num : ℝ)) • x := by rw [hmul_den]
      _ = ((r.num : ℤ) : A) • x := by rw [map_intCast]
      _ = r.num • x := Int.cast_smul_eq_zsmul A r.num x
  have hF := congrArg F hden_v
  rw [map_nsmul, map_zsmul] at hF
  have hF' : (r.den : ℝ) • F v = (r.den : ℝ) • ((r : ℝ) • F x) := by
    calc (r.den : ℝ) • F v
        = r.den • F v := by rw [Nat.cast_smul_eq_nsmul]
      _ = r.num • F x := hF
      _ = (r.num : ℝ) • F x := by rw [Int.cast_smul_eq_zsmul]
      _ = ((r.den : ℝ) * (r : ℝ)) • F x := by rw [hmul_den]
      _ = (r.den : ℝ) • ((r : ℝ) • F x) := mul_smul _ _ _
  have hden0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  exact smul_right_injective A hden0 hF'

private lemma polarizeQuadrance_real_smul_left {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (hpar : ClassicalParallelogram q)
    (ξ : ℝ) (x y : X) :
    polarizeQuadrance G q ((algebraMap ℝ A ξ) • x) y =
      ξ • polarizeQuadrance G q x y := by
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : T2Space A := t2Space_of_isModuleTopology A
  have _ : ContinuousSMul ℝ A := IsModuleTopology.toContinuousSMul ℝ A
  let L : ℝ → A := fun t ↦ polarizeQuadrance G q ((algebraMap ℝ A t) • x) y
  let R : ℝ → A := fun t ↦ t • polarizeQuadrance G q x y
  have hcontL : Continuous L := by
    have hint : Continuous (fun t : ℝ ↦
        haarIntegral G (fun g : G ↦ q ((algebraMap ℝ A t) • x + (g.1 : A) • y) * (g.1 : A))) :=
      continuous_haarIntegral_param (continuous_quadrance_param (G := G) hq x y)
    exact continuous_const.mul hint
  have hcontR : Continuous R := continuous_id.smul continuous_const
  have hfun : L = R := Rat.denseRange_cast.equalizer hcontL hcontR (funext fun r ↦
    polarizeQuadrance_rat_smul_left hq hG hpar r x y)
  exact congrFun hfun ξ

/-- **Theorem 1.6 (`\ref{thm-jvn}`), core construction**: if `q : X → A` is a quadrance
satisfying the classical parallelogram identity and `G ≤ unitary A` is a polarizing subgroup,
then `polarizeQuadrance G q` is a Hermitian form on `X`. -/
theorem isHermitianForm_polarizeQuadrance {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] {q : X → A}
    (hq : IsQuadrance q) (hG : IsPolarizing G) (hpar : ClassicalParallelogram q) :
    IsHermitianForm (polarizeQuadrance G q) where
  add_left x y z := polarizeQuadrance_add_left hq hG hpar x y z
  star_symm x y := star_polarizeQuadrance hq hG x y
  smul_left α x y := by
    rcases (isPolarizing_iff G).mp hG with ⟨_, hspan, _⟩
    have hα : α ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) := hspan.symm ▸ trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
    · rintro _ ⟨h, hh, rfl⟩
      exact polarizeQuadrance_smul_unitary_left hq hG hh x y
    · rw [zero_smul, zero_mul]
      exact polarizeQuadrance_zero_left hq hG y
    · intro a b _ _ ha hb
      rw [add_smul, polarizeQuadrance_add_left hq hG hpar, ha, hb, add_mul]
    · intro r a _ ha
      have hvec : (r • a) • x = (algebraMap ℝ A r) • (a • x) := by
        rw [Algebra.smul_def, mul_smul]
      rw [hvec, polarizeQuadrance_real_smul_left hq hG hpar, ha, smul_mul_assoc]

/-- **Theorem 1.6 (`\ref{thm-jvn}`), uniqueness**: if `(A, *)` is a polarizable real
`$*$-algebra`, then a Hermitian form `Q : X → X → A` is uniquely determined by its diagonal
restriction `x ↦ Q x x`. -/
theorem thm_jvn_unique {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    (hA : IsPolarizable A) {q : X → A} {Q₁ Q₂ : X → X → A}
    (hQ₁ : IsHermitianForm Q₁) (hQ₂ : IsHermitianForm Q₂)
    (hq₁ : ∀ x, Q₁ x x = q x) (hq₂ : ∀ x, Q₂ x x = q x) :
    Q₁ = Q₂ := by
  have hG : IsPolarizing (⊤ : Subgroup (unitary A)) := isPolarizing_top hA
  funext x y
  rw [polarization_identity_const hQ₁ hG x y, polarization_identity_const hQ₂ hG x y]
  congr 2
  funext g
  rw [hq₁, hq₂]

/-- **Theorem 1.6 (`\ref{thm-jvn}`, `\ref{eq-classpar}`), existence equivalence**: on a left
module `X` over a polarizable real `$*$-algebra` `A`, a quadrance `q : X → A` is the diagonal
restriction of a Hermitian form if and only if `q` satisfies the classical parallelogram identity
`q(x + y) + q(x - y) = 2(q(x) + q(y))`. -/
theorem thm_jvn_iff {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    (hA : IsPolarizable A) {q : X → A} (hq : IsQuadrance q) :
    (∃ Q : X → X → A, IsHermitianForm Q ∧ ∀ x, Q x x = q x) ↔
      ClassicalParallelogram q := by
  constructor
  · rintro ⟨Q, hQ, hQq⟩
    have hfun : q = fun x ↦ Q x x := funext fun x ↦ (hQq x).symm
    rw [hfun]
    exact classicalParallelogram_of_isHermitianForm hQ
  · intro hpar
    have hG : IsPolarizing (⊤ : Subgroup (unitary A)) := isPolarizing_top hA
    have _ : CompactSpace (⊤ : Subgroup (unitary A)) := hG.compactSpace
    exact ⟨polarizeQuadrance (⊤ : Subgroup (unitary A)) q,
      isHermitianForm_polarizeQuadrance hq hG hpar,
      polarizeQuadrance_diag hq hG⟩

/-- **Theorem 1.6 (`\ref{thm-jvn}`, `\ref{eq-classpar}`)** (unified): for a polarizable real
`$*$-algebra` `(A, *)`, a left `A`-module `X`, and a quadrance `q : X → A`, there exists a
Hermitian form `Q` on `X` with `Q x x = q x` for all `x` if and only if `q` satisfies the
classical parallelogram identity, and whenever such a Hermitian form exists it is unique. -/
theorem thm_jvn {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    (hA : IsPolarizable A) {q : X → A} (hq : IsQuadrance q) :
    ((∃ Q : X → X → A, IsHermitianForm Q ∧ ∀ x, Q x x = q x) ↔
      ClassicalParallelogram q) ∧
    (∀ Q₁ Q₂ : X → X → A, IsHermitianForm Q₁ → IsHermitianForm Q₂ →
      (∀ x, Q₁ x x = q x) → (∀ x, Q₂ x x = q x) → Q₁ = Q₂) :=
  ⟨thm_jvn_iff hA hq, fun _ _ hQ₁ hQ₂ hq₁ hq₂ ↦ thm_jvn_unique hA hQ₁ hQ₂ hq₁ hq₂⟩

/-- Unconditional non-degenerate joint witness showing that `ℍ[ℝ]` (non-commutative),
`⊤ : Subgroup (unitary ℍ[ℝ])`, `Q x y = x * star y`, and `q x = x * star x` simultaneously
satisfy `IsPolarizable`, `IsPolarizing`, `IsHermitianForm`, `IsQuadrance`, and
`ClassicalParallelogram` with `q 1 = 1 ≠ 0`. -/
theorem nonvacuity_hermitian_quadrance_quaternion :
    ∃ (q : Quaternion ℝ → Quaternion ℝ) (Q : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ),
      IsPolarizable (Quaternion ℝ) ∧
      IsPolarizing (⊤ : Subgroup (unitary (Quaternion ℝ))) ∧
      IsHermitianForm Q ∧
      IsQuadrance q ∧
      ClassicalParallelogram q ∧
      (∀ x, Q x x = q x) ∧
      q 1 ≠ 0 := by
  let Q : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ := fun x y ↦ x * star y
  have hQ : IsHermitianForm Q :=
    { add_left := fun x y z ↦ add_mul x y (star z)
      smul_left := fun α x y ↦ mul_assoc α x (star y)
      star_symm := fun x y ↦ by rw [star_mul, star_star] }
  have hA : IsPolarizable (Quaternion ℝ) := isPolarizable_realDivAlgTag .quaternion
  refine ⟨fun x ↦ Q x x, Q, hA, isPolarizing_top hA, hQ,
    isQuadrance_of_isHermitianForm hQ, classicalParallelogram_of_isHermitianForm hQ,
    fun _ ↦ rfl, ?_⟩
  simp [Q]

end JordanVonNeumann

end Papers.arxiv_2204_12014
