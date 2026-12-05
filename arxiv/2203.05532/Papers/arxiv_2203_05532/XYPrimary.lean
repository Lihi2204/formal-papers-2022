module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05532.RadicalCorollaries

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# `(x, y)`-Primary Ideals and Radical Structure of `a x + y^2` (`alg-geom.tex`, §3.2)

Completes Section 3 of `arXiv:2203.05532`, entirely on standard Lean axioms (`0` megatheorems):

* **Proposition 3.10** (, `alg-geom.tex:196-212`): public
  standard-Lean-axiom counterexample `not_xy_primary_unit_coeff_literal` showing the scalar factor
  noted in the proof (`alg-geom.tex:211`) is necessary, and sharp theorem `xy_primary_structure`
  proved directly via Nakayama's lemma and a `2 × 2` Jacobian determinant argument.
* **Proposition 3.11** (, `alg-geom.tex:214-248`,
  `radical_span_ax_add_y_sq`): `√(a x + y^2, b x + y^2) = (a x + y^2, b x + y^2, y (a - b))`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section Proposition310

/-- **Case-1 counterexample to the literal unit-coefficient display in Proposition 3.10**
(, `alg-geom.tex:202`):
over any field `K` of characteristic zero (in particular any algebraically closed field of
characteristic zero) in `Fin 4` variables,
`Q₁ = X 0 * X 2 + X 1 ^ 2` and `Q₂ = 2 • (X 0 * X 3 + X 1 ^ 2)` satisfy every hypothesis of
Proposition 3.10, yet there do not exist linear forms `a, b, x, y` with `Q₁ = a * x + y ^ 2` and
`Q₂ = b * x + y ^ 2` (since `Q₁ - Q₂ = X 0 * (X 2 - 2 • X 3) - X 1 ^ 2` is irreducible, whereas
`(a - b) * x` is reducible; the statement holds up to scalar `c` (`Q₂ = c • (b * x + y ^ 2)`)
as noted in the paper's proof at `alg-geom.tex:211`). -/
theorem not_xy_primary_unit_coeff_literal (K : Type*) [Field K] [CharZero K] :
    ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
      Q₁ ∈ quadForms (Fin 4) K ∧ Q₂ ∈ quadForms (Fin 4) K ∧
      Irreducible Q₁ ∧ Irreducible Q₂ ∧
      linSpace Q₁ ≠ linSpace Q₂ ∧
      ¬ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))).IsRadical ∧
      (∀ ℓ ∈ linearForms (Fin 4) K, ℓ ≠ 0 →
        ℓ ^ 2 ∉ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))) ∧
      ¬ ∃ a b x y : MvPolynomial (Fin 4) K,
        a ∈ linearForms (Fin 4) K ∧ b ∈ linearForms (Fin 4) K ∧
        x ∈ linearForms (Fin 4) K ∧ y ∈ linearForms (Fin 4) K ∧
        Q₁ = a * x + y ^ 2 ∧ Q₂ = b * x + y ^ 2 := by
  let Q₁ : MvPolynomial (Fin 4) K := X 0 * X 2 + X 1 ^ 2
  let Q₂ : MvPolynomial (Fin 4) K := (2 : K) • (X 0 * X 3 + X 1 ^ 2)
  have hQ₁ : Q₁ ∈ quadForms (Fin 4) K :=
    ((isHomogeneous_X K 0).mul (isHomogeneous_X K 2)).add ((isHomogeneous_X K 1).pow 2)
  have hQ₂ : Q₂ ∈ quadForms (Fin 4) K :=
    Submodule.smul_mem _ _
      (((isHomogeneous_X K 0).mul (isHomogeneous_X K 3)).add ((isHomogeneous_X K 1).pow 2))
  have hirr_form : ∀ (α β γ : K), (α ≠ 0 ∨ β ≠ 0) → γ ≠ 0 →
      Irreducible ((X (0 : Fin 4) : MvPolynomial (Fin 4) K) * (α • X 2 + β • X 3) +
        γ • X 1 ^ 2) := by
    intro α β γ hαβ hγ
    set P : MvPolynomial (Fin 4) K := X 0 * (α • X 2 + β • X 3) + γ • X 1 ^ 2
    have hP_quad : P ∈ quadForms (Fin 4) K :=
      Submodule.add_mem _
        (mul_mem_quadForms (isHomogeneous_X K 0)
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (isHomogeneous_X K 2))
            (Submodule.smul_mem _ _ (isHomogeneous_X K 3))))
        (Submodule.smul_mem _ _ (sq_mem_quadForms (isHomogeneous_X K 1)))
    have hP0 : P ≠ 0 := fun h0 ↦ by
      have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
      simp [P, hγ] at h
    by_contra hred
    obtain ⟨u, v, hu, hv, hPuv⟩ := (not_irreducible_quadForm_iff_exists_mul hP_quad hP0).mp hred
    have hu_eq : u = ∑ i : Fin 4, u.coeff (Finsupp.single i 1) • X i := by
      rw [← MvPolynomial.homogeneousComponent_one_eq_sum u, homogeneousComponent_eq_self hu]
    have hv_eq : v = ∑ i : Fin 4, v.coeff (Finsupp.single i 1) • X i := by
      rw [← MvPolynomial.homogeneousComponent_one_eq_sum v, homogeneousComponent_eq_self hv]
    let au := fun i : Fin 4 ↦ u.coeff (Finsupp.single i 1)
    let av := fun i : Fin 4 ↦ v.coeff (Finsupp.single i 1)
    have hev : ∀ t : Fin 4 → K, t 0 * (α * t 2 + β * t 3) + γ * t 1 ^ 2 =
        (∑ i : Fin 4, au i * t i) * (∑ i : Fin 4, av i * t i) := by
      intro t
      have h := congrArg (MvPolynomial.eval t) hPuv
      rw [hu_eq, hv_eq] at h
      simpa [P, au, av, map_sum, map_smul, map_mul, smul_eq_mul] using h
    have h1 : γ = au 1 * av 1 := by
      simpa [Fin.sum_univ_four] using hev ![0, 1, 0, 0]
    have h0 : au 0 = 0 ∨ av 0 = 0 := by
      simpa [Fin.sum_univ_four] using hev ![1, 0, 0, 0]
    have h01 : γ = (au 0 + au 1) * (av 0 + av 1) := by
      simpa [Fin.sum_univ_four] using hev ![1, 1, 0, 0]
    have hau1 : au 1 ≠ 0 := fun hz ↦ hγ (by rw [hz, zero_mul] at h1; exact h1)
    have hav1 : av 1 ≠ 0 := fun hz ↦ hγ (by rw [hz, mul_zero] at h1; exact h1)
    rcases h0 with hau0 | hav0
    · rw [hau0] at h01
      have hav0_0 : av 0 = 0 := (mul_eq_zero.mp (by linear_combination h1 - h01)).resolve_left hau1
      have h2 : α = au 2 * av 2 := by
        simpa [Fin.sum_univ_four, hau0, hav0_0] using hev ![1, 0, 1, 0]
      have h3 : β = au 3 * av 3 := by
        simpa [Fin.sum_univ_four, hau0, hav0_0] using hev ![1, 0, 0, 1]
      have h20 : au 2 = 0 ∨ av 2 = 0 := by
        simpa [Fin.sum_univ_four] using hev ![0, 0, 1, 0]
      have h30 : au 3 = 0 ∨ av 3 = 0 := by
        simpa [Fin.sum_univ_four] using hev ![0, 0, 0, 1]
      rcases hαβ with hα | hβ
      · rcases h20 with ha2 | hv2
        · rw [ha2, zero_mul] at h2; exact hα h2
        · rw [hv2, mul_zero] at h2; exact hα h2
      · rcases h30 with ha3 | hv3
        · rw [ha3, zero_mul] at h3; exact hβ h3
        · rw [hv3, mul_zero] at h3; exact hβ h3
    · rw [hav0] at h01
      have hau0_0 : au 0 = 0 := (mul_eq_zero.mp (by linear_combination h1 - h01)).resolve_right hav1
      have h2 : α = au 2 * av 2 := by
        simpa [Fin.sum_univ_four, hau0_0, hav0] using hev ![1, 0, 1, 0]
      have h3 : β = au 3 * av 3 := by
        simpa [Fin.sum_univ_four, hau0_0, hav0] using hev ![1, 0, 0, 1]
      have h20 : au 2 = 0 ∨ av 2 = 0 := by
        simpa [Fin.sum_univ_four] using hev ![0, 0, 1, 0]
      have h30 : au 3 = 0 ∨ av 3 = 0 := by
        simpa [Fin.sum_univ_four] using hev ![0, 0, 0, 1]
      rcases hαβ with hα | hβ
      · rcases h20 with ha2 | hv2
        · rw [ha2, zero_mul] at h2; exact hα h2
        · rw [hv2, mul_zero] at h2; exact hα h2
      · rcases h30 with ha3 | hv3
        · rw [ha3, zero_mul] at h3; exact hβ h3
        · rw [hv3, mul_zero] at h3; exact hβ h3
  have hQ₁_irr : Irreducible Q₁ := by
    simpa [Q₁] using hirr_form 1 0 1 (Or.inl one_ne_zero) one_ne_zero
  have hQ₂_irr : Irreducible Q₂ := by
    have heq : Q₂ = X 0 * ((0 : K) • X 2 + (2 : K) • X 3) + (2 : K) • X 1 ^ 2 := by
      dsimp only [Q₂]; simp [smul_add]
    rw [heq]
    exact hirr_form 0 2 2 (Or.inr two_ne_zero) two_ne_zero
  have hlin_ne : linSpace Q₁ ≠ linSpace Q₂ := by
    intro heq
    have hdec₁ : IsQuadDecomp Q₁ 2 ![X 0, X 1] ![X 2, X 1] :=
      ⟨fun i ↦ by fin_cases i <;> exact isHomogeneous_X K _,
       fun i ↦ by fin_cases i <;> exact isHomogeneous_X K _, by simp [Q₁, Fin.sum_univ_two, sq]⟩
    have hdec₂ : IsQuadDecomp Q₂ 2 ![(2 : K) • X 0, (2 : K) • X 1] ![X 3, X 1] :=
      ⟨fun i ↦ by fin_cases i <;> exact Submodule.smul_mem _ _ (isHomogeneous_X K _),
       fun i ↦ by fin_cases i <;> exact isHomogeneous_X K _, by
        simp [Q₂, Fin.sum_univ_two, sq, smul_add]⟩
    have hrk₁ : quadRank Q₁ = 2 :=
      le_antisymm (quadRank_le_of_repr hdec₁) (two_le_quadRank_of_irreducible hQ₁ hQ₁_irr)
    have hrk₂ : quadRank Q₂ = 2 :=
      le_antisymm (quadRank_le_of_repr hdec₂) (two_le_quadRank_of_irreducible hQ₂ hQ₂_irr)
    rw [linSpace_of_mem_quadForms hQ₁, linSpace_of_mem_quadForms hQ₂, hrk₁, hrk₂] at heq
    simp only [Nat.reduceLeDiff, ↓reduceIte] at heq
    rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec₁ hrk₁,
      ← minimal_repr_span_eq_linSpaceOld_of_eq hdec₂ hrk₂] at heq
    have hX2_in : (X (2 : Fin 4) : MvPolynomial (Fin 4) K) ∈
        Submodule.span K (Set.range ![(2 : K) • X 0, (2 : K) • X 1] ∪ Set.range ![X 3, X 1]) := by
      rw [← heq]
      exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    have hX2_0 : MvPolynomial.eval ![0, 0, 1, 0] (X (2 : Fin 4) : MvPolynomial (Fin 4) K) = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ MvPolynomial.eval ![0, 0, 1, 0] z = 0)
        (fun z hz ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun _ _ _ ha ↦ by simp [ha]) hX2_in
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i <;> simp
    simp at hX2_0
  have hnrad : ¬ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))).IsRadical := by
    intro hrad
    let P : MvPolynomial (Fin 4) K := X 1 * (X 2 - X 3)
    have hP_quad : P ∈ quadForms (Fin 4) K :=
      mul_mem_quadForms (isHomogeneous_X K 1)
        (Submodule.sub_mem _ (isHomogeneous_X K 2) (isHomogeneous_X K 3))
    have hP_rad : P ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))).radical := by
      refine ⟨2, ?_⟩
      have hsq : P ^ 2 = (-(X 3 * (X 2 - X 3))) * Q₁ +
          ((2⁻¹ : K) • (X 2 * (X 2 - X 3))) * Q₂ := by
        dsimp only [P, Q₁, Q₂]
        simp only [MvPolynomial.smul_eq_C_mul]
        have h2inv : (C (2⁻¹ : K) : MvPolynomial (Fin 4) K) * C 2 = 1 := by
          rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
        linear_combination (X 2 * (X 2 - X 3) * (X 0 * X 3 + X 1 ^ 2)) * (-h2inv)
      rw [hsq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert Q₁ {Q₂})))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))))
    have hP_span : P ∈ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K)) :=
      (mem_ideal_span_pair_quadForms_iff_mem_span hQ₁ hQ₂ hP_quad).mp (hrad hP_rad)
    rw [Submodule.mem_span_pair] at hP_span
    obtain ⟨c₁, c₂, hc⟩ := hP_span
    have h1 : c₁ = 0 := by
      simpa [Q₁, Q₂, P] using congrArg (MvPolynomial.eval ![1, 0, 1, 0]) hc
    have h2 : c₂ * 2 = 0 := by
      simpa [Q₁, Q₂, P] using congrArg (MvPolynomial.eval ![1, 0, 0, 1]) hc
    have h3 : c₁ + c₂ * 2 = 1 := by
      simpa [Q₁, Q₂, P] using congrArg (MvPolynomial.eval ![0, 1, 1, 0]) hc
    rw [h1, h2, zero_add] at h3
    exact zero_ne_one h3
  have hno_sq : ∀ ℓ ∈ linearForms (Fin 4) K, ℓ ≠ 0 →
      ℓ ^ 2 ∉ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K)) := by
    intro ℓ hℓ hℓ0 hmem
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨α, β, hαβ⟩ := hmem
    have hαβ_ne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2, zero_smul, zero_smul, add_zero] at hαβ
      exact hℓ0 (sq_eq_zero_iff.mp hαβ.symm)
    have hℓ_eq : ℓ = ∑ i : Fin 4, ℓ.coeff (Finsupp.single i 1) • X i := by
      rw [← MvPolynomial.homogeneousComponent_one_eq_sum ℓ, homogeneousComponent_eq_self hℓ]
    let a := fun i : Fin 4 ↦ ℓ.coeff (Finsupp.single i 1)
    have hev : ∀ t : Fin 4 → K, α * (t 0 * t 2 + t 1 ^ 2) + β * (2 * (t 0 * t 3 + t 1 ^ 2)) =
        (∑ i : Fin 4, a i * t i) ^ 2 := by
      intro t
      have h := congrArg (MvPolynomial.eval t) hαβ
      rw [hℓ_eq] at h
      simp only [Q₁, Q₂, MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_sum,
        eval_C, eval_X] at h
      exact h
    have h0 : a 0 = 0 :=
      sq_eq_zero_iff.mp (by simpa [Fin.sum_univ_four] using (hev ![1, 0, 0, 0]).symm)
    have h2 : a 2 = 0 :=
      sq_eq_zero_iff.mp (by simpa [Fin.sum_univ_four] using (hev ![0, 0, 1, 0]).symm)
    have h3 : a 3 = 0 :=
      sq_eq_zero_iff.mp (by simpa [Fin.sum_univ_four] using (hev ![0, 0, 0, 1]).symm)
    have h02 : α = (a 0 + a 2) ^ 2 := by simpa [Fin.sum_univ_four] using hev ![1, 0, 1, 0]
    have h03 : β * 2 = (a 0 + a 3) ^ 2 := by simpa [Fin.sum_univ_four] using hev ![1, 0, 0, 1]
    rw [h0, h2, zero_add, zero_pow two_ne_zero] at h02
    rw [h0, h3, zero_add, zero_pow two_ne_zero] at h03
    rcases hαβ_ne with hα | hβ
    · exact hα h02
    · exact hβ ((mul_eq_zero.mp h03).resolve_right two_ne_zero)
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁_irr, hQ₂_irr, hlin_ne, hnrad, hno_sq, ?_⟩
  rintro ⟨a, b, x, y, ha, hb, hx, -, hQ₁_eq, hQ₂_eq⟩
  have hdiff_irr : Irreducible (Q₁ - Q₂) := by
    have heq : Q₁ - Q₂ = X 0 * ((1 : K) • X 2 + (-2 : K) • X 3) + (-1 : K) • X 1 ^ 2 := by
      dsimp only [Q₁, Q₂]
      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_one, map_ofNat]
      ring
    rw [heq]
    exact hirr_form 1 (-2) (-1) (Or.inl one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  have hdiff_eq : Q₁ - Q₂ = (a - b) * x := by rw [hQ₁_eq, hQ₂_eq]; ring
  have hdiff_quad : Q₁ - Q₂ ∈ quadForms (Fin 4) K := Submodule.sub_mem _ hQ₁ hQ₂
  exact (not_irreducible_quadForm_iff_exists_mul hdiff_quad hdiff_irr.ne_zero).mpr
    ⟨a - b, x, Submodule.sub_mem _ ha hb, hx, hdiff_eq⟩ hdiff_irr

/-- Helper for Proposition 3.10: for an irreducible quadratic form `Q = L * X 0 + M * X 1 + C`
in `Fin (m + 2)` variables (`L, M ∈ span {X j | j ≥ 2}`, `C` binary in `X 0, X 1`),
we have `quadRank Q = 2` and `X 0, X 1 ∈ linSpaceOld Q`. -/
private lemma quadRank_eq_two_and_X0_X1_mem_linSpaceOld {K : Type*} [Field K]
    {m : ℕ} {L M : MvPolynomial (Fin (m + 2)) K} {a b c : K}
    (hL : L ∈ Submodule.span K (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m +
      2)) K)))
    (hM : M ∈ Submodule.span K (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m +
      2)) K)))
    (hirr : Irreducible (L * X 0 + M * X 1 + (a • X 0 ^ 2 + b • (X 0 * X 1) + c • X 1 ^ 2))) :
    let Q := L * X 0 + M * X 1 + (a • X 0 ^ 2 + b • (X 0 * X 1) + c • X 1 ^ 2)
    quadRank Q = 2 ∧
      (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ∈ linSpaceOld Q ∧
      (X (1 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ∈ linSpaceOld Q := by
  set Q := L * X 0 + M * X 1 + (a • X 0 ^ 2 + b • (X 0 * X 1) + c • X 1 ^ 2)
  have hZ_lin : ∀ z ∈ Submodule.span K
      (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)),
      z ∈ linearForms (Fin (m + 2)) K := fun z hz ↦
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact isHomogeneous_X K j.succ.succ) hz
  have hL_lin : L ∈ linearForms (Fin (m + 2)) K := hZ_lin L hL
  have hM_lin : M ∈ linearForms (Fin (m + 2)) K := hZ_lin M hM
  have hQ_quad : Q ∈ quadForms (Fin (m + 2)) K :=
    ((hL_lin.mul (isHomogeneous_X K 0)).add (hM_lin.mul (isHomogeneous_X K 1))).add
      (((Submodule.smul_mem (homogeneousSubmodule _ K 2) a ((isHomogeneous_X K 0).pow 2)).add
        (Submodule.smul_mem (homogeneousSubmodule _ K 2) b
          ((isHomogeneous_X K 0).mul (isHomogeneous_X K 1)))).add
        (Submodule.smul_mem (homogeneousSubmodule _ K 2) c ((isHomogeneous_X K 1).pow 2)))
  let A := L + a • X 0 + b • X 1
  let B := M + c • X 1
  have hA_lin : A ∈ linearForms (Fin (m + 2)) K :=
    Submodule.add_mem _ (Submodule.add_mem _ hL_lin (Submodule.smul_mem _ _ (isHomogeneous_X K 0)))
      (Submodule.smul_mem _ _ (isHomogeneous_X K 1))
  have hB_lin : B ∈ linearForms (Fin (m + 2)) K :=
    Submodule.add_mem _ hM_lin (Submodule.smul_mem _ _ (isHomogeneous_X K 1))
  have hQ_dec : IsQuadDecomp Q 2 ![A, B] ![X 0, X 1] :=
    ⟨fun i ↦ by fin_cases i <;> assumption,
     fun i ↦ by fin_cases i <;> exact isHomogeneous_X K _, by
      rw [Fin.sum_univ_two]
      dsimp only [Q, A, B]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.smul_eq_C_mul]
      ring⟩
  have hrk : quadRank Q = 2 :=
    le_antisymm (quadRank_le_of_repr hQ_dec) (two_le_quadRank_of_irreducible hQ_quad hirr)
  have hspan_eq := minimal_repr_span_eq_linSpaceOld_of_eq hQ_dec hrk
  refine ⟨hrk, ?_, ?_⟩
  · rw [← hspan_eq]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  · rw [← hspan_eq]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

/-- Nakayama-lemma Jacobian step for Proposition 3.10: if `I' = Ideal.span {Q₁', Q₂'}` with
`Qᵢ' = Lᵢ * X 0 + Mᵢ * X 1 + Cᵢ` (`Lᵢ, Mᵢ ∈ span {X j.succ.succ}`) has primary multiplicity `≠ 1`
at `p' = Ideal.span {X 0, X 1}`, then `L₁ * M₂ - L₂ * M₁ = 0`. -/
private lemma xy_primary_det_eq_zero {K : Type*} [Field K] {m : ℕ}
    {Q₁' Q₂' L₁ M₁ L₂ M₂ : MvPolynomial (Fin (m + 2)) K} {a₁ b₁ c₁ a₂ b₂ c₂ : K}
    (hL₁ : L₁ ∈ Submodule.span K (Set.range fun j : Fin m ↦
      (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)))
    (hM₁ : M₁ ∈ Submodule.span K (Set.range fun j : Fin m ↦
      (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)))
    (hL₂ : L₂ ∈ Submodule.span K (Set.range fun j : Fin m ↦
      (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)))
    (hM₂ : M₂ ∈ Submodule.span K (Set.range fun j : Fin m ↦
      (X j.succ.succ : MvPolynomial (Fin (m + 2)) K)))
    (hQ₁'_eq : Q₁' = L₁ * X 0 + M₁ * X 1 + (a₁ • X 0 ^ 2 + b₁ • (X 0 * X 1) + c₁ • X 1 ^ 2))
    (hQ₂'_eq : Q₂' = L₂ * X 0 + M₂ * X 1 + (a₂ • X 0 ^ 2 + b₂ • (X 0 * X 1) + c₂ • X 1 ^ 2))
    (hQ₁'_p' : Q₁' ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)))
    (hQ₂'_p' : Q₂' ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)))
    (hp'_prime : (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K))).IsPrime)
    (hpm'_ne1 : primaryMultiplicity (Ideal.span ({Q₁', Q₂'} : Set (MvPolynomial (Fin (m + 2)) K)))
      (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K))) ≠ 1) :
    L₁ * M₂ - L₂ * M₁ = 0 := by
  let I' : Ideal (MvPolynomial (Fin (m + 2)) K) := Ideal.span {Q₁', Q₂'}
  let p' : Ideal (MvPolynomial (Fin (m + 2)) K) := Ideal.span {X 0, X 1}
  let Zspan : Submodule K (MvPolynomial (Fin (m + 2)) K) :=
    Submodule.span K (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m + 2)) K))
  let πZ : MvPolynomial (Fin (m + 2)) K →ₐ[K] MvPolynomial (Fin (m + 2)) K :=
    MvPolynomial.aeval (Fin.cases 0 (Fin.cases 0 fun j ↦ X j.succ.succ))
  have hπZ_1 : πZ (X 1) = 0 := by
    dsimp only [πZ]
    rw [MvPolynomial.aeval_X, show (1 : Fin (m + 2)) = Fin.succ 0 from rfl,
      Fin.cases_succ, Fin.cases_zero]
  have hπZ_fix : ∀ z ∈ Zspan, πZ z = z := fun z hz ↦
    Submodule.span_induction (p := fun w _ ↦ πZ w = w)
      (by rintro _ ⟨j, rfl⟩; simp [πZ]) (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
      (fun c _ _ hx ↦ by rw [map_smul, hx]) hz
  have hπZ_p' : ∀ f ∈ p', πZ f = 0 := fun f hf ↦ by
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨u, v, huv⟩ := hf
    rw [← huv, map_add, map_mul, map_mul, hπZ_1]
    simp [πZ]
  by_contra hdet_ne
  set det := L₁ * M₂ - L₂ * M₁
  have hdet_not_p' : det ∉ p' := by
    intro hmem
    apply hdet_ne
    have h0 := hπZ_p' det hmem
    rwa [show πZ det = det by
      dsimp only [det]
      rw [map_sub, map_mul, map_mul, hπZ_fix L₁ hL₁, hπZ_fix M₂ hM₂,
        hπZ_fix L₂ hL₂, hπZ_fix M₁ hM₁]] at h0
  let Rp := Localization.AtPrime p'
  let ι : MvPolynomial (Fin (m + 2)) K →+* Rp := algebraMap _ Rp
  let I_p : Ideal Rp := I'.map ι
  let m_p : Ideal Rp := IsLocalRing.maximalIdeal Rp
  have hm_eq : p'.map ι = m_p := Localization.AtPrime.map_eq_maximalIdeal
  have hC_mem : ∀ (a b c : K),
      a • (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ^ 2 +
      b • (X 0 * X 1) + c • X 1 ^ 2 ∈ p' ^ 2 := by
    intro a b c
    have hX0 : (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ∈ p' :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hX1 : (X (1 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ∈ p' :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [sq]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · rw [MvPolynomial.smul_eq_C_mul, sq]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hX0 hX0)
    · rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hX0 hX1)
    · rw [MvPolynomial.smul_eq_C_mul, sq]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hX1 hX1)
  have hdetX0 : det * X 0 ∈ I' ⊔ p' ^ 2 := by
    let C₁ := a₁ • (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ^ 2 +
      b₁ • (X 0 * X 1) + c₁ • X 1 ^ 2
    let C₂ := a₂ • (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ^ 2 +
      b₂ • (X 0 * X 1) + c₂ • X 1 ^ 2
    have heq : det * X 0 = (M₂ * Q₁' - M₁ * Q₂') - (M₂ * C₁ - M₁ * C₂) := by
      dsimp only [det, C₁, C₂]
      rw [hQ₁'_eq, hQ₂'_eq]
      ring
    rw [heq]
    exact Ideal.sub_mem _
      (Ideal.mem_sup_left (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert Q₁' {Q₂'})))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem Q₁' (Set.mem_singleton Q₂'))))))
      (Ideal.mem_sup_right (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (hC_mem a₁ b₁ c₁)) (Ideal.mul_mem_left _ _ (hC_mem a₂ b₂ c₂))))
  have hdetX1 : det * X 1 ∈ I' ⊔ p' ^ 2 := by
    let C₁ := a₁ • (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ^ 2 +
      b₁ • (X 0 * X 1) + c₁ • X 1 ^ 2
    let C₂ := a₂ • (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ^ 2 +
      b₂ • (X 0 * X 1) + c₂ • X 1 ^ 2
    have heq : det * X 1 = (L₁ * Q₂' - L₂ * Q₁') - (L₁ * C₂ - L₂ * C₁) := by
      dsimp only [det, C₁, C₂]
      rw [hQ₁'_eq, hQ₂'_eq]
      ring
    rw [heq]
    exact Ideal.sub_mem _
      (Ideal.mem_sup_left (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem Q₁' (Set.mem_singleton Q₂'))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert Q₁' {Q₂'})))))
      (Ideal.mem_sup_right (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (hC_mem a₂ b₂ c₂)) (Ideal.mul_mem_left _ _ (hC_mem a₁ b₁ c₁))))
  have hu_det : IsUnit (ι det) := IsLocalization.map_units Rp (⟨det, hdet_not_p'⟩ : p'.primeCompl)
  have hm_le_sup : m_p ≤ I_p ⊔ m_p ^ 2 := by
    conv_lhs => rw [← hm_eq]
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro z (rfl | rfl)
    · have h1 := Ideal.mem_map_of_mem ι hdetX0
      rw [map_mul, Ideal.map_sup, Ideal.map_pow, hm_eq] at h1
      have h2 := Ideal.mul_mem_left _ hu_det.unit⁻¹.val h1
      rwa [← mul_assoc, hu_det.val_inv_mul, one_mul] at h2
    · have h1 := Ideal.mem_map_of_mem ι hdetX1
      rw [map_mul, Ideal.map_sup, Ideal.map_pow, hm_eq] at h1
      have h2 := Ideal.mul_mem_left _ hu_det.unit⁻¹.val h1
      rwa [← mul_assoc, hu_det.val_inv_mul, one_mul] at h2
  let N : Submodule Rp (Rp ⧸ I_p) := Submodule.map (Submodule.mkQ I_p) m_p
  have hN_fg : N.FG := (IsNoetherian.noetherian m_p).map (Submodule.mkQ I_p)
  have hN_le : N ≤ m_p • N := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := Submodule.mem_map.mp hw
    have hr_sup := hm_le_sup hr_m
    rw [Submodule.mem_sup] at hr_sup
    obtain ⟨u, huI, v, hv2, rfl⟩ := hr_sup
    have hmk : Submodule.mkQ I_p (u + v) = Submodule.mkQ I_p v := by
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I_p).mpr huI, zero_add]
    change Submodule.mkQ I_p (u + v) ∈ m_p • N
    rw [hmk]
    rw [sq] at hv2
    refine Submodule.smul_induction_on hv2 (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    rw [smul_eq_mul]
    have hmul : Submodule.mkQ I_p (a * b) = a • Submodule.mkQ I_p b := rfl
    rw [hmul]
    exact Submodule.smul_mem_smul ha (Submodule.mem_map_of_mem hb)
  have hN_bot : N = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson m_p N hN_fg hN_le
      (IsLocalRing.ringJacobson_eq_maximalIdeal Rp).ge
  have hm_le_I : m_p ≤ I_p := by
    intro r hr
    have hmemN : Submodule.mkQ I_p r ∈ N := Submodule.mem_map_of_mem hr
    rw [hN_bot, Submodule.mem_bot] at hmemN
    exact (Submodule.Quotient.mk_eq_zero I_p).mp hmemN
  have hI_le_m : I_p ≤ m_p := by
    rw [← hm_eq]
    exact Ideal.map_mono (Ideal.span_le.mpr (by rintro z (rfl | rfl) <;> assumption))
  have hI_eq_m : I_p = m_p := le_antisymm hI_le_m hm_le_I
  apply hpm'_ne1
  rw [primaryMultiplicity_eq_length_quotient_map]
  change Module.length Rp (Rp ⧸ I_p) = 1
  rw [hI_eq_m]
  exact Ideal.length_quotient_eq_one _

/-- **Proposition 3.10 (Structure of `(x, y)`-primary ideals of `(Q₁, Q₂)`)**
(, `alg-geom.tex:196-212`):
let `Q₁, Q₂ ∈ S_2` be irreducible quadratic forms over an algebraically closed field `K` of
characteristic zero with `linSpace Q₁ ≠ linSpace Q₂`, such that `I = Ideal.span {Q₁, Q₂}` is not
radical and `span{Q₁, Q₂}` contains no nonzero square `ℓ ^ 2` (`ℓ ∈ S_1`). Then:
1. there exist linearly independent `x, y ∈ S_1` such that `p = Ideal.span {x, y}` is a minimal
   prime of `I` and `minimalPrimaryComponent I p = Ideal.span {x, y ^ 2}`;
2. there exist `a, b ∈ S_1` and a nonzero scalar `c : K` such that
   `LinearIndependent K ![a, b, x, y]`, `Q₁ = a * x + y ^ 2`, and `Q₂ = c • (b * x + y ^ 2)`. -/
theorem xy_primary_structure {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {Q₁ Q₂ : MvPolynomial σ K}
    (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hirr₁ : Irreducible Q₁) (hirr₂ : Irreducible Q₂)
    (hlin_ne : linSpace Q₁ ≠ linSpace Q₂)
    (hnrad : ¬ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).IsRadical)
    (hno_sq : ∀ ℓ ∈ linearForms σ K, ℓ ≠ 0 →
      ℓ ^ 2 ∉ Submodule.span K ({Q₁, Q₂} : Set (MvPolynomial σ K))) :
    let I := Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))
    ∃ (a b x y : MvPolynomial σ K) (c : K),
      a ∈ linearForms σ K ∧ b ∈ linearForms σ K ∧
      x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      LinearIndependent K ![a, b, x, y] ∧
      c ≠ 0 ∧
      Q₁ = a * x + y ^ 2 ∧
      Q₂ = c • (b * x + y ^ 2) ∧
      ∃ hp : Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∈ I.minimalPrimes,
        have : (Ideal.span ({x, y} : Set (MvPolynomial σ K))).IsPrime := hp.1.1
        minimalPrimaryComponent I (Ideal.span ({x, y} : Set (MvPolynomial σ K))) =
          Ideal.span ({x, y ^ 2} : Set (MvPolynomial σ K)) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let I := Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))
  have hcase3c : ∃ (p : Ideal (MvPolynomial σ K)) (hp : p ∈ I.minimalPrimes),
      have : p.IsPrime := hp.1.1
      ∃ x₀ y₀ : MvPolynomial σ K,
        x₀ ∈ linearForms σ K ∧ y₀ ∈ linearForms σ K ∧ LinearIndependent K ![x₀, y₀] ∧
        p = Ideal.span ({x₀, y₀} : Set (MvPolynomial σ K)) ∧ 2 ≤ primaryMultNat I p := by
    rcases radical_structure_quadForms hQ₁ hQ₂ with hprime | ⟨hrad, -⟩ | ⟨-, h3⟩
    · exact (hnrad hprime.isRadical).elim
    · exact (hnrad hrad).elim
    · rcases h3 with ⟨-, x, -, hx, -, hx0, hx2, -⟩ | ⟨-, -, -, x, -, hx, hx0, -, -, -, hx2⟩ |
        ⟨-, p, hp, x₀, y₀, hx₀, hy₀, hind, hp_eq, -, hpm⟩
      · exact (hno_sq x hx hx0 hx2).elim
      · exact (hno_sq x hx hx0 hx2).elim
      · exact ⟨p, hp, x₀, y₀, hx₀, hy₀, hind, hp_eq, hpm⟩
  obtain ⟨p, hp, x₀, y₀, hx₀, hy₀, hind₀, hp_eq, hpm_ge2⟩ := hcase3c
  have : p.IsPrime := hp.1.1
  have hcard_ge2 : 2 ≤ Fintype.card σ := by
    have hdimL : Module.finrank K (linearForms σ K) = Fintype.card σ := by
      change Module.finrank K (homogeneousSubmodule σ K 1) = Fintype.card σ
      rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq]
      simp
    have h2 : 2 ≤ Module.finrank K (linearForms σ K) := by
      have hindL : LinearIndependent K (![⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩] : Fin 2 → linearForms σ K) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hval := congrArg Subtype.val hc
        simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Matrix.cons_val_zero, Matrix.cons_val_one, ZeroMemClass.coe_zero] at hval
        exact Fintype.linearIndependent_iff.mp hind₀ c (by simpa [Fin.sum_univ_two] using hval)
      have := hindL.fintype_card_le_finrank
      simpa using this
    omega
  set m := Fintype.card σ - 2
  have hcard : Fintype.card σ = m + 2 := by omega
  obtain ⟨Φ, hΦ0, hΦ1, hΦ_hom, hΦ_symm_hom⟩ :=
    exists_homog_algEquiv_X_zero_one hcard hx₀ hy₀ hind₀
  let Q₁' : MvPolynomial (Fin (m + 2)) K := Φ.symm Q₁
  let Q₂' : MvPolynomial (Fin (m + 2)) K := Φ.symm Q₂
  have hQ₁' : Q₁' ∈ quadForms (Fin (m + 2)) K := hΦ_symm_hom 2 Q₁ hQ₁
  have hQ₂' : Q₂' ∈ quadForms (Fin (m + 2)) K := hΦ_symm_hom 2 Q₂ hQ₂
  have hirr₁' : Irreducible Q₁' :=
    ⟨fun hu ↦ hirr₁.not_isUnit (by simpa [Q₁'] using hu.map Φ.toRingHom), fun u v huv ↦ by
      have h1 : Q₁ = Φ u * Φ v := by
        have := congrArg Φ huv
        simpa [Q₁', map_mul] using this
      rcases hirr₁.isUnit_or_isUnit h1 with hu | hv
      · exact Or.inl (by simpa using hu.map Φ.symm.toRingHom)
      · exact Or.inr (by simpa using hv.map Φ.symm.toRingHom)⟩
  have hirr₂' : Irreducible Q₂' :=
    ⟨fun hu ↦ hirr₂.not_isUnit (by simpa [Q₂'] using hu.map Φ.toRingHom), fun u v huv ↦ by
      have h1 : Q₂ = Φ u * Φ v := by
        have := congrArg Φ huv
        simpa [Q₂', map_mul] using this
      rcases hirr₂.isUnit_or_isUnit h1 with hu | hv
      · exact Or.inl (by simpa using hu.map Φ.symm.toRingHom)
      · exact Or.inr (by simpa using hv.map Φ.symm.toRingHom)⟩
  let I' : Ideal (MvPolynomial (Fin (m + 2)) K) := Ideal.span {Q₁', Q₂'}
  let p' : Ideal (MvPolynomial (Fin (m + 2)) K) := Ideal.span {X 0, X 1}
  have hp'_prime : p'.IsPrime :=
    isPrime_span_pair_linearForms (isHomogeneous_X K 0) (isHomogeneous_X K 1)
  have hp_comap : p.comap Φ.toRingEquiv.toRingHom = p' := by
    apply le_antisymm
    · intro f hf
      change Φ f ∈ p at hf
      rw [hp_eq, Ideal.mem_span_pair] at hf
      obtain ⟨r₁, r₂, hr⟩ := hf
      have h := congrArg Φ.symm hr
      have hx0' : Φ.symm x₀ = X 0 := by rw [← hΦ0, Φ.symm_apply_apply]
      have hy0' : Φ.symm y₀ = X 1 := by rw [← hΦ1, Φ.symm_apply_apply]
      rw [map_add, map_mul, map_mul, hx0', hy0', Φ.symm_apply_apply] at h
      exact Ideal.mem_span_pair.mpr ⟨Φ.symm r₁, Φ.symm r₂, h⟩
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · change Φ (X 0) ∈ p; rw [hΦ0, hp_eq]; exact Ideal.subset_span (Set.mem_insert x₀ {y₀})
      · change Φ (X 1) ∈ p; rw [hΦ1, hp_eq]
        exact Ideal.subset_span (Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀))
  have hI_comap : I.comap Φ.toRingEquiv.toRingHom = I' := by
    apply le_antisymm
    · intro f hf
      change Φ f ∈ I at hf
      rw [Ideal.mem_span_pair] at hf
      obtain ⟨r₁, r₂, hr⟩ := hf
      have h := congrArg Φ.symm hr
      rw [map_add, map_mul, map_mul, Φ.symm_apply_apply] at h
      exact Ideal.mem_span_pair.mpr ⟨Φ.symm r₁, Φ.symm r₂, h⟩
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · change Φ (Φ.symm Q₁) ∈ I; rw [Φ.apply_symm_apply]
        exact Ideal.subset_span (Set.mem_insert Q₁ {Q₂})
      · change Φ (Φ.symm Q₂) ∈ I; rw [Φ.apply_symm_apply]
        exact Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))
  have hQ₁'_p' : Q₁' ∈ p' := by
    rw [← hp_comap]
    change Φ (Φ.symm Q₁) ∈ p
    rw [Φ.apply_symm_apply]
    exact hp.1.2 (Ideal.subset_span (Set.mem_insert Q₁ {Q₂}))
  have hQ₂'_p' : Q₂' ∈ p' := by
    rw [← hp_comap]
    change Φ (Φ.symm Q₂) ∈ p
    rw [Φ.apply_symm_apply]
    exact hp.1.2 (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂)))
  have hpm'_ne1 : primaryMultiplicity I' p' ≠ 1 := by
    have hpm_eq : primaryMultiplicity I' p' = primaryMultiplicity I p := by
      have h := primaryMultiplicity_comap_ringEquiv Φ.toRingEquiv I p
      simpa only [hI_comap, hp_comap] using h
    rw [hpm_eq]
    intro h1
    rw [primaryMultNat_eq_toNat, h1] at hpm_ge2
    simp at hpm_ge2
  obtain ⟨L₁, M₁, a₁, b₁, c₁, hL₁, hM₁, hQ₁'_eq⟩ := quadForm_decomp_X0_X1 hQ₁' hQ₁'_p'
  obtain ⟨L₂, M₂, a₂, b₂, c₂, hL₂, hM₂, hQ₂'_eq⟩ := quadForm_decomp_X0_X1 hQ₂' hQ₂'_p'
  let Zspan : Submodule K (MvPolynomial (Fin (m + 2)) K) :=
    Submodule.span K (Set.range fun j : Fin m ↦ (X j.succ.succ : MvPolynomial (Fin (m + 2)) K))
  have hZ_lin : ∀ z ∈ Zspan, z ∈ linearForms (Fin (m + 2)) K := fun z hz ↦
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact isHomogeneous_X K j.succ.succ) hz
  have hL₁_lin : L₁ ∈ linearForms (Fin (m + 2)) K := hZ_lin L₁ hL₁
  have hM₁_lin : M₁ ∈ linearForms (Fin (m + 2)) K := hZ_lin M₁ hM₁
  have hL₂_lin : L₂ ∈ linearForms (Fin (m + 2)) K := hZ_lin L₂ hL₂
  have hM₂_lin : M₂ ∈ linearForms (Fin (m + 2)) K := hZ_lin M₂ hM₂
  let πZ : MvPolynomial (Fin (m + 2)) K →ₐ[K] MvPolynomial (Fin (m + 2)) K :=
    MvPolynomial.aeval (Fin.cases 0 (Fin.cases 0 fun j ↦ X j.succ.succ))
  have hπZ_1 : πZ (X 1) = 0 := by
    dsimp only [πZ]
    rw [MvPolynomial.aeval_X, show (1 : Fin (m + 2)) = Fin.succ 0 from rfl,
      Fin.cases_succ, Fin.cases_zero]
  have hπZ_fix : ∀ z ∈ Zspan, πZ z = z := fun z hz ↦
    Submodule.span_induction (p := fun w _ ↦ πZ w = w)
      (by rintro _ ⟨j, rfl⟩; simp [πZ]) (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
      (fun c _ _ hx ↦ by rw [map_smul, hx]) hz
  have hπZ_p' : ∀ f ∈ p', πZ f = 0 := fun f hf ↦ by
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨u, v, huv⟩ := hf
    rw [← huv, map_add, map_mul, map_mul, hπZ_1]
    simp [πZ]
  have hdet0 : L₁ * M₂ - L₂ * M₁ = 0 :=
    xy_primary_det_eq_zero hL₁ hM₁ hL₂ hM₂ hQ₁'_eq hQ₂'_eq hQ₁'_p' hQ₂'_p' hp'_prime hpm'_ne1
  have hLM₁_ne : L₁ ≠ 0 ∨ M₁ ≠ 0 := by
    by_contra! h0
    rw [h0.1, h0.2, zero_mul, zero_mul, add_zero, zero_add] at hQ₁'_eq
    exact binary_quadForm_not_irreducible (isHomogeneous_X K 0) (isHomogeneous_X K 1) a₁ b₁ c₁
      (hQ₁'_eq ▸ hirr₁')
  have hLM₂_ne : L₂ ≠ 0 ∨ M₂ ≠ 0 := by
    by_contra! h0
    rw [h0.1, h0.2, zero_mul, zero_mul, add_zero, zero_add] at hQ₂'_eq
    exact binary_quadForm_not_irreducible (isHomogeneous_X K 0) (isHomogeneous_X K 1) a₂ b₂ c₂
      (hQ₂'_eq ▸ hirr₂')
  have hnot_prop_LM : ∀ μ : K, ¬ (L₂ = μ • L₁ ∧ M₂ = μ • M₁) := by
    rintro μ ⟨hL2, hM2⟩
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rcases hLM₂_ne with h | h <;> simp [hL2, hM2] at h
    obtain ⟨hrk₁', hX0_1, hX1_1⟩ :=
      quadRank_eq_two_and_X0_X1_mem_linSpaceOld hL₁ hM₁ (hQ₁'_eq ▸ hirr₁')
    obtain ⟨hrk₂', hX0_2, hX1_2⟩ :=
      quadRank_eq_two_and_X0_X1_mem_linSpaceOld hL₂ hM₂ (hQ₂'_eq ▸ hirr₂')
    rw [← hQ₁'_eq] at hrk₁' hX0_1 hX1_1
    rw [← hQ₂'_eq] at hrk₂' hX0_2 hX1_2
    have hQ₂'_diff : Q₂' = μ • Q₁' +
        ((a₂ - μ * a₁) • X 0 ^ 2 + (b₂ - μ * b₁) • (X 0 * X 1) + (c₂ - μ * c₁) • X 1 ^ 2) := by
      rw [hQ₂'_eq, hQ₁'_eq, hL2, hM2]
      simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
      ring
    have hQ₂'_adj : Q₂' ∈ Algebra.adjoin K (linSpaceOld Q₁' : Set (MvPolynomial (Fin (m +
      2)) K)) := by
      rw [hQ₂'_diff]
      have h0a := Algebra.subset_adjoin (R := K) hX0_1
      have h1a := Algebra.subset_adjoin (R := K) hX1_1
      refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (mem_adjoin_linSpaceOld hQ₁') μ) ?_
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ ?_ ?_) ?_
      · exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ h0a 2) _
      · exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ h0a h1a) _
      · exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ h1a 2) _
    have hQ₁'_diff : Q₁' = μ⁻¹ • Q₂' +
        ((a₁ - μ⁻¹ * a₂) • X 0 ^ 2 + (b₁ - μ⁻¹ * b₂) • (X 0 * X 1) +
          (c₁ - μ⁻¹ * c₂) • X 1 ^ 2) := by
      rw [hQ₂'_diff]
      simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
      have hinv : (C μ⁻¹ : MvPolynomial (Fin (m + 2)) K) * C μ = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hμ0, map_one]
      linear_combination (Q₁' - (C a₁ * X 0 ^ 2 + C b₁ * (X 0 * X 1) + C c₁ * X 1 ^ 2)) * (-hinv)
    have hQ₁'_adj : Q₁' ∈ Algebra.adjoin K (linSpaceOld Q₂' : Set (MvPolynomial (Fin (m +
      2)) K)) := by
      rw [hQ₁'_diff]
      have h0a := Algebra.subset_adjoin (R := K) hX0_2
      have h1a := Algebra.subset_adjoin (R := K) hX1_2
      refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (mem_adjoin_linSpaceOld hQ₂') μ⁻¹) ?_
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ ?_ ?_) ?_
      · exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ h0a 2) _
      · exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ h0a h1a) _
      · exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ h1a 2) _
    have hold_eq : linSpaceOld Q₁' = linSpaceOld Q₂' := le_antisymm
      ((linSpaceOld_le_iff_mem_adjoin hQ₁' (linSpaceOld_le_linearForms hQ₂')).mpr hQ₁'_adj)
      ((linSpaceOld_le_iff_mem_adjoin hQ₂' (linSpaceOld_le_linearForms hQ₁')).mpr hQ₂'_adj)
    obtain ⟨hrk₁_Φ, hmap₁⟩ := quadRank_and_linSpaceOld_map_algEquiv Φ
      (fun ℓ hℓ ↦ hΦ_hom 1 ℓ hℓ) (fun ℓ hℓ ↦ hΦ_symm_hom 1 ℓ hℓ) hQ₁'
    obtain ⟨hrk₂_Φ, hmap₂⟩ := quadRank_and_linSpaceOld_map_algEquiv Φ
      (fun ℓ hℓ ↦ hΦ_hom 1 ℓ hℓ) (fun ℓ hℓ ↦ hΦ_symm_hom 1 ℓ hℓ) hQ₂'
    have hΦQ₁' : Φ Q₁' = Q₁ := Φ.apply_symm_apply Q₁
    have hΦQ₂' : Φ Q₂' = Q₂ := Φ.apply_symm_apply Q₂
    rw [hΦQ₁', hrk₁'] at hrk₁_Φ
    rw [hΦQ₂', hrk₂'] at hrk₂_Φ
    rw [hΦQ₁'] at hmap₁
    rw [hΦQ₂'] at hmap₂
    apply hlin_ne
    rw [linSpace_of_mem_quadForms hQ₁, linSpace_of_mem_quadForms hQ₂, hrk₁_Φ, hrk₂_Φ]
    simp only [Nat.reduceLeDiff, ↓reduceIte]
    rw [hmap₁, hmap₂, hold_eq]
  have hcol_prop : ∃ (x' y₀' a₀ b₀ : MvPolynomial (Fin (m + 2)) K),
      x' ∈ Submodule.span K ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)) ∧
      y₀' ∈ Submodule.span K ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)) ∧
      LinearIndependent K ![x', y₀'] ∧
      a₀ ∈ Zspan ∧ b₀ ∈ Zspan ∧ LinearIndependent K ![a₀, b₀] ∧
      L₁ * X 0 + M₁ * X 1 = a₀ * x' ∧
      L₂ * X 0 + M₂ * X 1 = b₀ * x' := by
    have hprod_eq : L₁ * M₂ = L₂ * M₁ := sub_eq_zero.mp hdet0
    have hX01_ind : LinearIndependent K
        (![X 0, X 1] : Fin 2 → MvPolynomial (Fin (m + 2)) K) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      · have h := congrArg (MvPolynomial.eval (Pi.single (0 : Fin (m + 2)) (1 : K))) hc
        simpa [Fin.sum_univ_two] using h
      · have h := congrArg (MvPolynomial.eval (Pi.single (1 : Fin (m + 2)) (1 : K))) hc
        simpa [Fin.sum_univ_two] using h
    by_cases hL₁0 : L₁ = 0
    · have hM₁0 : M₁ ≠ 0 := hLM₁_ne.resolve_left (not_not.mpr hL₁0)
      have hL₂0 : L₂ = 0 := (mul_eq_zero.mp (by rw [← hprod_eq, hL₁0, zero_mul])).resolve_right hM₁0
      refine ⟨X 1, X 0, M₁, M₂,
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        Submodule.subset_span (Set.mem_insert _ _), ?_, hM₁, hM₂, ?_, by simp [hL₁0],
          by simp [hL₂0]⟩
      · exact (linearIndependent_pair_iff_not_proportional
            (MvPolynomial.X_ne_zero 1)).mpr fun c hc ↦
          (linearIndependent_pair_iff_not_proportional (MvPolynomial.X_ne_zero 0)).mp hX01_ind c⁻¹
            (by
              by_cases hc0 : c = 0
              · rw [hc0, zero_smul] at hc; exact (MvPolynomial.X_ne_zero 0 hc).elim
              · rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])
      · exact (linearIndependent_pair_iff_not_proportional hM₁0).mpr fun μ hμ ↦
          hnot_prop_LM μ ⟨by simp [hL₁0, hL₂0], hμ⟩
    · by_cases hM₁0 : M₁ = 0
      · have hM₂0 : M₂ = 0 := (mul_eq_zero.mp (by rw [hprod_eq, hM₁0, mul_zero])).resolve_left hL₁0
        refine ⟨X 0, X 1, L₁, L₂, Submodule.subset_span (Set.mem_insert _ _),
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hX01_ind,
          hL₁, hL₂, ?_, by simp [hM₁0], by simp [hM₂0]⟩
        exact (linearIndependent_pair_iff_not_proportional hL₁0).mpr fun μ hμ ↦
          hnot_prop_LM μ ⟨hμ, by simp [hM₁0, hM₂0]⟩
      · have hL₁_prime : Prime L₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms hL₁_lin hL₁0)
        have hprop_of_dvd : ∀ z ∈ linearForms (Fin (m + 2)) K, L₁ ∣ z → ∃ μ : K, z = μ • L₁ := by
          intro z hz ⟨q, hq⟩
          by_cases hz0 : z = 0
          · exact ⟨0, by simp [hz0]⟩
          · have hq0 : q ≠ 0 := fun h0 ↦ hz0 (by rw [hq, h0, mul_zero])
            have hz_hom : z.IsHomogeneous 1 := hz
            have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hL₁0
            set dq := q.totalDegree
            have hsum : 1 + dq = 1 :=
              MvPolynomial.IsHomogeneous.inj_right (hq ▸ hL₁_lin.mul hdq) hz_hom hz0
            have hqC : q = C (constantCoeff q) :=
              (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
                q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
            exact ⟨constantCoeff q, by
              rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
        rcases hL₁_prime.dvd_or_dvd ⟨M₂, hprod_eq.symm⟩ with hdvd2 | hdvd1
        · exfalso
          obtain ⟨μ, hμ⟩ := hprop_of_dvd L₂ hL₂_lin hdvd2
          have hM₂_eq : M₂ = μ • M₁ := by
            apply mul_left_cancel₀ hL₁0
            rw [hprod_eq, hμ, smul_mul_assoc, mul_smul_comm]
          exact hnot_prop_LM μ ⟨hμ, hM₂_eq⟩
        · obtain ⟨μ, hμ⟩ := hprop_of_dvd M₁ hM₁_lin hdvd1
          have hM₂_eq : M₂ = μ • L₂ := by
            apply mul_left_cancel₀ hL₁0
            rw [hprod_eq, hμ, mul_smul_comm, mul_smul_comm, mul_comm L₁ L₂]
          let x' : MvPolynomial (Fin (m + 2)) K := X 0 + μ • X 1
          have hx'_mem : x' ∈ Submodule.span K
              ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)) :=
            Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          have hx'_ne : x' ≠ 0 := fun h0 ↦ by
            have h := congrArg (MvPolynomial.eval (Pi.single 0 1)) h0
            simp [x'] at h
          have hx'1_ind : LinearIndependent K ![x', (X 1 : MvPolynomial (Fin (m + 2)) K)] := by
            rw [linearIndependent_pair_iff_not_proportional hx'_ne]
            intro c hc
            have h := congrArg (MvPolynomial.eval (Pi.single 0 1)) hc
            simp [x'] at h
            have h1 := congrArg (MvPolynomial.eval (Pi.single 1 1)) hc
            simp [x', h.symm] at h1
          have hL12_ind : LinearIndependent K ![L₁, L₂] := by
            rw [linearIndependent_pair_iff_not_proportional hL₁0]
            intro ν hν
            exact hnot_prop_LM ν ⟨hν, by rw [hM₂_eq, hν, hμ, smul_comm]⟩
          refine ⟨x', X 1, L₁, L₂, hx'_mem,
            Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
            hx'1_ind, hL₁, hL₂, hL12_ind, ?_, ?_⟩
          · dsimp only [x']; rw [hμ]; simp only [MvPolynomial.smul_eq_C_mul]; ring
          · dsimp only [x']; rw [hM₂_eq]; simp only [MvPolynomial.smul_eq_C_mul]; ring
  obtain ⟨x', y₀', a₀, b₀, hx'_sp, hy₀'_sp, hxy₀'_ind, ha₀_Z, hb₀_Z, hab₀_ind, hQ₁_lin, hQ₂_lin⟩ :=
    hcol_prop
  have hspan_eq_xy : Submodule.span K ({x', y₀'} : Set (MvPolynomial (Fin (m + 2)) K)) =
      Submodule.span K ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)) := by
    have hle : Submodule.span K ({x', y₀'} : Set (MvPolynomial (Fin (m + 2)) K)) ≤
        Submodule.span K ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)) := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl) <;> assumption
    have hfin1 : Module.finrank K
        (Submodule.span K ({x', y₀'} : Set (MvPolynomial (Fin (m + 2)) K))) = 2 := by
      rw [show ({x', y₀'} : Set _) = Set.range ![x', y₀'] by ext z; simp; tauto,
        finrank_span_eq_card hxy₀'_ind, Fintype.card_fin]
    have hfin2 : Module.finrank K
        (Submodule.span K ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K))) ≤ 2 := by
      have h := finrank_span_le_card (R := K) ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K))
      have hcard_le : (({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K)).toFinset).card ≤ 2 := by
        simp
      exact h.trans hcard_le
    have : FiniteDimensional K
        (Submodule.span K ({X 0, X 1} : Set (MvPolynomial (Fin (m + 2)) K))) :=
      FiniteDimensional.span_of_finite K (Set.toFinite _)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hX0_xy : (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ∈
      Submodule.span K ({x', y₀'} : Set (MvPolynomial (Fin (m + 2)) K)) :=
    hspan_eq_xy ▸ Submodule.subset_span (Set.mem_insert _ _)
  have hX1_xy : (X (1 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ∈
      Submodule.span K ({x', y₀'} : Set (MvPolynomial (Fin (m + 2)) K)) :=
    hspan_eq_xy ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨p₀, q₀, hX0_eq⟩ := Submodule.mem_span_pair.mp hX0_xy
  obtain ⟨p₁, q₁, hX1_eq⟩ := Submodule.mem_span_pair.mp hX1_xy
  have hbinary_in_xy : ∀ (a b c : K), ∃ (α β γ : K),
      a • (X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K) ^ 2 +
      b • (X 0 * X 1) + c • X 1 ^ 2 = (α • x' + β • y₀') * x' + γ • y₀' ^ 2 := by
    intro a b c
    refine ⟨a * p₀ ^ 2 + b * p₀ * p₁ + c * p₁ ^ 2,
      2 * a * p₀ * q₀ + b * (p₀ * q₁ + p₁ * q₀) + 2 * c * p₁ * q₁,
      a * q₀ ^ 2 + b * q₀ * q₁ + c * q₁ ^ 2, ?_⟩
    rw [← hX0_eq, ← hX1_eq]
    simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨α₁, β₁, γ₁, hC₁_xy⟩ := hbinary_in_xy a₁ b₁ c₁
  obtain ⟨α₂, β₂, γ₂, hC₂_xy⟩ := hbinary_in_xy a₂ b₂ c₂
  have hx'_lin : x' ∈ linearForms (Fin (m + 2)) K :=
    Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> exact isHomogeneous_X K _) hx'_sp
  have hy₀'_lin : y₀' ∈ linearForms (Fin (m + 2)) K :=
    Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> exact isHomogeneous_X K _) hy₀'_sp
  have hQ₁'_xy : Q₁' = (a₀ + α₁ • x' + β₁ • y₀') * x' + γ₁ • y₀' ^ 2 := by
    rw [hQ₁'_eq, hQ₁_lin, hC₁_xy]; ring
  have hQ₂'_xy : Q₂' = (b₀ + α₂ • x' + β₂ • y₀') * x' + γ₂ • y₀' ^ 2 := by
    rw [hQ₂'_eq, hQ₂_lin, hC₂_xy]; ring
  have hγ₁0 : γ₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hQ₁'_xy
    exact (not_irreducible_quadForm_iff_exists_mul hQ₁' hirr₁'.ne_zero).mpr
      ⟨a₀ + α₁ • x' + β₁ • y₀', x',
       Submodule.add_mem _ (Submodule.add_mem _ (hZ_lin a₀ ha₀_Z) (Submodule.smul_mem _ _ hx'_lin))
         (Submodule.smul_mem _ _ hy₀'_lin),
       hx'_lin, hQ₁'_xy⟩ hirr₁'
  have hγ₂0 : γ₂ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hQ₂'_xy
    exact (not_irreducible_quadForm_iff_exists_mul hQ₂' hirr₂'.ne_zero).mpr
      ⟨b₀ + α₂ • x' + β₂ • y₀', x',
       Submodule.add_mem _ (Submodule.add_mem _ (hZ_lin b₀ hb₀_Z) (Submodule.smul_mem _ _ hx'_lin))
         (Submodule.smul_mem _ _ hy₀'_lin),
       hx'_lin, hQ₂'_xy⟩ hirr₂'
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ₁ two_pos
  have hδ0 : δ ≠ 0 := fun h0 ↦ hγ₁0 (by rw [← hδ, h0, zero_pow (by omega)])
  let c : K := γ₂ / γ₁
  have hc0 : c ≠ 0 := div_ne_zero hγ₂0 hγ₁0
  let y' : MvPolynomial (Fin (m + 2)) K := δ • y₀'
  let a' : MvPolynomial (Fin (m + 2)) K := a₀ + α₁ • x' + β₁ • y₀'
  let b' : MvPolynomial (Fin (m + 2)) K := c⁻¹ • (b₀ + α₂ • x' + β₂ • y₀')
  have hy'_lin : y' ∈ linearForms (Fin (m + 2)) K := Submodule.smul_mem _ _ hy₀'_lin
  have ha'_lin : a' ∈ linearForms (Fin (m + 2)) K :=
    Submodule.add_mem _ (Submodule.add_mem _ (hZ_lin a₀ ha₀_Z) (Submodule.smul_mem _ _ hx'_lin))
      (Submodule.smul_mem _ _ hy₀'_lin)
  have hb'_lin : b' ∈ linearForms (Fin (m + 2)) K :=
    Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.add_mem _ (hZ_lin b₀ hb₀_Z) (Submodule.smul_mem _ _ hx'_lin))
        (Submodule.smul_mem _ _ hy₀'_lin))
  have hQ₁'_final : Q₁' = a' * x' + y' ^ 2 := by
    rw [hQ₁'_xy]
    dsimp only [a', y']
    simp only [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, hδ]
  have hQ₂'_final : Q₂' = c • (b' * x' + y' ^ 2) := by
    rw [hQ₂'_xy]
    dsimp only [b', y', c]
    simp only [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, hδ]
    have hmul1 : (C (γ₂ / γ₁) : MvPolynomial (Fin (m + 2)) K) * C (γ₂ / γ₁)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
    have hmul2 : (C (γ₂ / γ₁) : MvPolynomial (Fin (m + 2)) K) * C γ₁ = C γ₂ := by
      rw [← map_mul, div_mul_cancel₀ _ hγ₁0]
    linear_combination (b₀ + C α₂ * x' + C β₂ * y₀') * x' * (-hmul1) + y₀' ^ 2 * (-hmul2)
  have hx'_p' : x' ∈ p' := by
    dsimp only [p']; rw [← ideal_span_coe_submodule_eq]; exact Ideal.subset_span hx'_sp
  have hy₀'_p' : y₀' ∈ p' := by
    dsimp only [p']; rw [← ideal_span_coe_submodule_eq]; exact Ideal.subset_span hy₀'_sp
  have hπ_y' : πZ y' = 0 := by
    dsimp only [y']; rw [map_smul, hπZ_p' y₀' hy₀'_p', smul_zero]
  have hπ_a' : πZ a' = a₀ := by
    dsimp only [a']; rw [map_add, map_add, map_smul, map_smul, hπZ_fix a₀ ha₀_Z,
      hπZ_p' x' hx'_p', hπZ_p' y₀' hy₀'_p', smul_zero, smul_zero, add_zero, add_zero]
  have hπ_b' : πZ b' = c⁻¹ • b₀ := by
    dsimp only [b']; rw [map_smul, map_add, map_add, map_smul, map_smul, hπZ_fix b₀ hb₀_Z,
      hπZ_p' x' hx'_p', hπZ_p' y₀' hy₀'_p', smul_zero, smul_zero, add_zero, add_zero]
  have hind'_4 : LinearIndependent K ![a', b', x', y'] := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    rw [Fin.sum_univ_four] at hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
    have hπ := congrArg πZ hr
    have hπ_lhs : πZ (r 0 • a' + r 1 • b' + r 2 • x' + r 3 • y') =
        r 0 • a₀ + (r 1 * c⁻¹) • b₀ := by
      rw [map_add, map_add, map_add, map_smul, hπ_a', map_smul, hπ_b',
        map_smul, hπZ_p' x' hx'_p', map_smul, hπ_y']
      simp [smul_smul]
    rw [hπ_lhs, map_zero] at hπ
    have hr01 := Fintype.linearIndependent_iff.mp hab₀_ind ![r 0, r 1 * c⁻¹] (by
      simpa [Fin.sum_univ_two] using hπ)
    have hr0 : r 0 = 0 := hr01 0
    have hr1 : r 1 = 0 := (mul_eq_zero.mp (hr01 1)).resolve_right (inv_ne_zero hc0)
    rw [hr0, hr1, zero_smul, zero_smul, zero_add, zero_add] at hr
    have hr23 := Fintype.linearIndependent_iff.mp hxy₀'_ind ![r 2, r 3 * δ] (by
      simpa [Fin.sum_univ_two, y', smul_smul] using hr)
    have hr2 : r 2 = 0 := hr23 0
    have hr3 : r 3 = 0 := (mul_eq_zero.mp (hr23 1)).resolve_right hδ0
    intro i
    fin_cases i <;> assumption
  have hp'_eq_xy' : p' = Ideal.span ({x', y'} : Set (MvPolynomial (Fin (m + 2)) K)) := by
    have hsp : Submodule.span K ({x', y'} : Set (MvPolynomial (Fin (m + 2)) K)) =
        Submodule.span K ({x', y₀'} : Set (MvPolynomial (Fin (m + 2)) K)) := by
      have hy0_eq : y₀' = δ⁻¹ • y' := by
        dsimp only [y']; rw [smul_smul, inv_mul_cancel₀ hδ0, one_smul]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.smul_mem _ δ
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · rw [hy0_eq]
          exact Submodule.smul_mem _ δ⁻¹
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [← ideal_span_coe_submodule_eq, hsp, hspan_eq_xy, ideal_span_coe_submodule_eq]
  have hcomp' : minimalPrimaryComponent I' p' =
      Ideal.span ({x', y' ^ 2} : Set (MvPolynomial (Fin (m + 2)) K)) := by
    apply le_antisymm
    · intro f hf
      rw [mem_minimalPrimaryComponent_iff] at hf
      obtain ⟨s, hs_not, hsf_I'⟩ := hf
      have hI'_le : I' ≤ Ideal.span ({x', y' ^ 2} : Set (MvPolynomial (Fin (m + 2)) K)) := by
        rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · rw [hQ₁'_final]
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ a' (Ideal.subset_span (Set.mem_insert _ _)))
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · rw [hQ₂'_final, MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _
            (Ideal.add_mem _
              (Ideal.mul_mem_left _ b' (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hxy'_ind : LinearIndependent K ![x', y'] := by
        rw [Fintype.linearIndependent_iff]
        intro r hr
        have h4 := Fintype.linearIndependent_iff.mp hind'_4 ![0, 0, r 0, r 1] (by
          simpa [Fin.sum_univ_four, Fin.sum_univ_two] using hr)
        intro i; fin_cases i
        · exact h4 2
        · exact h4 3
      exact mem_span_x_y_sq_of_mul_mem hx'_lin hy'_lin hxy'_ind
        (hp'_eq_xy' ▸ hs_not) (hI'_le hsf_I')
    · rw [Ideal.span_le]
      have hab_not_p' : a' - b' ∉ p' := by
        intro hmem
        have h0 := hπZ_p' (a' - b') hmem
        rw [map_sub, hπ_a', hπ_b'] at h0
        have hdep := Fintype.linearIndependent_iff.mp hab₀_ind ![1, -c⁻¹] (by
          simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using h0)
        exact one_ne_zero (hdep 0)
      have hx'_mem : x' ∈ minimalPrimaryComponent I' p' := by
        rw [mem_minimalPrimaryComponent_iff]
        refine ⟨a' - b', hab_not_p', ?_⟩
        have heq : (a' - b') * x' = Q₁' - C c⁻¹ * Q₂' := by
          rw [hQ₁'_final, hQ₂'_final, MvPolynomial.smul_eq_C_mul]
          have hinv : (C c⁻¹ : MvPolynomial (Fin (m + 2)) K) * C c = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
          linear_combination (b' * x' + y' ^ 2) * hinv
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert Q₁' {Q₂'}))
          (Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem Q₁' (Set.mem_singleton Q₂'))))
      rintro z (rfl | rfl)
      · exact hx'_mem
      · have hy2_eq : y' ^ 2 = Q₁' - a' * x' := by rw [hQ₁'_final]; ring
        rw [hy2_eq]
        exact Ideal.sub_mem _
          (le_minimalPrimaryComponent I' p' (Ideal.subset_span (Set.mem_insert Q₁' {Q₂'})))
          (Ideal.mul_mem_left _ a' hx'_mem)
  let a := Φ a'
  let b := Φ b'
  let x := Φ x'
  let y := Φ y'
  have ha_lin : a ∈ linearForms σ K := hΦ_hom 1 a' ha'_lin
  have hb_lin : b ∈ linearForms σ K := hΦ_hom 1 b' hb'_lin
  have hx_lin : x ∈ linearForms σ K := hΦ_hom 1 x' hx'_lin
  have hy_lin : y ∈ linearForms σ K := hΦ_hom 1 y' hy'_lin
  have hind_4 : LinearIndependent K ![a, b, x, y] := by
    have hmap : ![a, b, x, y] = Φ.toLinearMap ∘ ![a', b', x', y'] := by
      ext i; fin_cases i <;> rfl
    rw [hmap]
    exact hind'_4.map' Φ.toLinearMap Φ.toLinearEquiv.ker
  have hQ₁_final : Q₁ = a * x + y ^ 2 := by
    have h := congrArg Φ hQ₁'_final
    simpa [Q₁', a, x, y, map_add, map_mul, map_pow] using h
  have hQ₂_final : Q₂ = c • (b * x + y ^ 2) := by
    have h := congrArg Φ hQ₂'_final
    simpa [Q₂', b, x, y, map_smul, map_add, map_mul, map_pow] using h
  have hp_eq_xy : p = Ideal.span ({x, y} : Set (MvPolynomial σ K)) := by
    apply le_antisymm
    · intro f hf
      have hf' : Φ.symm f ∈ p' := by
        rw [← hp_comap]
        change Φ (Φ.symm f) ∈ p
        rwa [Φ.apply_symm_apply]
      rw [hp'_eq_xy', Ideal.mem_span_pair] at hf'
      obtain ⟨r₁, r₂, hr⟩ := hf'
      have h := congrArg Φ hr
      rw [map_add, map_mul, map_mul, Φ.apply_symm_apply] at h
      exact Ideal.mem_span_pair.mpr ⟨Φ r₁, Φ r₂, h⟩
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · have hmem : x' ∈ p.comap Φ.toRingEquiv.toRingHom :=
          hp_comap.symm ▸ hp'_eq_xy'.symm ▸ Ideal.subset_span (Set.mem_insert x' {y'})
        exact hmem
      · have hmem : y' ∈ p.comap Φ.toRingEquiv.toRingHom :=
          hp_comap.symm ▸ hp'_eq_xy'.symm ▸
            Ideal.subset_span (Set.mem_insert_of_mem x' (Set.mem_singleton y'))
        exact hmem
  have hp_xy : Ideal.span ({x, y} : Set (MvPolynomial σ K)) ∈ I.minimalPrimes := hp_eq_xy ▸ hp
  refine ⟨a, b, x, y, c, ha_lin, hb_lin, hx_lin, hy_lin, hind_4, hc0, hQ₁_final, hQ₂_final,
    hp_xy, ?_⟩
  have : (Ideal.span ({x, y} : Set (MvPolynomial σ K))).IsPrime := hp_xy.1.1
  change minimalPrimaryComponent I (Ideal.span ({x, y} : Set (MvPolynomial σ K))) =
    Ideal.span ({x, y ^ 2} : Set (MvPolynomial σ K))
  apply le_antisymm
  · intro f hf
    rw [mem_minimalPrimaryComponent_iff] at hf
    obtain ⟨s, hs_not, hsf_I⟩ := hf
    have hf' : Φ.symm f ∈ minimalPrimaryComponent I' p' := by
      rw [mem_minimalPrimaryComponent_iff]
      refine ⟨Φ.symm s, ?_, ?_⟩
      · intro hs'
        apply hs_not
        rw [← hp_eq_xy]
        have h : Φ (Φ.symm s) ∈ p := by
          rw [← hp_comap] at hs'
          exact hs'
        rwa [Φ.apply_symm_apply] at h
      · rw [← hI_comap]
        change Φ (Φ.symm s * Φ.symm f) ∈ I
        rwa [map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply]
    rw [hcomp', Ideal.mem_span_pair] at hf'
    obtain ⟨u, v, huv⟩ := hf'
    have h := congrArg Φ huv
    rw [map_add, map_mul, map_mul, map_pow, Φ.apply_symm_apply] at h
    exact Ideal.mem_span_pair.mpr ⟨Φ u, Φ v, h⟩
  · intro f hf
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨u, v, huv⟩ := hf
    have hf' : Φ.symm f ∈ minimalPrimaryComponent I' p' := by
      rw [hcomp', Ideal.mem_span_pair]
      refine ⟨Φ.symm u, Φ.symm v, ?_⟩
      have h := congrArg Φ.symm huv
      simpa [x, y, map_add, map_mul, map_pow] using h
    rw [mem_minimalPrimaryComponent_iff] at hf'
    obtain ⟨s', hs'_not, hs'f'⟩ := hf'
    rw [mem_minimalPrimaryComponent_iff]
    refine ⟨Φ s', ?_, ?_⟩
    · intro hs_mem
      apply hs'_not
      rw [← hp_comap]
      change Φ s' ∈ p
      rwa [hp_eq_xy]
    · rw [← hI_comap] at hs'f'
      change Φ (s' * Φ.symm f) ∈ I at hs'f'
      rwa [map_mul, Φ.apply_symm_apply] at hs'f'

end Proposition310

section Proposition311

/-- **Proposition 3.11** (, `alg-geom.tex:214-248`):
if `a, b, x, y ∈ S_1` are linearly independent linear forms over a field `K` of characteristic zero
and `Q₁ = a * x + y ^ 2`, `Q₂ = b * x + y ^ 2`, then
`√(Q₁, Q₂) = Ideal.span {Q₁, Q₂, y * (a - b)}`. -/
theorem radical_span_ax_add_y_sq {σ K : Type*} [Field K] [CharZero K]
    {a b x y : MvPolynomial σ K}
    (ha : a ∈ linearForms σ K) (hb : b ∈ linearForms σ K)
    (hx : x ∈ linearForms σ K) (hy : y ∈ linearForms σ K)
    (hind : LinearIndependent K ![a, b, x, y]) :
    let Q₁ := a * x + y ^ 2
    let Q₂ := b * x + y ^ 2
    (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))).radical =
      Ideal.span ({Q₁, Q₂, y * (a - b)} : Set (MvPolynomial σ K)) := by
  classical
  let Q₁ := a * x + y ^ 2
  let Q₂ := b * x + y ^ 2
  let P₁ : Ideal (MvPolynomial σ K) := Ideal.span {x, y}
  let P₂ : Ideal (MvPolynomial σ K) := Ideal.span {Q₁, a - b}
  have hP₁_prime : P₁.IsPrime := isPrime_span_pair_linearForms hx hy
  have hab_lin : a - b ∈ linearForms σ K := Submodule.sub_mem _ ha hb
  have hP₂_prime : P₂.IsPrime := by
    obtain ⟨φ, hφ_ab, hφ_idem, hφ_lin, hφ_quad, _, hφ_ker⟩ := exists_modLinearEnd hab_lin
    have hφ_ind : LinearIndependent K ![φ a, φ x, φ y] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      have hcomb_ker : c 0 • a + c 1 • x + c 2 • y ∈
          Ideal.span ({a - b} : Set (MvPolynomial σ K)) := by
        rw [hφ_ker, map_add, map_add, map_smul, map_smul, map_smul]
        exact hc
      have hcomb_lin : c 0 • a + c 1 • x + c 2 • y ∈ linearForms σ K :=
        Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hx))
          (Submodule.smul_mem _ _ hy)
      have hcomb_sp : c 0 • a + c 1 • x + c 2 • y ∈ Submodule.span K {a - b} :=
        (mem_ideal_span_subspace_iff_mem
          (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hab_lin) hcomb_lin).mp
          (by rwa [ideal_span_coe_submodule_eq])
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcomb_sp
      have h4 := Fintype.linearIndependent_iff.mp hind ![c 0 - r, r, c 1, c 2] (by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [sub_smul, smul_sub] at *
        linear_combination -hr)
      have hr0 : r = 0 := h4 1
      intro i
      fin_cases i
      · have := h4 0; rw [hr0, sub_zero] at this; exact this
      · exact h4 2
      · exact h4 3
    have hφQ₁_eq : φ Q₁ = φ a * φ x + φ y ^ 2 := by
      dsimp only [Q₁]; rw [map_add, map_mul, map_pow]
    have hφQ₁_quad : φ Q₁ ∈ quadForms σ K :=
      (hφ_quad Q₁ ((ha.mul hx).add (hy.pow 2))).1
    have hφQ₁_ne : φ Q₁ ≠ 0 := by
      intro h0
      have hφy0 : φ y ≠ 0 := by simpa using hφ_ind.ne_zero 2
      have hφy_p : Prime (φ y) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_mem_linearForms (hφ_lin y hy).1 hφy0)
      have hdvd : φ y ∣ φ a ∨ φ y ∣ φ x :=
        hφy_p.dvd_or_dvd ⟨-φ y, by rw [hφQ₁_eq] at h0; linear_combination h0⟩
      have hprop_y : ∀ z ∈ linearForms σ K, φ y ∣ z → ∃ c : K, z = c • φ y := by
        intro z hz ⟨q, hq⟩
        by_cases hz0 : z = 0
        · exact ⟨0, by simp [hz0]⟩
        · have hz_hom : z.IsHomogeneous 1 := hz
          have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hφy0
          set dq := q.totalDegree
          have hsum : 1 + dq = 1 :=
            MvPolynomial.IsHomogeneous.inj_right (hq ▸ (hφ_lin y hy).1.mul hdq) hz_hom hz0
          have hqC : q = C (constantCoeff q) :=
            (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
              q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
          exact ⟨constantCoeff q, by
            rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
      rcases hdvd with hda | hdx
      · obtain ⟨c, hc⟩ := hprop_y (φ a) (hφ_lin a ha).1 hda
        have h3 := Fintype.linearIndependent_iff.mp hφ_ind ![1, 0, -c] (by
          simp [Fin.sum_univ_three, hc])
        exact one_ne_zero (h3 0)
      · obtain ⟨c, hc⟩ := hprop_y (φ x) (hφ_lin x hx).1 hdx
        have h3 := Fintype.linearIndependent_iff.mp hφ_ind ![0, 1, -c] (by
          simp [Fin.sum_univ_three, hc])
        exact one_ne_zero (h3 1)
    have hφQ₁_irr : Irreducible (φ Q₁) := by
      by_contra hred
      obtain ⟨u, v, hu, hv, huv⟩ :=
        (not_irreducible_quadForm_iff_exists_mul hφQ₁_quad hφQ₁_ne).mp hred
      obtain ⟨ψ, hψ_u, _, hψ_lin, _, _, hψ_ker⟩ := exists_modLinearEnd hu
      have hψ_eq : ψ (φ a) * ψ (φ x) + ψ (φ y) ^ 2 = 0 := by
        have h := congrArg ψ (hφQ₁_eq.symm.trans huv)
        rw [map_add, map_mul, map_pow, map_mul, hψ_u, zero_mul] at h
        exact h
      have hψy_ne : ψ (φ y) ≠ 0 → ∃ c : K, ψ (φ a) = c • ψ (φ y) ∨ ψ (φ x) = c • ψ (φ y) := by
        intro hne
        have hp : Prime (ψ (φ y)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms (hψ_lin _ (hφ_lin y hy).1).1 hne)
        have hdvd : ψ (φ y) ∣ ψ (φ a) ∨ ψ (φ y) ∣ ψ (φ x) :=
          hp.dvd_or_dvd ⟨-ψ (φ y), by linear_combination hψ_eq⟩
        have hprop : ∀ z ∈ linearForms σ K, ψ (φ y) ∣ z → ∃ c : K, z = c • ψ (φ y) := by
          intro z hz ⟨q, hq⟩
          by_cases hz0 : z = 0
          · exact ⟨0, by simp [hz0]⟩
          · have hz_hom : z.IsHomogeneous 1 := hz
            have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hne
            set dq := q.totalDegree
            have hsum : 1 + dq = 1 :=
              MvPolynomial.IsHomogeneous.inj_right (hq ▸ (hψ_lin _ (hφ_lin y hy).1).1.mul hdq)
                hz_hom hz0
            have hqC : q = C (constantCoeff q) :=
              (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
                q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
            exact ⟨constantCoeff q, by
              rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
        rcases hdvd with hda | hdx
        · obtain ⟨c, hc⟩ := hprop (ψ (φ a)) (hψ_lin _ (hφ_lin a ha).1).1 hda
          exact ⟨c, Or.inl hc⟩
        · obtain ⟨c, hc⟩ := hprop (ψ (φ x)) (hψ_lin _ (hφ_lin x hx).1).1 hdx
          exact ⟨c, Or.inr hc⟩
      have hspan_le_2 : Submodule.span K (Set.range ![φ a, φ x, φ y]) ≤
          Submodule.span K ({u, φ y} : Set (MvPolynomial σ K)) := by
        by_cases hψy0 : ψ (φ y) = 0
        · rw [hψy0, zero_pow (by omega), add_zero] at hψ_eq
          exfalso
          have hmem_u : ∀ w ∈ linearForms σ K, ψ w = 0 → w ∈ K ∙ u := fun w hw h0 ↦
            (mem_ideal_span_subspace_iff_mem
              (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu) hw).mp
              (by rw [ideal_span_coe_submodule_eq, hψ_ker]; exact h0)
          obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp (hmem_u (φ y) (hφ_lin y hy).1 hψy0)
          rcases mul_eq_zero.mp hψ_eq with hψa0 | hψx0
          · obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.mp (hmem_u (φ a) (hφ_lin a ha).1 hψa0)
            have hφy_ne : φ y ≠ 0 := by simpa using hφ_ind.ne_zero 2
            have hcy0 : cy ≠ 0 := fun h0 ↦ hφy_ne (by rw [← hcy, h0, zero_smul])
            have h3 := Fintype.linearIndependent_iff.mp hφ_ind ![cy, 0, -ca] (by
              rw [Fin.sum_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_smul, add_zero, ← hca, ← hcy, smul_smul]
              rw [← add_smul, mul_comm cy ca, neg_mul, add_neg_cancel, zero_smul])
            exact hcy0 (h3 0)
          · obtain ⟨cx, hcx⟩ := Submodule.mem_span_singleton.mp (hmem_u (φ x) (hφ_lin x hx).1 hψx0)
            have hφy_ne : φ y ≠ 0 := by simpa using hφ_ind.ne_zero 2
            have hcy0 : cy ≠ 0 := fun h0 ↦ hφy_ne (by rw [← hcy, h0, zero_smul])
            have h3 := Fintype.linearIndependent_iff.mp hφ_ind ![0, cy, -cx] (by
              rw [Fin.sum_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_smul, zero_add, ← hcx, ← hcy, smul_smul]
              rw [← add_smul, mul_comm cy cx, neg_mul, add_neg_cancel, zero_smul])
            exact hcy0 (h3 1)
        · obtain ⟨c, hc⟩ := hψy_ne hψy0
          have hboth : ∃ ca cx : K, ψ (φ a) = ca • ψ (φ y) ∧ ψ (φ x) = cx • ψ (φ y) := by
            rcases hc with hca | hcx
            · have hc0 : c ≠ 0 := fun h0 ↦ by
                rw [hca, h0, zero_smul, zero_mul, zero_add, sq_eq_zero_iff] at hψ_eq
                exact hψy0 hψ_eq
              refine ⟨c, -c⁻¹, hca, ?_⟩
              have hfac : ψ (φ y) * (c • ψ (φ x) + ψ (φ y)) = 0 := by
                rw [hca] at hψ_eq
                simp only [MvPolynomial.smul_eq_C_mul] at hψ_eq ⊢
                linear_combination hψ_eq
              have hlin0 : c • ψ (φ x) + ψ (φ y) = 0 := (mul_eq_zero.mp hfac).resolve_left hψy0
              calc
                ψ (φ x) = c⁻¹ • (c • ψ (φ x)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
                _ = c⁻¹ • (-ψ (φ y)) := by rw [eq_neg_of_add_eq_zero_left hlin0]
                _ = (-c⁻¹) • ψ (φ y) := by rw [smul_neg, neg_smul]
            · have hc0 : c ≠ 0 := fun h0 ↦ by
                rw [hcx, h0, zero_smul, mul_zero, zero_add, sq_eq_zero_iff] at hψ_eq
                exact hψy0 hψ_eq
              refine ⟨-c⁻¹, c, ?_, hcx⟩
              have hfac : ψ (φ y) * (c • ψ (φ a) + ψ (φ y)) = 0 := by
                rw [hcx] at hψ_eq
                simp only [MvPolynomial.smul_eq_C_mul] at hψ_eq ⊢
                linear_combination hψ_eq
              have hlin0 : c • ψ (φ a) + ψ (φ y) = 0 := (mul_eq_zero.mp hfac).resolve_left hψy0
              calc
                ψ (φ a) = c⁻¹ • (c • ψ (φ a)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
                _ = c⁻¹ • (-ψ (φ y)) := by rw [eq_neg_of_add_eq_zero_left hlin0]
                _ = (-c⁻¹) • ψ (φ y) := by rw [smul_neg, neg_smul]
          obtain ⟨ca, cx, hca, hcx⟩ := hboth
          have hmem_uy : ∀ (w : MvPolynomial σ K) (k : K), w ∈ linearForms σ K →
              ψ w = k • ψ (φ y) → w ∈ Submodule.span K ({u, φ y} : Set (MvPolynomial σ K)) := by
            intro w k hw hwk
            have hsub0 : ψ (w - k • φ y) = 0 := by rw [map_sub, map_smul, hwk, sub_self]
            have hsub_u : w - k • φ y ∈ K ∙ u :=
              (mem_ideal_span_subspace_iff_mem
                (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu)
                (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hφ_lin y hy).1))).mp
                (by rw [ideal_span_coe_submodule_eq, hψ_ker]; exact hsub0)
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsub_u
            have hw_eq : w = r • u + k • φ y := by linear_combination -hr
            rw [hw_eq]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {φ y})))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton (φ y)))))
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact hmem_uy (φ a) ca (hφ_lin a ha).1 hca
          · exact hmem_uy (φ x) cx (hφ_lin x hx).1 hcx
          · exact Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton (φ y)))
      have hdim3 : 3 ≤ Module.finrank K
          (Submodule.span K ({u, φ y} : Set (MvPolynomial σ K))) := by
        have : FiniteDimensional K
            (Submodule.span K ({u, φ y} : Set (MvPolynomial σ K))) :=
          FiniteDimensional.span_of_finite K (Set.toFinite _)
        have h1 := Submodule.finrank_mono hspan_le_2
        rw [finrank_span_eq_card hφ_ind, Fintype.card_fin] at h1
        exact h1
      have hdim2 : Module.finrank K (Submodule.span K ({u, φ y} : Set (MvPolynomial σ K))) ≤ 2 := by
        have h1 := finrank_span_le_card (R := K) ({u, φ y} : Set (MvPolynomial σ K))
        have h2 : (({u, φ y} : Set (MvPolynomial σ K)).toFinset).card ≤ 2 := by
          simpa using Finset.card_insert_le u {φ y}
        exact h1.trans h2
      omega
    have hφQ₁_prime : Prime (φ Q₁) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hφQ₁_irr
    have hP₂_eq : P₂ = (Ideal.span ({φ Q₁} : Set (MvPolynomial σ K))).comap φ.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact Ideal.subset_span rfl
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          change φ (a - b) ∈ Ideal.span {φ Q₁}
          rw [hφ_ab]
          exact Ideal.zero_mem _
      · intro f hf
        change φ f ∈ Ideal.span {φ Q₁} at hf
        rw [Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hsub : f - q * Q₁ ∈ Ideal.span ({a - b} : Set (MvPolynomial σ K)) := by
          rw [hφ_ker, map_sub, map_mul]
          have hφ_hq : φ (φ Q₁ * q) = φ Q₁ * φ q := by rw [map_mul, hφ_idem]
          have hφ_f : φ f = φ (φ f) := (hφ_idem f).symm
          rw [hφ_f, hq, hφ_hq, mul_comm (φ Q₁)]
          exact sub_self _
        rw [Ideal.mem_span_singleton] at hsub
        obtain ⟨r, hr⟩ := hsub
        have hf_eq : f = q * Q₁ + r * (a - b) := by linear_combination hr
        rw [hf_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert Q₁ {a - b})))
          (Ideal.mul_mem_left _ r
            (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton (a - b)))))
    rw [hP₂_eq]
    have : (Ideal.span ({φ Q₁} : Set (MvPolynomial σ K))).IsPrime :=
      (Ideal.span_singleton_prime hφQ₁_ne).mpr hφQ₁_prime
    exact Ideal.comap_isPrime φ.toRingHom _
  have hy2_P₁ : y ^ 2 ∈ P₁ := by
    rw [sq]
    exact Ideal.mul_mem_left _ y
      (Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y)))
  have hQ₁_P₁ : Q₁ ∈ P₁ :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_insert x {y}))) hy2_P₁
  have hQ₂_P₁ : Q₂ ∈ P₁ :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ b (Ideal.subset_span (Set.mem_insert x {y}))) hy2_P₁
  have hQ₁_P₂ : Q₁ ∈ P₂ := Ideal.subset_span (Set.mem_insert Q₁ {a - b})
  have hQ₂_P₂ : Q₂ ∈ P₂ := by
    have heq : Q₂ = Q₁ - x * (a - b) := by dsimp only [Q₁, Q₂]; ring
    rw [heq]
    exact Ideal.sub_mem _ hQ₁_P₂
      (Ideal.mul_mem_left _ x
        (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton (a - b)))))
  have hab_not_P₁ : a - b ∉ P₁ := by
    intro hmem
    have hsp := (mem_ideal_span_pair_iff_mem_span hx hy hab_lin).mp hmem
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hsp
    have h4 := Fintype.linearIndependent_iff.mp hind ![1, -1, -c₁, -c₂] (by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul,
        MvPolynomial.smul_eq_C_mul]
      simp only [MvPolynomial.smul_eq_C_mul] at hc
      linear_combination -hc)
    exact one_ne_zero (h4 0)
  have hinf_eq : P₁ ⊓ P₂ = Ideal.span ({Q₁, Q₂, y * (a - b)} : Set (MvPolynomial σ K)) := by
    apply le_antisymm
    · intro f ⟨hf₁, hf₂⟩
      change f ∈ Ideal.span {Q₁, a - b} at hf₂
      rw [Ideal.mem_span_pair] at hf₂
      obtain ⟨g₃, g₄, hg⟩ := hf₂
      have hg4_ab : g₄ * (a - b) ∈ P₁ := by
        have heq : g₄ * (a - b) = f - g₃ * Q₁ := by linear_combination hg
        rw [heq]
        exact Ideal.sub_mem _ hf₁ (Ideal.mul_mem_left _ g₃ hQ₁_P₁)
      have hg4_P₁ : g₄ ∈ P₁ := (hP₁_prime.mem_or_mem hg4_ab).resolve_right hab_not_P₁
      rw [Ideal.mem_span_pair] at hg4_P₁
      obtain ⟨u, v, huv⟩ := hg4_P₁
      have hf_eq : f = (g₃ + u) * Q₁ + (-u) * Q₂ + v * (y * (a - b)) := by
        dsimp only [Q₁, Q₂] at *
        linear_combination -hg + (a - b) * (-huv)
      rw [hf_eq]
      exact Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert Q₁ _)))
          (Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_insert Q₂ _)))))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem Q₁
            (Set.mem_insert_of_mem Q₂ (Set.mem_singleton _)))))
    · rw [Ideal.span_le]
      rintro z (rfl | rfl | rfl)
      · exact ⟨hQ₁_P₁, hQ₁_P₂⟩
      · exact ⟨hQ₂_P₁, hQ₂_P₂⟩
      · exact ⟨Ideal.mul_mem_right _ _
            (Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))),
          Ideal.mul_mem_left _ y
            (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton (a - b))))⟩
  apply le_antisymm
  · rw [← hinf_eq, ← (Ideal.IsRadical.inf hP₁_prime.isRadical hP₂_prime.isRadical).radical]
    refine Ideal.radical_mono (Ideal.span_le.mpr ?_)
    rintro z (rfl | rfl)
    · exact ⟨hQ₁_P₁, hQ₁_P₂⟩
    · exact ⟨hQ₂_P₁, hQ₂_P₂⟩
  · rw [Ideal.span_le]
    rintro z (rfl | rfl | rfl)
    · exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert Q₁ {Q₂}))
    · exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂)))
    · refine ⟨2, ?_⟩
      have hsq : (y * (a - b)) ^ 2 = (-(b * (a - b))) * Q₁ + (a * (a - b)) * Q₂ := by
        dsimp only [Q₁, Q₂]; ring
      rw [hsq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert Q₁ {Q₂})))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))))

end Proposition311

end Papers.arxiv_2203_05532

end
