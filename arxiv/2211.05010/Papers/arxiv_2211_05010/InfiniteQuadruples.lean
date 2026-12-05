module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "On a conjecture of Franu\v si\'c and Jadrijevi\' c: Counter-examples",
   arXiv:2211.05010, https://arxiv.org/abs/2211.05010. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_05010.PellNorms
import Papers.arxiv_2211_05010.PreliminaryDescent

/-!
# Infinitely Many Diophantine Quadruples in Five Congruence Classes of $\mathbb{Z}[\sqrt{d}]$

This module formalizes Section 4 (Cases 1–5) and the main infinitude result of
Chakraborty, Gupta, and Hoque, *On a conjecture of Franušić and Jadrijević: Counter-examples*
(`arXiv:2211.05010`), under standard Lean axioms.

Assuming $d \equiv 2 \pmod{4}$ is a squarefree positive integer for which both $x^2 - d y^2 = -1$
and $x^2 - d y^2 = 6$ admit integer solutions, we construct infinitely many ring $D(n)$-quadruples
in $\mathbb{Z}[\sqrt{d}]$ (`Zsqrtd d`) whenever $n$ belongs to any of the five congruence classes
$(4 m + 1) + 4 k \sqrt{d}$, $(4 m + 1) + (4 k + 2) \sqrt{d}$, $(4 m + 3) + 4 k \sqrt{d}$,
$(4 m + 3) + (4 k + 2) \sqrt{d}$, or $(4 m + 2) + (4 k + 2) \sqrt{d}$ with $m, k \in \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2211_05010.infinite_quadruples_four_add_one_four`:
  infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ for $n = (4 m + 1) + 4 k \sqrt{d}$.
- `Papers.arxiv_2211_05010.infinite_quadruples_four_add_one_four_add_two`:
  infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ for
  $n = (4 m + 1) + (4 k + 2) \sqrt{d}$.
- `Papers.arxiv_2211_05010.infinite_quadruples_four_add_three_four`:
  infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ for $n = (4 m + 3) + 4 k \sqrt{d}$.
- `Papers.arxiv_2211_05010.infinite_quadruples_four_add_three_four_add_two`:
  infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ for
  $n = (4 m + 3) + (4 k + 2) \sqrt{d}$.
- `Papers.arxiv_2211_05010.infinite_quadruples_four_add_two_four_add_two`:
  infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ for
  $n = (4 m + 2) + (4 k + 2) \sqrt{d}$.
- `Papers.arxiv_2211_05010.infinite_quadruples_of_mem_five_classes`:
  unified infinitude theorem across all five residue classes.
- `Papers.arxiv_2211_05010.infinite_quadruples_d_eq_10`:
  concrete non-vacuity specialization at $d = 10$.

## Source correspondence

- `main.tex` Section 1, `\label{1.1}`:
  `infinite_quadruples_of_mem_five_classes`.
- `main.tex` Section 4:
  - Case 1 ($n = (4 m + 1, 4 k)$): `infinite_quadruples_four_add_one_four`
  - Case 2 ($n = (4 m + 1, 4 k + 2)$): `infinite_quadruples_four_add_one_four_add_two`
  - Case 3 ($n = (4 m + 3, 4 k)$): `infinite_quadruples_four_add_three_four`
  - Case 4 ($n = (4 m + 3, 4 k + 2)$): `infinite_quadruples_four_add_three_four_add_two`
  - Case 5 ($n = (4 m + 2, 4 k + 2)$): `infinite_quadruples_four_add_two_four_add_two`

## Formalization Notes

In Section 4, Case 1 (`main.tex` line 210), the prose cites part (i) of `\label{lem3.1}` when
factoring $3 = (-6 \alpha - 3, 6 \beta + 3)(2 \alpha + 1, 2 \beta + 1)$; the factor
$(2 \alpha + 1, 2 \beta + 1) = (6 a + 3, 6 b + 1)$ actually has norm $-1$ and comes from part (ii)
of `\label{lem3.1}` (with $\alpha = 3 a + 1$ and $\beta = 3 b$). This is only a prose label slip
and all algebraic formulas in Case 1 and Case 2 hold as written.
-/

namespace Finset
export PaperLib.Finset (IsRingDiophantineTuple)
end Finset

public section

namespace Papers.arxiv_2211_05010

/-! ### Algebraic and finiteness helpers in $\mathbb{Z}[\sqrt{d}]$ -/

private lemma eq_zero_or_eq_zero_of_mul_eq_zero {d : ℤ} (hd : ¬ IsSquare d) {x y : ℤ√d}
    (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  have hns : ∀ r : ℤ, d ≠ r * r := fun r hr ↦ hd ⟨r, by rw [hr]⟩
  have hnorm : x.norm * y.norm = 0 := by
    rw [← Zsqrtd.norm_mul, hxy, Zsqrtd.norm_zero]
  rcases mul_eq_zero.mp hnorm with hx | hy
  · exact Or.inl ((Zsqrtd.norm_eq_zero hns x).mp hx)
  · exact Or.inr ((Zsqrtd.norm_eq_zero hns y).mp hy)

private lemma zsqrtd_re_intCast_mul {d : ℤ} (k : ℤ) (z : ℤ√d) :
    ((k : ℤ√d) * z).re = k * z.re := by
  simp [Zsqrtd.re_mul]

private lemma zsqrtd_im_intCast_mul {d : ℤ} (k : ℤ) (z : ℤ√d) :
    ((k : ℤ√d) * z).im = k * z.im := by
  simp [Zsqrtd.im_mul]

private lemma zsqrtd_re_two_mul {d : ℤ} (z : ℤ√d) : ((2 : ℤ√d) * z).re = 2 * z.re := by
  rw [two_mul, Zsqrtd.re_add]
  ring

private lemma zsqrtd_im_two_mul {d : ℤ} (z : ℤ√d) : ((2 : ℤ√d) * z).im = 2 * z.im := by
  rw [two_mul, Zsqrtd.im_add]
  ring

private lemma zsqrtd_eq_zero_of_four_mul_eq_zero {d : ℤ} {z : ℤ√d} (hz : (4 : ℤ√d) * z = 0) :
    z = 0 := by
  have h4 : (4 : ℤ√d) * z = ((4 : ℤ) : ℤ√d) * z := by norm_num
  rw [h4] at hz
  have hre : (((4 : ℤ) : ℤ√d) * z).re = 0 := congr_arg Zsqrtd.re hz
  have him : (((4 : ℤ) : ℤ√d) * z).im = 0 := congr_arg Zsqrtd.im hz
  rw [zsqrtd_re_intCast_mul] at hre
  rw [zsqrtd_im_intCast_mul] at him
  ext
  · change z.re = 0; omega
  · change z.im = 0; omega

private lemma finite_quad_poly_zsqrtd {d A : ℤ} (hd : d ≠ 0) (hA : A ≠ 0) (B E : ℤ√d) :
    {a : ℤ√d | (A : ℤ√d) * a ^ 2 + B * a + E = 0}.Finite := by
  have hfin_pair :
      {p : ℤ × ℤ |
        A * p.1 ^ 2 + (A * d) * p.2 ^ 2 + B.re * p.1 + (d * B.im) * p.2 + E.re = 0 ∧
        (2 * A) * p.1 * p.2 + B.im * p.1 + B.re * p.2 + E.im = 0}.Finite :=
    finite_conic_hyperbola_solutions hA (mul_ne_zero hA hd) (mul_ne_zero (by decide) hA)
  let φ : ℤ√d → ℤ × ℤ := fun a ↦ (a.re, a.im)
  have hφ_inj : Function.Injective φ := by
    intro a₁ a₂ h
    ext
    · exact congr_arg Prod.fst h
    · exact congr_arg Prod.snd h
  refine (hfin_pair.preimage hφ_inj.injOn).subset ?_
  intro a ha
  change (A : ℤ√d) * a ^ 2 + B * a + E = 0 at ha
  have hre := congr_arg Zsqrtd.re ha
  have him := congr_arg Zsqrtd.im ha
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_zero, Zsqrtd.im_zero,
    sq] at hre him
  refine ⟨?_, ?_⟩
  · dsimp [φ]; linear_combination hre
  · dsimp [φ]; linear_combination him

/-! ### Unified parametric Euler-quadruple infinitude engine -/

private lemma infinite_eulerQuadruples_of_unit_family {d : ℤ} (hd_ne : d ≠ 0)
    {n α₁ α₂ C : ℤ√d} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h3n : 3 * n = α₁ * α₂) (h2C : 2 * C = α₁ + α₂)
    (hC0 : C ≠ 0) (hC2 : C ^ 2 ≠ 4 * n)
    {U : Set (ℤ√d)} (hU_inf : U.Infinite)
    (hU_sub : ∀ a ∈ U, a.norm = ε ∧ (C - a).re % 2 = 0 ∧ (C - a).im % 2 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite := by
  let r : ℤ√d → ℤ√d := fun a ↦ ⟨(C - a).re / 2, (C - a).im / 2⟩
  let invA : ℤ√d → ℤ√d := fun a ↦ (ε : ℤ√d) * star a
  let b : ℤ√d → ℤ√d := fun a ↦ (r a ^ 2 - n) * invA a
  let Q₁ : Set (ℤ√d) := {a | ((1 : ℤ) : ℤ√d) * a ^ 2 + (-2 * C) * a + (C ^ 2 - 4 * n) = 0}
  let Q₂ : Set (ℤ√d) := {a | ((1 : ℤ) : ℤ√d) * a ^ 2 + (2 * C) * a + (C ^ 2 - 4 * n) = 0}
  let Q₃ : Set (ℤ√d) := {a | ((3 : ℤ) : ℤ√d) * a ^ 2 + (2 * C) * a + (4 * n - C ^ 2) = 0}
  let Q₄ : Set (ℤ√d) := {a | ((3 : ℤ) : ℤ√d) * a ^ 2 + (-2 * C) * a + (4 * n - C ^ 2) = 0}
  let Q₅ : Set (ℤ√d) := {a | ((4 : ℤ) : ℤ√d) * a ^ 2 + 0 * a + 4 * (4 * n - C ^ 2) = 0}
  let Q₆ : Set (ℤ√d) := {a | ((1 : ℤ) : ℤ√d) * a ^ 2 + (-2 * C) * a + (-3 * (C ^ 2 - 4 * n)) = 0}
  let Q₇ : Set (ℤ√d) := {a | ((1 : ℤ) : ℤ√d) * a ^ 2 + (2 * C) * a + (-3 * (C ^ 2 - 4 * n)) = 0}
  let Bad : Set (ℤ√d) := Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ ∪ Q₅ ∪ Q₆ ∪ Q₇
  have hBad_fin : Bad.Finite :=
    ((((((finite_quad_poly_zsqrtd hd_ne (by decide) _ _).union
      (finite_quad_poly_zsqrtd hd_ne (by decide) _ _)).union
      (finite_quad_poly_zsqrtd hd_ne (by decide) _ _)).union
      (finite_quad_poly_zsqrtd hd_ne (by decide) _ _)).union
      (finite_quad_poly_zsqrtd hd_ne (by decide) _ _)).union
      (finite_quad_poly_zsqrtd hd_ne (by decide) _ _)).union
      (finite_quad_poly_zsqrtd hd_ne (by decide) _ _)
  have hU'_inf : (U \ Bad).Infinite := hU_inf.sdiff hBad_fin
  have hquad : ∀ a ∈ U \ Bad,
      ({a, b a, a + b a + 2 * r a, a + 4 * b a + 4 * r a} : Finset (ℤ√d)).IsRingDiophantineTuple
        n 4 := by
    intro a ⟨haU, haBad⟩
    obtain ⟨ha_norm, hre_even, him_even⟩ := hU_sub a haU
    have h2r : 2 * r a = C - a := by
      ext
      · rw [zsqrtd_re_two_mul]; change 2 * ((C - a).re / 2) = (C - a).re; omega
      · rw [zsqrtd_im_two_mul]; change 2 * ((C - a).im / 2) = (C - a).im; omega
    have haC : a + 2 * r a = C := by linear_combination h2r
    have ha_inv : a * invA a = 1 := by
      dsimp [invA]
      calc
        a * ((ε : ℤ√d) * star a) = (ε : ℤ√d) * (a * star a) := by ring
        _ = (ε : ℤ√d) * (a.norm : ℤ√d) := by rw [← Zsqrtd.norm_eq_mul_conj]
        _ = 1 := by
          rw [ha_norm]
          rcases hε with rfl | rfl <;> norm_num
    have hab : a * b a = r a ^ 2 - n := by
      dsimp [b]
      calc
        a * ((r a ^ 2 - n) * invA a) = (r a ^ 2 - n) * (a * invA a) := by ring
        _ = r a ^ 2 - n := by rw [ha_inv, mul_one]
    have hr_eq : a * b a + n = r a ^ 2 := by linear_combination hab
    have hab4 : 4 * a * b a = (C - a) ^ 2 - 4 * n := by
      calc
        4 * a * b a = 4 * (a * b a) := by ring
        _ = 4 * (r a ^ 2 - n) := by rw [hab]
        _ = (2 * r a) ^ 2 - 4 * n := by ring
        _ = (C - a) ^ 2 - 4 * n := by rw [h2r]
    have hy₂ : 4 * a * b a = a ^ 2 - 2 * C * a + (C ^ 2 - 4 * n) := by
      linear_combination hab4
    have hy₃ : 4 * a * (a + b a + 2 * r a) = a ^ 2 + 2 * C * a + (C ^ 2 - 4 * n) := by
      linear_combination hab4 + 4 * a * h2r
    have hy₄ : 4 * a * (a + 4 * b a + 4 * r a) = 4 * (C ^ 2 - 4 * n) := by
      linear_combination 4 * hab4 + 8 * a * h2r
    have hnot1 : a ∉ Q₁ := fun h ↦ haBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    have hnot2 : a ∉ Q₂ := fun h ↦ haBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    have hnot3 : a ∉ Q₃ := fun h ↦ haBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hnot4 : a ∉ Q₄ := fun h ↦ haBad (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hnot5 : a ∉ Q₅ := fun h ↦ haBad (Or.inl (Or.inl (Or.inr h)))
    have hnot6 : a ∉ Q₆ := fun h ↦ haBad (Or.inl (Or.inr h))
    have hnot7 : a ∉ Q₇ := fun h ↦ haBad (Or.inr h)
    refine isRingDiophantineTuple_eulerQuadruple_zsqrtd (α := α₁ - C) (α₁ := α₁) (α₂ := α₂)
      hr_eq h3n (by linear_combination -haC) (by linear_combination -haC - h2C)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro ha0
      rw [ha0, Zsqrtd.norm_zero] at ha_norm
      rcases hε with rfl | rfl <;> omega
    · intro hb0
      apply hnot1
      change ((1 : ℤ) : ℤ√d) * a ^ 2 + (-2 * C) * a + (C ^ 2 - 4 * n) = 0
      rw [hb0, mul_zero] at hy₂
      push_cast
      linear_combination -hy₂
    · intro hc0
      apply hnot2
      change ((1 : ℤ) : ℤ√d) * a ^ 2 + (2 * C) * a + (C ^ 2 - 4 * n) = 0
      rw [hc0, mul_zero] at hy₃
      push_cast
      linear_combination -hy₃
    · intro hd0
      rw [hd0, mul_zero] at hy₄
      have hsub : C ^ 2 - 4 * n = 0 := zsqrtd_eq_zero_of_four_mul_eq_zero hy₄.symm
      exact hC2 (sub_eq_zero.mp hsub)
    · intro hab_eq
      apply hnot3
      change ((3 : ℤ) : ℤ√d) * a ^ 2 + (2 * C) * a + (4 * n - C ^ 2) = 0
      have h4eq : 4 * a * a = 4 * a * b a := by rw [← hab_eq]
      rw [hy₂] at h4eq
      push_cast
      linear_combination h4eq
    · intro hac_eq
      apply hnot4
      change ((3 : ℤ) : ℤ√d) * a ^ 2 + (-2 * C) * a + (4 * n - C ^ 2) = 0
      have h4eq : 4 * a * a = 4 * a * (a + b a + 2 * r a) := by rw [← hac_eq]
      rw [hy₃] at h4eq
      push_cast
      linear_combination h4eq
    · intro had_eq
      apply hnot5
      change ((4 : ℤ) : ℤ√d) * a ^ 2 + 0 * a + 4 * (4 * n - C ^ 2) = 0
      have h4eq : 4 * a * a = 4 * a * (a + 4 * b a + 4 * r a) := by rw [← had_eq]
      rw [hy₄] at h4eq
      push_cast
      linear_combination h4eq
    · intro hbc_eq
      have hC_eq : C = 0 := by linear_combination -haC - hbc_eq
      exact hC0 hC_eq
    · intro hbd_eq
      apply hnot6
      change ((1 : ℤ) : ℤ√d) * a ^ 2 + (-2 * C) * a + (-3 * (C ^ 2 - 4 * n)) = 0
      have h4eq : 4 * a * b a = 4 * a * (a + 4 * b a + 4 * r a) := by rw [← hbd_eq]
      rw [hy₂, hy₄] at h4eq
      push_cast
      linear_combination h4eq
    · intro hcd_eq
      apply hnot7
      change ((1 : ℤ) : ℤ√d) * a ^ 2 + (2 * C) * a + (-3 * (C ^ 2 - 4 * n)) = 0
      have h4eq : 4 * a * (a + b a + 2 * r a) = 4 * a * (a + 4 * b a + 4 * r a) := by
        rw [← hcd_eq]
      rw [hy₃, hy₄] at h4eq
      push_cast
      linear_combination h4eq
  intro hfin
  have hcov_fin :
      (⋃ S ∈ {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}, (S : Set (ℤ√d))).Finite :=
    hfin.biUnion fun S _ ↦ S.finite_toSet
  refine hU'_inf (hcov_fin.subset ?_)
  intro a ha
  exact Set.mem_biUnion (hquad a ha) (Finset.mem_coe.mpr (by simp))

/-! ### Oriented unit families and mod-$4$ non-degeneracy lemmas -/

private lemma infinite_unit_set_pos_one {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {a : ℤ√d | a.norm = 1 ∧ a.re % 2 = 1 ∧ a.im % 2 = 0}.Infinite := by
  have hP := infinite_oriented_norm_eq_one hd_mod hd_sf h_neg_one h_six
  refine Set.infinite_of_injOn_mapsTo
      (f := fun p : ℤ × ℤ ↦ (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d)) ?_ ?_ hP
  · intro p₁ _ p₂ _ heq
    have hre := congr_arg Zsqrtd.re heq
    have him := congr_arg Zsqrtd.im heq
    simp only at hre him
    ext <;> omega
  · intro p hp
    exact ⟨hp, by dsimp; omega, by dsimp; omega⟩

private lemma infinite_unit_set_neg_one {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {a : ℤ√d | a.norm = -1 ∧ a.re % 2 = 1 ∧ a.im % 2 = 1}.Infinite := by
  have hP := infinite_oriented_norm_eq_neg_one hd_mod hd_sf h_neg_one h_six
  refine Set.infinite_of_injOn_mapsTo
      (f := fun p : ℤ × ℤ ↦ (⟨6 * p.1 + 3, 6 * p.2 + 1⟩ : ℤ√d)) ?_ ?_ hP
  · intro p₁ _ p₂ _ heq
    have hre := congr_arg Zsqrtd.re heq
    have him := congr_arg Zsqrtd.im heq
    simp only at hre him
    ext <;> omega
  · intro p hp
    exact ⟨hp, by dsimp; omega, by dsimp; omega⟩

private lemma exists_odd_unit_factor_three {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    ∃ α β : ℤ,
      (⟨2 * α + 1, 2 * β + 1⟩ : ℤ√d).norm = -1 ∧
      (⟨-6 * α - 3, 6 * β + 3⟩ : ℤ√d) * ⟨2 * α + 1, 2 * β + 1⟩ = 3 := by
  obtain ⟨⟨a₀, b₀⟩, hp⟩ :=
    (infinite_oriented_norm_eq_neg_one hd_mod hd_sf h_neg_one h_six).nonempty
  change (⟨6 * a₀ + 3, 6 * b₀ + 1⟩ : ℤ√d).norm = -1 at hp
  refine ⟨3 * a₀ + 1, 3 * b₀, ?_, ?_⟩
  · have heq : (⟨2 * (3 * a₀ + 1) + 1, 2 * (3 * b₀) + 1⟩ : ℤ√d) = ⟨6 * a₀ + 3, 6 * b₀ + 1⟩ := by
      ext <;> dsimp <;> ring
    rwa [heq]
  · set u : ℤ√d := ⟨6 * a₀ + 3, 6 * b₀ + 1⟩
    have hleft : (⟨-6 * (3 * a₀ + 1) - 3, 6 * (3 * b₀) + 3⟩ : ℤ√d) = (-3 : ℤ√d) * star u := by
      ext <;> simp [u] <;> ring
    have hright : (⟨2 * (3 * a₀ + 1) + 1, 2 * (3 * b₀) + 1⟩ : ℤ√d) = u := by
      ext <;> dsimp [u] <;> ring
    rw [hleft, hright]
    calc
      (-3 : ℤ√d) * star u * u = (-3 : ℤ√d) * (u * star u) := by ring
      _ = (-3 : ℤ√d) * (u.norm : ℤ√d) := by rw [← Zsqrtd.norm_eq_mul_conj]
      _ = 3 := by rw [hp]; norm_num

private lemma sq_mod_four_of_both_odd {d : ℤ} (hd_mod : d % 4 = 2) {z : ℤ√d}
    (hre : z.re % 2 = 1) (him : z.im % 2 = 1) :
    (z ^ 2).re % 4 = 3 ∧ (z ^ 2).im % 4 = 2 := by
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℤ, z.re = 2 * q₁ + 1 := ⟨z.re / 2, by omega⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : ℤ, z.im = 2 * q₂ + 1 := ⟨z.im / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ qd : ℤ, d = 4 * qd + 2 := ⟨d / 4, by omega⟩
  have hsq_re : (z ^ 2).re =
      4 * (q₁ ^ 2 + q₁ + qd * (2 * q₂ + 1) ^ 2 + 2 * q₂ ^ 2 + 2 * q₂) + 3 := by
    simp only [sq, Zsqrtd.re_mul, hq₁, hq₂, hqd]
    ring
  have hsq_im : (z ^ 2).im = 4 * (2 * q₁ * q₂ + q₁ + q₂) + 2 := by
    simp only [sq, Zsqrtd.im_mul, hq₁, hq₂]
    ring
  exact ⟨by omega, by omega⟩

private lemma not_four_mul_eq_sq_of_im_mod_four_eq_two {d : ℤ} (hd_mod : d % 4 = 2)
    {C n : ℤ√d} (hn_im : n.im % 4 = 2) (hn_re : n.re % 4 ≠ 3) :
    C ^ 2 ≠ 4 * n := by
  intro hC2
  have h4eq : (4 : ℤ√d) * n = ((4 : ℤ) : ℤ√d) * n := by norm_num
  have hre4 : C.re * C.re + d * C.im * C.im = 4 * n.re := by
    have h := congr_arg Zsqrtd.re hC2
    rw [sq, Zsqrtd.re_mul, h4eq, zsqrtd_re_intCast_mul] at h
    exact h
  have him4 : C.re * C.im + C.im * C.re = 4 * n.im := by
    have h := congr_arg Zsqrtd.im hC2
    rw [sq, Zsqrtd.im_mul, h4eq, zsqrtd_im_intCast_mul] at h
    exact h
  obtain ⟨qd, hqd⟩ : ∃ qd : ℤ, d = 4 * qd + 2 := ⟨d / 4, by omega⟩
  have hCre_even : C.re % 2 = 0 := by
    by_contra hodd
    obtain ⟨q, hq⟩ : ∃ q : ℤ, C.re = 2 * q + 1 := ⟨C.re / 2, by omega⟩
    have hlin : 2 * (2 * q ^ 2 + 2 * q + (2 * qd + 1) * C.im ^ 2) + 1 = 4 * n.re := by
      linear_combination hre4 - (C.re + 2 * q + 1) * hq - C.im * C.im * hqd
    omega
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℤ, C.re = 2 * c₁ := ⟨C.re / 2, by omega⟩
  have hCim_even : C.im % 2 = 0 := by
    by_contra hodd
    obtain ⟨q, hq⟩ : ∃ q : ℤ, C.im = 2 * q + 1 := ⟨C.im / 2, by omega⟩
    have hlin : 4 * (c₁ ^ 2 + qd * (2 * q + 1) ^ 2 + 2 * q ^ 2 + 2 * q) + 2 = 4 * n.re := by
      linear_combination hre4 - (C.re + 2 * c₁) * hc₁ - d * (C.im + 2 * q + 1) * hq -
        (2 * q + 1) ^ 2 * hqd
    omega
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℤ, C.im = 2 * c₂ := ⟨C.im / 2, by omega⟩
  let C₀ : ℤ√d := ⟨c₁, c₂⟩
  have hn_eq_re : n.re = (C₀ ^ 2).re := by
    simp only [C₀, sq, Zsqrtd.re_mul]
    have hlin : 4 * n.re = 4 * (c₁ * c₁ + d * c₂ * c₂) := by
      linear_combination -hre4 + (C.re + 2 * c₁) * hc₁ + d * (C.im + 2 * c₂) * hc₂
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hlin
  have hn_eq_im : n.im = (C₀ ^ 2).im := by
    simp only [C₀, sq, Zsqrtd.im_mul]
    have hlin : 4 * n.im = 4 * (c₁ * c₂ + c₂ * c₁) := by
      linear_combination -him4 + 2 * C.im * hc₁ + 2 * (2 * c₁) * hc₂
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hlin
  have hc₁_odd : C₀.re % 2 = 1 := by
    change c₁ % 2 = 1
    by_contra hc₁_ev
    obtain ⟨q, hq⟩ : ∃ q : ℤ, c₁ = 2 * q := ⟨c₁ / 2, by omega⟩
    have him0 : (C₀ ^ 2).im = 4 * (q * c₂) := by
      simp only [C₀, sq, Zsqrtd.im_mul, hq]
      ring
    rw [hn_eq_im, him0] at hn_im
    omega
  have hc₂_odd : C₀.im % 2 = 1 := by
    change c₂ % 2 = 1
    by_contra hc₂_ev
    obtain ⟨q, hq⟩ : ∃ q : ℤ, c₂ = 2 * q := ⟨c₂ / 2, by omega⟩
    have him0 : (C₀ ^ 2).im = 4 * (c₁ * q) := by
      simp only [C₀, sq, Zsqrtd.im_mul, hq]
      ring
    rw [hn_eq_im, him0] at hn_im
    omega
  have hmod := (sq_mod_four_of_both_odd hd_mod hc₁_odd hc₂_odd).1
  rw [← hn_eq_re] at hmod
  exact hn_re hmod

private lemma odd_unit_factor_C_ne_zero {d : ℤ} (hd_mod : d % 4 = 2) {u n α₁ α₂ C : ℤ√d}
    (hu_odd : (star u).re % 2 = 1 ∧ (star u).im % 2 = 1)
    (hα₁_eq : α₁ = ((-3 : ℤ) : ℤ√d) * star u)
    (h3n : 3 * n = α₁ * α₂) (h2C : 2 * C = α₁ + α₂) (hn_re : n.re % 4 = 1) :
    C ≠ 0 := by
  intro hC0
  have hα₂ : α₂ = -α₁ := by
    have hsum : α₁ + α₂ = 0 := by rw [← h2C, hC0, mul_zero]
    linear_combination hsum
  have h3n_sq : ((3 : ℤ) : ℤ√d) * n = ((-9 : ℤ) : ℤ√d) * (star u) ^ 2 := by
    have h3 : ((3 : ℤ) : ℤ√d) * n = 3 * n := by norm_num
    rw [h3, h3n, hα₂, hα₁_eq]
    push_cast
    ring
  have hre3 := congr_arg Zsqrtd.re h3n_sq
  rw [zsqrtd_re_intCast_mul, zsqrtd_re_intCast_mul] at hre3
  have hsu_re := (sq_mod_four_of_both_odd hd_mod hu_odd.1 hu_odd.2).1
  omega

/-! ### Case 1: $n = (4 m + 1) + 4 k \sqrt{d}$ -/

private lemma infinite_quadruples_case1_aux {d : ℤ} (hd_ne : d ≠ 0) (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 1, 4 * k⟩ 4}.Infinite := by
  obtain ⟨α, β, _, hfac⟩ := exists_odd_unit_factor_three hd_mod hd_sf h_neg_one h_six
  let n : ℤ√d := ⟨4 * m + 1, 4 * k⟩
  let u : ℤ√d := ⟨2 * α + 1, 2 * β + 1⟩
  let α₁ : ℤ√d := ⟨-6 * α - 3, 6 * β + 3⟩
  let α₂ : ℤ√d := u * n
  let C : ℤ√d := ⟨4 * m * α - 2 * α + 2 * m - 1 + 2 * d * (2 * β * k + k),
    4 * α * k + 2 * k + 4 * β * m + 4 * β + 2 * m + 2⟩
  have h3n : 3 * n = α₁ * α₂ := by
    dsimp [α₁, α₂, u]
    rw [← mul_assoc, hfac]
  have h2C : 2 * C = α₁ + α₂ := by
    ext
    · rw [zsqrtd_re_two_mul]; simp only [C, α₁, α₂, u, n, Zsqrtd.re_add, Zsqrtd.re_mul]; ring
    · rw [zsqrtd_im_two_mul]; simp only [C, α₁, α₂, u, n, Zsqrtd.im_add, Zsqrtd.im_mul]; ring
  have hα₁_eq : α₁ = ((-3 : ℤ) : ℤ√d) * star u := by
    ext <;> simp [α₁, u] <;> ring
  have hsu_odd : (star u).re % 2 = 1 ∧ (star u).im % 2 = 1 := by
    simp only [u, Zsqrtd.re_star, Zsqrtd.im_star]
    exact ⟨by omega, by omega⟩
  have hC0 : C ≠ 0 :=
    odd_unit_factor_C_ne_zero hd_mod hsu_odd hα₁_eq h3n h2C (by dsimp [n]; omega)
  have hC2 : C ^ 2 ≠ 4 * n := by
    intro hC2_eq
    have hprod : (3 * α₁ - α₂) * (α₁ - 3 * α₂) = 0 := by
      calc
        (3 * α₁ - α₂) * (α₁ - 3 * α₂) = 3 * (α₁ + α₂) ^ 2 - 16 * (α₁ * α₂) := by ring
        _ = 3 * (2 * C) ^ 2 - 16 * (3 * n) := by rw [← h2C, ← h3n]
        _ = 12 * (C ^ 2 - 4 * n) := by ring
        _ = 0 := by rw [hC2_eq]; ring
    rcases eq_zero_or_eq_zero_of_mul_eq_zero (not_isSquare_of_mod_four_eq_two hd_mod) hprod with
      h1 | h2
    · have hα₂ : α₂ = 3 * α₁ := by linear_combination -h1
      have h3n_eq : ((3 : ℤ) : ℤ√d) * n = ((27 : ℤ) : ℤ√d) * (star u) ^ 2 := by
        have h3 : ((3 : ℤ) : ℤ√d) * n = 3 * n := by norm_num
        rw [h3, h3n, hα₂, hα₁_eq]
        push_cast
        ring
      have him3 := congr_arg Zsqrtd.im h3n_eq
      rw [zsqrtd_im_intCast_mul, zsqrtd_im_intCast_mul] at him3
      have hnim : n.im = 4 * k := rfl
      have hsu_im := (sq_mod_four_of_both_odd hd_mod hsu_odd.1 hsu_odd.2).2
      rw [hnim] at him3
      omega
    · have hα₁ : α₁ = 3 * α₂ := by linear_combination h2
      have h3n_eq : ((3 : ℤ) : ℤ√d) * n = ((3 : ℤ) : ℤ√d) * α₂ ^ 2 := by
        have h3 : ((3 : ℤ) : ℤ√d) * n = 3 * n := by norm_num
        rw [h3, h3n, hα₁]
        push_cast
        ring
      have hα₂_re : α₂.re = 2 * (4 * m * α + α + 2 * m + 2 * d * (2 * β * k + k)) + 1 := by
        simp only [α₂, u, n, Zsqrtd.re_mul]; ring
      have hα₂_im : α₂.im = 2 * (4 * α * k + 2 * k + 4 * β * m + β + 2 * m) + 1 := by
        simp only [α₂, u, n, Zsqrtd.im_mul]; ring
      have hα₂_re_mod : α₂.re % 2 = 1 := by rw [hα₂_re]; omega
      have hα₂_im_mod : α₂.im % 2 = 1 := by rw [hα₂_im]; omega
      have hα₂_sq := sq_mod_four_of_both_odd hd_mod hα₂_re_mod hα₂_im_mod
      have him3 := congr_arg Zsqrtd.im h3n_eq
      rw [zsqrtd_im_intCast_mul, zsqrtd_im_intCast_mul] at him3
      have hnim : n.im = 4 * k := rfl
      have h2_im := hα₂_sq.2
      rw [hnim] at him3
      omega
  have hCre : C.re = 2 * (2 * m * α - α + m + d * (2 * β * k + k)) - 1 := by dsimp [C]; ring
  have hCim : C.im = 2 * (2 * α * k + k + 2 * β * m + 2 * β + m + 1) := by dsimp [C]; ring
  refine infinite_eulerQuadruples_of_unit_family hd_ne (Or.inl rfl) h3n h2C hC0 hC2
    (infinite_unit_set_pos_one hd_mod hd_sf h_neg_one h_six) ?_
  intro a ⟨ha_norm, hare, haim⟩
  refine ⟨ha_norm, ?_, ?_⟩
  · rw [Zsqrtd.re_sub, hCre]; omega
  · rw [Zsqrtd.im_sub, hCim]; omega

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then for all $m, k \in \mathbb{Z}$ there are infinitely many ring
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ with $n = (4 m + 1) + 4 k \sqrt{d}$. -/
theorem infinite_quadruples_four_add_one_four {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 1, 4 * k⟩ 4}.Infinite := by
  have hd2 := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  exact infinite_quadruples_case1_aux (by omega) hd_mod hd_sf h_neg_one h_six m k

/-! ### Case 2: $n = (4 m + 1) + (4 k + 2) \sqrt{d}$ -/

private lemma infinite_quadruples_case2_aux {d : ℤ} (hd_ne : d ≠ 0) (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 1, 4 * k + 2⟩ 4}.Infinite := by
  obtain ⟨α, β, _, hfac⟩ := exists_odd_unit_factor_three hd_mod hd_sf h_neg_one h_six
  let n : ℤ√d := ⟨4 * m + 1, 4 * k + 2⟩
  let u : ℤ√d := ⟨2 * α + 1, 2 * β + 1⟩
  let α₁ : ℤ√d := ⟨-6 * α - 3, 6 * β + 3⟩
  let α₂ : ℤ√d := u * n
  let C : ℤ√d := ⟨4 * m * α - 2 * α + 2 * m - 1 + d * (4 * β * k + 2 * β + 2 * k + 1),
    4 * α * k + 2 * α + 2 * k + 3 + 4 * m * β + 4 * β + 2 * m⟩
  have h3n : 3 * n = α₁ * α₂ := by
    dsimp [α₁, α₂, u]
    rw [← mul_assoc, hfac]
  have h2C : 2 * C = α₁ + α₂ := by
    ext
    · rw [zsqrtd_re_two_mul]; simp only [C, α₁, α₂, u, n, Zsqrtd.re_add, Zsqrtd.re_mul]; ring
    · rw [zsqrtd_im_two_mul]; simp only [C, α₁, α₂, u, n, Zsqrtd.im_add, Zsqrtd.im_mul]; ring
  have hα₁_eq : α₁ = ((-3 : ℤ) : ℤ√d) * star u := by
    ext <;> simp [α₁, u] <;> ring
  have hsu_odd : (star u).re % 2 = 1 ∧ (star u).im % 2 = 1 := by
    simp only [u, Zsqrtd.re_star, Zsqrtd.im_star]
    exact ⟨by omega, by omega⟩
  have hC0 : C ≠ 0 :=
    odd_unit_factor_C_ne_zero hd_mod hsu_odd hα₁_eq h3n h2C (by dsimp [n]; omega)
  have hC2 : C ^ 2 ≠ 4 * n :=
    not_four_mul_eq_sq_of_im_mod_four_eq_two hd_mod (by dsimp [n]; omega) (by dsimp [n]; omega)
  obtain ⟨qd, hqd⟩ : ∃ qd : ℤ, d = 2 * qd := ⟨d / 2, by omega⟩
  have hCre : C.re = 2 * (2 * m * α - α + m + qd * (4 * β * k + 2 * β + 2 * k + 1)) - 1 := by
    change 4 * m * α - 2 * α + 2 * m - 1 + d * (4 * β * k + 2 * β + 2 * k + 1) = _
    linear_combination (4 * β * k + 2 * β + 2 * k + 1) * hqd
  have hCim : C.im = 2 * (2 * α * k + α + k + 1 + 2 * m * β + 2 * β + m) + 1 := by
    dsimp [C]; ring
  refine infinite_eulerQuadruples_of_unit_family hd_ne (Or.inr rfl) h3n h2C hC0 hC2
    (infinite_unit_set_neg_one hd_mod hd_sf h_neg_one h_six) ?_
  intro a ⟨ha_norm, hare, haim⟩
  refine ⟨ha_norm, ?_, ?_⟩
  · rw [Zsqrtd.re_sub, hCre]; omega
  · rw [Zsqrtd.im_sub, hCim]; omega

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then for all $m, k \in \mathbb{Z}$ there are infinitely many ring
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ with $n = (4 m + 1) + (4 k + 2) \sqrt{d}$. -/
theorem infinite_quadruples_four_add_one_four_add_two {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 1, 4 * k + 2⟩ 4}.Infinite := by
  have hd2 := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  exact infinite_quadruples_case2_aux (by omega) hd_mod hd_sf h_neg_one h_six m k

/-! ### Case 3: $n = (4 m + 3) + 4 k \sqrt{d}$ -/

private lemma three_add_nondegeneracy {d : ℤ} (hd_mod : d % 4 = 2) {n C : ℤ√d}
    (hn_re : n.re % 4 = 3) (h2C : 2 * C = (3 : ℤ√d) + n) :
    C ≠ 0 ∧ C ^ 2 ≠ 4 * n := by
  refine ⟨?_, ?_⟩
  · intro hC0
    have hsum : (3 : ℤ√d) + n = 0 := by rw [← h2C, hC0, mul_zero]
    have hre := congr_arg Zsqrtd.re hsum
    simp only [Zsqrtd.re_add, Zsqrtd.re_ofNat, Zsqrtd.re_zero] at hre
    omega
  · intro hC2
    have hprod : (n - 1) * (n - 9) = 0 := by
      calc
        (n - 1) * (n - 9) = ((3 : ℤ√d) + n) ^ 2 - 16 * n := by ring
        _ = (2 * C) ^ 2 - 16 * n := by rw [← h2C]
        _ = 4 * (C ^ 2 - 4 * n) := by ring
        _ = 0 := by rw [hC2]; ring
    rcases eq_zero_or_eq_zero_of_mul_eq_zero (not_isSquare_of_mod_four_eq_two hd_mod) hprod with
      h1 | h9
    · have hn1 : n = 1 := sub_eq_zero.mp h1
      rw [hn1] at hn_re
      simp at hn_re
    · have hn9 : n = 9 := sub_eq_zero.mp h9
      have hre9 : n.re = 9 := by rw [hn9]; rfl
      omega

private lemma infinite_quadruples_case3_aux {d : ℤ} (hd_ne : d ≠ 0) (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 3, 4 * k⟩ 4}.Infinite := by
  let n : ℤ√d := ⟨4 * m + 3, 4 * k⟩
  let C : ℤ√d := ⟨2 * m + 3, 2 * k⟩
  have h2C : 2 * C = (3 : ℤ√d) + n := by
    ext
    · rw [zsqrtd_re_two_mul]; change 2 * (2 * m + 3) = 3 + (4 * m + 3); ring
    · rw [zsqrtd_im_two_mul]; change 2 * (2 * k) = 0 + 4 * k; ring
  obtain ⟨hC0, hC2⟩ := three_add_nondegeneracy hd_mod (by dsimp [n]; omega) h2C
  refine infinite_eulerQuadruples_of_unit_family hd_ne (Or.inl rfl) (α₁ := 3) (α₂ := n)
    rfl h2C hC0 hC2 (infinite_unit_set_pos_one hd_mod hd_sf h_neg_one h_six) ?_
  intro a ⟨ha_norm, hare, haim⟩
  refine ⟨ha_norm, ?_, ?_⟩
  · simp only [C, Zsqrtd.re_sub]; omega
  · simp only [C, Zsqrtd.im_sub]; omega

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then for all $m, k \in \mathbb{Z}$ there are infinitely many ring
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ with $n = (4 m + 3) + 4 k \sqrt{d}$. -/
theorem infinite_quadruples_four_add_three_four {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 3, 4 * k⟩ 4}.Infinite := by
  have hd2 := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  exact infinite_quadruples_case3_aux (by omega) hd_mod hd_sf h_neg_one h_six m k

/-! ### Case 4: $n = (4 m + 3) + (4 k + 2) \sqrt{d}$ -/

private lemma infinite_quadruples_case4_aux {d : ℤ} (hd_ne : d ≠ 0) (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 3, 4 * k + 2⟩ 4}.Infinite := by
  let n : ℤ√d := ⟨4 * m + 3, 4 * k + 2⟩
  let C : ℤ√d := ⟨2 * m + 3, 2 * k + 1⟩
  have h2C : 2 * C = (3 : ℤ√d) + n := by
    ext
    · rw [zsqrtd_re_two_mul]; change 2 * (2 * m + 3) = 3 + (4 * m + 3); ring
    · rw [zsqrtd_im_two_mul]; change 2 * (2 * k + 1) = 0 + (4 * k + 2); ring
  obtain ⟨hC0, hC2⟩ := three_add_nondegeneracy hd_mod (by dsimp [n]; omega) h2C
  refine infinite_eulerQuadruples_of_unit_family hd_ne (Or.inr rfl) (α₁ := 3) (α₂ := n)
    rfl h2C hC0 hC2 (infinite_unit_set_neg_one hd_mod hd_sf h_neg_one h_six) ?_
  intro a ⟨ha_norm, hare, haim⟩
  refine ⟨ha_norm, ?_, ?_⟩
  · simp only [C, Zsqrtd.re_sub]; omega
  · simp only [C, Zsqrtd.im_sub]; omega

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then for all $m, k \in \mathbb{Z}$ there are infinitely many ring
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ with $n = (4 m + 3) + (4 k + 2) \sqrt{d}$. -/
theorem infinite_quadruples_four_add_three_four_add_two {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 3, 4 * k + 2⟩ 4}.Infinite := by
  have hd2 := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  exact infinite_quadruples_case4_aux (by omega) hd_mod hd_sf h_neg_one h_six m k

/-! ### Case 5: $n = (4 m + 2) + (4 k + 2) \sqrt{d}$ -/

private lemma infinite_quadruples_case5_aux {d : ℤ} (hd_ne : d ≠ 0) (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k + 2⟩ 4}.Infinite := by
  obtain ⟨M, N, hw_norm⟩ := exists_oriented_norm_eq_six hd_mod hd_sf h_neg_one h_six
  let n : ℤ√d := ⟨4 * m + 2, 4 * k + 2⟩
  let w : ℤ√d := ⟨12 * M + 4, 6 * N + 1⟩
  let α₁ : ℤ√d := ⟨12 * M + 4, -6 * N - 1⟩
  let α₂ : ℤ√d := w * ⟨2 * m + 1, 2 * k + 1⟩
  let C : ℤ√d := ⟨12 * M * m + 12 * M + 4 * m + 4 + (d / 2) * (12 * N * k + 6 * N + 2 * k + 1),
    12 * M * k + 6 * M + 4 * k + 2 + 6 * N * m + m⟩
  have hα₁_star : α₁ = star w := by
    ext
    · simp [α₁, w]
    · simp [α₁, w]; ring
  have hw_prod : α₁ * w = 6 := by
    rw [hα₁_star, mul_comm, ← Zsqrtd.norm_eq_mul_conj, hw_norm]
    norm_num
  have hn_two : 3 * n = 6 * (⟨2 * m + 1, 2 * k + 1⟩ : ℤ√d) := by
    have h3 : (3 : ℤ√d) * n = ((3 : ℤ) : ℤ√d) * n := by norm_num
    have h6 : (6 : ℤ√d) * (⟨2 * m + 1, 2 * k + 1⟩ : ℤ√d) =
        ((6 : ℤ) : ℤ√d) * ⟨2 * m + 1, 2 * k + 1⟩ := by norm_num
    ext
    · rw [h3, h6, zsqrtd_re_intCast_mul, zsqrtd_re_intCast_mul]; dsimp [n]; ring
    · rw [h3, h6, zsqrtd_im_intCast_mul, zsqrtd_im_intCast_mul]; dsimp [n]; ring
  have h3n : 3 * n = α₁ * α₂ := by
    dsimp [α₂]
    rw [← mul_assoc, hw_prod, hn_two]
  have hd_half : 2 * (d / 2) = d := by omega
  have h2C : 2 * C = α₁ + α₂ := by
    ext
    · rw [zsqrtd_re_two_mul]
      simp only [C, α₁, α₂, w, Zsqrtd.re_add, Zsqrtd.re_mul]
      linear_combination (12 * N * k + 6 * N + 2 * k + 1) * hd_half
    · rw [zsqrtd_im_two_mul]
      simp only [C, α₁, α₂, w, Zsqrtd.im_add, Zsqrtd.im_mul]
      ring
  have hC0 : C ≠ 0 := by
    intro hC0
    have hα₂ : α₂ = -α₁ := by
      have hsum : α₁ + α₂ = 0 := by rw [← h2C, hC0, mul_zero]
      linear_combination hsum
    have h3n_sq : 3 * n = -α₁ ^ 2 := by rw [h3n, hα₂]; ring
    have h3_im : (3 * n).im = 12 * k + 6 := by
      have h3 : (3 : ℤ√d) * n = ((3 : ℤ) : ℤ√d) * n := by norm_num
      rw [h3, zsqrtd_im_intCast_mul]
      dsimp [n]
      ring
    have hsq_im : (-α₁ ^ 2).im = 8 * ((3 * M + 1) * (6 * N + 1)) := by
      simp only [α₁, sq, Zsqrtd.im_neg, Zsqrtd.im_mul]
      ring
    have him_eq : (3 * n).im = (-α₁ ^ 2).im := congr_arg Zsqrtd.im h3n_sq
    rw [h3_im, hsq_im] at him_eq
    omega
  have hC2 : C ^ 2 ≠ 4 * n :=
    not_four_mul_eq_sq_of_im_mod_four_eq_two hd_mod (by dsimp [n]; omega) (by dsimp [n]; omega)
  obtain ⟨qh, hqh⟩ : ∃ qh : ℤ, d / 2 = 2 * qh + 1 := ⟨(d / 2) / 2, by omega⟩
  have hCre_odd : C.re % 2 = 1 := by
    have hCre_eq : C.re =
        2 * (6 * M * m + 6 * M + 2 * m + 2 + qh * (12 * N * k + 6 * N + 2 * k + 1) +
          6 * N * k + 3 * N + k) + 1 := by
      change 12 * M * m + 12 * M + 4 * m + 4 + (d / 2) * (12 * N * k + 6 * N + 2 * k + 1) = _
      linear_combination (12 * N * k + 6 * N + 2 * k + 1) * hqh
    rw [hCre_eq]
    omega
  have hCim_par : C.im = 2 * (6 * M * k + 3 * M + 2 * k + 1 + 3 * N * m) + m := by
    dsimp [C]; ring
  have hm_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm_cases with hm_even | hm_odd
  · refine infinite_eulerQuadruples_of_unit_family hd_ne (Or.inl rfl) h3n h2C hC0 hC2
      (infinite_unit_set_pos_one hd_mod hd_sf h_neg_one h_six) ?_
    intro a ⟨ha_norm, hare, haim⟩
    refine ⟨ha_norm, ?_, ?_⟩
    · rw [Zsqrtd.re_sub]; omega
    · rw [Zsqrtd.im_sub, hCim_par]; omega
  · refine infinite_eulerQuadruples_of_unit_family hd_ne (Or.inr rfl) h3n h2C hC0 hC2
      (infinite_unit_set_neg_one hd_mod hd_sf h_neg_one h_six) ?_
    intro a ⟨ha_norm, hare, haim⟩
    refine ⟨ha_norm, ?_, ?_⟩
    · rw [Zsqrtd.re_sub]; omega
    · rw [Zsqrtd.im_sub, hCim_par]; omega

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then for all $m, k \in \mathbb{Z}$ there are infinitely many ring
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ with $n = (4 m + 2) + (4 k + 2) \sqrt{d}$. -/
theorem infinite_quadruples_four_add_two_four_add_two {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (m k : ℤ) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k + 2⟩ 4}.Infinite := by
  have hd2 := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  exact infinite_quadruples_case5_aux (by omega) hd_mod hd_sf h_neg_one h_six m k

/-! ### Unified infinitude theorem across all five residue classes -/

/-- If $d \equiv 2 \pmod{4}$ is a squarefree positive integer for which both $x^2 - d y^2 = -1$
and $x^2 - d y^2 = 6$ admit integer solutions, then there exist infinitely many ring
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ whenever $n$ lies in
$\{(4 m + 1) + 4 k \sqrt{d},\, (4 m + 1) + (4 k + 2) \sqrt{d},\, (4 m + 3) + 4 k \sqrt{d},\,
(4 m + 3) + (4 k + 2) \sqrt{d},\, (4 m + 2) + (4 k + 2) \sqrt{d}\}$ for integers $m, k$. -/
theorem infinite_quadruples_of_mem_five_classes {d : ℤ} (hd_mod : d % 4 = 2)
    (hd_sf : Squarefree d) (hd_pos : 0 < d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) {n : ℤ√d} {m k : ℤ}
    (hn : n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 2, 4 * k + 2⟩) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite := by
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact infinite_quadruples_case1_aux hd_ne hd_mod hd_sf h_neg_one h_six m k
  · exact infinite_quadruples_case2_aux hd_ne hd_mod hd_sf h_neg_one h_six m k
  · exact infinite_quadruples_case3_aux hd_ne hd_mod hd_sf h_neg_one h_six m k
  · exact infinite_quadruples_case4_aux hd_ne hd_mod hd_sf h_neg_one h_six m k
  · exact infinite_quadruples_case5_aux hd_ne hd_mod hd_sf h_neg_one h_six m k

/-- Concrete non-vacuity specialization at $d = 10$: for every $n \in \mathbb{Z}[\sqrt{10}]$ in
any of the five congruence classes, $\mathbb{Z}[\sqrt{10}]$ admits infinitely many ring
$D(n)$-quadruples. -/
theorem infinite_quadruples_d_eq_10 {n : ℤ√10} {m k : ℤ}
    (hn : n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 2, 4 * k + 2⟩) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite := by
  obtain ⟨hd_mod, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_10
  exact infinite_quadruples_of_mem_five_classes hd_mod hd_sf (by decide) h_neg_one h_six hn

end Papers.arxiv_2211_05010
