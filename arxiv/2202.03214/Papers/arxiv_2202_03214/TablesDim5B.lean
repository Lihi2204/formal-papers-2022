module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2202_03214.DimFiveCriteria

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tables 3–4: 5-Dimensional Complex Zinbiel Algebras ($Z_5^{19}$–$Z_5^{31}$)

Formalization of the 13 non-trivial, non-split 5-dimensional complex Zinbiel algebras
$Z_5^{19}$–$Z_5^{23}$ (Table 3, 2-dimensional annihilator II) and $Z_5^{24}$–$Z_5^{31}$
(Table 4, 1-dimensional annihilator I) from Ceballos–Towers (`arXiv:2202.03214`,
`main.tex`:362–410), together with exact values of $\alpha(Z)$ and $\beta(Z)$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2202_03214.Z5_19`–`Z5_31`
- `Papers.arxiv_2202_03214.Z5_19_alpha_beta`–`Z5_31_alpha_beta`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 5, Table 3 (L362–381): $Z_5^{19}$–$Z_5^{23}$.
  - Section 5, Table 4 (L385–410): $Z_5^{24}$–$Z_5^{31}$.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### Private dimension-bound helpers for Tables 3–4 -/

section Helpers

private theorem isZinbielOp_of_pivot1 (c : Fin 5 → Fin 5 → Fin 5 → ℂ) (r : Fin 5)
    (hp0 : ∀ i j, c i j 0 = 0)
    (hp2 : ∀ i j, c i j 2 = 0)
    (hp3 : ∀ i j, c i j 3 = 0)
    (hp4 : ∀ x m, c 4 x m = 0 ∧ c x 4 m = 0)
    (hi0 : ∀ i j m, i ≠ 0 → c i j 1 = 0 ∧ c i 1 m = 0)
    (hmr : ∀ k m, m ≠ r → c 1 k m = 0 ∧ c 0 1 m = 0)
    (h0r : ∀ j k : Fin 5, c 0 j 1 * c 1 k r = c 0 1 r * (c j k 1 + c k j 1)) :
    IsZinbielOp (structPrec c) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hsumL : ∑ p : Fin 5, c i j p * c p k m = c i j 1 * c 1 k m := by
    simp [Fin.sum_univ_five, hp0, hp2, hp3, (hp4 _ _).1]
  have hsumR : ∑ q : Fin 5, c i q m * (c j k q + c k j q) =
      c i 1 m * (c j k 1 + c k j 1) := by
    simp [Fin.sum_univ_five, hp0, hp2, hp3, (hp4 _ _).2]
  rw [hsumL, hsumR]
  by_cases hi : i = 0
  · subst hi
    by_cases hm : m = r
    · subst hm; exact h0r j k
    · simp [(hmr k m hm).1, (hmr k m hm).2]
  · simp [(hi0 i j m hi).1, (hi0 i j m hi).2]

private theorem dim5_alpha_beta_three_124 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h03 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 3 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![1, 2, 4] a) 1) (Pi.single (![1, 2, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![1, 2, 4] _ fun p hp ↦ by
        fin_cases p
        · exact (hp (h03 x y).1).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact (hp (h03 x y).2).elim
        · exact ⟨2, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![1, 2, 4] (by decide))
    hup

private theorem finrank_le_three_of_skew01 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (q : Fin 5)
    (h2 : ∀ x y : Fin 5 → ℂ, Z.prec x y 2 = x 0 * y 1 - x 1 * y 0)
    (hq : ∀ x : Fin 5 → ℂ, Z.prec x (Pi.single 2 1) q = x 0)
    (S : Submodule ℂ (Fin 5 → ℂ))
    (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0)
    (he1 : 4 ≤ Module.finrank ℂ S → Pi.single (1 : Fin 5) (1 : ℂ) ∈ S → False) :
    Module.finrank ℂ S ≤ 3 := by
  by_contra hgt
  have hS : 4 ≤ Module.finrank ℂ S := by omega
  obtain ⟨v, hv, hvne, hv2, hv3, hv4⟩ := exists_nonzero_mem_ker_three hS 2 3 4
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hvne
      ext i; fin_cases i <;> assumption
    have he1_mem : Pi.single (1 : Fin 5) (1 : ℂ) ∈ S := by
      have heq : Pi.single (1 : Fin 5) (1 : ℂ) = (v 1)⁻¹ • v := by
        ext i; fin_cases i <;> simp [hv0, hv2, hv3, hv4, inv_mul_cancel₀ hv1]
      rw [heq]
      exact S.smul_mem _ hv
    exact he1 hS he1_mem
  · obtain ⟨u, hu, hune, hu0, hu3, hu4⟩ := exists_nonzero_mem_ker_three hS 0 3 4
    have hvu : v 0 * u 1 = 0 := by
      have h := congrFun (hab v hv u hu) 2
      rw [h2 v u, hu0, mul_zero, sub_zero] at h
      exact h
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hvu).resolve_left hv0
    have hu2 : u 2 ≠ 0 := by
      intro hu2
      apply hune
      ext i; fin_cases i <;> assumption
    have he2_mem : Pi.single (2 : Fin 5) (1 : ℂ) ∈ S := by
      have heq : Pi.single (2 : Fin 5) (1 : ℂ) = (u 2)⁻¹ • u := by
        ext i; fin_cases i <;> simp [hu0, hu1, hu3, hu4, inv_mul_cancel₀ hu2]
      rw [heq]
      exact S.smul_mem _ hu
    have hv0_eq : v 0 = 0 := by
      have h := congrFun (hab v hv (Pi.single 2 1) he2_mem) q
      rwa [hq v] at h
    exact hv0 hv0_eq

private theorem finrank_le_three_of_sq0_pair23 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h1 : ∀ x : Fin 5 → ℂ, Z.prec x x 1 = x 0 * x 0)
    (h23 : Z.prec (Pi.single 2 1) (Pi.single 3 1) 4 = 1)
    (S : Submodule ℂ (Fin 5 → ℂ))
    (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) :
    Module.finrank ℂ S ≤ 3 := by
  by_contra hgt
  have hS : 4 ≤ Module.finrank ℂ S := by omega
  have hx0 : ∀ x ∈ S, x 0 = 0 := fun x hx ↦
    mul_self_eq_zero.mp (by rw [← h1 x, hab x hx x hx]; rfl)
  obtain ⟨u, hu, hune, hu1, hu3, hu4⟩ := exists_nonzero_mem_ker_three hS 1 3 4
  have hu0 : u 0 = 0 := hx0 u hu
  have hu2 : u 2 ≠ 0 := by
    intro hu2
    apply hune
    ext i; fin_cases i <;> assumption
  have he2 : Pi.single (2 : Fin 5) (1 : ℂ) ∈ S := by
    have heq : Pi.single (2 : Fin 5) (1 : ℂ) = (u 2)⁻¹ • u := by
      ext i; fin_cases i <;> simp [hu0, hu1, hu3, hu4, inv_mul_cancel₀ hu2]
    rw [heq]
    exact S.smul_mem _ hu
  obtain ⟨v, hv, hvne, hv1, hv2, hv4⟩ := exists_nonzero_mem_ker_three hS 1 2 4
  have hv0 : v 0 = 0 := hx0 v hv
  have hv3 : v 3 ≠ 0 := by
    intro hv3
    apply hvne
    ext i; fin_cases i <;> assumption
  have he3 : Pi.single (3 : Fin 5) (1 : ℂ) ∈ S := by
    have heq : Pi.single (3 : Fin 5) (1 : ℂ) = (v 3)⁻¹ • v := by
      ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv4, inv_mul_cancel₀ hv3]
    rw [heq]
    exact S.smul_mem _ hv
  have h01 : (1 : ℂ) = 0 := by
    rw [← h23, hab _ he2 _ he3]
    rfl
  exact one_ne_zero h01

end Helpers

/-! ### Table 3: Algebras `Z₅¹⁹`–`Z₅²³` -/

private def c5_19 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁹`. -/
noncomputable def Z5_19 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_19 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_19
      (by decide)

@[simp] theorem Z5_19_prec_apply (x y : Fin 5 → ℂ) :
    Z5_19.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0 + x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_19, ofStruct_prec_apply, c5_19, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁹) = 3` and `β(Z₅¹⁹) = 3`. -/
theorem Z5_19_alpha_beta : alphaInv Z5_19 = 3 ∧ betaInv Z5_19 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun hS he1 ↦ by
      obtain ⟨w, hw, hwne, hw1, hw3, hw4⟩ := exists_nonzero_mem_ker_three hS 1 3 4
      have hw0 : w 0 = 0 := by simpa using congrFun (hab _ he1 w hw) 2
      have hw2 : w 2 = 0 := by simpa using congrFun (hab _ he1 w hw) 3
      apply hwne
      ext i; fin_cases i <;> assumption)

private def c5_20 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²⁰`. -/
noncomputable def Z5_20 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_20 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_20
      (by decide)

@[simp] theorem Z5_20_prec_apply (x y : Fin 5 → ℂ) :
    Z5_20.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 1 + x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_20, ofStruct_prec_apply, c5_20, Fin.sum_univ_five]; ring

/-- `α(Z₅²⁰) = 3` and `β(Z₅²⁰) = 3`. -/
theorem Z5_20_alpha_beta : alphaInv Z5_20 = 3 ∧ betaInv Z5_20 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun hS he1 ↦ by
      obtain ⟨w, hw, hwne, hw1, hw3, hw4⟩ := exists_nonzero_mem_ker_three hS 1 3 4
      have hw0 : w 0 = 0 := by simpa using congrFun (hab _ he1 w hw) 2
      have hw2 : w 2 = 0 := by simpa using congrFun (hab _ he1 w hw) 3
      apply hwne
      ext i; fin_cases i <;> assumption)

private def c5_21 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²¹`. -/
noncomputable def Z5_21 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_21 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_21
      (by decide)

@[simp] theorem Z5_21_prec_apply (x y : Fin 5 → ℂ) :
    Z5_21.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0 + x 1 * y 1 + x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_21, ofStruct_prec_apply, c5_21, Fin.sum_univ_five] <;> ring

/-- `α(Z₅²¹) = 3` and `β(Z₅²¹) = 3`. -/
theorem Z5_21_alpha_beta : alphaInv Z5_21 = 3 ∧ betaInv Z5_21 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_22 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²²`. -/
noncomputable def Z5_22 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_22 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_22
      (by decide)

@[simp] theorem Z5_22_prec_apply (x y : Fin 5 → ℂ) :
    Z5_22.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0, x 0 * y 2 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_22, ofStruct_prec_apply, c5_22, Fin.sum_univ_five]; ring

/-- `α(Z₅²²) = 3` and `β(Z₅²²) = 3`. -/
theorem Z5_22_alpha_beta : alphaInv Z5_22 = 3 ∧ betaInv Z5_22 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 4)

private def c5_23 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²³`. -/
noncomputable def Z5_23 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_23 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_23
      (by decide)

@[simp] theorem Z5_23_prec_apply (x y : Fin 5 → ℂ) :
    Z5_23.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 1, x 0 * y 2 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_23, ofStruct_prec_apply, c5_23, Fin.sum_univ_five]; ring

/-- `α(Z₅²³) = 3` and `β(Z₅²³) = 3`. -/
theorem Z5_23_alpha_beta : alphaInv Z5_23 = 3 ∧ betaInv Z5_23 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 4)

/-! ### Table 4: Algebras `Z₅²⁴`–`Z₅³¹` -/

private def c5_24 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 4 => 1
  | 0, 2, 4 => 1
  | 1, 0, 4 => 2
  | 3, 3, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²⁴`. -/
noncomputable def Z5_24 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_24 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_24
      (by decide)

@[simp] theorem Z5_24_prec_apply (x y : Fin 5 → ℂ) :
    Z5_24.prec x y =
      ![0, x 0 * y 0, 0, 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 1 * y 0) + x 3 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_24, ofStruct_prec_apply, c5_24, Fin.sum_univ_five]; ring

/-- `α(Z₅²⁴) = 3` and `β(Z₅²⁴) = 3`. -/
theorem Z5_24_alpha_beta : alphaInv Z5_24 = 3 ∧ betaInv Z5_24 = 3 :=
  dim5_alpha_beta_three_124 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_proj_inj S 1 2 4 fun x hx hx1 hx2 hx4 ↦ by
      have hxx := hab x hx x hx
      have hx0 : x 0 = 0 := mul_self_eq_zero.mp (by simpa using congrFun hxx 1)
      have hx3 : x 3 = 0 := mul_self_eq_zero.mp (by simpa [hx0] using congrFun hxx 4)
      ext i; fin_cases i <;> assumption)

private def c5_25 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 0, 1 => 1
  | 0, 1, 4 => 1
  | 1, 0, 4 => 2
  | 2, 3, 4 => 1
  | 3, 2, 4 => α
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅²⁵(α)`. -/
noncomputable def Z5_25 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c5_25 α) <| isZinbielOp_of_pivot1 (c5_25 α) 4
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun i j m hi ↦ by fin_cases i <;> simp_all [c5_25])
    (fun k m hm ↦ by fin_cases m <;> simp_all [c5_25])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [c5_25])

@[simp] theorem Z5_25_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_25 α).prec x y =
      ![0, x 0 * y 0, 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 3 + α * (x 3 * y 2)] := by
  ext m; fin_cases m <;> simp [Z5_25, ofStruct_prec_apply, c5_25, Fin.sum_univ_five]; ring

/-- For every `α : ℂ`, `α(Z₅²⁵(α)) = 3` and `β(Z₅²⁵(α)) = 3`. -/
theorem Z5_25_alpha_beta (α : ℂ) : alphaInv (Z5_25 α) = 3 ∧ betaInv (Z5_25 α) = 3 :=
  dim5_alpha_beta_three_124 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq0_pair23 (by simp) (by simp))

private def c5_26 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 4 => 1
  | 1, 0, 4 => 2
  | 2, 2, 4 => 1
  | 2, 3, 4 => 1
  | 3, 2, 4 => -1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²⁶`. -/
noncomputable def Z5_26 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_26 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_26
      (by decide)

@[simp] theorem Z5_26_prec_apply (x y : Fin 5 → ℂ) :
    Z5_26.prec x y =
      ![0, x 0 * y 0, 0, 0,
        x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 2 + x 2 * y 3 - x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_26, ofStruct_prec_apply, c5_26, Fin.sum_univ_five]; ring

/-- `α(Z₅²⁶) = 3` and `β(Z₅²⁶) = 3`. -/
theorem Z5_26_alpha_beta : alphaInv Z5_26 = 3 ∧ betaInv Z5_26 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_proj_inj S 1 3 4 fun x hx hx1 hx3 hx4 ↦ by
      have hxx := hab x hx x hx
      have hx0 : x 0 = 0 := mul_self_eq_zero.mp (by simpa using congrFun hxx 1)
      have hx2 : x 2 = 0 := mul_self_eq_zero.mp (by simpa [hx0, hx3] using congrFun hxx 4)
      ext i; fin_cases i <;> assumption)

private def c5_27 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 4 => 1
  | 0, 3, 4 => 1
  | 1, 0, 4 => 2
  | 2, 3, 4 => 1
  | 3, 2, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²⁷`. -/
noncomputable def Z5_27 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_27 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_27
      (by decide)

@[simp] theorem Z5_27_prec_apply (x y : Fin 5 → ℂ) :
    Z5_27.prec x y =
      ![0, x 0 * y 0, 0, 0,
        x 0 * y 1 + x 0 * y 3 + 2 * (x 1 * y 0) + x 2 * y 3 + 2 * (x 3 * y 2)] := by
  ext m; fin_cases m <;> simp [Z5_27, ofStruct_prec_apply, c5_27, Fin.sum_univ_five]; ring

/-- `α(Z₅²⁷) = 3` and `β(Z₅²⁷) = 3`. -/
theorem Z5_27_alpha_beta : alphaInv Z5_27 = 3 ∧ betaInv Z5_27 = 3 :=
  dim5_alpha_beta_three_124 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq0_pair23 (by simp) (by simp))

private def c5_28 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 2 => 1
  | 0, 2, 4 => 1
  | 1, 1, 3 => 1
  | 1, 3, 4 => 1
  | 2, 0, 4 => 2
  | 3, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²⁸`. -/
noncomputable def Z5_28 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_28 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_28
      (by decide)

@[simp] theorem Z5_28_prec_apply (x y : Fin 5 → ℂ) :
    Z5_28.prec x y =
      ![0, 0, x 0 * y 0, x 1 * y 1,
        x 0 * y 2 + x 1 * y 3 + 2 * (x 2 * y 0) + 2 * (x 3 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_28, ofStruct_prec_apply, c5_28, Fin.sum_univ_five]; ring

/-- `α(Z₅²⁸) = 3` and `β(Z₅²⁸) = 3`. -/
theorem Z5_28_alpha_beta : alphaInv Z5_28 = 3 ∧ betaInv Z5_28 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ by
      have hxx := hab x hx x hx
      have hx0 : x 0 = 0 := mul_self_eq_zero.mp (by simpa using congrFun hxx 2)
      have hx1 : x 1 = 0 := mul_self_eq_zero.mp (by simpa using congrFun hxx 3)
      ext i; fin_cases i <;> assumption)

private def c5_29 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 3, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²⁹`. -/
noncomputable def Z5_29 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_29 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_29
      (by decide)

@[simp] theorem Z5_29_prec_apply (x y : Fin 5 → ℂ) :
    Z5_29.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 2 + x 1 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_29, ofStruct_prec_apply, c5_29, Fin.sum_univ_five]; ring

/-- `α(Z₅²⁹) = 3` and `β(Z₅²⁹) = 3`. -/
theorem Z5_29_alpha_beta : alphaInv Z5_29 = 3 ∧ betaInv Z5_29 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun hS he1 ↦ by
      obtain ⟨w, hw, hwne, hw1, hw2, hw4⟩ := exists_nonzero_mem_ker_three hS 1 2 4
      have hw0 : w 0 = 0 := by simpa using congrFun (hab _ he1 w hw) 2
      have hw3 : w 3 = 0 := by simpa using congrFun (hab _ he1 w hw) 4
      apply hwne
      ext i; fin_cases i <;> assumption)

private def c5_30 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 3, 0, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³⁰`. -/
noncomputable def Z5_30 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_30 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_30
      (by decide)

@[simp] theorem Z5_30_prec_apply (x y : Fin 5 → ℂ) :
    Z5_30.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 2 + x 3 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_30, ofStruct_prec_apply, c5_30, Fin.sum_univ_five]; ring

/-- `α(Z₅³⁰) = 4` and `β(Z₅³⁰) = 4`. -/
theorem Z5_30_alpha_beta : alphaInv Z5_30 = 4 ∧ betaInv Z5_30 = 4 :=
  dim5_alpha_beta_four_1234 Z5_30 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_31 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | 3, 0, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³¹`. -/
noncomputable def Z5_31 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_31 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_31
      (by decide)

@[simp] theorem Z5_31_prec_apply (x y : Fin 5 → ℂ) :
    Z5_31.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 2 + x 1 * y 1 + x 3 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_31, ofStruct_prec_apply, c5_31, Fin.sum_univ_five]; ring

/-- `α(Z₅³¹) = 3` and `β(Z₅³¹) = 3`. -/
theorem Z5_31_alpha_beta : alphaInv Z5_31 = 3 ∧ betaInv Z5_31 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 4)

end Papers.arxiv_2202_03214
