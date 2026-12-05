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
# Table 2: 5-Dimensional Complex Zinbiel Algebras with 2-Dimensional Annihilator (I)

Formalization of the 18 non-trivial, non-split 5-dimensional complex Zinbiel algebras
$Z_5^1$–$Z_5^{18}$ with 2-dimensional annihilator from Table 2 of Ceballos–Towers
(`arXiv:2202.03214`, `main.tex`:314–359), together with exact values of the invariants $\alpha(Z)$
and $\beta(Z)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.Z5_1`–`Z5_18`
- `Papers.arxiv_2202_03214.Z5_1_alpha_beta`–`Z5_18_alpha_beta`
- `Papers.arxiv_2202_03214.Z5_2_alpha_beta_ne_three`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 5, Table 2 (L314–359): $Z_5^1$–$Z_5^{18}$.

## Formalization Notes

- For $Z_5^2$ (`main.tex`:323), Table 2 lists $\alpha(Z_5^2) = \beta(Z_5^2) = 3$, overlooking that
  $\mathrm{span}\{e_2, e_3, e_4, e_5\}$ is a 4-dimensional abelian ideal because every non-zero
  basis product involves $e_1$ (`[e_1, e_1] = e_2`, `[e_1, e_2] = e_4`, `[e_1, e_3] = e_4`,
  `[e_2, e_1] = 2 e_4`). Thus $\alpha(Z_5^2) = \beta(Z_5^2) = 4$.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### Private upper-bound helpers for Table 2 -/

section Helpers

private theorem isZinbielOp_of_pivot1 (c : Fin 5 → Fin 5 → Fin 5 → ℂ) (r : Fin 5)
    (hp0 : ∀ i j, c i j 0 = 0)
    (hp2 : ∀ i j, c i j 2 = 0)
    (hp3 : ∀ x m, c 3 x m = 0 ∧ c x 3 m = 0)
    (hp4 : ∀ x m, c 4 x m = 0 ∧ c x 4 m = 0)
    (hi0 : ∀ i j m, i ≠ 0 → c i j 1 = 0 ∧ c i 1 m = 0)
    (hmr : ∀ k m, m ≠ r → c 1 k m = 0 ∧ c 0 1 m = 0)
    (h0r : ∀ j k : Fin 5, c 0 j 1 * c 1 k r = c 0 1 r * (c j k 1 + c k j 1)) :
    IsZinbielOp (structPrec c) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hsumL : ∑ p : Fin 5, c i j p * c p k m = c i j 1 * c 1 k m := by
    simp [Fin.sum_univ_five, hp0, hp2, (hp3 _ _).1, (hp4 _ _).1]
  have hsumR : ∑ q : Fin 5, c i q m * (c j k q + c k j q) =
      c i 1 m * (c j k 1 + c k j 1) := by
    simp [Fin.sum_univ_five, hp0, hp2, (hp3 _ _).2, (hp4 _ _).2]
  rw [hsumL, hsumR]
  by_cases hi : i = 0
  · subst hi
    by_cases hm : m = r
    · subst hm; exact h0r j k
    · simp [(hmr k m hm).1, (hmr k m hm).2]
  · simp [(hi0 i j m hi).1, (hi0 i j m hi).2]

private theorem finrank_le_three_of_sq02 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (q : Fin 5)
    (h1 : ∀ x : Fin 5 → ℂ, Z.prec x x 1 = x 0 * x 0)
    (hq : ∀ x : Fin 5 → ℂ, x 0 = 0 → Z.prec x x q = x 2 * x 2)
    (S : Submodule ℂ (Fin 5 → ℂ))
    (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) :
    Module.finrank ℂ S ≤ 3 :=
  finrank_le_three_of_proj_inj S 1 3 4 fun x hx hx1 hx3 hx4 ↦ by
    have hxx := hab x hx x hx
    have hx0 : x 0 = 0 := mul_self_eq_zero.mp (by rw [← h1 x, hxx]; rfl)
    have hx2 : x 2 = 0 := mul_self_eq_zero.mp (by rw [← hq x hx0, hxx]; rfl)
    ext i; fin_cases i <;> assumption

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

end Helpers

/-! ### Algebras `Z₅¹`–`Z₅¹¹` -/

private def c5_1 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 1, 0, 3 => 2
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹`. -/
noncomputable def Z5_1 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_1 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_1
      (by decide)

@[simp] theorem Z5_1_prec_apply (x y : Fin 5 → ℂ) :
    Z5_1.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 2, 0] := by
  ext m; fin_cases m <;> simp [Z5_1, ofStruct_prec_apply, c5_1, Fin.sum_univ_five]; ring

/-- `α(Z₅¹) = 3` and `β(Z₅¹) = 3`. -/
theorem Z5_1_alpha_beta : alphaInv Z5_1 = 3 ∧ betaInv Z5_1 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 3 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_2 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 1, 0, 3 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅²`. -/
noncomputable def Z5_2 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_2 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_2
      (by decide)

@[simp] theorem Z5_2_prec_apply (x y : Fin 5 → ℂ) :
    Z5_2.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 1 * y 0), 0] := by
  ext m; fin_cases m <;> simp [Z5_2, ofStruct_prec_apply, c5_2, Fin.sum_univ_five]; ring

/-- `α(Z₅²) = 4` and `β(Z₅²) = 4`. -/
theorem Z5_2_alpha_beta : alphaInv Z5_2 = 4 ∧ betaInv Z5_2 = 4 :=
  dim5_alpha_beta_four_1234 Z5_2 (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

/-- `Z₅²` satisfies `α(Z₅²) ≠ 3` and `β(Z₅²) ≠ 3`. -/
theorem Z5_2_alpha_beta_ne_three : alphaInv Z5_2 ≠ 3 ∧ betaInv Z5_2 ≠ 3 := by
  obtain ⟨hα, hβ⟩ := Z5_2_alpha_beta
  omega

private def c5_3 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³`. -/
noncomputable def Z5_3 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_3 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_3
      (by decide)

@[simp] theorem Z5_3_prec_apply (x y : Fin 5 → ℂ) :
    Z5_3.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_3, ofStruct_prec_apply, c5_3, Fin.sum_univ_five]; ring

/-- `α(Z₅³) = 4` and `β(Z₅³) = 4`. -/
theorem Z5_3_alpha_beta : alphaInv Z5_3 = 4 ∧ betaInv Z5_3 = 4 :=
  dim5_alpha_beta_four_1234 Z5_3 (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_4 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => α
  | 1, 0, 3 => 2
  | 2, 0, 4 => 1
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅⁴(α)`. -/
noncomputable def Z5_4 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c5_4 α) <| isZinbielOp_of_pivot1 (c5_4 α) 3
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun i j m hi ↦ by fin_cases i <;> simp_all [c5_4])
    (fun k m hm ↦ by fin_cases m <;> simp_all [c5_4])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [c5_4])

@[simp] theorem Z5_4_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_4 α).prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), α * (x 0 * y 2) + x 2 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_4, ofStruct_prec_apply, c5_4, Fin.sum_univ_five] <;> ring

/-- For every `α : ℂ`, `α(Z₅⁴(α)) = 4` and `β(Z₅⁴(α)) = 4`. -/
theorem Z5_4_alpha_beta (α : ℂ) : alphaInv (Z5_4 α) = 4 ∧ betaInv (Z5_4 α) = 4 :=
  dim5_alpha_beta_four_1234 (Z5_4 α) (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_5 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵`. -/
noncomputable def Z5_5 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_5 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_5
      (by decide)

@[simp] theorem Z5_5_prec_apply (x y : Fin 5 → ℂ) :
    Z5_5.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), x 0 * y 2 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_5, ofStruct_prec_apply, c5_5, Fin.sum_univ_five]; ring

/-- `α(Z₅⁵) = 3` and `β(Z₅⁵) = 3`. -/
theorem Z5_5_alpha_beta : alphaInv Z5_5 = 3 ∧ betaInv Z5_5 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_6 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶`. -/
noncomputable def Z5_6 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_6 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_6
      (by decide)

@[simp] theorem Z5_6_prec_apply (x y : Fin 5 → ℂ) :
    Z5_6.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_6, ofStruct_prec_apply, c5_6, Fin.sum_univ_five]; ring

/-- `α(Z₅⁶) = 3` and `β(Z₅⁶) = 3`. -/
theorem Z5_6_alpha_beta : alphaInv Z5_6 = 3 ∧ betaInv Z5_6 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x _ ↦ by simp))

private def c5_7 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷`. -/
noncomputable def Z5_7 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_7 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_7
      (by decide)

@[simp] theorem Z5_7_prec_apply (x y : Fin 5 → ℂ) :
    Z5_7.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 1 * y 0), x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_7, ofStruct_prec_apply, c5_7, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷) = 3` and `β(Z₅⁷) = 3`. -/
theorem Z5_7_alpha_beta : alphaInv Z5_7 = 3 ∧ betaInv Z5_7 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x _ ↦ by simp))

private def c5_8 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁸`. -/
noncomputable def Z5_8 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_8 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_8
      (by decide)

@[simp] theorem Z5_8_prec_apply (x y : Fin 5 → ℂ) :
    Z5_8.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 1 * y 0), x 0 * y 2 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_8, ofStruct_prec_apply, c5_8, Fin.sum_univ_five]; ring

/-- `α(Z₅⁸) = 3` and `β(Z₅⁸) = 3`. -/
theorem Z5_8_alpha_beta : alphaInv Z5_8 = 3 ∧ betaInv Z5_8 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_9 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 0, 3 => 1
  | 2, 0, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁹`. -/
noncomputable def Z5_9 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_9 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_9
      (by decide)

@[simp] theorem Z5_9_prec_apply (x y : Fin 5 → ℂ) :
    Z5_9.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 0,
        x 0 * y 2 + 2 * (x 2 * y 0)] := by
  ext m; fin_cases m <;> simp [Z5_9, ofStruct_prec_apply, c5_9, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁹) = 4` and `β(Z₅⁹) = 4`. -/
theorem Z5_9_alpha_beta : alphaInv Z5_9 = 4 ∧ betaInv Z5_9 = 4 :=
  dim5_alpha_beta_four_1234 Z5_9 (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_10 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁰`. -/
noncomputable def Z5_10 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_10 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_10
      (by decide)

@[simp] theorem Z5_10_prec_apply (x y : Fin 5 → ℂ) :
    Z5_10.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_10, ofStruct_prec_apply, c5_10, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁰) = 3` and `β(Z₅¹⁰) = 3`. -/
theorem Z5_10_alpha_beta : alphaInv Z5_10 = 3 ∧ betaInv Z5_10 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 3 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_11 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => α
  | 1, 0, 3 => 2
  | 2, 0, 4 => 1
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅¹¹(α)`. -/
noncomputable def Z5_11 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c5_11 α) <| isZinbielOp_of_pivot1 (c5_11 α) 3
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun i j m hi ↦ by fin_cases i <;> simp_all [c5_11])
    (fun k m hm ↦ by fin_cases m <;> simp_all [c5_11])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [c5_11])

@[simp] theorem Z5_11_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_11 α).prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 2,
        α * (x 0 * y 2) + x 2 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_11, ofStruct_prec_apply, c5_11, Fin.sum_univ_five] <;> ring

/-- For every `α : ℂ`, `α(Z₅¹¹(α)) = 3` and `β(Z₅¹¹(α)) = 3`. -/
theorem Z5_11_alpha_beta (α : ℂ) : alphaInv (Z5_11 α) = 3 ∧ betaInv (Z5_11 α) = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 3 (by simp) (fun x hx0 ↦ by simp [hx0]))

/-! ### Algebras `Z₅¹²`–`Z₅¹⁸` -/

private def c5_12 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 3 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹²`. -/
noncomputable def Z5_12 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_12 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_12
      (by decide)

@[simp] theorem Z5_12_prec_apply (x y : Fin 5 → ℂ) :
    Z5_12.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 + x 1 * y 1, 0] := by
  ext m; fin_cases m <;> simp [Z5_12, ofStruct_prec_apply, c5_12, Fin.sum_univ_five]; ring

/-- `α(Z₅¹²) = 3` and `β(Z₅¹²) = 3`. -/
theorem Z5_12_alpha_beta : alphaInv Z5_12 = 3 ∧ betaInv Z5_12 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 3 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_13 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 3 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹³`. -/
noncomputable def Z5_13 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_13 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_13
      (by decide)

@[simp] theorem Z5_13_prec_apply (x y : Fin 5 → ℂ) :
    Z5_13.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2, 0] := by
  ext m; fin_cases m <;> simp [Z5_13, ofStruct_prec_apply, c5_13, Fin.sum_univ_five]; ring

/-- `α(Z₅¹³) = 4` and `β(Z₅¹³) = 4`. -/
theorem Z5_13_alpha_beta : alphaInv Z5_13 = 4 ∧ betaInv Z5_13 = 4 :=
  dim5_alpha_beta_four_1234 Z5_13 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_14 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁴`. -/
noncomputable def Z5_14 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_14 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_14
      (by decide)

@[simp] theorem Z5_14_prec_apply (x y : Fin 5 → ℂ) :
    Z5_14.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_14, ofStruct_prec_apply, c5_14, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁴) = 4` and `β(Z₅¹⁴) = 4`. -/
theorem Z5_14_alpha_beta : alphaInv Z5_14 = 4 ∧ betaInv Z5_14 = 4 :=
  dim5_alpha_beta_four_1234 Z5_14 (i := 0) (j := 0) (m := 3) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_15 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁵`. -/
noncomputable def Z5_15 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_15 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_15
      (by decide)

@[simp] theorem Z5_15_prec_apply (x y : Fin 5 → ℂ) :
    Z5_15.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 1, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_15, ofStruct_prec_apply, c5_15, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁵) = 4` and `β(Z₅¹⁵) = 4`. -/
theorem Z5_15_alpha_beta : alphaInv Z5_15 = 4 ∧ betaInv Z5_15 = 4 :=
  dim5_alpha_beta_four_1234 Z5_15 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_16 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁶`. -/
noncomputable def Z5_16 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_16 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_16
      (by decide)

@[simp] theorem Z5_16_prec_apply (x y : Fin 5 → ℂ) :
    Z5_16.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 1 * y 1, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_16, ofStruct_prec_apply, c5_16, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁶) = 3` and `β(Z₅¹⁶) = 3`. -/
theorem Z5_16_alpha_beta : alphaInv Z5_16 = 3 ∧ betaInv Z5_16 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_17 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁷`. -/
noncomputable def Z5_17 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_17 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_17
      (by decide)

@[simp] theorem Z5_17_prec_apply (x y : Fin 5 → ℂ) :
    Z5_17.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0 + x 1 * y 1, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_17, ofStruct_prec_apply, c5_17, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁷) = 3` and `β(Z₅¹⁷) = 3`. -/
theorem Z5_17_alpha_beta : alphaInv Z5_17 = 3 ∧ betaInv Z5_17 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun _ he1 ↦ by
      simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_18 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅¹⁸`. -/
noncomputable def Z5_18 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_18 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_18
      (by decide)

@[simp] theorem Z5_18_prec_apply (x y : Fin 5 → ℂ) :
    Z5_18.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_18, ofStruct_prec_apply, c5_18, Fin.sum_univ_five]; ring

/-- `α(Z₅¹⁸) = 3` and `β(Z₅¹⁸) = 3`. -/
theorem Z5_18_alpha_beta : alphaInv Z5_18 = 3 ∧ betaInv Z5_18 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab fun hS he1 ↦ by
      obtain ⟨w, hw, hwne, hw1, hw3, hw4⟩ := exists_nonzero_mem_ker_three hS 1 3 4
      have hw0 : w 0 = 0 := by simpa using congrFun (hab _ he1 w hw) 2
      have hw2 : w 2 = 0 := by simpa using congrFun (hab _ he1 w hw) 3
      apply hwne
      ext i; fin_cases i <;> assumption)

end Papers.arxiv_2202_03214
