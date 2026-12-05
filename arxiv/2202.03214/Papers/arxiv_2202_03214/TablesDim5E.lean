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

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tables 7–8: 5-Dimensional Complex Zinbiel Algebras ($Z_5^{60}$–$Z_5^{82}$)

Formalization of the 23 non-trivial, non-split 5-dimensional complex Zinbiel algebras
$Z_5^{60}$–$Z_5^{74}$ (Table 7, 1-dimensional annihilator IV) and $Z_5^{75}$–$Z_5^{82}$
(Table 8, 1-dimensional annihilator V) from Ceballos–Towers (`arXiv:2202.03214`,
`main.tex`:505–576), together with exact values of $\alpha(Z)$ and $\beta(Z)$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2202_03214.Z5_60`–`Z5_82`
- `Papers.arxiv_2202_03214.Z5_60_alpha_beta`–`Z5_82_alpha_beta`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 5, Table 7 (L505–547): $Z_5^{60}$–$Z_5^{74}$.
  - Section 5, Table 8 (L551–576): $Z_5^{75}$–$Z_5^{82}$.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### Private structure-constant and upper-bound helpers for Tables 7–8 -/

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

private theorem isZinbielOp_structPrec_half_intCast5
    (d : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (h : ∀ i j k m : Fin 5,
      ∑ p : Fin 5, d i j p * d p k m = ∑ q : Fin 5, d i q m * (d j k q + d k j q)) :
    IsZinbielOp (structPrec (fun i j m ↦ ((d i j m : ℂ) / 2))) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hcast := congrArg (Int.cast : ℤ → ℂ) (h i j k m)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add] at hcast
  calc ∑ p : Fin 5, ((d i j p : ℂ) / 2) * ((d p k m : ℂ) / 2)
      = (∑ p : Fin 5, (d i j p : ℂ) * (d p k m : ℂ)) / 4 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = (∑ q : Fin 5, (d i q m : ℂ) * ((d j k q : ℂ) + (d k j q : ℂ))) / 4 := by
          rw [hcast]
    _ = ∑ q : Fin 5, ((d i q m : ℂ) / 2) * (((d j k q : ℂ) / 2) + ((d k j q : ℂ) / 2)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ ↦ by ring

private theorem finrank_le_three_of_sq0_three1 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (q : Fin 5)
    (h1 : ∀ x : Fin 5 → ℂ, Z.prec x x 1 = x 0 * x 0)
    (hq : ∀ x : Fin 5 → ℂ, x 0 = 0 → x 3 = 0 → Z.prec x x q = 3 * (x 1 * x 1))
    (S : Submodule ℂ (Fin 5 → ℂ))
    (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) :
    Module.finrank ℂ S ≤ 3 :=
  finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ by
    have hxx := hab x hx x hx
    have hx0 : x 0 = 0 := mul_self_eq_zero.mp (by rw [← h1 x, hxx]; rfl)
    have hx1_mul : 3 * (x 1 * x 1) = 0 := by rw [← hq x hx0 hx3, hxx]; rfl
    have hx1 : x 1 = 0 :=
      mul_self_eq_zero.mp ((mul_eq_zero.mp hx1_mul).resolve_left (by norm_num))
    ext i; fin_cases i <;> assumption

private theorem mem_span_234_of_zero012 {w : Fin 5 → ℂ}
    (h : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0) :
    w ∈ Submodule.span ℂ (Set.range fun a : Fin 3 ↦ Pi.single (![2, 3, 4] a) (1 : ℂ)) :=
  mem_coord_span5 ![2, 3, 4] w fun p hp ↦ by
    fin_cases p
    · exact (hp h.1).elim
    · exact (hp h.2.1).elim
    · exact (hp h.2.2).elim
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem dim5_alpha_beta_three_234_sub {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (hl : ∀ x y : Fin 5 → ℂ, x 0 = 0 → x 1 = 0 →
      Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0 ∧ Z.prec x y 2 = 0)
    (hr : ∀ x y : Fin 5 → ℂ, y 0 = 0 → y 1 = 0 →
      Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0 ∧ Z.prec x y 2 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![2, 3, 4] a) 1) (Pi.single (![2, 3, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 := by
  let v : Fin 3 → (Fin 5 → ℂ) := fun a ↦ Pi.single (![2, 3, 4] a) 1
  refine alpha_beta_eq_three
    ((isIdeal_span_range_iff v (fun j : Fin 5 ↦ Pi.single j 1)
      (span_range_piSingle_eq_top ℂ 5)).mpr fun i j ↦ by
      have h0 : v i 0 = 0 := by fin_cases i <;> simp [v]
      have h1 : v i 1 = 0 := by fin_cases i <;> simp [v]
      exact ⟨mem_span_234_of_zero012 (hl _ _ h0 h1), mem_span_234_of_zero012 (hr _ _ h0 h1)⟩)
    ((isAbelian_span_range_iff v).mpr hab)
    (finrank_coord_span5 ![2, 3, 4] (by decide))
    hup

private theorem not_single1_mem_of_ker134 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h12 : ∀ w : Fin 5 → ℂ, Z.prec (Pi.single 1 1) w 2 = -w 0)
    (h13 : ∀ w : Fin 5 → ℂ, Z.prec (Pi.single 1 1) w 3 = w 2)
    (S : Submodule ℂ (Fin 5 → ℂ))
    (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0)
    (hS : 4 ≤ Module.finrank ℂ S)
    (he1 : Pi.single (1 : Fin 5) (1 : ℂ) ∈ S) : False := by
  obtain ⟨w, hw, hwne, hw1, hw3, hw4⟩ := exists_nonzero_mem_ker_three hS 1 3 4
  have hw0 : w 0 = 0 := neg_eq_zero.mp (by rw [← h12 w, hab _ he1 w hw]; rfl)
  have hw2 : w 2 = 0 := by rw [← h13 w, hab _ he1 w hw]; rfl
  apply hwne
  ext i; fin_cases i <;> assumption

end Helpers

/-! ### Table 7: Algebras `Z₅⁶⁰`–`Z₅⁷⁴` -/

private def c5_60 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 3 => 1
  | 1, 0, 3 => -1
  | 1, 1, 2 => 1
  | 1, 2, 4 => 1
  | 1, 3, 4 => 1
  | 2, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶⁰`. -/
noncomputable def Z5_60 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_60 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_60 (by decide)

@[simp] theorem Z5_60_prec_apply (x y : Fin 5 → ℂ) :
    Z5_60.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 - x 1 * y 0,
        x 1 * y 2 + x 1 * y 3 + 2 * (x 2 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_60, ofStruct_prec_apply, c5_60, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁶⁰) = 4` and `β(Z₅⁶⁰) = 4`. -/
theorem Z5_60_alpha_beta : alphaInv Z5_60 = 4 ∧ betaInv Z5_60 = 4 :=
  dim5_alpha_beta_four_0234 Z5_60 (i := 1) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_61 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => 2
  | 1, 1, 4 => 3
  | 2, 0, 4 => 3
  | 3, 3, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶¹`. -/
noncomputable def Z5_61 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_61 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_61 (by decide)

@[simp] theorem Z5_61_prec_apply (x y : Fin 5 → ℂ) :
    Z5_61.prec x y =
      ![0, x 0 * y 0, x 0 * y 1 + 2 * (x 1 * y 0), 0,
        x 0 * y 2 + 3 * (x 1 * y 1) + 3 * (x 2 * y 0) + x 3 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_61, ofStruct_prec_apply, c5_61, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁶¹) = 3` and `β(Z₅⁶¹) = 3`. -/
theorem Z5_61_alpha_beta : alphaInv Z5_61 = 3 ∧ betaInv Z5_61 = 3 := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C 3
  have hdeg : P.degree ≠ 0 := by
    have h2 : P.degree = 2 := by dsimp [P]; compute_degree!
    rw [h2]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  have hr_eq : r * r + 3 = 0 := by simpa [P, sq] using hr
  let v : Fin 3 → (Fin 5 → ℂ) :=
    ![Pi.single 1 1 + r • Pi.single 3 1, Pi.single 2 1, Pi.single 4 1]
  have hv1 : Pi.single (2 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hv2 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨2, rfl⟩
  refine alpha_beta_eq_three
    ((isIdeal_span_range_iff v (fun j : Fin 5 ↦ Pi.single j 1)
      (span_range_piSingle_eq_top ℂ 5)).mpr fun i j ↦ by
      have h0 : v i 0 = 0 := by fin_cases i <;> simp [v]
      refine ⟨?_, ?_⟩
      · rw [Z5_61_prec_apply]; simp only [h0, zero_mul]
        exact vec5_two_four_mem_span hv1 hv2 _ _
      · rw [Z5_61_prec_apply]; simp only [h0, mul_zero]
        exact vec5_two_four_mem_span hv1 hv2 _ _)
    ((isAbelian_span_range_iff v).mpr fun a b ↦ by
      ext m
      fin_cases a <;> fin_cases b <;> fin_cases m <;> simp [v]
      linear_combination hr_eq)
    (finrank_span_range_eq_of_tri v ![1, 2, 4]
      (fun a ↦ by fin_cases a <;> simp [v])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [v]))
    (finrank_le_three_of_sq0_three1 4 (by simp) (fun x hx0 hx3 ↦ by simp [hx0, hx3]))

private def c5_62 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 0, 3, 4 => 1
  | 1, 0, 2 => 2
  | 1, 1, 4 => 3
  | 2, 0, 4 => 3
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶²`. -/
noncomputable def Z5_62 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_62 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_62 (by decide)

@[simp] theorem Z5_62_prec_apply (x y : Fin 5 → ℂ) :
    Z5_62.prec x y =
      ![0, x 0 * y 0, x 0 * y 1 + 2 * (x 1 * y 0), 0,
        x 0 * y 2 + x 0 * y 3 + 3 * (x 1 * y 1) + 3 * (x 2 * y 0)] := by
  ext m; fin_cases m <;> simp [Z5_62, ofStruct_prec_apply, c5_62, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁶²) = 3` and `β(Z₅⁶²) = 3`. -/
theorem Z5_62_alpha_beta : alphaInv Z5_62 = 3 ∧ betaInv Z5_62 = 3 :=
  dim5_alpha_beta_three_234_sub (fun x y hx0 hx1 ↦ by simp [hx0, hx1])
    (fun x y hy0 hy1 ↦ by simp [hy0, hy1]) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq0_three1 4 (by simp) (fun x hx0 _ ↦ by simp [hx0]))

private def c5_63_twice : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 2
  | 0, 1, 2 => 1
  | 0, 2, 3 => 4
  | 0, 3, 4 => 2
  | 1, 0, 2 => 2
  | 1, 1, 3 => 6
  | 1, 2, 4 => 16
  | 2, 0, 3 => 12
  | 2, 1, 4 => 24
  | 3, 0, 4 => 8
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶³`. -/
noncomputable def Z5_63 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_63_twice i j m : ℂ) / 2)) <|
    isZinbielOp_structPrec_half_intCast5 c5_63_twice (by decide)

@[simp] theorem Z5_63_prec_apply (x y : Fin 5 → ℂ) :
    Z5_63.prec x y =
      ![0, x 0 * y 0, (1 / 2 : ℂ) * (x 0 * y 1) + x 1 * y 0,
        2 * (x 0 * y 2) + 3 * (x 1 * y 1) + 6 * (x 2 * y 0),
        x 0 * y 3 + 8 * (x 1 * y 2) + 12 * (x 2 * y 1) + 4 * (x 3 * y 0)] := by
  ext m; fin_cases m <;> simp [Z5_63, ofStruct_prec_apply, c5_63_twice, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁶³) = 3` and `β(Z₅⁶³) = 3`. -/
theorem Z5_63_alpha_beta : alphaInv Z5_63 = 3 ∧ betaInv Z5_63 = 3 :=
  dim5_alpha_beta_three_234_sub (fun x y hx0 hx1 ↦ by simp [hx0, hx1])
    (fun x y hy0 hy1 ↦ by simp [hy0, hy1]) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq0_three1 3 (by simp) (fun x hx0 _ ↦ by simp [hx0]))

private def c5_64 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶⁴`. -/
noncomputable def Z5_64 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_64 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_64 (by decide)

@[simp] theorem Z5_64_prec_apply (x y : Fin 5 → ℂ) :
    Z5_64.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_64, ofStruct_prec_apply, c5_64, Fin.sum_univ_five]; ring

/-- `α(Z₅⁶⁴) = 4` and `β(Z₅⁶⁴) = 4`. -/
theorem Z5_64_alpha_beta : alphaInv Z5_64 = 4 ∧ betaInv Z5_64 = 4 :=
  dim5_alpha_beta_four_1234 Z5_64 (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_65 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => α
  | 1, 0, 3 => 2
  | 2, 0, 4 => 1
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅⁶⁵(α)`. -/
noncomputable def Z5_65 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c5_65 α) <| isZinbielOp_of_pivot1 (c5_65 α) 3
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun i j m hi ↦ by fin_cases i <;> simp_all [c5_65])
    (fun k m hm ↦ by fin_cases m <;> simp_all [c5_65])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [c5_65])

@[simp] theorem Z5_65_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_65 α).prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), α * (x 0 * y 2) + x 2 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_65, ofStruct_prec_apply, c5_65, Fin.sum_univ_five] <;> ring

/-- For every `α : ℂ`, `α(Z₅⁶⁵(α)) = 4` and `β(Z₅⁶⁵(α)) = 4`. -/
theorem Z5_65_alpha_beta (α : ℂ) : alphaInv (Z5_65 α) = 4 ∧ betaInv (Z5_65 α) = 4 :=
  dim5_alpha_beta_four_1234 (Z5_65 α) (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_66 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶⁶`. -/
noncomputable def Z5_66 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_66 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_66 (by decide)

@[simp] theorem Z5_66_prec_apply (x y : Fin 5 → ℂ) :
    Z5_66.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), x 0 * y 2 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_66, ofStruct_prec_apply, c5_66, Fin.sum_univ_five]; ring

/-- `α(Z₅⁶⁶) = 3` and `β(Z₅⁶⁶) = 3`. -/
theorem Z5_66_alpha_beta : alphaInv Z5_66 = 3 ∧ betaInv Z5_66 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_67 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶⁷`. -/
noncomputable def Z5_67 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_67 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_67 (by decide)

@[simp] theorem Z5_67_prec_apply (x y : Fin 5 → ℂ) :
    Z5_67.prec x y = ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0), x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_67, ofStruct_prec_apply, c5_67, Fin.sum_univ_five]; ring

/-- `α(Z₅⁶⁷) = 3` and `β(Z₅⁶⁷) = 3`. -/
theorem Z5_67_alpha_beta : alphaInv Z5_67 = 3 ∧ betaInv Z5_67 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x _ ↦ by simp))

private def c5_68 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶⁸`. -/
noncomputable def Z5_68 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_68 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_68 (by decide)

@[simp] theorem Z5_68_prec_apply (x y : Fin 5 → ℂ) :
    Z5_68.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 1 * y 0), x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_68, ofStruct_prec_apply, c5_68, Fin.sum_univ_five]; ring

/-- `α(Z₅⁶⁸) = 3` and `β(Z₅⁶⁸) = 3`. -/
theorem Z5_68_alpha_beta : alphaInv Z5_68 = 3 ∧ betaInv Z5_68 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x _ ↦ by simp))

private def c5_69 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁶⁹`. -/
noncomputable def Z5_69 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_69 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_69 (by decide)

@[simp] theorem Z5_69_prec_apply (x y : Fin 5 → ℂ) :
    Z5_69.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 1 * y 0), x 0 * y 2 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_69, ofStruct_prec_apply, c5_69, Fin.sum_univ_five]; ring

/-- `α(Z₅⁶⁹) = 3` and `β(Z₅⁶⁹) = 3`. -/
theorem Z5_69_alpha_beta : alphaInv Z5_69 = 3 ∧ betaInv Z5_69 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 4 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_70 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 0, 3 => 1
  | 2, 0, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁰`. -/
noncomputable def Z5_70 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_70 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_70 (by decide)

@[simp] theorem Z5_70_prec_apply (x y : Fin 5 → ℂ) :
    Z5_70.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 0,
        x 0 * y 2 + 2 * (x 2 * y 0)] := by
  ext m; fin_cases m <;> simp [Z5_70, ofStruct_prec_apply, c5_70, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁷⁰) = 4` and `β(Z₅⁷⁰) = 4`. -/
theorem Z5_70_alpha_beta : alphaInv Z5_70 = 4 ∧ betaInv Z5_70 = 4 :=
  dim5_alpha_beta_four_1234 Z5_70 (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_71 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 3 => 2
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷¹`. -/
noncomputable def Z5_71 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_71 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_71 (by decide)

@[simp] theorem Z5_71_prec_apply (x y : Fin 5 → ℂ) :
    Z5_71.prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_71, ofStruct_prec_apply, c5_71, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷¹) = 3` and `β(Z₅⁷¹) = 3`. -/
theorem Z5_71_alpha_beta : alphaInv Z5_71 = 3 ∧ betaInv Z5_71 = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 3 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_72 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 0, 1 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => α
  | 1, 0, 3 => 2
  | 2, 0, 4 => 1
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅⁷²(α)`. -/
noncomputable def Z5_72 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c5_72 α) <| isZinbielOp_of_pivot1 (c5_72 α) 3
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun x m ↦ by fin_cases x <;> fin_cases m <;> exact ⟨rfl, rfl⟩)
    (fun i j m hi ↦ by fin_cases i <;> simp_all [c5_72])
    (fun k m hm ↦ by fin_cases m <;> simp_all [c5_72])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [c5_72])

@[simp] theorem Z5_72_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_72 α).prec x y =
      ![0, x 0 * y 0, 0, x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 2,
        α * (x 0 * y 2) + x 2 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_72, ofStruct_prec_apply, c5_72, Fin.sum_univ_five] <;> ring

/-- For every `α : ℂ`, `α(Z₅⁷²(α)) = 3` and `β(Z₅⁷²(α)) = 3`. -/
theorem Z5_72_alpha_beta (α : ℂ) : alphaInv (Z5_72 α) = 3 ∧ betaInv (Z5_72 α) = 3 :=
  dim5_alpha_beta_three_134 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq02 3 (by simp) (fun x hx0 ↦ by simp [hx0]))

private def c5_73 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷³`. -/
noncomputable def Z5_73 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_73 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_73 (by decide)

@[simp] theorem Z5_73_prec_apply (x y : Fin 5 → ℂ) :
    Z5_73.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_73, ofStruct_prec_apply, c5_73, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷³) = 4` and `β(Z₅⁷³) = 4`. -/
theorem Z5_73_alpha_beta : alphaInv Z5_73 = 4 ∧ betaInv Z5_73 = 4 :=
  dim5_alpha_beta_four_1234 Z5_73 (i := 0) (j := 0) (m := 3) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c5_74 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁴`. -/
noncomputable def Z5_74 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_74 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_74 (by decide)

@[simp] theorem Z5_74_prec_apply (x y : Fin 5 → ℂ) :
    Z5_74.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 1, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_74, ofStruct_prec_apply, c5_74, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷⁴) = 4` and `β(Z₅⁷⁴) = 4`. -/
theorem Z5_74_alpha_beta : alphaInv Z5_74 = 4 ∧ betaInv Z5_74 = 4 :=
  dim5_alpha_beta_four_1234 Z5_74 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

/-! ### Table 8: Algebras `Z₅⁷⁵`–`Z₅⁸²` -/

private def c5_75 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁵`. -/
noncomputable def Z5_75 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_75 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_75 (by decide)

@[simp] theorem Z5_75_prec_apply (x y : Fin 5 → ℂ) :
    Z5_75.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 1 * y 1, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_75, ofStruct_prec_apply, c5_75, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷⁵) = 3` and `β(Z₅⁷⁵) = 3`. -/
theorem Z5_75_alpha_beta : alphaInv Z5_75 = 3 ∧ betaInv Z5_75 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      fun _ he1 ↦ by simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_76 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁶`. -/
noncomputable def Z5_76 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_76 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_76 (by decide)

@[simp] theorem Z5_76_prec_apply (x y : Fin 5 → ℂ) :
    Z5_76.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0 + x 1 * y 1, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_76, ofStruct_prec_apply, c5_76, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷⁶) = 3` and `β(Z₅⁷⁶) = 3`. -/
theorem Z5_76_alpha_beta : alphaInv Z5_76 = 3 ∧ betaInv Z5_76 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      fun _ he1 ↦ by simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_77 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁷`. -/
noncomputable def Z5_77 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_77 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_77 (by decide)

@[simp] theorem Z5_77_prec_apply (x y : Fin 5 → ℂ) :
    Z5_77.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_77, ofStruct_prec_apply, c5_77, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷⁷) = 3` and `β(Z₅⁷⁷) = 3`. -/
theorem Z5_77_alpha_beta : alphaInv Z5_77 = 3 ∧ betaInv Z5_77 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      (not_single1_mem_of_ker134 (by simp) (by simp) S hab))

private def c5_78 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁸`. -/
noncomputable def Z5_78 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_78 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_78 (by decide)

@[simp] theorem Z5_78_prec_apply (x y : Fin 5 → ℂ) :
    Z5_78.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0 + x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_78, ofStruct_prec_apply, c5_78, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷⁸) = 3` and `β(Z₅⁷⁸) = 3`. -/
theorem Z5_78_alpha_beta : alphaInv Z5_78 = 3 ∧ betaInv Z5_78 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      (not_single1_mem_of_ker134 (by simp) (by simp) S hab))

private def c5_79 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁷⁹`. -/
noncomputable def Z5_79 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_79 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_79 (by decide)

@[simp] theorem Z5_79_prec_apply (x y : Fin 5 → ℂ) :
    Z5_79.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 1 + x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_79, ofStruct_prec_apply, c5_79, Fin.sum_univ_five]; ring

/-- `α(Z₅⁷⁹) = 3` and `β(Z₅⁷⁹) = 3`. -/
theorem Z5_79_alpha_beta : alphaInv Z5_79 = 3 ∧ betaInv Z5_79 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      (not_single1_mem_of_ker134 (by simp) (by simp) S hab))

private def c5_80 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | 1, 2, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁸⁰`. -/
noncomputable def Z5_80 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_80 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_80 (by decide)

@[simp] theorem Z5_80_prec_apply (x y : Fin 5 → ℂ) :
    Z5_80.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0 + x 1 * y 1 + x 1 * y 2, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_80, ofStruct_prec_apply, c5_80, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁸⁰) = 3` and `β(Z₅⁸⁰) = 3`. -/
theorem Z5_80_alpha_beta : alphaInv Z5_80 = 3 ∧ betaInv Z5_80 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      fun _ he1 ↦ by simpa using congrFun (hab _ he1 _ he1) 3)

private def c5_81 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁸¹`. -/
noncomputable def Z5_81 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_81 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_81 (by decide)

@[simp] theorem Z5_81_prec_apply (x y : Fin 5 → ℂ) :
    Z5_81.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 0, x 0 * y 2 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_81, ofStruct_prec_apply, c5_81, Fin.sum_univ_five]; ring

/-- `α(Z₅⁸¹) = 3` and `β(Z₅⁸¹) = 3`. -/
theorem Z5_81_alpha_beta : alphaInv Z5_81 = 3 ∧ betaInv Z5_81 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      fun _ he1 ↦ by simpa using congrFun (hab _ he1 _ he1) 4)

private def c5_82 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁸²`. -/
noncomputable def Z5_82 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c5_82 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c5_82 (by decide)

@[simp] theorem Z5_82_prec_apply (x y : Fin 5 → ℂ) :
    Z5_82.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 1, x 0 * y 2 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_82, ofStruct_prec_apply, c5_82, Fin.sum_univ_five]; ring

/-- `α(Z₅⁸²) = 3` and `β(Z₅⁸²) = 3`. -/
theorem Z5_82_alpha_beta : alphaInv Z5_82 = 3 ∧ betaInv Z5_82 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_skew01 4 (by simp) (by simp) S hab
      fun _ he1 ↦ by simpa using congrFun (hab _ he1 _ he1) 4)

end Papers.arxiv_2202_03214
