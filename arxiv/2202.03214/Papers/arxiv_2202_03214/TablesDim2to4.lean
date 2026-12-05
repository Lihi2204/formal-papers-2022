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

public import Papers.arxiv_2202_03214.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Table 1: Complex Non-Trivial Non-Split Zinbiel Algebras of Dimension Less Than Five

Formalization of all 21 non-trivial, non-split complex Zinbiel algebras of dimension $\le 4$ from
Table 1 of Ceballos–Towers (`arXiv:2202.03214`, `main.tex`:235–312): $Z_2^1$, $Z_3^1$–$Z_3^4$, and
$Z_4^1$–$Z_4^{16}$, together with exact values of the invariants $\alpha(Z)$ and $\beta(Z)$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.Z2_1`, `Z2_1_alpha_beta`
- `Papers.arxiv_2202_03214.Z3_1`–`Z3_4`, `Z3_1_alpha_beta`–`Z3_4_alpha_beta`,
  `Z3_3_one_alpha_ne_one`
- `Papers.arxiv_2202_03214.Z4_1`–`Z4_16`, `Z4_1_alpha_beta`–`Z4_16_alpha_beta`,
  `Z4_8_alpha_beta_eq_one`, `Z4_8_alpha_beta_ne_one`, `Z4_9_zero_alpha_ne_one`

## Formalization Notes

- For $Z_3^3(\alpha)$ (`main.tex`:248), Table 1 lists $\alpha(Z_3^3) = \beta(Z_3^3) = 1$ for
  $\alpha \neq 0$, overlooking that over $\mathbb{C}$ a root $r$ of $r^2 + r + \alpha = 0$ yields
  a 2-dimensional abelian ideal $\mathrm{span}\{r e_0 + e_1, e_2\}$. Thus
  $\alpha(Z_3^3(\alpha)) = \beta(Z_3^3(\alpha)) = 2$ for every $\alpha \in \mathbb{C}$.
- For $Z_4^9(\alpha)$ (`main.tex`:282–284), Table 1 lists $\alpha(Z_4^9) = \beta(Z_4^9) = 1$,
  overlooking the 2-dimensional abelian ideal $\mathrm{span}\{e_0 + i e_1, e_3\}$. The true
  invariants are $\alpha(Z_4^9(\alpha)) = \beta(Z_4^9(\alpha)) = 2$ for every
  $\alpha \in \mathbb{C}$.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### Common verification and dimension-bound helpers -/

section Helpers

private theorem isZinbielOp_structPrec_intCast {d : ℕ}
    (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k m : Fin d,
      ∑ p : Fin d, c i j p * c p k m = ∑ q : Fin d, c i q m * (c j k q + c k j q)) :
    IsZinbielOp (structPrec (fun i j m ↦ ((c i j m : ℚ) : ℂ))) :=
  isZinbielOp_structPrec_ratCast (fun i j m ↦ (c i j m : ℚ)) fun i j k m ↦ by
    have hcast := congrArg (Int.cast : ℤ → ℚ) (h i j k m)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_add] using hcast

private theorem isZinbielOp_of_graded {d : ℕ} (c : Fin d → Fin d → Fin d → ℂ) (r : ℕ)
    (hout : ∀ i j p : Fin d, p.1 < r → c i j p = 0)
    (hl : ∀ p k m : Fin d, r ≤ p.1 → c p k m = 0)
    (hr : ∀ i q m : Fin d, r ≤ q.1 → c i q m = 0) :
    IsZinbielOp (structPrec c) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hL : ∀ p : Fin d, c i j p * c p k m = 0 := fun p ↦ by
    rcases lt_or_ge p.1 r with hp | hp
    · rw [hout i j p hp, zero_mul]
    · rw [hl p k m hp, mul_zero]
  have hR : ∀ q : Fin d, c i q m * (c j k q + c k j q) = 0 := fun q ↦ by
    rcases lt_or_ge q.1 r with hq | hq
    · rw [hout j k q hq, hout k j q hq, add_zero, mul_zero]
    · rw [hr i q m hq, zero_mul]
  simp [Finset.sum_eq_zero (fun p _ ↦ hL p), Finset.sum_eq_zero (fun q _ ↦ hR q)]

private theorem finrank_coord_span {k d : ℕ} (idx : Fin k → Fin d) (hstrict : StrictMono idx) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun a : Fin k ↦ (Pi.single (idx a) 1 : Fin d → ℂ))) = k :=
  finrank_span_range_eq_of_tri (fun a ↦ (Pi.single (idx a) 1 : Fin d → ℂ)) idx
    (fun a ↦ by simp)
    (fun a b hab ↦ Pi.single_eq_of_ne (hstrict.injective.ne (ne_of_lt hab)) 1)

private theorem mem_coord_span {k d : ℕ} (idx : Fin k → Fin d) (w : Fin d → ℂ)
    (h : ∀ m : Fin d, w m ≠ 0 → ∃ a : Fin k, idx a = m) :
    w ∈ Submodule.span ℂ (Set.range fun a : Fin k ↦ (Pi.single (idx a) 1 : Fin d → ℂ)) := by
  let S := Submodule.span ℂ (Set.range fun a : Fin k ↦ (Pi.single (idx a) 1 : Fin d → ℂ))
  have hw : w = ∑ m : Fin d, w m • (Pi.single m 1 : Fin d → ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine Submodule.sum_mem S fun m _ ↦ ?_
  by_cases hm : w m = 0
  · rw [hm, zero_smul]
    exact S.zero_mem
  · obtain ⟨a, rfl⟩ := h m hm
    exact S.smul_mem (w (idx a)) (Submodule.subset_span ⟨a, rfl⟩)

private theorem alpha_beta_eq_sub_one {d : ℕ} (Z : ZinbielAlgebra ℂ (Fin d → ℂ))
    {i j m : Fin d} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    {k : ℕ} {v : Fin k → (Fin d → ℂ)} (hk : k = d - 1)
    (hid : IsIdeal Z (Submodule.span ℂ (Set.range v)))
    (hab : IsAbelian Z (Submodule.span ℂ (Set.range v)))
    (hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = k) :
    alphaInv Z = d - 1 ∧ betaInv Z = d - 1 := by
  have hnot : ∃ x y : Fin d → ℂ, Z.prec x y ≠ 0 :=
    ⟨Pi.single i 1, Pi.single j 1, fun h ↦ hne (by simp [h])⟩
  have hlt := alphaInv_lt_finrank_of_not_abelian hnot
  have hfin : Module.finrank ℂ (Fin d → ℂ) = d := Module.finrank_fin_fun ℂ
  have hlo : d - 1 ≤ betaInv Z := hk ▸ hdim ▸ finrank_le_betaInv hid hab
  have hle : betaInv Z ≤ alphaInv Z := betaInv_le_alphaInv Z
  omega

private theorem alpha_beta_eq_two {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    {v : Fin 2 → (Fin 4 → ℂ)}
    (hid : IsIdeal Z (Submodule.span ℂ (Set.range v)))
    (hab : IsAbelian Z (Submodule.span ℂ (Set.range v)))
    (hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = 2)
    (hup : ∀ S : Submodule ℂ (Fin 4 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 2) :
    alphaInv Z = 2 ∧ betaInv Z = 2 := by
  have hlo : 2 ≤ betaInv Z := hdim ▸ finrank_le_betaInv hid hab
  have hle : betaInv Z ≤ alphaInv Z := betaInv_le_alphaInv Z
  have hi : alphaInv Z ≤ 2 :=
    alphaInv_le_iff.mpr fun S _ habS ↦ hup S (isAbelian_iff.mp habS)
  omega

private theorem dim3_alpha_beta_two (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    {i j m : Fin 3} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    (h0 : ∀ x y : Fin 3 → ℂ, Z.prec x y 0 = 0)
    (hab : ∀ a b : Fin 2, Z.prec (Pi.single (![1, 2] a) 1) (Pi.single (![1, 2] b) 1) = 0) :
    alphaInv Z = 2 ∧ betaInv Z = 2 :=
  alpha_beta_eq_sub_one Z hne rfl
    (isIdeal_iff.mpr fun x _ y ↦
      ⟨mem_coord_span ![1, 2] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h0 x y)).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩,
        mem_coord_span ![1, 2] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h0 y x)).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span ![1, 2] (by decide))

private theorem dim4_alpha_beta_three_123 (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    {i j m : Fin 4} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    (h0 : ∀ x y : Fin 4 → ℂ, Z.prec x y 0 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![1, 2, 3] a) 1) (Pi.single (![1, 2, 3] b) 1) = 0) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_sub_one Z hne rfl
    (isIdeal_iff.mpr fun x _ y ↦
      ⟨mem_coord_span ![1, 2, 3] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h0 x y)).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩,
        mem_coord_span ![1, 2, 3] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h0 y x)).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span ![1, 2, 3] (by decide))

private theorem dim4_alpha_beta_three_023 (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    {i j m : Fin 4} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    (h1 : ∀ x y : Fin 4 → ℂ, Z.prec x y 1 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![0, 2, 3] a) 1) (Pi.single (![0, 2, 3] b) 1) = 0) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_sub_one Z hne rfl
    (isIdeal_iff.mpr fun x _ y ↦
      ⟨mem_coord_span ![0, 2, 3] _ fun p hp ↦ by
          fin_cases p
          · exact ⟨0, rfl⟩
          · exact (hp (h1 x y)).elim
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩,
        mem_coord_span ![0, 2, 3] _ fun p hp ↦ by
          fin_cases p
          · exact ⟨0, rfl⟩
          · exact (hp (h1 y x)).elim
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span ![0, 2, 3] (by decide))

private theorem dim4_alpha_beta_two_23 {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (h01 : ∀ x y : Fin 4 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0)
    (hab : ∀ a b : Fin 2, Z.prec (Pi.single (![2, 3] a) 1) (Pi.single (![2, 3] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 4 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 2) :
    alphaInv Z = 2 ∧ betaInv Z = 2 :=
  alpha_beta_eq_two
    (isIdeal_iff.mpr fun x _ y ↦
      ⟨mem_coord_span ![2, 3] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h01 x y).1).elim
          · exact (hp (h01 x y).2).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩,
        mem_coord_span ![2, 3] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h01 y x).1).elim
          · exact (hp (h01 y x).2).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span ![2, 3] (by decide))
    hup

private theorem dim4_alpha_beta_two_13 {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (h02 : ∀ x y : Fin 4 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 2 = 0)
    (hab : ∀ a b : Fin 2, Z.prec (Pi.single (![1, 3] a) 1) (Pi.single (![1, 3] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 4 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 2) :
    alphaInv Z = 2 ∧ betaInv Z = 2 :=
  alpha_beta_eq_two
    (isIdeal_iff.mpr fun x _ y ↦
      ⟨mem_coord_span ![1, 3] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h02 x y).1).elim
          · exact ⟨0, rfl⟩
          · exact (hp (h02 x y).2).elim
          · exact ⟨1, rfl⟩,
        mem_coord_span ![1, 3] _ fun p hp ↦ by
          fin_cases p
          · exact (hp (h02 y x).1).elim
          · exact ⟨0, rfl⟩
          · exact (hp (h02 y x).2).elim
          · exact ⟨1, rfl⟩⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span ![1, 3] (by decide))
    hup

private theorem finrank_le_two_of_proj_inj (S : Submodule ℂ (Fin 4 → ℂ)) (a b : Fin 4)
    (hinj : ∀ x ∈ S, x a = 0 → x b = 0 → x = 0) :
    Module.finrank ℂ S ≤ 2 := by
  let f : S →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x ↦ ![x.1 a, x.1 b]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext1
    exact hinj x.1 x.2 (congrFun hx 0) (congrFun hx 1)
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  simpa using hle

private theorem exists_nonzero_mem_ker_two {S : Submodule ℂ (Fin 4 → ℂ)}
    (hS : 3 ≤ Module.finrank ℂ S) (a b : Fin 4) :
    ∃ u ∈ S, u ≠ 0 ∧ u a = 0 ∧ u b = 0 := by
  let L : S →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x ↦ ![x.1 a, x.1 b]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro h
    have hrk := L.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero] at hrk
    have hr : Module.finrank ℂ (LinearMap.range L) ≤ 2 := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨u, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨u.1, u.2, fun hz ↦ hu0.2 (Subtype.ext hz), ?_, ?_⟩
  · simpa [L] using congrFun (LinearMap.mem_ker.mp hu0.1) 0
  · simpa [L] using congrFun (LinearMap.mem_ker.mp hu0.1) 1

private theorem finrank_le_two_of_ker_pivots {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (S : Submodule ℂ (Fin 4 → ℂ)) (_hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0)
    (c q : Fin 4) (hcq : (c = 2 ∧ q = 1) ∨ (c = 1 ∧ q = 2))
    (hquad : ∀ w ∈ S, w 0 = 0 → w q = 0)
    (hlin : Pi.single c (1 : ℂ) ∈ S → ∀ w ∈ S, w 0 = 0) :
    Module.finrank ℂ S ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ Module.finrank ℂ S := by omega
  obtain ⟨u, hu, hune, hu0, hu3⟩ := exists_nonzero_mem_ker_two h3 0 3
  have huq : u q = 0 := hquad u hu hu0
  have huc : u c ≠ 0 := by
    intro hc
    apply hune
    ext i
    rcases hcq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> assumption
  have hec : Pi.single c (1 : ℂ) ∈ S := by
    have heq : Pi.single c (1 : ℂ) = (u c)⁻¹ • u := by
      ext i
      rcases hcq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;>
        simp [hu0, huq, hu3, inv_mul_cancel₀ huc]
    rw [heq]
    exact S.smul_mem _ hu
  have hle : Module.finrank ℂ S ≤ 2 :=
    finrank_le_two_of_proj_inj S c 3 fun w hw hwc hw3 ↦ by
      have hw0 : w 0 = 0 := hlin hec w hw
      have hwq : w q = 0 := hquad w hw hw0
      ext i
      rcases hcq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> assumption
  omega

private theorem vec3_two_mem_span {S : Submodule ℂ (Fin 3 → ℂ)}
    (h2 : Pi.single (2 : Fin 3) (1 : ℂ) ∈ S) (a : ℂ) :
    ![0, 0, a] ∈ S := by
  have heq : (![0, 0, a] : Fin 3 → ℂ) = a • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]
  exact S.smul_mem a h2

private theorem vec4_three_mem_span {S : Submodule ℂ (Fin 4 → ℂ)}
    (h3 : Pi.single (3 : Fin 4) (1 : ℂ) ∈ S) (a : ℂ) :
    ![0, 0, 0, a] ∈ S := by
  have heq : (![0, 0, 0, a] : Fin 4 → ℂ) = a • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]
  exact S.smul_mem a h3

private theorem vec4_two_three_mem_span {S : Submodule ℂ (Fin 4 → ℂ)}
    (h2 : Pi.single (2 : Fin 4) (1 : ℂ) ∈ S) (h3 : Pi.single (3 : Fin 4) (1 : ℂ) ∈ S)
    (a b : ℂ) : ![0, 0, a, b] ∈ S := by
  have heq : (![0, 0, a, b] : Fin 4 → ℂ) = a • Pi.single 2 1 + b • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]
  exact S.add_mem (S.smul_mem a h2) (S.smul_mem b h3)

private theorem isIdeal_of_prec_mem {d : ℕ} {Z : ZinbielAlgebra ℂ (Fin d → ℂ)}
    {I : Submodule ℂ (Fin d → ℂ)} (h : ∀ x y : Fin d → ℂ, Z.prec x y ∈ I) :
    IsIdeal Z I :=
  isIdeal_iff.mpr fun x _ y ↦ ⟨h x y, h y x⟩

end Helpers

/-! ### Dimension 2 -/

section Dim2

private def c2_1 : Fin 2 → Fin 2 → Fin 2 → ℤ
  | 0, 0, 1 => 1
  | _, _, _ => 0

/-- The 2-dimensional complex non-trivial non-split Zinbiel algebra `Z₂¹`. -/
noncomputable def Z2_1 : ZinbielAlgebra ℂ (Fin 2 → ℂ) :=
  ofStruct (fun i j m ↦ ((c2_1 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c2_1 (by decide)

@[simp] theorem Z2_1_prec_apply (x y : Fin 2 → ℂ) :
    Z2_1.prec x y = ![0, x 0 * y 0] := by
  ext m; fin_cases m <;> simp [Z2_1, ofStruct_prec_apply, c2_1, Fin.sum_univ_two]

/-- `α(Z₂¹) = 1` and `β(Z₂¹) = 1`. -/
theorem Z2_1_alpha_beta : alphaInv Z2_1 = 1 ∧ betaInv Z2_1 = 1 :=
  alpha_beta_eq_sub_one Z2_1 (i := 0) (j := 0) (m := 1) (by simp) rfl
    (isIdeal_iff.mpr fun x _ y ↦
      ⟨mem_coord_span ![1] _ fun p hp ↦ by
          fin_cases p
          · simp at hp
          · exact ⟨0, rfl⟩,
        mem_coord_span ![1] _ fun p hp ↦ by
          fin_cases p
          · simp at hp
          · exact ⟨0, rfl⟩⟩)
    ((isAbelian_span_range_iff _).mpr fun a b ↦ by fin_cases a; fin_cases b; simp)
    (finrank_coord_span ![1] (by decide))

end Dim2

/-! ### Dimension 3 -/

section Dim3

private def c3_1 : Fin 3 → Fin 3 → Fin 3 → ℚ
  | 0, 0, 1 => 1
  | 0, 1, 2 => 1 / 2
  | 1, 0, 2 => 1
  | _, _, _ => 0

/-- The 3-dimensional complex Zinbiel algebra `Z₃¹`. -/
noncomputable def Z3_1 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  ofStruct (fun i j m ↦ (c3_1 i j m : ℂ)) <|
    isZinbielOp_structPrec_ratCast c3_1
      (by
        intro i j k m
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
          simp [c3_1, Fin.sum_univ_three]
        norm_num)

@[simp] theorem Z3_1_prec_apply (x y : Fin 3 → ℂ) :
    Z3_1.prec x y = ![0, x 0 * y 0, (1 / 2 : ℂ) * (x 0 * y 1) + x 1 * y 0] := by
  ext m; fin_cases m <;> simp [Z3_1, ofStruct_prec_apply, c3_1, Fin.sum_univ_three]; ring

/-- `α(Z₃¹) = 2` and `β(Z₃¹) = 2`. -/
theorem Z3_1_alpha_beta : alphaInv Z3_1 = 2 ∧ betaInv Z3_1 = 2 :=
  dim3_alpha_beta_two Z3_1 (i := 0) (j := 0) (m := 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c3_2 : Fin 3 → Fin 3 → Fin 3 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 3-dimensional complex Zinbiel algebra `Z₃²`. -/
noncomputable def Z3_2 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  ofStruct (fun i j m ↦ ((c3_2 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c3_2 (by decide)

@[simp] theorem Z3_2_prec_apply (x y : Fin 3 → ℂ) :
    Z3_2.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0] := by
  ext m; fin_cases m <;> simp [Z3_2, ofStruct_prec_apply, c3_2, Fin.sum_univ_three]; ring

/-- `α(Z₃²) = 2` and `β(Z₃²) = 2`. -/
theorem Z3_2_alpha_beta : alphaInv Z3_2 = 2 ∧ betaInv Z3_2 = 2 :=
  dim3_alpha_beta_two Z3_2 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c3_3 (α : ℂ) : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 0, 0, 2 => 1
  | 0, 1, 2 => 1
  | 1, 1, 2 => α
  | _, _, _ => 0

/-- The parametric 3-dimensional complex Zinbiel algebra `Z₃³(α)`. -/
def Z3_3 (α : ℂ) : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  ofStruct (c3_3 α) <| isZinbielOp_of_graded (c3_3 α) 2
    (fun i j p hp ↦ by fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [c3_3])
    (fun p k m hp ↦ by fin_cases p <;> fin_cases k <;> fin_cases m <;> simp_all [c3_3])
    (fun i q m hq ↦ by fin_cases i <;> fin_cases q <;> fin_cases m <;> simp_all [c3_3])

@[simp] theorem Z3_3_prec_apply (α : ℂ) (x y : Fin 3 → ℂ) :
    (Z3_3 α).prec x y = ![0, 0, x 0 * y 0 + x 0 * y 1 + α * (x 1 * y 1)] := by
  ext m; fin_cases m <;> simp [Z3_3, ofStruct_prec_apply, c3_3, Fin.sum_univ_three]; ring

/-- Over `ℂ`, `α(Z₃³(α)) = 2` and `β(Z₃³(α)) = 2` for every `α : ℂ`. -/
theorem Z3_3_alpha_beta (α : ℂ) : alphaInv (Z3_3 α) = 2 ∧ betaInv (Z3_3 α) = 2 := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C α
  have hdeg : P.degree ≠ 0 := by
    have h2 : P.degree = 2 := by
      dsimp [P]
      compute_degree!
    rw [h2]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  have hr_eq : r * r + r + α = 0 := by
    simpa [P, sq] using hr
  let v : Fin 2 → (Fin 3 → ℂ) := ![r • Pi.single 0 1 + Pi.single 1 1, Pi.single 2 1]
  have hv1 : Pi.single (2 : Fin 3) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  refine alpha_beta_eq_sub_one (Z3_3 α) (i := 0) (j := 0) (m := 2)
    (by simp) rfl
    (isIdeal_of_prec_mem fun x y ↦ by rw [Z3_3_prec_apply]; exact vec3_two_mem_span hv1 _)
    ((isAbelian_span_range_iff v).mpr fun a b ↦ by
      fin_cases a <;> fin_cases b
      · ext m; fin_cases m
        · simp [v]
        · simp [v]
        · simp [v]
          linear_combination hr_eq
      · simp [v]
      · simp [v]
      · simp [v])
    (finrank_span_range_eq_of_tri v ![1, 2]
      (fun a ↦ by fin_cases a <;> simp [v])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [v]))

/-- At `α = 1`, `Z₃³(1)` has `α(Z₃³(1)) ≠ 1` and `β(Z₃³(1)) ≠ 1`. -/
theorem Z3_3_one_alpha_ne_one : alphaInv (Z3_3 1) ≠ 1 ∧ betaInv (Z3_3 1) ≠ 1 := by
  obtain ⟨hα, hβ⟩ := Z3_3_alpha_beta 1
  omega

private def c3_4 : Fin 3 → Fin 3 → Fin 3 → ℤ
  | 0, 0, 2 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => 1
  | _, _, _ => 0

/-- The 3-dimensional complex Zinbiel algebra `Z₃⁴`. -/
noncomputable def Z3_4 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  ofStruct (fun i j m ↦ ((c3_4 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c3_4 (by decide)

@[simp] theorem Z3_4_prec_apply (x y : Fin 3 → ℂ) :
    Z3_4.prec x y = ![0, 0, x 0 * y 0 + x 0 * y 1 + x 1 * y 0] := by
  ext m; fin_cases m <;> simp [Z3_4, ofStruct_prec_apply, c3_4, Fin.sum_univ_three]

/-- `α(Z₃⁴) = 2` and `β(Z₃⁴) = 2`. -/
theorem Z3_4_alpha_beta : alphaInv Z3_4 = 2 ∧ betaInv Z3_4 = 2 :=
  dim3_alpha_beta_two Z3_4 (i := 0) (j := 0) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

end Dim3

/-! ### Dimension 4 -/

section Dim4

private def c4_1 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 1 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => 2
  | 0, 2, 3 => 1
  | 1, 1, 3 => 3
  | 2, 0, 3 => 3
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹`. -/
noncomputable def Z4_1 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_1 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_1
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_1_prec_apply (x y : Fin 4 → ℂ) :
    Z4_1.prec x y =
      ![0, x 0 * y 0, x 0 * y 1 + 2 * (x 1 * y 0),
        x 0 * y 2 + 3 * (x 1 * y 1) + 3 * (x 2 * y 0)] := by
  ext m; fin_cases m <;> simp [Z4_1, ofStruct_prec_apply, c4_1, Fin.sum_univ_four] <;> ring

/-- `α(Z₄¹) = 2` and `β(Z₄¹) = 2`. -/
theorem Z4_1_alpha_beta : alphaInv Z4_1 = 2 ∧ betaInv Z4_1 = 2 := by
  let v : Fin 2 → (Fin 4 → ℂ) := fun a ↦ Pi.single (![2, 3] a) 1
  have hv1 : Pi.single (3 : Fin 4) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  refine alpha_beta_eq_two
    ((isIdeal_span_range_iff v (fun j : Fin 4 ↦ Pi.single j 1)
      (span_range_piSingle_eq_top ℂ 4)).mpr fun i j ↦ by
      refine ⟨?_, ?_⟩
      · rw [Z4_1_prec_apply]
        have h0 : v i 0 = 0 := by fin_cases i <;> simp [v]
        have h1 : v i 1 = 0 := by fin_cases i <;> simp [v]
        simp only [h0, h1, zero_mul, mul_zero, add_zero]
        exact vec4_three_mem_span hv1 _
      · rw [Z4_1_prec_apply]
        have h0 : v i 0 = 0 := by fin_cases i <;> simp [v]
        have h1 : v i 1 = 0 := by fin_cases i <;> simp [v]
        simp only [h0, h1, mul_zero, add_zero]
        exact vec4_three_mem_span hv1 _)
    ((isAbelian_span_range_iff v).mpr fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [v])
    (finrank_coord_span ![2, 3] (by decide))
    (fun S hab ↦ finrank_le_two_of_proj_inj S 2 3 fun x hx hx2 hx3 ↦ by
      have hxx := hab x hx x hx
      rw [Z4_1_prec_apply] at hxx
      have h0 : x 0 = 0 := mul_self_eq_zero.mp (congrFun hxx 1)
      have h1_mul : 3 * (x 1 * x 1) = 0 := by
        have := congrFun hxx 3
        simpa [h0] using this
      have h1 : x 1 = 0 :=
        mul_self_eq_zero.mp ((mul_eq_zero.mp h1_mul).resolve_left (by norm_num))
      ext i; fin_cases i <;> assumption)

private def c4_2 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 2, 0, 3 => 2
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄²`. -/
noncomputable def Z4_2 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_2 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_2
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_2_prec_apply (x y : Fin 4 → ℂ) :
    Z4_2.prec x y = ![0, 0, x 0 * y 0, x 0 * y 1 + x 0 * y 2 + 2 * (x 2 * y 0)] := by
  ext m; fin_cases m <;> simp [Z4_2, ofStruct_prec_apply, c4_2, Fin.sum_univ_four]; ring

/-- `α(Z₄²) = 3` and `β(Z₄²) = 3`. -/
theorem Z4_2_alpha_beta : alphaInv Z4_2 = 3 ∧ betaInv Z4_2 = 3 :=
  dim4_alpha_beta_three_123 Z4_2 (i := 0) (j := 0) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c4_3 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 2 => 1
  | 0, 2, 3 => 1
  | 1, 1, 3 => 1
  | 2, 0, 3 => 2
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄³`. -/
noncomputable def Z4_3 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_3 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_3
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_3_prec_apply (x y : Fin 4 → ℂ) :
    Z4_3.prec x y = ![0, 0, x 0 * y 0, x 0 * y 2 + x 1 * y 1 + 2 * (x 2 * y 0)] := by
  ext m; fin_cases m <;> simp [Z4_3, ofStruct_prec_apply, c4_3, Fin.sum_univ_four]; ring

/-- `α(Z₄³) = 2` and `β(Z₄³) = 2`. -/
theorem Z4_3_alpha_beta : alphaInv Z4_3 = 2 ∧ betaInv Z4_3 = 2 :=
  dim4_alpha_beta_two_23 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_two_of_proj_inj S 2 3 fun x hx hx2 hx3 ↦ by
      have hxx := hab x hx x hx
      rw [Z4_3_prec_apply] at hxx
      have h0 : x 0 = 0 := mul_self_eq_zero.mp (congrFun hxx 2)
      have h1 : x 1 = 0 := by
        have := congrFun hxx 3
        simpa [h0] using this
      ext i; fin_cases i <;> assumption)

private def c4_4 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 3 => 1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄⁴`. -/
noncomputable def Z4_4 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_4 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_4
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_4_prec_apply (x y : Fin 4 → ℂ) :
    Z4_4.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2] := by
  ext m; fin_cases m <;> simp [Z4_4, ofStruct_prec_apply, c4_4, Fin.sum_univ_four]; ring

/-- `α(Z₄⁴) = 3` and `β(Z₄⁴) = 3`. -/
theorem Z4_4_alpha_beta : alphaInv Z4_4 = 3 ∧ betaInv Z4_4 = 3 :=
  dim4_alpha_beta_three_123 Z4_4 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c4_5 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 3 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄⁵`. -/
noncomputable def Z4_5 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_5 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_5
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_5_prec_apply (x y : Fin 4 → ℂ) :
    Z4_5.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z4_5, ofStruct_prec_apply, c4_5, Fin.sum_univ_four]; ring

/-- `α(Z₄⁵) = 2` and `β(Z₄⁵) = 2`. -/
theorem Z4_5_alpha_beta : alphaInv Z4_5 = 2 ∧ betaInv Z4_5 = 2 :=
  dim4_alpha_beta_two_23 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ by
      by_cases h0 : ∀ x ∈ S, x 0 = 0
      · refine finrank_le_two_of_proj_inj S 2 3 fun x hx hx2 hx3 ↦ ?_
        have hx0 := h0 x hx
        have hx1 : x 1 = 0 := by
          have := congrFun (hab x hx x hx) 3
          simpa [hx0] using this
        ext i; fin_cases i <;> assumption
      · push Not at h0
        obtain ⟨x, hx, hx0⟩ := h0
        refine finrank_le_two_of_proj_inj S 0 3 fun y hy hy0 hy3 ↦ ?_
        have hy1 : y 1 = 0 := by
          have := congrFun (hab y hy y hy) 3
          simpa [hy0] using this
        have hxy : x 0 * y 2 = 0 := by
          have := congrFun (hab x hx y hy) 3
          simpa [hy1] using this
        have hy2 : y 2 = 0 := (mul_eq_zero.mp hxy).resolve_left hx0
        ext i; fin_cases i <;> assumption)

private def c4_6 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 1, 2 => -2
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄⁶`. -/
noncomputable def Z4_6 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_6 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_6
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_6_prec_apply (x y : Fin 4 → ℂ) :
    Z4_6.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0 - 2 * (x 1 * y 1), x 0 * y 0 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z4_6, ofStruct_prec_apply, c4_6, Fin.sum_univ_four]; ring

/-- `α(Z₄⁶) = 2` and `β(Z₄⁶) = 2`. -/
theorem Z4_6_alpha_beta : alphaInv Z4_6 = 2 ∧ betaInv Z4_6 = 2 :=
  dim4_alpha_beta_two_23 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_two_of_proj_inj S 2 3 fun x hx hx2 hx3 ↦ by
      have hxx := hab x hx x hx
      rw [Z4_6_prec_apply] at hxx
      have h1_mul : -2 * (x 1 * x 1) = 0 := by
        have h2 := congrFun hxx 2
        change x 0 * x 1 - x 1 * x 0 - 2 * (x 1 * x 1) = 0 at h2
        linear_combination h2
      have h1 : x 1 = 0 :=
        mul_self_eq_zero.mp ((mul_eq_zero.mp h1_mul).resolve_left (by norm_num))
      have h0 : x 0 = 0 := by
        have := congrFun hxx 3
        simpa [h1] using this
      ext i; fin_cases i <;> assumption)

private def c4_7 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 3 => 1
  | 1, 1, 2 => -1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄⁷`. -/
noncomputable def Z4_7 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_7 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_7
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_7_prec_apply (x y : Fin 4 → ℂ) :
    Z4_7.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 1, x 1 * y 0] := by
  ext m; fin_cases m <;> simp [Z4_7, ofStruct_prec_apply, c4_7, Fin.sum_univ_four]; ring

/-- `α(Z₄⁷) = 3` and `β(Z₄⁷) = 3`. -/
theorem Z4_7_alpha_beta : alphaInv Z4_7 = 3 ∧ betaInv Z4_7 = 3 :=
  dim4_alpha_beta_three_023 Z4_7 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c4_8 (α : ℂ) : Fin 4 → Fin 4 → Fin 4 → ℂ
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 1, 0, 2 => -α
  | 1, 1, 3 => -1
  | _, _, _ => 0

/-- The parametric 4-dimensional complex Zinbiel algebra `Z₄⁸(α)`. -/
def Z4_8 (α : ℂ) : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (c4_8 α) <| isZinbielOp_of_graded (c4_8 α) 2
    (fun i j p hp ↦ by fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [c4_8])
    (fun p k m hp ↦ by fin_cases p <;> fin_cases k <;> fin_cases m <;> simp_all [c4_8])
    (fun i q m hq ↦ by fin_cases i <;> fin_cases q <;> fin_cases m <;> simp_all [c4_8])

@[simp] theorem Z4_8_prec_apply (α : ℂ) (x y : Fin 4 → ℂ) :
    (Z4_8 α).prec x y = ![0, 0, x 0 * y 0 - α * (x 1 * y 0), x 0 * y 1 - x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z4_8, ofStruct_prec_apply, c4_8, Fin.sum_univ_four] <;> ring

/-- `α(Z₄⁸(1)) = 3` and `β(Z₄⁸(1)) = 3`. -/
theorem Z4_8_alpha_beta_eq_one : alphaInv (Z4_8 1) = 3 ∧ betaInv (Z4_8 1) = 3 := by
  let v : Fin 3 → (Fin 4 → ℂ) :=
    ![Pi.single 0 1 + Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]
  have hv1 : Pi.single (2 : Fin 4) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hv2 : Pi.single (3 : Fin 4) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨2, rfl⟩
  refine alpha_beta_eq_sub_one (Z4_8 1) (i := 0) (j := 0) (m := 2)
    (by simp) rfl
    (isIdeal_of_prec_mem fun x y ↦ by
      rw [Z4_8_prec_apply]; exact vec4_two_three_mem_span hv1 hv2 _ _)
    ((isAbelian_span_range_iff v).mpr fun a b ↦ by
      fin_cases a <;> fin_cases b <;> ext m <;> fin_cases m <;> simp [v])
    (finrank_span_range_eq_of_tri v ![0, 2, 3]
      (fun a ↦ by fin_cases a <;> simp [v])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [v]))

/-- For `α ≠ 1`, `α(Z₄⁸(α)) = 2` and `β(Z₄⁸(α)) = 2`. -/
theorem Z4_8_alpha_beta_ne_one {α : ℂ} (hα : α ≠ 1) :
    alphaInv (Z4_8 α) = 2 ∧ betaInv (Z4_8 α) = 2 :=
  dim4_alpha_beta_two_23 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_two_of_proj_inj S 2 3 fun x hx hx2 hx3 ↦ by
      have hxx := hab x hx x hx
      rw [Z4_8_prec_apply] at hxx
      have h2 : (x 0 - α * x 1) * x 0 = 0 := by
        have h2' := congrFun hxx 2
        change x 0 * x 0 - α * (x 1 * x 0) = 0 at h2'
        linear_combination h2'
      have h3 : (x 0 - x 1) * x 1 = 0 := by
        have h3' := congrFun hxx 3
        change x 0 * x 1 - x 1 * x 1 = 0 at h3'
        linear_combination h3'
      have h01 : x 0 = 0 ∧ x 1 = 0 := by
        rcases mul_eq_zero.mp h2 with h2a | h0
        · rcases mul_eq_zero.mp h3 with h3a | h1
          · have : (1 - α) * x 1 = 0 := by linear_combination h2a - h3a
            have hx1 : x 1 = 0 := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hα.symm)
            exact ⟨by linear_combination h3a + hx1, hx1⟩
          · exact ⟨by linear_combination h2a + α * h1, h1⟩
        · simp only [h0, zero_sub, neg_mul, neg_eq_zero, mul_self_eq_zero] at h3
          exact ⟨h0, h3⟩
      ext i; fin_cases i <;> simp [h01.1, h01.2, hx2, hx3])

private def c4_9 (α : ℂ) : Fin 4 → Fin 4 → Fin 4 → ℂ
  | 0, 0, 3 => 1
  | 0, 1, 3 => α
  | 1, 0, 3 => -α
  | 1, 1, 3 => 1
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The parametric 4-dimensional complex Zinbiel algebra `Z₄⁹(α)`. -/
def Z4_9 (α : ℂ) : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (c4_9 α) <| isZinbielOp_of_graded (c4_9 α) 3
    (fun i j p hp ↦ by fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [c4_9])
    (fun p k m hp ↦ by fin_cases p <;> fin_cases k <;> fin_cases m <;> simp_all [c4_9])
    (fun i q m hq ↦ by fin_cases i <;> fin_cases q <;> fin_cases m <;> simp_all [c4_9])

@[simp] theorem Z4_9_prec_apply (α : ℂ) (x y : Fin 4 → ℂ) :
    (Z4_9 α).prec x y =
      ![0, 0, 0, x 0 * y 0 + α * (x 0 * y 1) - α * (x 1 * y 0) + x 1 * y 1 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z4_9, ofStruct_prec_apply, c4_9, Fin.sum_univ_four]; ring

/-- Over `ℂ`, `α(Z₄⁹(α)) = 2` and `β(Z₄⁹(α)) = 2` for every `α : ℂ`. -/
theorem Z4_9_alpha_beta (α : ℂ) : alphaInv (Z4_9 α) = 2 ∧ betaInv (Z4_9 α) = 2 := by
  let v : Fin 2 → (Fin 4 → ℂ) := ![Pi.single 0 1 + Complex.I • Pi.single 1 1, Pi.single 3 1]
  have hv1 : Pi.single (3 : Fin 4) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  refine alpha_beta_eq_two
    (isIdeal_of_prec_mem fun x y ↦ by rw [Z4_9_prec_apply]; exact vec4_three_mem_span hv1 _)
    ((isAbelian_span_range_iff v).mpr fun a b ↦ by
      fin_cases a <;> fin_cases b
      · ext m; fin_cases m
        · simp [v]
        · simp [v]
        · simp [v]
        · simp [v]
          linear_combination Complex.I_sq
      · simp [v]
      · simp [v]
      · simp [v])
    (finrank_span_range_eq_of_tri v ![0, 3]
      (fun a ↦ by fin_cases a <;> simp [v])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [v]))
    (fun S hab ↦ by
      by_contra hgt
      have h3 : 3 ≤ Module.finrank ℂ S := by omega
      have hdot : ∀ x ∈ S, ∀ y ∈ S, x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 := by
        intro x hx y hy
        have h1 := congrFun (hab x hx y hy) 3
        have h2 := congrFun (hab y hy x hx) 3
        rw [Z4_9_prec_apply] at h1 h2
        change x 0 * y 0 + α * (x 0 * y 1) - α * (x 1 * y 0) + x 1 * y 1 + x 2 * y 2 = 0 at h1
        change y 0 * x 0 + α * (y 0 * x 1) - α * (y 1 * x 0) + y 1 * x 1 + y 2 * x 2 = 0 at h2
        have hsum : 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) = 0 := by
          linear_combination h1 + h2
        exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
      obtain ⟨u, hu, hune, hu2, hu3⟩ := exists_nonzero_mem_ker_two h3 2 3
      have huu := hdot u hu u hu
      have hu01_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hune (by ext i; fin_cases i <;> simp [h0.1, h0.2, hu2, hu3])
      have hu0 : u 0 ≠ 0 := by
        rcases hu01_ne with h0 | h1
        · exact h0
        · intro h0
          have : u 1 = 0 := by simpa [h0, hu2] using huu
          exact h1 this
      have hle : Module.finrank ℂ S ≤ 2 :=
        finrank_le_two_of_proj_inj S 0 3 fun w hw hw0 hw3 ↦ by
          have hwu := hdot u hu w hw
          have hww := hdot w hw w hw
          have huw1 : u 1 * w 1 = 0 := by
            simpa [hw0, hu2] using hwu
          have hu1_ne : u 1 ≠ 0 := by
            intro h1
            have : u 0 = 0 := by simpa [h1, hu2] using huu
            exact hu0 this
          have hw1 : w 1 = 0 := (mul_eq_zero.mp huw1).resolve_left hu1_ne
          have hw2 : w 2 = 0 := by
            simpa [hw0, hw1] using hww
          ext i; fin_cases i <;> assumption
      omega)

/-- At `α = 0`, `Z₄⁹(0)` has `α(Z₄⁹(0)) ≠ 1` and `β(Z₄⁹(0)) ≠ 1`. -/
theorem Z4_9_zero_alpha_ne_one : alphaInv (Z4_9 0) ≠ 1 ∧ betaInv (Z4_9 0) ≠ 1 := by
  obtain ⟨hα, hβ⟩ := Z4_9_alpha_beta 0
  omega

private def c4_10 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 3 => 1
  | 0, 2, 3 => 1
  | 1, 0, 3 => -1
  | 1, 1, 3 => 1
  | 2, 0, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹⁰`. -/
noncomputable def Z4_10 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_10 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_10
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_10_prec_apply (x y : Fin 4 → ℂ) :
    Z4_10.prec x y =
      ![0, 0, 0, x 0 * y 1 + x 0 * y 2 - x 1 * y 0 + x 1 * y 1 + x 2 * y 0] := by
  ext m; fin_cases m <;> simp [Z4_10, ofStruct_prec_apply, c4_10, Fin.sum_univ_four]; ring

/-- `α(Z₄¹⁰) = 2` and `β(Z₄¹⁰) = 2`. -/
theorem Z4_10_alpha_beta : alphaInv Z4_10 = 2 ∧ betaInv Z4_10 = 2 :=
  dim4_alpha_beta_two_23 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_two_of_ker_pivots S hab 2 1 (Or.inl ⟨rfl, rfl⟩)
      (fun w hw hw0 ↦ by simpa [hw0] using congrFun (hab w hw w hw) 3)
      (fun he2 w hw ↦ by simpa using congrFun (hab w hw (Pi.single 2 1) he2) 3))

private def c4_11 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 3 => 1
  | 0, 1, 3 => 1
  | 1, 0, 3 => -1
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹¹`. -/
noncomputable def Z4_11 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_11 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_11
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_11_prec_apply (x y : Fin 4 → ℂ) :
    Z4_11.prec x y = ![0, 0, 0, x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z4_11, ofStruct_prec_apply, c4_11, Fin.sum_univ_four]; ring

/-- `α(Z₄¹¹) = 2` and `β(Z₄¹¹) = 2`. -/
theorem Z4_11_alpha_beta : alphaInv Z4_11 = 2 ∧ betaInv Z4_11 = 2 :=
  dim4_alpha_beta_two_13 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_two_of_ker_pivots S hab 1 2 (Or.inr ⟨rfl, rfl⟩)
      (fun w hw hw0 ↦ by simpa [hw0] using congrFun (hab w hw w hw) 3)
      (fun he1 w hw ↦ by simpa using congrFun (hab w hw (Pi.single 1 1) he1) 3))

private def c4_12 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹²`. -/
noncomputable def Z4_12 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_12 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_12
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_12_prec_apply (x y : Fin 4 → ℂ) :
    Z4_12.prec x y = ![0, 0, x 0 * y 1, x 1 * y 0] := by
  ext m; fin_cases m <;> simp [Z4_12, ofStruct_prec_apply, c4_12, Fin.sum_univ_four]

/-- `α(Z₄¹²) = 3` and `β(Z₄¹²) = 3`. -/
theorem Z4_12_alpha_beta : alphaInv Z4_12 = 3 ∧ betaInv Z4_12 = 3 :=
  dim4_alpha_beta_three_023 Z4_12 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c4_13 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹³`. -/
noncomputable def Z4_13 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_13 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_13
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_13_prec_apply (x y : Fin 4 → ℂ) :
    Z4_13.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z4_13, ofStruct_prec_apply, c4_13, Fin.sum_univ_four]; ring

/-- `α(Z₄¹³) = 3` and `β(Z₄¹³) = 3`. -/
theorem Z4_13_alpha_beta : alphaInv Z4_13 = 3 ∧ betaInv Z4_13 = 3 :=
  dim4_alpha_beta_three_023 Z4_13 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c4_14 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 1, 0, 3 => 1
  | 2, 0, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹⁴`. -/
noncomputable def Z4_14 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_14 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_14
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_14_prec_apply (x y : Fin 4 → ℂ) :
    Z4_14.prec x y = ![0, 0, 0, x 1 * y 0 + x 2 * y 0] := by
  ext m; fin_cases m <;> simp [Z4_14, ofStruct_prec_apply, c4_14, Fin.sum_univ_four]

/-- `α(Z₄¹⁴) = 3` and `β(Z₄¹⁴) = 3`. -/
theorem Z4_14_alpha_beta : alphaInv Z4_14 = 3 ∧ betaInv Z4_14 = 3 :=
  dim4_alpha_beta_three_123 Z4_14 (i := 1) (j := 0) (m := 3) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private noncomputable def c4_15 (α : ℂ) (_ : α ≠ 1) : Fin 4 → Fin 4 → Fin 4 → ℂ
  | 0, 1, 3 => 1
  | 1, 1, 2 => 1
  | 1, 0, 3 => (1 + α) / (1 - α)
  | _, _, _ => 0

/-- The parametric 4-dimensional complex Zinbiel algebra `Z₄¹⁵(α)` for `α ≠ 1`. -/
noncomputable def Z4_15 (α : ℂ) (hα : α ≠ 1) : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (c4_15 α hα) <| isZinbielOp_of_graded (c4_15 α hα) 2
    (fun i j p hp ↦ by fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [c4_15])
    (fun p k m hp ↦ by fin_cases p <;> fin_cases k <;> fin_cases m <;> simp_all [c4_15])
    (fun i q m hq ↦ by fin_cases i <;> fin_cases q <;> fin_cases m <;> simp_all [c4_15])

@[simp] theorem Z4_15_prec_apply (α : ℂ) (hα : α ≠ 1) (x y : Fin 4 → ℂ) :
    (Z4_15 α hα).prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 + ((1 + α) / (1 - α)) * (x 1 * y 0)] := by
  ext m
  fin_cases m <;> simp [Z4_15, ofStruct_prec_apply, c4_15, Fin.sum_univ_four]
  ring

/-- For `α ≠ 1`, `α(Z₄¹⁵(α)) = 3` and `β(Z₄¹⁵(α)) = 3`. -/
theorem Z4_15_alpha_beta (α : ℂ) (hα : α ≠ 1) :
    alphaInv (Z4_15 α hα) = 3 ∧ betaInv (Z4_15 α hα) = 3 :=
  dim4_alpha_beta_three_023 (Z4_15 α hα) (i := 0) (j := 1) (m := 3) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c4_16 : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 1, 3 => 1
  | 1, 0, 3 => -1
  | 2, 2, 3 => 1
  | _, _, _ => 0

/-- The 4-dimensional complex Zinbiel algebra `Z₄¹⁶`. -/
noncomputable def Z4_16 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  ofStruct (fun i j m ↦ ((c4_16 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast c4_16
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z4_16_prec_apply (x y : Fin 4 → ℂ) :
    Z4_16.prec x y = ![0, 0, 0, x 0 * y 1 - x 1 * y 0 + x 2 * y 2] := by
  ext m; fin_cases m <;> simp [Z4_16, ofStruct_prec_apply, c4_16, Fin.sum_univ_four]; ring

/-- `α(Z₄¹⁶) = 2` and `β(Z₄¹⁶) = 2`. -/
theorem Z4_16_alpha_beta : alphaInv Z4_16 = 2 ∧ betaInv Z4_16 = 2 :=
  dim4_alpha_beta_two_13 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_two_of_ker_pivots S hab 1 2 (Or.inr ⟨rfl, rfl⟩)
      (fun w hw hw0 ↦ by simpa [hw0] using congrFun (hab w hw w hw) 3)
      (fun he1 w hw ↦ by simpa using congrFun (hab (Pi.single 1 1) he1 w hw) 3))

end Dim4

end Papers.arxiv_2202_03214
