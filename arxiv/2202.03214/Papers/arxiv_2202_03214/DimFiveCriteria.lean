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
public import Papers.arxiv_2202_03214.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Shared Structure-Constant and Dimension-Bound Infrastructure for 5-Dimensional Zinbiel Algebras

Reusable constructors, coordinate-ideal criteria, and codimension-one / projection upper-bound
lemmas for proving exact values of the invariants $\alpha(Z)$ and $\beta(Z)$ on the 82 complex
5-dimensional Zinbiel algebras $Z_5^1$–$Z_5^{82}$ in Section 5 of Ceballos–Towers
(`arXiv:2202.03214`, `main.tex`:314–576) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.isZinbielOp_structPrec_intCast5`, `finrank_coord_span5`,
  `mem_coord_span5`, `isIdeal_of_prec_mem5`
- `Papers.arxiv_2202_03214.alpha_beta_eq_four_of_span`, `dim5_alpha_beta_four_1234`,
  `dim5_alpha_beta_four_0234`, `dim5_alpha_beta_four_0123`
- `Papers.arxiv_2202_03214.alpha_beta_eq_three`, `dim5_alpha_beta_three_234`,
  `dim5_alpha_beta_three_134`, `dim5_alpha_beta_three_034`
- `Papers.arxiv_2202_03214.finrank_le_three_of_proj_inj`, `exists_nonzero_mem_ker_three`,
  `finrank_le_three_of_no_codim_one`, `single_mem_of_inter_pair`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 5, Tables 2–7 (L314–576).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Structure-constant and coordinate-span helpers on `Fin 5 → ℂ` -/

/-- Transfers an integer structure-constant Zinbiel check on `Fin 5` to `ℂ`. -/
theorem isZinbielOp_structPrec_intCast5
    (c : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (h : ∀ i j k m : Fin 5,
      ∑ p : Fin 5, c i j p * c p k m = ∑ q : Fin 5, c i q m * (c j k q + c k j q)) :
    IsZinbielOp (structPrec (fun i j m ↦ ((c i j m : ℚ) : ℂ))) :=
  isZinbielOp_structPrec_ratCast (fun i j m ↦ (c i j m : ℚ)) fun i j k m ↦ by
    have hcast := congrArg (Int.cast : ℤ → ℚ) (h i j k m)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_add] using hcast

/-- Dimension of the span of strictly increasing coordinate basis vectors in `Fin 5 → ℂ`. -/
theorem finrank_coord_span5 {k : ℕ} (idx : Fin k → Fin 5) (hstrict : StrictMono idx) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun a : Fin k ↦ (Pi.single (idx a) 1 : Fin 5 → ℂ))) = k :=
  finrank_span_range_eq_of_tri (fun a ↦ (Pi.single (idx a) 1 : Fin 5 → ℂ)) idx
    (fun a ↦ by simp)
    (fun a b hab ↦ Pi.single_eq_of_ne (hstrict.injective.ne (ne_of_lt hab)) 1)

/-- Membership in a coordinate span in `Fin 5 → ℂ` from vanishing outside `idx`. -/
theorem mem_coord_span5 {k : ℕ} (idx : Fin k → Fin 5) (w : Fin 5 → ℂ)
    (h : ∀ m : Fin 5, w m ≠ 0 → ∃ a : Fin k, idx a = m) :
    w ∈ Submodule.span ℂ (Set.range fun a : Fin k ↦ (Pi.single (idx a) 1 : Fin 5 → ℂ)) := by
  let S := Submodule.span ℂ (Set.range fun a : Fin k ↦ (Pi.single (idx a) 1 : Fin 5 → ℂ))
  have hw : w = ∑ m : Fin 5, w m • (Pi.single m 1 : Fin 5 → ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine Submodule.sum_mem S fun m _ ↦ ?_
  by_cases hm : w m = 0
  · rw [hm, zero_smul]; exact S.zero_mem
  · obtain ⟨a, rfl⟩ := h m hm
    exact S.smul_mem (w (idx a)) (Submodule.subset_span ⟨a, rfl⟩)

/-- Any subspace containing all products `Z.prec x y` is a two-sided ideal of `Z`. -/
theorem isIdeal_of_prec_mem5 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    {I : Submodule ℂ (Fin 5 → ℂ)} (h : ∀ x y : Fin 5 → ℂ, Z.prec x y ∈ I) :
    IsIdeal Z I :=
  isIdeal_iff.mpr fun x _ y ↦ ⟨h x y, h y x⟩

/-- Scalar multiples of `Pi.single 4 1` in `Fin 5 → ℂ`. -/
theorem vec5_four_mem_span {S : Submodule ℂ (Fin 5 → ℂ)}
    (h4 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ S) (a : ℂ) :
    ![0, 0, 0, 0, a] ∈ S := by
  have heq : (![0, 0, 0, 0, a] : Fin 5 → ℂ) = a • Pi.single 4 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]; exact S.smul_mem a h4

/-- Linear combinations of `Pi.single 2 1` and `Pi.single 4 1` in `Fin 5 → ℂ`. -/
theorem vec5_two_four_mem_span {S : Submodule ℂ (Fin 5 → ℂ)}
    (h2 : Pi.single (2 : Fin 5) (1 : ℂ) ∈ S) (h4 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ S)
    (a b : ℂ) : ![0, 0, a, 0, b] ∈ S := by
  have heq : (![0, 0, a, 0, b] : Fin 5 → ℂ) = a • Pi.single 2 1 + b • Pi.single 4 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]; exact S.add_mem (S.smul_mem a h2) (S.smul_mem b h4)

/-- Linear combinations of `Pi.single 3 1` and `Pi.single 4 1` in `Fin 5 → ℂ`. -/
theorem vec5_three_four_mem_span {S : Submodule ℂ (Fin 5 → ℂ)}
    (h3 : Pi.single (3 : Fin 5) (1 : ℂ) ∈ S) (h4 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ S)
    (a b : ℂ) : ![0, 0, 0, a, b] ∈ S := by
  have heq : (![0, 0, 0, a, b] : Fin 5 → ℂ) = a • Pi.single 3 1 + b • Pi.single 4 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]; exact S.add_mem (S.smul_mem a h3) (S.smul_mem b h4)

/-- Linear combinations of `Pi.single 2 1`, `Pi.single 3 1`, and `Pi.single 4 1` in
`Fin 5 → ℂ`. -/
theorem vec5_two_three_four_mem_span {S : Submodule ℂ (Fin 5 → ℂ)}
    (h2 : Pi.single (2 : Fin 5) (1 : ℂ) ∈ S)
    (h3 : Pi.single (3 : Fin 5) (1 : ℂ) ∈ S)
    (h4 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ S)
    (a b c : ℂ) : ![0, 0, a, b, c] ∈ S := by
  have heq : (![0, 0, a, b, c] : Fin 5 → ℂ) =
      a • Pi.single 2 1 + b • Pi.single 3 1 + c • Pi.single 4 1 := by
    ext i; fin_cases i <;> simp
  rw [heq]
  exact S.add_mem (S.add_mem (S.smul_mem a h2) (S.smul_mem b h3)) (S.smul_mem c h4)

/-! ### 2. Exact criteria for `α(Z) = 4 ∧ β(Z) = 4` -/

/-- General criterion for `α(Z) = 4 ∧ β(Z) = 4` on `Fin 5 → ℂ` from a non-zero product and a
4-dimensional abelian ideal. -/
theorem alpha_beta_eq_four_of_span (Z : ZinbielAlgebra ℂ (Fin 5 → ℂ))
    {i j m : Fin 5} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    {v : Fin 4 → (Fin 5 → ℂ)}
    (hid : IsIdeal Z (Submodule.span ℂ (Set.range v)))
    (hab : IsAbelian Z (Submodule.span ℂ (Set.range v)))
    (hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = 4) :
    alphaInv Z = 4 ∧ betaInv Z = 4 := by
  have hnot : ∃ x y : Fin 5 → ℂ, Z.prec x y ≠ 0 :=
    ⟨Pi.single i 1, Pi.single j 1, fun h ↦ hne (by simp [h])⟩
  have hlt := alphaInv_lt_finrank_of_not_abelian hnot
  have hfin : Module.finrank ℂ (Fin 5 → ℂ) = 5 := Module.finrank_fin_fun ℂ
  have hlo : 4 ≤ betaInv Z := hdim ▸ finrank_le_betaInv hid hab
  have hle : betaInv Z ≤ alphaInv Z := betaInv_le_alphaInv Z
  omega

/-- Criterion for `α(Z) = 4 ∧ β(Z) = 4` witnessed by `span{e₂, e₃, e₄, e₅}` (`![1, 2, 3, 4]`). -/
theorem dim5_alpha_beta_four_1234 (Z : ZinbielAlgebra ℂ (Fin 5 → ℂ))
    {i j m : Fin 5} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    (h0 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0)
    (hab : ∀ a b : Fin 4,
      Z.prec (Pi.single (![1, 2, 3, 4] a) 1) (Pi.single (![1, 2, 3, 4] b) 1) = 0) :
    alphaInv Z = 4 ∧ betaInv Z = 4 :=
  alpha_beta_eq_four_of_span Z hne
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![1, 2, 3, 4] _ fun p hp ↦ by
        fin_cases p
        · exact (hp (h0 x y)).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![1, 2, 3, 4] (by decide))

/-- Criterion for `α(Z) = 4 ∧ β(Z) = 4` witnessed by `span{e₁, e₃, e₄, e₅}` (`![0, 2, 3, 4]`). -/
theorem dim5_alpha_beta_four_0234 (Z : ZinbielAlgebra ℂ (Fin 5 → ℂ))
    {i j m : Fin 5} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    (h1 : ∀ x y : Fin 5 → ℂ, Z.prec x y 1 = 0)
    (hab : ∀ a b : Fin 4,
      Z.prec (Pi.single (![0, 2, 3, 4] a) 1) (Pi.single (![0, 2, 3, 4] b) 1) = 0) :
    alphaInv Z = 4 ∧ betaInv Z = 4 :=
  alpha_beta_eq_four_of_span Z hne
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![0, 2, 3, 4] _ fun p hp ↦ by
        fin_cases p
        · exact ⟨0, rfl⟩
        · exact (hp (h1 x y)).elim
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![0, 2, 3, 4] (by decide))

/-- Criterion for `α(Z) = 4 ∧ β(Z) = 4` witnessed by `span{e₁, e₂, e₃, e₄}` (`![0, 1, 2, 3]`). -/
theorem dim5_alpha_beta_four_0123 (Z : ZinbielAlgebra ℂ (Fin 5 → ℂ))
    {i j m : Fin 5} (hne : Z.prec (Pi.single i 1) (Pi.single j 1) m ≠ 0)
    (h4 : ∀ x y : Fin 5 → ℂ, Z.prec x y 4 = 0)
    (hab : ∀ a b : Fin 4,
      Z.prec (Pi.single (![0, 1, 2, 3] a) 1) (Pi.single (![0, 1, 2, 3] b) 1) = 0) :
    alphaInv Z = 4 ∧ betaInv Z = 4 :=
  alpha_beta_eq_four_of_span Z hne
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![0, 1, 2, 3] _ fun p hp ↦ by
        fin_cases p
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact (hp (h4 x y)).elim)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![0, 1, 2, 3] (by decide))

/-! ### 3. Exact criteria and upper-bound helpers for `α(Z) = 3 ∧ β(Z) = 3` -/

/-- General criterion for `α(Z) = 3 ∧ β(Z) = 3` on `Fin 5 → ℂ`. -/
theorem alpha_beta_eq_three {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    {v : Fin 3 → (Fin 5 → ℂ)}
    (hid : IsIdeal Z (Submodule.span ℂ (Set.range v)))
    (hab : IsAbelian Z (Submodule.span ℂ (Set.range v)))
    (hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = 3)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 := by
  have hlo : 3 ≤ betaInv Z := hdim ▸ finrank_le_betaInv hid hab
  have hle : betaInv Z ≤ alphaInv Z := betaInv_le_alphaInv Z
  have hi : alphaInv Z ≤ 3 :=
    alphaInv_le_iff.mpr fun S _ habS ↦ hup S (isAbelian_iff.mp habS)
  omega

/-- Criterion for `α(Z) = 3 ∧ β(Z) = 3` witnessed by `span{e₃, e₄, e₅}` (`![2, 3, 4]`) when
`Z^2 ⊆ span{e₃, e₄, e₅}`. -/
theorem dim5_alpha_beta_three_234 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h01 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![2, 3, 4] a) 1) (Pi.single (![2, 3, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![2, 3, 4] _ fun p hp ↦ by
        fin_cases p
        · exact (hp (h01 x y).1).elim
        · exact (hp (h01 x y).2).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![2, 3, 4] (by decide))
    hup

/-- Criterion for `α(Z) = 3 ∧ β(Z) = 3` witnessed by `span{e₂, e₄, e₅}` (`![1, 3, 4]`) when
`Z^2 ⊆ span{e₂, e₄, e₅}`. -/
theorem dim5_alpha_beta_three_134 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h02 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 2 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![1, 3, 4] a) 1) (Pi.single (![1, 3, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![1, 3, 4] _ fun p hp ↦ by
        fin_cases p
        · exact (hp (h02 x y).1).elim
        · exact ⟨0, rfl⟩
        · exact (hp (h02 x y).2).elim
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![1, 3, 4] (by decide))
    hup

/-- Criterion for `α(Z) = 3 ∧ β(Z) = 3` witnessed by `span{e₁, e₄, e₅}` (`![0, 3, 4]`) when
`Z^2 ⊆ span{e₁, e₄, e₅}`. -/
theorem dim5_alpha_beta_three_034 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h12 : ∀ x y : Fin 5 → ℂ, Z.prec x y 1 = 0 ∧ Z.prec x y 2 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![0, 3, 4] a) 1) (Pi.single (![0, 3, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![0, 3, 4] _ fun p hp ↦ by
        fin_cases p
        · exact ⟨0, rfl⟩
        · exact (hp (h12 x y).1).elim
        · exact (hp (h12 x y).2).elim
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![0, 3, 4] (by decide))
    hup

/-- If coordinate projection to `(a, b, c)` is injective on `S`, then `finrank ℂ S ≤ 3`. -/
theorem finrank_le_three_of_proj_inj (S : Submodule ℂ (Fin 5 → ℂ)) (a b c : Fin 5)
    (hinj : ∀ x ∈ S, x a = 0 → x b = 0 → x c = 0 → x = 0) :
    Module.finrank ℂ S ≤ 3 := by
  let f : S →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x ↦ ![x.1 a, x.1 b, x.1 c]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext1
    exact hinj x.1 x.2 (congrFun hx 0) (congrFun hx 1) (congrFun hx 2)
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  simpa using hle

/-- Every submodule `S` of `Fin 5 → ℂ` of dimension `≥ 4` contains a nonzero vector vanishing at
any three prescribed coordinates `a, b, c`. -/
theorem exists_nonzero_mem_ker_three {S : Submodule ℂ (Fin 5 → ℂ)}
    (hS : 4 ≤ Module.finrank ℂ S) (a b c : Fin 5) :
    ∃ u ∈ S, u ≠ 0 ∧ u a = 0 ∧ u b = 0 ∧ u c = 0 := by
  let L : S →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x ↦ ![x.1 a, x.1 b, x.1 c]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro h
    have hrk := L.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero] at hrk
    have hr : Module.finrank ℂ (LinearMap.range L) ≤ 3 := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨u, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨u.1, u.2, fun hz ↦ hu0.2 (Subtype.ext hz), ?_, ?_, ?_⟩
  · simpa [L] using congrFun (LinearMap.mem_ker.mp hu0.1) 0
  · simpa [L] using congrFun (LinearMap.mem_ker.mp hu0.1) 1
  · simpa [L] using congrFun (LinearMap.mem_ker.mp hu0.1) 2

/-- Bounds `finrank ℂ S ≤ 3` by contradiction from codimension-one 2-plane intersections. -/
theorem finrank_le_three_of_no_codim_one (S : Submodule ℂ (Fin 5 → ℂ))
    (h : (∀ u v : Fin 5 → ℂ, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v ∈ S) → False) :
    Module.finrank ℂ S ≤ 3 := by
  by_contra hgt
  have hfin5 : Module.finrank ℂ (Fin 5 → ℂ) = 5 := Module.finrank_fin_fun ℂ
  have hcod : Module.finrank ℂ (Fin 5 → ℂ) - 1 ≤ Module.finrank ℂ S := by omega
  exact h (finrank_sub_one_inter_pair hcod)

/-- If `S` meets `span{eᵢ, eⱼ}` nontrivially and every vector `a • eᵢ + b • eⱼ ∈ S` has `a = 0`,
then `eⱼ ∈ S`. -/
theorem single_mem_of_inter_pair {S : Submodule ℂ (Fin 5 → ℂ)}
    (hinter : ∀ u v : Fin 5 → ℂ, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v ∈ S)
    (i j : Fin 5)
    (ha0 : ∀ a b : ℂ, a • Pi.single i (1 : ℂ) + b • Pi.single j (1 : ℂ) ∈ S → a = 0) :
    Pi.single j (1 : ℂ) ∈ S := by
  obtain ⟨a, b, hab, hmem⟩ := hinter (Pi.single i 1) (Pi.single j 1)
  have ha : a = 0 := ha0 a b hmem
  have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
  rw [ha, zero_smul, zero_add] at hmem
  exact (Submodule.smul_mem_iff S hb).mp hmem

end Papers.arxiv_2202_03214
