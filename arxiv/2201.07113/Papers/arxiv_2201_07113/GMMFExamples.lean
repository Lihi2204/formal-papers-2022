module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07113.GMMFBent
public import Papers.arxiv_2201_07113.PosSubspaceEven
public import Papers.arxiv_2201_07113.PosSubspaceOdd
public import Papers.arxiv_2201_07113.NegSubspaceEven
public import Papers.arxiv_2201_07113.NegSubspaceOdd

/-!
# Shared Helpers and Even-Dimension GMMF Three-Weight Code Examples

This module provides shared GMMF example helpers and formalizes the three even-dimension
Generalized Maiorana–McFarland (GMMF) examples and their three-weight ternary linear codes from
Sections 3 and 4 (`main.tex:703-727, 960-972`) of Rumi Melih Pelen, *Three Weight Ternary Linear
Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`):

- Additive-constant invariance of weak regularity and KSW sign (`isWeaklyRegularBent_add_const`).
- Reusable two-branch GMMF polynomial, KSW dual, and subspace verification machinery.
- Example 1 ($m = 4, s = 1, n = 6, j_0 = 0, r = 5$): `[98, 5, 54]_3` code on `C_0(F)`.
- Example 2 ($m = 4, s = 1, n = 6, j_0 = 1, r = 5$): `[98, 5, 54]_3` code on `C_1(F)`.
- Example 5 ($m = 6, s = 1, n = 8, j_0 = 0, r = 7$): `[756, 7, 486]_3` code on `D_2(F)`.

## Main declarations

- `isWeaklyRegularBent_add_const`: constant shift of a weakly regular $p$-ary bent function.
- `ex1Fibers`, `ex1Bent`, `ex1Fibers_and_polynomials`, `ex1Bent_and_code`: $n = 6, j_0 = 0$ GMMF
  bent function on $B_+(F)$ and $[98, 5, 54]_3$ code.
- `ex2Fibers`, `ex2Bent`, `ex2Fibers_and_polynomials`, `ex2Fiber0_dual_printed_formula_ne`,
  `ex2Bent_and_code`: $n = 6, j_0 = 1$ GMMF bent function on $B_+(F)$ and $[98, 5, 54]_3$ code.
- `ex5Fibers`, `ex5Bent`, `ex5Fibers_and_polynomials`, `ex5Bent_and_code`: $n = 8, j_0 = 0$ GMMF
  bent function on $B_-(F)$ and $[756, 7, 486]_3$ code.

## Source correspondence

- Example 1 (`main.tex:703-713`): `ex1Fibers`, `ex1Bent`, `ex1Fibers_and_polynomials`,
  `ex1Bent_and_code`.
- Example 2 (`main.tex:715-727`): `ex2Fibers`, `ex2Bent`, `ex2Fibers_and_polynomials`,
  `ex2Fiber0_dual_printed_formula_ne`, `ex2Bent_and_code`.
- Example 5 (`main.tex:960-972`): `ex5Fibers`, `ex5Bent`, `ex5Fibers_and_polynomials`,
  `ex5Bent_and_code`.

## Formalization notes

1. In Example 2 (`main.tex:720`), the prose display for $(f^{(0)})^*$ omits the constant shift
   $+ 1$, whereas $(f^{(0)})^*(x) = 2x_1^2 + x_2^2 + x_3^2 + 2x_4^2 + 1$
   (`ex2Fiber0_dual_printed_formula_ne`, `ex2Fibers_and_polynomials`; which the subsequent
   Lagrange interpolation at `main.tex:720` uses to obtain $+ 2x_5^2 + 1$ in $F^*$).
2. In Example 5 (`main.tex:968`), $\mathrm{Dim}(W^+(F))$ is a typographical slip for
   $\mathrm{Dim}(W^-(F)) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction InformationTheory
open scoped BigOperators

section SharedGMMFExampleHelpers

/-- The canonical dot-product bilinear form on `Fin m → ZMod 3`. -/
abbrev dotBilin3 (m : ℕ) : LinearMap.BilinForm (ZMod 3) (Fin m → ZMod 3) :=
  dotProductBilin (ZMod 3) (ZMod 3)

lemma dotBilin3_def (m : ℕ) :
    dotBilin3 m = dotProductBilin (ZMod 3) (ZMod 3) := rfl

@[simp, grind =]
lemma dotBilin3_apply {m : ℕ} (x y : Fin m → ZMod 3) :
    dotBilin3 m x y = x ⬝ᵥ y := rfl

/-- The canonical product dot-product bilinear form on
`(Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)`. -/
abbrev gmmfDotBilin (m s : ℕ) :
    LinearMap.BilinForm (ZMod 3)
      ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) :=
  (dotBilin3 m).prod ((dotBilin3 s).prod (dotBilin3 s))

lemma gmmfDotBilin_def (m s : ℕ) :
    gmmfDotBilin m s = (dotBilin3 m).prod ((dotBilin3 s).prod (dotBilin3 s)) := rfl

lemma gmmfDotBilin_apply {m s : ℕ}
    (u v : (Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) :
    gmmfDotBilin m s u v = u.1 ⬝ᵥ v.1 + (u.2.1 ⬝ᵥ v.2.1 + u.2.2 ⬝ᵥ v.2.2) := by
  simp [gmmfDotBilin, LinearMap.BilinForm.prod_apply]

/-- The $5$-dimensional / $(m + 1)$-dimensional non-degenerate subspace $\mathbb{F}_3^m \times \{0\}
\times \mathbb{F}_3^1$ inside $(\mathbb{F}_3^m) \times (\mathbb{F}_3^1) \times (\mathbb{F}_3^1)$. -/
def gmmfBotSubmodule (m : ℕ) :
    Submodule (ZMod 3) ((Fin m → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) :=
  (⊤ : Submodule (ZMod 3) (Fin m → ZMod 3)).prod
    ((⊥ : Submodule (ZMod 3) (Fin 1 → ZMod 3)).prod (⊤ : Submodule (ZMod 3) (Fin 1 → ZMod 3)))

/-- Shifting a weakly regular $p$-ary bent function by an additive constant $c$ preserves weak
regularity and the KSW sign while shifting the KSW dual by $c$. -/
theorem isWeaklyRegularBent_add_const {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V}
    {g : V → ZMod p} (hg : IsWeaklyRegularBent B g) (c : ZMod p) :
    IsWeaklyRegularBent B (fun x ↦ g x + c) ∧
      (∀ α : V, paryBentSign B (fun x ↦ g x + c) α = paryBentSign B g α) ∧
      (∀ α : V, paryBentDual B (fun x ↦ g x + c) α = paryBentDual B g α + c) := by
  obtain ⟨hbent_g, s, hs⟩ := hg
  obtain ⟨hbent, hsign, hdual⟩ := isPAryBent_add_const hp2 hbent_g c
  exact ⟨⟨hbent, s, fun α ↦ (hsign α).trans (hs α)⟩, hsign, hdual⟩

/-- Quadratic character sign $(-1)^{\lfloor m/2 \rfloor} \prod_i \left(\frac{d_i}{3}\right)$
for a nondegenerate ternary diagonal quadratic form. -/
def ternaryQuadSign {m : ℕ} (d : Fin m → ZMod 3) : ℤ :=
  (-1) ^ (m / 2) * ∏ i : Fin m, if d i = 1 then 1 else -1

lemma ternaryQuadSign_def {m : ℕ} (d : Fin m → ZMod 3) :
    ternaryQuadSign d = (-1) ^ (m / 2) * ∏ i : Fin m, if d i = 1 then 1 else -1 := rfl

private lemma neg_inv_four_mul_zmod3 (a : ZMod 3) : -(4 * a)⁻¹ = -a := by
  have hlt : a.val < 3 := ZMod.val_lt a
  have hval : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  rw [← hval]
  interval_cases a.val
  · simp
  · rw [Nat.cast_one, mul_one, show (4 : ZMod 3) = 1 by decide, inv_one]
  · rw [Nat.cast_ofNat, show (4 : ZMod 3) * 2 = 2 by decide,
      inv_eq_of_mul_eq_one_left (by decide : (2 : ZMod 3) * 2 = 1)]

private lemma legendreSym_three_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) :
    legendreSym 3 a.val = if a = 1 then 1 else -1 := by
  fin_cases a
  · exact absurd rfl ha
  · decide
  · decide

lemma zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

lemma zmod3_poly_eq {a b : ZMod 3} (h : a - b = 0) : a = b :=
  sub_eq_zero.mp h

private lemma fin1_eq_zero_iff (z : Fin 1 → ZMod 3) : z = 0 ↔ z 0 = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩

lemma twoBranch_fibers_apply {m : ℕ} (d₀ d₁ : Fin m → ZMod 3) (c₀ : ZMod 3)
    (z : Fin 1 → ZMod 3) (x : Fin m → ZMod 3) :
    (if z = 0 then quadForm d₀ x + c₀ else quadForm d₁ x) =
      (quadForm d₀ x + c₀) * (1 - z 0 ^ 2) + quadForm d₁ x * z 0 ^ 2 := by
  rcases zmod3_cases (z 0) with hz | hz | hz
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((fin1_eq_zero_iff z).mpr hz) h, hz]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ by rw [h] at hz; contradiction, hz]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ by rw [h] at hz; contradiction, hz]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

lemma twoBranch_lagrange {m : ℕ} (fFam : (Fin 1 → ZMod 3) → (Fin m → ZMod 3) → ZMod 3)
    (x : Fin m → ZMod 3) (y z : Fin 1 → ZMod 3) :
    pelenGMMF (dotBilin3 1) fFam (x, y, z) =
      -(fFam 0 x * (z 0 - 1) * (z 0 - 2) +
        (fFam ![1] x + y 0) * z 0 * (z 0 - 2) +
        (fFam ![2] x + 2 * y 0) * z 0 * (z 0 - 1)) := by
  have hz_eq : ![z 0] = z := funext fun i ↦ by fin_cases i; rfl
  have h0_eq : (![0] : Fin 1 → ZMod 3) = 0 := funext fun i ↦ by fin_cases i; rfl
  have hlag (t : ZMod 3) :
      -(fFam ![0] x * (t - 1) * (t - 2) + (fFam ![1] x + y 0) * t * (t - 2) +
        (fFam ![2] x + 2 * y 0) * t * (t - 1)) = fFam ![t] x + t * y 0 := by
    rcases zmod3_cases t with rfl | rfl | rfl <;>
      simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    · apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
    · rw [mul_one, show (1 : ZMod 3) - 2 = -1 by decide, mul_neg_one, neg_neg, one_mul]
    · apply zmod3_poly_eq; ring_nf
      simp [show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]
  simpa [pelenGMMF_def, dotBilin3, dotProductBilin_apply_apply, dotProduct, hz_eq, h0_eq,
    mul_comm] using (hlag (z 0)).symm

lemma twoBranch_poly_eval {m : ℕ} (d₀ d₁ : Fin m → ZMod 3) (c₀ : ZMod 3)
    {fFam : (Fin 1 → ZMod 3) → (Fin m → ZMod 3) → ZMod 3}
    (hdef : ∀ z x, fFam z x = if z = 0 then quadForm d₀ x + c₀ else quadForm d₁ x)
    (x : Fin m → ZMod 3) (y z : Fin 1 → ZMod 3) :
    pelenGMMF (dotBilin3 1) fFam (x, y, z) =
      (quadForm d₀ x + c₀) * (1 - z 0 ^ 2) + quadForm d₁ x * z 0 ^ 2 + y 0 * z 0 := by
  change fFam z x + dotBilin3 1 z y = _
  rw [hdef z x, twoBranch_fibers_apply]
  simp [dotBilin3, dotProductBilin_apply_apply, dotProduct, mul_comm]

lemma twoBranch_dual_eval {m : ℕ} (d₀ d₁ : Fin m → ZMod 3) (c₀ : ZMod 3)
    {fFam : (Fin 1 → ZMod 3) → (Fin m → ZMod 3) → ZMod 3}
    (hdu0 : ∀ x, paryBentDual (dotBilin3 m) (fFam 0) x = quadForm (-d₀) x + c₀)
    (hdu1 : ∀ z, z ≠ 0 → ∀ x, paryBentDual (dotBilin3 m) (fFam z) x = quadForm (-d₁) x)
    (hdualF : ∀ x y z,
      paryBentDual (gmmfDotBilin m 1) (pelenGMMF (dotBilin3 1) fFam) (x, y, z) =
        paryBentDual (dotBilin3 m) (fFam y) x - y 0 * z 0)
    (x : Fin m → ZMod 3) (y z : Fin 1 → ZMod 3) :
    paryBentDual (gmmfDotBilin m 1) (pelenGMMF (dotBilin3 1) fFam) (x, y, z) =
      (quadForm (-d₀) x + c₀) * (1 - y 0 ^ 2) + quadForm (-d₁) x * y 0 ^ 2 + 2 * y 0 * z 0 := by
  rw [hdualF x y z]
  have h1 : paryBentDual (dotBilin3 m) (fFam y) x =
      if y = 0 then quadForm (-d₀) x + c₀ else quadForm (-d₁) x := by
    by_cases hy : y = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, hy, hdu0 x]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, hdu1 y hy x]
  rw [h1, twoBranch_fibers_apply]
  apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

lemma ternary_shifted_quadForm_props {m : ℕ} {d : Fin m → ZMod 3} (hd : ∀ i, d i ≠ 0)
    (c : ZMod 3) :
    let B₁ := dotBilin3 m
    let f := fun x : Fin m → ZMod 3 ↦ quadForm d x + c
    IsWeaklyRegularBent B₁ f ∧ (∀ x, f x = f (-x)) ∧
      (∀ α, paryBentDual B₁ f α = quadForm (-d) α + c) ∧
      (ternaryQuadSign d = 1 → IsBentTypePlus B₁ f) ∧
      (ternaryQuadSign d = -1 → IsBentTypeMinus B₁ f) := by
  let B₁ := dotBilin3 m
  obtain ⟨hwr, hsign_c, hdual_c⟩ :=
    isWeaklyRegularBent_add_const (p := 3) (by decide) (isWeaklyRegularBent_quadForm (by decide) hd)
      c
  have hdual_q (α : Fin m → ZMod 3) : paryBentDual B₁ (quadForm d) α = quadForm (-d) α := by
    rw [paryBentDual_quadForm (by decide) hd α, quadForm_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_inv_four_mul_zmod3 (d i), Pi.neg_apply]
  have hfin : Module.finrank (ZMod 3) (Fin m → ZMod 3) = m := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hprod : (∏ i : Fin m, legendreSym 3 (d i).val) =
      ∏ i : Fin m, if d i = 1 then (1 : ℤ) else -1 :=
    Finset.prod_congr rfl fun i _ ↦ legendreSym_three_of_ne_zero (hd i)
  have hwalsh0 : paryWalshTransform B₁ (quadForm d) 0 =
      (ternaryQuadSign d : ℂ) * kswBaseFactor 3 (Module.finrank (ZMod 3) (Fin m → ZMod 3)) *
        Complex.ofReal (((3 : ℕ) : ℝ) ^
          ((Module.finrank (ZMod 3) (Fin m → ZMod 3) : ℝ) / 2)) := by
    rw [paryWalshTransform_quadForm (p := 3) (by decide) hd 0, hfin, hprod]
    simp only [ternaryQuadSign, show (3 - 1) / 2 = 1 by decide, one_mul, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_ofNat, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero,
      pRootOfUnityZMod_zero]
    ring
  refine ⟨hwr, fun x ↦ by dsimp only; rw [quadForm_neg_arg],
    fun α ↦ (hdual_c α).trans (by rw [hdual_q α]), fun hs1 ↦ ?_, fun hsm1 ↦ ?_⟩
  · refine ⟨hwr.1, (hsign_c 0).trans ?_⟩
    have hw' : paryWalshTransform B₁ (quadForm d) 0 =
        (if true then (1 : ℂ) else -1) *
          kswBaseFactor 3 (Module.finrank (ZMod 3) (Fin m → ZMod 3)) *
          Complex.ofReal (((3 : ℕ) : ℝ) ^
            ((Module.finrank (ZMod 3) (Fin m → ZMod 3) : ℝ) / 2)) *
          pRootOfUnityZMod 3 (quadForm (-d) 0) := by
      rw [hwalsh0, hs1]; simp [quadForm_zero]
    exact (eq_paryBentSign_and_paryBentDual_of_eq (by decide) hw').1
  · refine ⟨hwr.1, (hsign_c 0).trans ?_⟩
    have hw' : paryWalshTransform B₁ (quadForm d) 0 =
        (if false then (1 : ℂ) else -1) *
          kswBaseFactor 3 (Module.finrank (ZMod 3) (Fin m → ZMod 3)) *
          Complex.ofReal (((3 : ℕ) : ℝ) ^
            ((Module.finrank (ZMod 3) (Fin m → ZMod 3) : ℝ) / 2)) *
          pRootOfUnityZMod 3 (quadForm (-d) 0) := by
      rw [hwalsh0, hsm1]; simp [quadForm_zero]
    exact (eq_paryBentSign_and_paryBentDual_of_eq (by decide) hw').1

private lemma isNonDegenerateSubspace_bot_dotProduct (s : ℕ) :
    IsNonDegenerateSubspace (dotBilin3 s) (⊥ : Submodule (ZMod 3) (Fin s → ZMod 3)) := by
  have hsymm : (dotBilin3 s).IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  rw [isNonDegenerateSubspace_iff hsymm.isRefl]
  intro x hx _; exact hx

lemma gmmf_space_props (m s : ℕ) :
    let B := gmmfDotBilin m s
    B.IsSymm ∧ B.Nondegenerate ∧
      Module.finrank (ZMod 3) ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) =
        m + 2 * s := by
  refine ⟨⟨fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ ↦ by
      simp [gmmfDotBilin, dotBilin3, LinearMap.BilinForm.prod_apply, dotProduct_comm]⟩,
    LinearMap.BilinForm.nondegenerate_prod_iff.mpr
      ⟨nondegenerate_dotProductBilin 3 (Fin m),
        LinearMap.BilinForm.nondegenerate_prod_iff.mpr
          ⟨nondegenerate_dotProductBilin 3 (Fin s), nondegenerate_dotProductBilin 3 (Fin s)⟩⟩,
    by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin]; ring⟩

lemma twoBranch_gmmf_props {m : ℕ} {d₀ d₁ : Fin m → ZMod 3}
    (hd₀ : ∀ i, d₀ i ≠ 0) (hd₁ : ∀ i, d₁ i ≠ 0) (c₀ : ZMod 3) (targetPos : Bool)
    (hs₀ : ternaryQuadSign d₀ = if targetPos then 1 else -1)
    (hs₁ : ternaryQuadSign d₁ = if targetPos then -1 else 1)
    {fFam : (Fin 1 → ZMod 3) → (Fin m → ZMod 3) → ZMod 3}
    (hf₀ : fFam 0 = fun x ↦ quadForm d₀ x + c₀)
    (hf₁ : ∀ z : Fin 1 → ZMod 3, z ≠ 0 → fFam z = quadForm d₁) :
    let B₁ := dotBilin3 m
    let B₂ := dotBilin3 1
    let B := gmmfDotBilin m 1
    let F := pelenGMMF B₂ fFam
    let W := gmmfBotSubmodule m
    (IsWeaklyRegularBent B₁ (fFam 0) ∧
      (if targetPos then IsBentTypePlus B₁ (fFam 0) else IsBentTypeMinus B₁ (fFam 0)) ∧
      ∀ x, paryBentDual B₁ (fFam 0) x = quadForm (-d₀) x + c₀) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (fFam z) ∧
      (if targetPos then IsBentTypeMinus B₁ (fFam z) else IsBentTypePlus B₁ (fFam z)) ∧
      ∀ x, paryBentDual B₁ (fFam z) x = quadForm (-d₁) x) ∧
    IsNonWeaklyRegularBent B F ∧ IsPAryDualBent B F ∧
    (if targetPos then IsBentTypePlus B F else IsBentTypeMinus B F) ∧
    (∀ v, F v = F (-v)) ∧ F 0 = c₀ ∧
    (if targetPos then gmmfPosIndexSet B₁ fFam else gmmfNegIndexSet B₁ fFam) = {0} ∧
    (W : Set _) = (if targetPos then paryBentPosSet B F else paryBentNegSet B F) ∧
    IsNonDegenerateSubspace B W ∧ Module.finrank (ZMod 3) W = m + 1 ∧
    (∀ x y z, paryBentDual B F (x, y, z) = paryBentDual B₁ (fFam y) x - y 0 * z 0) := by
  let B₁ := dotBilin3 m
  let B₂ := dotBilin3 1
  have hB₁_symm : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin m)
  have hB₂_symm : B₂.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 1)
  obtain ⟨hwr0, hev0, hdu0, hp0, hm0⟩ := ternary_shifted_quadForm_props hd₀ c₀
  obtain ⟨hwr1, hev1, hdu1, hp1, hm1⟩ := ternary_shifted_quadForm_props hd₁ 0
  have hwr_all (z : Fin 1 → ZMod 3) : IsWeaklyRegularBent B₁ (fFam z) := by
    by_cases hz : z = 0
    · rw [hz, hf₀]; exact hwr0
    · rw [hf₁ z hz]; simpa using hwr1
  have hsign0 : paryBentSign B₁ (fFam 0) 0 = targetPos := by
    rw [hf₀]
    cases targetPos
    · exact (hm0 hs₀).2
    · exact (hp0 hs₀).2
  have hsign1 (z : Fin 1 → ZMod 3) (hz : z ≠ 0) : paryBentSign B₁ (fFam z) 0 = !targetPos := by
    rw [hf₁ z hz]
    cases targetPos
    · simpa using (hp1 hs₁).2
    · simpa using (hm1 hs₁).2
  obtain ⟨hbentF, hsignF, hdualF⟩ :=
    pelenGMMF_bent_and_dual (B₁ := B₁) (B₂ := B₂) (by decide) hB₂_symm hB₂_nd
      (fun z ↦ (hwr_all z).1)
  have hnwr : IsNonWeaklyRegularBent (gmmfDotBilin m 1) (pelenGMMF B₂ fFam) := by
    rw [gmmfDotBilin_def, pelenGMMF_nonWeaklyRegular_iff (B₁ := B₁) (B₂ := B₂) (by decide) hB₂_symm
      hB₂_nd (fun z ↦ (hwr_all z).1)]
    refine Or.inr ⟨0, fun _ ↦ 1, 0, 0, ?_⟩
    rw [hsign0, hsign1 (fun _ ↦ 1) (fun h ↦ by have := congrFun h 0; norm_num at this)]
    cases targetPos <;> decide
  have hdualBent := pelenGMMF_dualBent_of_weaklyRegular (B₁ := B₁) (B₂ := B₂) (by decide)
    hB₁_symm hB₁_nd hB₂_symm hB₂_nd hwr_all
  have hevF : ∀ v, pelenGMMF B₂ fFam v = pelenGMMF B₂ fFam (-v) := by
    refine (pelenGMMF_weaklyRegular_type_and_even (B₁ := B₁) (B₂ := B₂) (by decide)
      hB₂_symm hB₂_nd hwr_all).2.2 (fun z x ↦ ?_) (fun z ↦ ?_)
    · by_cases hz : z = 0
      · rw [hz, hf₀]; exact hev0 x
      · rw [hf₁ z hz, quadForm_neg_arg]
    · by_cases hz : z = 0
      · rw [hz, neg_zero]
      · rw [hf₁ (-z) (neg_ne_zero.mpr hz), hf₁ z hz]
  have hidx_eq :
      (if targetPos then gmmfPosIndexSet B₁ fFam else gmmfNegIndexSet B₁ fFam) = {0} := by
    ext z
    cases targetPos
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_gmmfNegIndexSet_iff, isBentTypeMinus_iff,
        Set.mem_singleton_iff]
      by_cases hz : z = 0
      · subst hz; exact iff_of_true ⟨(hwr_all 0).1, hsign0⟩ rfl
      · refine iff_of_false (fun h ↦ ?_) hz
        have h1 := hsign1 z hz; rw [h.2] at h1; exact Bool.false_ne_true h1
    · simp only [↓reduceIte, mem_gmmfPosIndexSet_iff, isBentTypePlus_iff, Set.mem_singleton_iff]
      by_cases hz : z = 0
      · subst hz; exact iff_of_true ⟨(hwr_all 0).1, hsign0⟩ rfl
      · refine iff_of_false (fun h ↦ ?_) hz
        have h1 := hsign1 z hz; rw [h.2] at h1; exact Bool.false_ne_true h1.symm
  have hW_props :
      (gmmfBotSubmodule m : Set _) = (if targetPos then
          paryBentPosSet (gmmfDotBilin m 1) (pelenGMMF B₂ fFam)
        else paryBentNegSet (gmmfDotBilin m 1) (pelenGMMF B₂ fFam)) ∧
      IsNonDegenerateSubspace (gmmfDotBilin m 1) (gmmfBotSubmodule m) ∧
      Module.finrank (ZMod 3) (gmmfBotSubmodule m) = m + 1 := by
    cases targetPos
    · have hU : ((⊥ : Submodule (ZMod 3) (Fin 1 → ZMod 3)) : Set (Fin 1 → ZMod 3)) =
          gmmfNegIndexSet B₁ fFam := by
        have hidx' : gmmfNegIndexSet B₁ fFam = {0} := hidx_eq
        rw [hidx']; ext z; simp
      obtain ⟨h1, h2, h3⟩ := pelenGMMF_negSet_submodule (B₁ := B₁) (B₂ := B₂) (by decide)
        hB₁_symm hB₁_nd hB₂_symm hB₂_nd hwr_all hU (isNonDegenerateSubspace_bot_dotProduct 1)
      have h1' : (gmmfBotSubmodule m :
          Set ((Fin m → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) =
          paryBentNegSet (gmmfDotBilin m 1) (pelenGMMF B₂ fFam) := h1
      have h2' : IsNonDegenerateSubspace (gmmfDotBilin m 1) (gmmfBotSubmodule m) := h2
      have h3' : Module.finrank (ZMod 3) (gmmfBotSubmodule m) =
          Module.finrank (ZMod 3) (Fin m → ZMod 3) +
            Module.finrank (ZMod 3) (⊥ : Submodule (ZMod 3) (Fin 1 → ZMod 3)) +
            Module.finrank (ZMod 3) (Fin 1 → ZMod 3) := h3
      refine ⟨h1', h2', ?_⟩
      rw [h3', Module.finrank_pi, Fintype.card_fin, finrank_bot, Module.finrank_pi,
        Fintype.card_fin]
    · have hU : ((⊥ : Submodule (ZMod 3) (Fin 1 → ZMod 3)) : Set (Fin 1 → ZMod 3)) =
          gmmfPosIndexSet B₁ fFam := by
        have hidx' : gmmfPosIndexSet B₁ fFam = {0} := hidx_eq
        rw [hidx']; ext z; simp
      obtain ⟨h1, h2, h3⟩ := pelenGMMF_posSet_submodule (B₁ := B₁) (B₂ := B₂) (by decide)
        hB₁_symm hB₁_nd hB₂_symm hB₂_nd hwr_all hU (isNonDegenerateSubspace_bot_dotProduct 1)
      have h1' : (gmmfBotSubmodule m :
          Set ((Fin m → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) =
          paryBentPosSet (gmmfDotBilin m 1) (pelenGMMF B₂ fFam) := h1
      have h2' : IsNonDegenerateSubspace (gmmfDotBilin m 1) (gmmfBotSubmodule m) := h2
      have h3' : Module.finrank (ZMod 3) (gmmfBotSubmodule m) =
          Module.finrank (ZMod 3) (Fin m → ZMod 3) +
            Module.finrank (ZMod 3) (⊥ : Submodule (ZMod 3) (Fin 1 → ZMod 3)) +
            Module.finrank (ZMod 3) (Fin 1 → ZMod 3) := h3
      refine ⟨h1', h2', ?_⟩
      rw [h3', Module.finrank_pi, Fintype.card_fin, finrank_bot, Module.finrank_pi,
        Fintype.card_fin]
  refine ⟨⟨by rw [hf₀]; exact hwr0, ?_, fun x ↦ by rw [hf₀]; exact hdu0 x⟩,
    fun z hz ↦ ⟨hwr_all z, ?_, fun x ↦ by rw [hf₁ z hz]; simpa using hdu1 x⟩,
    hnwr, hdualBent, ?_, hevF, ?_, hidx_eq, hW_props.1, hW_props.2.1, hW_props.2.2,
    fun x y z ↦ ?_⟩
  · cases targetPos <;> exact ⟨(hwr_all 0).1, hsign0⟩
  · cases targetPos <;> exact ⟨(hwr_all z).1, hsign1 z hz⟩
  · cases targetPos <;> exact ⟨hbentF, (hsignF 0 0 0).trans hsign0⟩
  · change pelenGMMF B₂ fFam (0, 0, 0) = c₀; simp [pelenGMMF_def, hf₀, quadForm_zero]
  · change paryBentDual (gmmfDotBilin m 1) (pelenGMMF B₂ fFam) (x, y, z) =
      paryBentDual B₁ (fFam y) x - y 0 * z 0
    rw [hdualF x y z]; simp [B₂, dotBilin3, dotProductBilin_apply_apply, dotProduct]

private abbrev SixVarPosCodeSummary
    (fFam : (Fin 1 → ZMod 3) → (Fin 4 → ZMod 3) → ZMod 3) (c₀ : ZMod 3) : Prop :=
  let B := gmmfDotBilin 4 1
  let S := bentPosPreimage B (pelenGMMF (dotBilin3 1) fFam) c₀
  let C := genericEvalCode B S
  Fintype.card (nonzeroSubset S) = 98 ∧ Module.finrank (ZMod 3) C = 5 ∧
    Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 54 ∧ IsTWeightCode C 3 ∧
    ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
      if w = 0 then 1 else if w = 54 then 32 else if w = 66 then 162
      else if w = 72 then 48 else 0

private lemma sixVarPosCode_of_subspace (fFam : (Fin 1 → ZMod 3) → (Fin 4 → ZMod 3) → ZMod 3)
    (c₀ : ZMod 3) (W : Submodule (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)))
    (hnwr : IsNonWeaklyRegularBent (gmmfDotBilin 4 1) (pelenGMMF (dotBilin3 1) fFam))
    (hdual : IsPAryDualBent (gmmfDotBilin 4 1) (pelenGMMF (dotBilin3 1) fFam))
    (hev : ∀ v, pelenGMMF (dotBilin3 1) fFam v = pelenGMMF (dotBilin3 1) fFam (-v))
    (hF0 : pelenGMMF (dotBilin3 1) fFam 0 = c₀)
    (hW_set : (W : Set _) = paryBentPosSet (gmmfDotBilin 4 1) (pelenGMMF (dotBilin3 1) fFam))
    (hW_nd : IsNonDegenerateSubspace (gmmfDotBilin 4 1) W)
    (hW_dim : Module.finrank (ZMod 3) W = 5) :
    SixVarPosCodeSummary fFam c₀ := by
  classical
  obtain ⟨hB_symm, hB_nd, hdimV⟩ := gmmf_space_props 4 1
  have hn_even : Even (Module.finrank (ZMod 3)
      ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hdimV]; decide
  have hr_ge : Module.finrank (ZMod 3)
      ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) / 2 + 1 ≤
      Module.finrank (ZMod 3) W := by rw [hdimV, hW_dim]; decide
  have hcode := posSubspaceCode_even_threeWeight hB_symm hB_nd hn_even hnwr hdual hev W hW_set hW_nd
    hr_ge
  dsimp only at hcode ⊢; rw [hF0, hdimV, hW_dim] at hcode
  obtain ⟨hlen, _, hdimC, _, hw_dist, htwt, hmindist⟩ := hcode
  rw [show 3 ^ (5 - 1) - 3 ^ ((4 + 2 * 1) / 2 - 1) + 3 ^ ((4 + 2 * 1) / 2) - 1 = 98 by
      norm_num] at hlen
  rw [show 2 * 3 ^ (5 - 2) = 54 by norm_num] at hmindist
  refine ⟨hlen, hdimC, hmindist, htwt, fun w ↦ ?_⟩
  have hw := hw_dist w
  rw [show 3 ^ (2 * 5 - (4 + 2 * 1) - 1) - 3 ^ (5 - (4 + 2 * 1) / 2 - 1) +
      3 ^ (5 - (4 + 2 * 1) / 2) - 1 = 32 by norm_num,
    show 2 * 3 ^ (2 * 5 - (4 + 2 * 1) - 1) - 2 * 3 ^ (5 - (4 + 2 * 1) / 2 - 1) = 48 by norm_num,
    show 3 ^ 5 - 3 ^ (2 * 5 - (4 + 2 * 1)) = 162 by norm_num,
    show 2 * 3 ^ (5 - 2) = 54 by norm_num,
    show 2 * (3 ^ (5 - 2) + 3 ^ ((4 + 2 * 1) / 2 - 1)) = 72 by norm_num,
    show 2 * (3 ^ (5 - 2) - 3 ^ ((4 + 2 * 1) / 2 - 2) + 3 ^ ((4 + 2 * 1) / 2 - 1)) = 66 by
      norm_num] at hw
  rw [hw]
  split_ifs <;> first | rfl | omega

end SharedGMMFExampleHelpers

/-! ### Six-Variable GMMF Bent Functions on $B_+(F)$ ($m = 4, s = 1, n = 6, r = 5$) -/

section EvenSixVarPosExamples

/-- Fiber family $f^{(z)} : \mathbb{F}_3^4 \to \mathbb{F}_3$ ($z \in \mathbb{F}_3^1$) with
$f^{(0)}(x) = 2x_0^2 + 2x_1^2 + x_2^2 + x_3^2$ and
$f^{(1)}(x) = f^{(2)}(x) = x_0^2 + x_1^2 + 2x_2^2 + x_3^2$. -/
def ex1Fibers (z : Fin 1 → ZMod 3) (x : Fin 4 → ZMod 3) : ZMod 3 :=
  if z = 0 then 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  else x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2

/-- Six-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex1Fibers` ($j_0 = 0$). -/
def ex1Bent : ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 1) ex1Fibers

private lemma ex1Fibers_eq_quadForm :
    (∀ z x, ex1Fibers z x =
      if z = 0 then quadForm ![2, 2, 1, 1] x + 0 else quadForm ![1, 1, 2, 1] x) ∧
    ex1Fibers 0 = (fun x ↦ quadForm ![2, 2, 1, 1] x + 0) ∧
    ∀ z : Fin 1 → ZMod 3, z ≠ 0 → ex1Fibers z = quadForm ![1, 1, 2, 1] :=
  ⟨fun z x ↦ by split_ifs <;> simp [ex1Fibers, quadForm_def, Fin.sum_univ_four, *],
   funext fun x ↦ by simp [ex1Fibers, quadForm_def, Fin.sum_univ_four],
   fun z hz ↦ funext fun x ↦ by simp [ex1Fibers, hz, quadForm_def, Fin.sum_univ_four]⟩

/-- Fiber weak regularity, KSW types and duals, Lagrange interpolation, and closed-form polynomial
identities for `ex1Bent` and its KSW dual. -/
theorem ex1Fibers_and_polynomials :
    let B₁ := dotBilin3 4
    let B := gmmfDotBilin 4 1
    (IsWeaklyRegularBent B₁ (ex1Fibers 0) ∧ IsBentTypePlus B₁ (ex1Fibers 0) ∧
      ∀ x, paryBentDual B₁ (ex1Fibers 0) x = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (ex1Fibers z) ∧ IsBentTypeMinus B₁ (ex1Fibers z) ∧
      ∀ x, paryBentDual B₁ (ex1Fibers z) x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2) ∧
    (∀ x y z, ex1Bent (x, y, z) =
      -(ex1Fibers 0 x * (z 0 - 1) * (z 0 - 2) +
        (ex1Fibers ![1] x + y 0) * z 0 * (z 0 - 2) +
        (ex1Fibers ![2] x + 2 * y 0) * z 0 * (z 0 - 1))) ∧
    (∀ x y z, ex1Bent (x, y, z) =
      2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 * z 0 ^ 2 + 2 * x 1 ^ 2 +
        x 2 ^ 2 * z 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + y 0 * z 0) ∧
    (∀ x y z, paryBentDual B ex1Bent (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + x 1 ^ 2 * y 0 ^ 2 + x 1 ^ 2 +
        2 * x 2 ^ 2 * y 0 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * y 0 * z 0) := by
  obtain ⟨hdef, hf₀, hf₁⟩ := ex1Fibers_eq_quadForm
  obtain ⟨⟨hwr0, hp0, hdu0⟩, hfib1, _, _, _, _, _, _, _, _, _, hdualF⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 true (by decide) (by decide) hf₀ hf₁
  have hdu0' (x : Fin 4 → ZMod 3) :
      paryBentDual (dotBilin3 4) (ex1Fibers 0) x =
        x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 := by
    rw [hdu0 x, quadForm_def, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  have hdu1' (z : Fin 1 → ZMod 3) (hz : z ≠ 0) (x : Fin 4 → ZMod 3) :
      paryBentDual (dotBilin3 4) (ex1Fibers z) x =
        2 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 := by
    rw [(hfib1 z hz).2.2 x, quadForm_def, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  refine ⟨⟨hwr0, hp0, hdu0'⟩, fun z hz ↦ ⟨(hfib1 z hz).1, (hfib1 z hz).2.1, hdu1' z hz⟩,
    twoBranch_lagrange ex1Fibers, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ex1Bent, twoBranch_poly_eval _ _ 0 hdef, quadForm_def, quadForm_def, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero, add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  · rw [ex1Bent, twoBranch_dual_eval _ _ 0 hdu0 (fun z hz ↦ (hfib1 z hz).2.2) hdualF,
      quadForm_def, quadForm_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero,
      add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

/-- Non-weak regularity, dual-bentness, $5$-dimensional non-degenerate sign-set subspace
$B_+(\text{`ex1Bent`}) = \mathbb{F}_3^4 \times \{0\} \times \mathbb{F}_3$, and $[98, 5, 54]_3$
three-weight code parameters and weight distribution of $\mathcal{C}_{C_0(\text{`ex1Bent`})}$. -/
theorem ex1Bent_and_code :
    let B₁ := dotBilin3 4
    let B := gmmfDotBilin 4 1
    let S := bentPosPreimage B ex1Bent 0
    let C := genericEvalCode B S
    IsNonWeaklyRegularBent B ex1Bent ∧ IsPAryDualBent B ex1Bent ∧ IsBentTypePlus B ex1Bent ∧
      (∀ v, ex1Bent v = ex1Bent (-v)) ∧ ex1Bent 0 = 0 ∧ gmmfPosIndexSet B₁ ex1Fibers = {0} ∧
      (∃ W : Submodule (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)),
        (W : Set _) = paryBentPosSet B ex1Bent ∧ IsNonDegenerateSubspace B W ∧
        Module.finrank (ZMod 3) W = 5) ∧
      Fintype.card (nonzeroSubset S) = 98 ∧ Module.finrank (ZMod 3) C = 5 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 54 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 54 then 32 else if w = 66 then 162
        else if w = 72 then 48 else 0 := by
  classical
  obtain ⟨_, hf₀, hf₁⟩ := ex1Fibers_eq_quadForm
  obtain ⟨_, _, hnwr, hdual, hplus, hev, hF0, hidx, hW_set, hW_nd, hW_dim, _⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 true (by decide) (by decide) hf₀ hf₁
  exact ⟨hnwr, hdual, hplus, hev, hF0, hidx, ⟨gmmfBotSubmodule 4, hW_set, hW_nd, hW_dim⟩,
    sixVarPosCode_of_subspace ex1Fibers 0 (gmmfBotSubmodule 4) hnwr hdual hev hF0 hW_set
      hW_nd hW_dim⟩

/-- Fiber family $f^{(z)} : \mathbb{F}_3^4 \to \mathbb{F}_3$ ($z \in \mathbb{F}_3^1$) with
$f^{(0)}(x) = x_0^2 + 2x_1^2 + 2x_2^2 + x_3^2 + 1$ and
$f^{(1)}(x) = f^{(2)}(x) = 2x_0^2 + 2x_1^2 + 2x_2^2 + x_3^2$. -/
def ex2Fibers (z : Fin 1 → ZMod 3) (x : Fin 4 → ZMod 3) : ZMod 3 :=
  if z = 0 then x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2 + 1
  else 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2

/-- Six-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex2Fibers` ($j_0 = 1$). -/
def ex2Bent : ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 1) ex2Fibers

private lemma ex2Fibers_eq_quadForm :
    (∀ z x, ex2Fibers z x =
      if z = 0 then quadForm ![1, 2, 2, 1] x + 1 else quadForm ![2, 2, 2, 1] x) ∧
    ex2Fibers 0 = (fun x ↦ quadForm ![1, 2, 2, 1] x + 1) ∧
    ∀ z : Fin 1 → ZMod 3, z ≠ 0 → ex2Fibers z = quadForm ![2, 2, 2, 1] :=
  ⟨fun z x ↦ by split_ifs <;> simp [ex2Fibers, quadForm_def, Fin.sum_univ_four, *],
   funext fun x ↦ by simp [ex2Fibers, quadForm_def, Fin.sum_univ_four],
   fun z hz ↦ funext fun x ↦ by simp [ex2Fibers, hz, quadForm_def, Fin.sum_univ_four]⟩

/-- Fiber weak regularity, KSW types and duals, Lagrange interpolation, and closed-form polynomial
identities for `ex2Bent` and its KSW dual. -/
theorem ex2Fibers_and_polynomials :
    let B₁ := dotBilin3 4
    let B := gmmfDotBilin 4 1
    (IsWeaklyRegularBent B₁ (ex2Fibers 0) ∧ IsBentTypePlus B₁ (ex2Fibers 0) ∧
      ∀ x, paryBentDual B₁ (ex2Fibers 0) x = 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 + 1) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (ex2Fibers z) ∧ IsBentTypeMinus B₁ (ex2Fibers z) ∧
      ∀ x, paryBentDual B₁ (ex2Fibers z) x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2) ∧
    (∀ x y z, ex2Bent (x, y, z) =
      -(ex2Fibers 0 x * (z 0 - 1) * (z 0 - 2) +
        (ex2Fibers ![1] x + y 0) * z 0 * (z 0 - 2) +
        (ex2Fibers ![2] x + 2 * y 0) * z 0 * (z 0 - 1))) ∧
    (∀ x y z, ex2Bent (x, y, z) =
      x 0 ^ 2 * z 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2 +
        y 0 * z 0 + 2 * z 0 ^ 2 + 1) ∧
    (∀ x y z, paryBentDual B ex2Bent (x, y, z) =
      2 * x 0 ^ 2 * y 0 ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * y 0 ^ 2 + x 2 ^ 2 +
        2 * x 3 ^ 2 + 2 * y 0 * z 0 + 1) := by
  obtain ⟨hdef, hf₀, hf₁⟩ := ex2Fibers_eq_quadForm
  obtain ⟨⟨hwr0, hp0, hdu0⟩, hfib1, _, _, _, _, _, _, _, _, _, hdualF⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 1 true (by decide) (by decide) hf₀ hf₁
  have hdu0' (x : Fin 4 → ZMod 3) :
      paryBentDual (dotBilin3 4) (ex2Fibers 0) x =
        2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 + 1 := by
    rw [hdu0 x, quadForm_def, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val, add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  have hdu1' (z : Fin 1 → ZMod 3) (hz : z ≠ 0) (x : Fin 4 → ZMod 3) :
      paryBentDual (dotBilin3 4) (ex2Fibers z) x =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 := by
    rw [(hfib1 z hz).2.2 x, quadForm_def, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  refine ⟨⟨hwr0, hp0, hdu0'⟩, fun z hz ↦ ⟨(hfib1 z hz).1, (hfib1 z hz).2.1, hdu1' z hz⟩,
    twoBranch_lagrange ex2Fibers, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ex2Bent, twoBranch_poly_eval _ _ 1 hdef, quadForm_def, quadForm_def, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  · rw [ex2Bent, twoBranch_dual_eval _ _ 1 hdu0 (fun z hz ↦ (hfib1 z hz).2.2) hdualF,
      quadForm_def, quadForm_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

/-- Counterexample to the omitted `+ 1` constant in Example 2's printed dual $(f^{(0)})^*$
(`main.tex:720`): at $x_0 = 0 \in \mathbb{F}_3^4$, `paryBentDual (dotBilin3 4) (ex2Fibers 0) 0 = 1`,
whereas the printed expression $2x_1^2 + x_2^2 + x_3^2 + 2x_4^2$ evaluates to $0$. -/
theorem ex2Fiber0_dual_printed_formula_ne :
    let B₁ := dotBilin3 4
    let x₀ : Fin 4 → ZMod 3 := 0
    paryBentDual B₁ (ex2Fibers 0) x₀ = 1 ∧
      (2 * x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2 + 2 * x₀ 3 ^ 2 : ZMod 3) = 0 ∧
      paryBentDual B₁ (ex2Fibers 0) x₀ ≠
        2 * x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2 + 2 * x₀ 3 ^ 2 := by
  have h := ex2Fibers_and_polynomials.1.2.2 0
  refine ⟨by simpa using h, by decide, ?_⟩
  rw [h]
  decide

/-- Non-weak regularity, dual-bentness, $5$-dimensional non-degenerate sign-set subspace
$B_+(\text{`ex2Bent`}) = \mathbb{F}_3^4 \times \{0\} \times \mathbb{F}_3$, and $[98, 5, 54]_3$
three-weight code parameters and weight distribution of $\mathcal{C}_{C_1(\text{`ex2Bent`})}$. -/
theorem ex2Bent_and_code :
    let B₁ := dotBilin3 4
    let B := gmmfDotBilin 4 1
    let S := bentPosPreimage B ex2Bent 1
    let C := genericEvalCode B S
    IsNonWeaklyRegularBent B ex2Bent ∧ IsPAryDualBent B ex2Bent ∧ IsBentTypePlus B ex2Bent ∧
      (∀ v, ex2Bent v = ex2Bent (-v)) ∧ ex2Bent 0 = 1 ∧ gmmfPosIndexSet B₁ ex2Fibers = {0} ∧
      (∃ W : Submodule (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)),
        (W : Set _) = paryBentPosSet B ex2Bent ∧ IsNonDegenerateSubspace B W ∧
        Module.finrank (ZMod 3) W = 5) ∧
      Fintype.card (nonzeroSubset S) = 98 ∧ Module.finrank (ZMod 3) C = 5 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 54 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 54 then 32 else if w = 66 then 162
        else if w = 72 then 48 else 0 := by
  classical
  obtain ⟨_, hf₀, hf₁⟩ := ex2Fibers_eq_quadForm
  obtain ⟨_, _, hnwr, hdual, hplus, hev, hF0, hidx, hW_set, hW_nd, hW_dim, _⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 1 true (by decide) (by decide) hf₀ hf₁
  exact ⟨hnwr, hdual, hplus, hev, hF0, hidx, ⟨gmmfBotSubmodule 4, hW_set, hW_nd, hW_dim⟩,
    sixVarPosCode_of_subspace ex2Fibers 1 (gmmfBotSubmodule 4) hnwr hdual hev hF0 hW_set
      hW_nd hW_dim⟩

end EvenSixVarPosExamples

/-! ### Eight-Variable GMMF Bent Function on $B_-(F)$ ($m = 6, s = 1, n = 8, r = 7$) -/

section EvenEightVarNegExample

/-- Fiber family $f^{(z)} : \mathbb{F}_3^6 \to \mathbb{F}_3$ ($z \in \mathbb{F}_3^1$) with
$f^{(0)}(x) = 2x_0^2 + 2x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2$ and
$f^{(1)}(x) = f^{(2)}(x) = x_0^2 + 2x_1^2 + 2x_2^2 + 2x_3^2 + x_4^2 + x_5^2$. -/
def ex5Fibers (z : Fin 1 → ZMod 3) (x : Fin 6 → ZMod 3) : ZMod 3 :=
  if z = 0 then 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2
  else x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2

/-- Eight-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex5Fibers` ($m = 6, s = 1, j_0 = 0$). -/
def ex5Bent : ((Fin 6 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 1) ex5Fibers

private lemma ex5Fibers_eq_quadForm :
    (∀ z x, ex5Fibers z x =
      if z = 0 then quadForm ![2, 2, 1, 1, 1, 1] x + 0 else quadForm ![1, 2, 2, 2, 1, 1] x) ∧
    ex5Fibers 0 = (fun x ↦ quadForm ![2, 2, 1, 1, 1, 1] x + 0) ∧
    ∀ z : Fin 1 → ZMod 3, z ≠ 0 → ex5Fibers z = quadForm ![1, 2, 2, 2, 1, 1] :=
  ⟨fun z x ↦ by split_ifs <;> simp [ex5Fibers, quadForm_def, Fin.sum_univ_six, *],
   funext fun x ↦ by simp [ex5Fibers, quadForm_def, Fin.sum_univ_six],
   fun z hz ↦ funext fun x ↦ by simp [ex5Fibers, hz, quadForm_def, Fin.sum_univ_six]⟩

/-- Fiber weak regularity, KSW types and duals, Lagrange interpolation, and closed-form polynomial
identities for `ex5Bent` and its KSW dual. -/
theorem ex5Fibers_and_polynomials :
    let B₁ := dotBilin3 6
    let B := gmmfDotBilin 6 1
    (IsWeaklyRegularBent B₁ (ex5Fibers 0) ∧ IsBentTypeMinus B₁ (ex5Fibers 0) ∧
      ∀ x, paryBentDual B₁ (ex5Fibers 0) x =
        x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 + 2 * x 5 ^ 2) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (ex5Fibers z) ∧ IsBentTypePlus B₁ (ex5Fibers z) ∧
      ∀ x, paryBentDual B₁ (ex5Fibers z) x =
        2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 4 ^ 2 + 2 * x 5 ^ 2) ∧
    (∀ x y z, ex5Bent (x, y, z) =
      -(ex5Fibers 0 x * (z 0 - 1) * (z 0 - 2) +
        (ex5Fibers ![1] x + y 0) * z 0 * (z 0 - 2) +
        (ex5Fibers ![2] x + 2 * y 0) * z 0 * (z 0 - 1))) ∧
    (∀ x y z, ex5Bent (x, y, z) =
      2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + x 3 ^ 2 * z 0 ^ 2 + 2 * x 1 ^ 2 +
        x 2 ^ 2 * z 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + y 0 * z 0) ∧
    (∀ x y z, paryBentDual B ex5Bent (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 3 ^ 2 * y 0 ^ 2 + x 1 ^ 2 +
        2 * x 2 ^ 2 * y 0 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 + 2 * x 5 ^ 2 +
        2 * y 0 * z 0) := by
  obtain ⟨hdef, hf₀, hf₁⟩ := ex5Fibers_eq_quadForm
  obtain ⟨⟨hwr0, hm0, hdu0⟩, hfib1, _, _, _, _, _, _, _, _, _, hdualF⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 false (by decide) (by decide) hf₀ hf₁
  have hdu0' (x : Fin 6 → ZMod 3) :
      paryBentDual (dotBilin3 6) (ex5Fibers 0) x =
        x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 + 2 * x 5 ^ 2 := by
    rw [hdu0 x, quadForm_def, Fin.sum_univ_six]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  have hdu1' (z : Fin 1 → ZMod 3) (hz : z ≠ 0) (x : Fin 6 → ZMod 3) :
      paryBentDual (dotBilin3 6) (ex5Fibers z) x =
        2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 4 ^ 2 + 2 * x 5 ^ 2 := by
    rw [(hfib1 z hz).2.2 x, quadForm_def, Fin.sum_univ_six]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  refine ⟨⟨hwr0, hm0, hdu0'⟩, fun z hz ↦ ⟨(hfib1 z hz).1, (hfib1 z hz).2.1, hdu1' z hz⟩,
    twoBranch_lagrange ex5Fibers, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ex5Bent, twoBranch_poly_eval _ _ 0 hdef, quadForm_def, quadForm_def, Fin.sum_univ_six,
      Fin.sum_univ_six]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero, add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  · rw [ex5Bent, twoBranch_dual_eval _ _ 0 hdu0 (fun z hz ↦ (hfib1 z hz).2.2) hdualF,
      quadForm_def, quadForm_def, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero,
      add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

/-- Non-weak regularity, dual-bentness, $7$-dimensional non-degenerate sign-set subspace
$B_-(\text{`ex5Bent`}) = \mathbb{F}_3^6 \times \{0\} \times \mathbb{F}_3$, and $[756, 7, 486]_3$
three-weight code parameters and weight distribution of $\mathcal{C}_{D_2(\text{`ex5Bent`})}$. -/
theorem ex5Bent_and_code :
    let B₁ := dotBilin3 6
    let B := gmmfDotBilin 6 1
    let S := bentNegPreimage B ex5Bent 2
    let C := genericEvalCode B S
    IsNonWeaklyRegularBent B ex5Bent ∧ IsPAryDualBent B ex5Bent ∧ IsBentTypeMinus B ex5Bent ∧
      (∀ v, ex5Bent v = ex5Bent (-v)) ∧ ex5Bent 0 = 0 ∧ gmmfNegIndexSet B₁ ex5Fibers = {0} ∧
      (∃ W : Submodule (ZMod 3) ((Fin 6 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)),
        (W : Set _) = paryBentNegSet B ex5Bent ∧ IsNonDegenerateSubspace B W ∧
        Module.finrank (ZMod 3) W = 7) ∧
      Fintype.card (nonzeroSubset S) = 756 ∧ Module.finrank (ZMod 3) C = 7 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 486 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 486 then 476 else if w = 504 then 1458
        else if w = 540 then 252 else 0 := by
  classical
  obtain ⟨_, hf₀, hf₁⟩ := ex5Fibers_eq_quadForm
  obtain ⟨_, _, hnwr, hdual, hminus, hev, hF0, hidx, hW_set, hW_nd, hW_dim, _⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 false (by decide) (by decide) hf₀ hf₁
  obtain ⟨hB_symm, hB_nd, hdimV⟩ := gmmf_space_props 6 1
  have hn_even : Even (Module.finrank (ZMod 3)
      ((Fin 6 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hdimV]; decide
  have hr_ge : Module.finrank (ZMod 3)
      ((Fin 6 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) / 2 + 1 ≤
      Module.finrank (ZMod 3) (gmmfBotSubmodule 6) := by rw [hdimV, hW_dim]; decide
  have hcode := negSubspaceCode_even_threeWeight hB_symm hB_nd hn_even hnwr hdual hev
    (gmmfBotSubmodule 6) hW_set hW_nd hr_ge
  dsimp only at hcode ⊢; change pelenGMMF (dotBilin3 1) ex5Fibers 0 = 0 at hF0
  rw [hF0, zero_add, hdimV, hW_dim] at hcode
  obtain ⟨hlen, hdimC, _, _, _, hdist0, hdist1, hdist2, hdist3, hother, htwt, hmindist⟩ := hcode
  rw [show 3 ^ (7 - 1) + 3 ^ ((6 + 2 * 1) / 2 - 1) = 756 by norm_num] at hlen
  rw [show 2 * 3 ^ (7 - 2) = 486 by norm_num] at hmindist
  refine ⟨hnwr, hdual, hminus, hev, hF0, hidx, ⟨gmmfBotSubmodule 6, hW_set, hW_nd, hW_dim⟩,
    hlen, hdimC, hmindist, htwt, fun w ↦ ?_⟩
  rw [show 2 * 3 ^ (2 * 7 - (6 + 2 * 1) - 1) - 3 ^ (7 - (6 + 2 * 1) / 2 - 1) - 1 = 476 by
      norm_num,
    show 2 * 3 ^ (7 - 2) = 486 by norm_num] at hdist1
  rw [show 3 ^ (2 * 7 - (6 + 2 * 1) - 1) + 3 ^ (7 - (6 + 2 * 1) / 2 - 1) = 252 by norm_num,
    show 2 * (3 ^ (7 - 2) + 3 ^ ((6 + 2 * 1) / 2 - 1)) = 540 by norm_num] at hdist2
  rw [show 3 ^ 7 - 3 ^ (2 * 7 - (6 + 2 * 1)) = 1458 by norm_num,
    show 2 * (3 ^ (7 - 2) + 3 ^ ((6 + 2 * 1) / 2 - 2)) = 504 by norm_num] at hdist3
  rw [show 2 * 3 ^ (7 - 2) = 486 by norm_num,
    show 2 * (3 ^ (7 - 2) + 3 ^ ((6 + 2 * 1) / 2 - 1)) = 540 by norm_num,
    show 2 * (3 ^ (7 - 2) + 3 ^ ((6 + 2 * 1) / 2 - 2)) = 504 by norm_num] at hother
  rcases eq_or_ne w 0 with rfl | h0
  · exact hdist0
  · rcases eq_or_ne w 486 with rfl | h486
    · exact hdist1
    · rcases eq_or_ne w 504 with rfl | h504
      · exact hdist3
      · rcases eq_or_ne w 540 with rfl | h540
        · exact hdist2
        · simp only [h0, ↓reduceIte, h486, h504, h540]
          exact hother w h0 h486 h540 h504

end EvenEightVarNegExample

end Papers.arxiv_2201_07113
