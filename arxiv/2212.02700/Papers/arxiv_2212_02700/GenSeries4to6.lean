module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.GenSeriesCore
public import Papers.arxiv_2212_02700.ParallelChains4to6
public import Papers.arxiv_2212_02700.RationalIdentityDefs2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Series Closed Forms for Parallel Chain Families $C_4, C_5, C_6$

This module constructs the formal multivariate generating series `fam4Series`, `fam5Series`, and
`fam6Series` of the parallel chain grid families $C_4, C_5, C_6$ from Tables 4–6 of
`arXiv:2212.02700`, establishes their exact multiplicity extraction formulas, and proves that their
images in `K6` equal the closed-form rational functions `fam4Rat X6`, `fam5Rat X6`, and
`fam6Rat X6`.

## Main declarations

- `Papers.arxiv_2212_02700.fam4GridSet`, `Papers.arxiv_2212_02700.fam4GridOf`,
  `Papers.arxiv_2212_02700.fam4Series`, `Papers.arxiv_2212_02700.coeff_fam4Series`,
  `Papers.arxiv_2212_02700.toK6_fam4Series`.
- `Papers.arxiv_2212_02700.fam5GridSet`, `Papers.arxiv_2212_02700.fam5GridOf`,
  `Papers.arxiv_2212_02700.fam5Series`, `Papers.arxiv_2212_02700.coeff_fam5Series`,
  `Papers.arxiv_2212_02700.toK6_fam5Series`.
- `Papers.arxiv_2212_02700.fam6GridSet`, `Papers.arxiv_2212_02700.fam6GridOf`,
  `Papers.arxiv_2212_02700.fam6Series`, `Papers.arxiv_2212_02700.coeff_fam6Series`,
  `Papers.arxiv_2212_02700.toK6_fam6Series`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4,
generating series for Tables 4–6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-! ### Shared weighted-cone reindexing and affine-segment telescoping helpers -/

private abbrev w456 : Fin 5 → ℕ := ![1, 3, 6, 2, 2]

private lemma w456_pos (j : Fin 5) : 0 < w456 j := by
  fin_cases j <;> decide

private lemma sum_w456 (t : Fin 5 → ℕ) :
    ∑ j : Fin 5, t j * w456 j = t 0 + 3 * t 1 + 6 * t 2 + 2 * t 3 + 2 * t 4 := by
  simp only [Fin.sum_univ_five, w456, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma coneGap_fin5 (b : Fin 6 → ℕ) (v : Fin 5 → Fin 6 → ℕ)
    (t : Fin 5 → ℕ) (c : Fin 6) :
    coneGap b v t c =
      b c + (t 0 * v 0 c + t 1 * v 1 c + t 2 * v 2 c + t 3 * v 3 c + t 4 * v 4 c) := by
  rw [coneGap_apply, Fin.sum_univ_five]

private lemma fin5_ext {α : Type*} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  ext c; fin_cases c <;> assumption

private lemma fin6_ext {f g : Fin 6 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  ext c; fin_cases c <;> assumption

private lemma fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ j, P j := by
  intro j; fin_cases j <;> assumption

private lemma fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ c, P c := by
  intro c; fin_cases c <;> assumption

private lemma ne_of_vec6_ne {u v : Fin 6 → ℕ}
    (h : u 0 ≠ v 0 ∨ u 1 ≠ v 1 ∨ u 2 ≠ v 2 ∨ u 3 ≠ v 3 ∨ u 4 ≠ v 4 ∨ u 5 ≠ v 5) : u ≠ v := by
  intro heq
  rcases h with h | h | h | h | h | h <;> exact h (congrFun heq _)

private lemma update0_apply (t : Fin 5 → ℕ) (a : ℕ) :
    Function.update t 0 a 0 = a ∧ Function.update t 0 a 1 = t 1 ∧
      Function.update t 0 a 2 = t 2 ∧ Function.update t 0 a 3 = t 3 ∧
      Function.update t 0 a 4 = t 4 := by
  simp [Function.update]

private lemma update1_apply (t : Fin 5 → ℕ) (a : ℕ) :
    Function.update t 1 a 0 = t 0 ∧ Function.update t 1 a 1 = a ∧
      Function.update t 1 a 2 = t 2 ∧ Function.update t 1 a 3 = t 3 ∧
      Function.update t 1 a 4 = t 4 := by
  simp [Function.update]

private lemma add7_congr {α : Type*} [Add α]
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : α}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄)
    (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) (h₇ : a₇ = b₇) :
    (((((a₁ + a₂) + a₃) + a₄) + a₅) + a₆) + a₇ =
      (((((b₁ + b₂) + b₃) + b₄) + b₅) + b₆) + b₇ := by
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

private lemma add8_congr {α : Type*} [Add α]
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : α}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄)
    (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) (h₇ : a₇ = b₇) (h₈ : a₈ = b₈) :
    ((((((a₁ + a₂) + a₃) + a₄) + a₅) + a₆) + a₇) + a₈ =
      ((((((b₁ + b₂) + b₃) + b₄) + b₅) + b₆) + b₇) + b₈ := by
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

private lemma gapTuple_five_ext {n : ℕ} (a : YoungLattice 5 n) (g : Fin 6 → ℕ)
    (h0 : n - a.val 4 = g 0) (h1 : a.val 4 - a.val 3 = g 1)
    (h2 : a.val 3 - a.val 2 = g 2) (h3 : a.val 2 - a.val 1 = g 3)
    (h4 : a.val 1 - a.val 0 = g 4) (h5 : a.val 0 = g 5) :
    a.gapTuple = g := by
  have h := YoungLattice.gapTuple_five_eq a
  apply fin6_ext
  · exact h.1.trans h0
  · exact h.2.1.trans h1
  · exact h.2.2.1.trans h2
  · exact h.2.2.2.1.trans h3
  · exact h.2.2.2.2.1.trans h4
  · exact h.2.2.2.2.2.trans h5

private lemma gapTuple_five_of_coords {n : ℕ} (a : YoungLattice 5 n)
    {v0 v1 v2 v3 v4 g0 g1 g2 g3 g4 g5 : ℕ}
    (ha0 : a.val 0 = v0) (ha1 : a.val 1 = v1) (ha2 : a.val 2 = v2)
    (ha3 : a.val 3 = v3) (ha4 : a.val 4 = v4)
    (h0 : n - v4 = g0) (h1 : v4 - v3 = g1) (h2 : v3 - v2 = g2)
    (h3 : v2 - v1 = g3) (h4 : v1 - v0 = g4) (h5 : v0 = g5) :
    a.gapTuple = ![g0, g1, g2, g3, g4, g5] :=
  gapTuple_five_ext a _ (by rw [ha4, h0]; rfl) (by rw [ha4, ha3, h1]; rfl)
    (by rw [ha3, ha2, h2]; rfl) (by rw [ha2, ha1, h3]; rfl) (by rw [ha1, ha0, h4]; rfl)
    (by rw [ha0, h5]; rfl)

private def affineSeg (b : Fin 6 → ℕ) (v : Fin 5 → Fin 6 → ℕ) (δm δp : Fin 6 → ℕ)
    (t : Fin 5 → ℕ) (r : ℕ) : Fin 6 → ℕ :=
  fun c ↦ coneGap b v t c + r * δp c - r * δm c

private lemma affineSeg_step (b₀ b₁ : Fin 6 → ℕ) (v₀ v₁ : Fin 5 → Fin 6 → ℕ)
    (δm δp : Fin 6 → ℕ) (M : (Fin 5 → ℕ) → ℕ)
    (hdisj : ∀ c : Fin 6, δm c = 0 ∨ δp c = 0)
    (hend : ∀ t : Fin 5 → ℕ, ∀ c : Fin 6,
      coneGap b₀ v₀ t c + M t * δp c = coneGap b₁ v₁ t c + M t * δm c)
    (t : Fin 5 → ℕ) (r : ℕ) (hr : r < M t) :
    affineSeg b₀ v₀ δm δp t r + δp = affineSeg b₀ v₀ δm δp t (r + 1) + δm := by
  ext c
  dsimp only [Pi.add_apply, affineSeg]
  rcases hdisj c with hm | hp
  · simp only [hm, mul_zero, Nat.sub_zero, add_zero, Nat.add_mul, one_mul]
    omega
  · have he := hend t c
    simp only [hp, mul_zero, add_zero] at he ⊢
    have hle : (r + 1) * δm c ≤ M t * δm c := Nat.mul_le_mul_right _ hr
    have hmul : (r + 1) * δm c = r * δm c + δm c := by ring
    omega

private lemma affineSeg_end (b₀ b₁ : Fin 6 → ℕ) (v₀ v₁ : Fin 5 → Fin 6 → ℕ)
    (δm δp : Fin 6 → ℕ) (M : (Fin 5 → ℕ) → ℕ)
    (hend : ∀ t : Fin 5 → ℕ, ∀ c : Fin 6,
      coneGap b₀ v₀ t c + M t * δp c = coneGap b₁ v₁ t c + M t * δm c)
    (t : Fin 5 → ℕ) :
    affineSeg b₀ v₀ δm δp t (M t) = coneGap b₁ v₁ t := by
  ext c
  have he := hend t c
  dsimp only [affineSeg]
  omega

private lemma ite_of_true {c : Prop} [Decidable c] {α : Type*} {x y : α} (h : c) :
    (if c then x else y) = x := by
  simp [h]

private lemma ite_of_false {c : Prop} [Decidable c] {α : Type*} {x y : α} (h : ¬ c) :
    (if c then x else y) = y := by
  simp [h]

private lemma ite_le_right {s a x y : ℕ} (hle : a ≤ s) (heq : s = a → x = y) :
    (if s ≤ a then x else y) = y := by
  by_cases h : s ≤ a
  · rw [ite_of_true h]; exact heq (Nat.le_antisymm h hle)
  · rw [ite_of_false h]

private lemma toK6_segSeries_param_open_affine {c₀ : ℕ}
    (ℓ : (Fin 5 → ℕ) → ℕ) (g : (Fin 5 → ℕ) → ℕ → Fin 6 → ℕ)
    {δm δp b₀ b₁ : Fin 6 → ℕ} {v₀ v₁ : Fin 5 → Fin 6 → ℕ}
    (hg : ∀ t : Fin 5 → ℕ, ∀ r < ℓ t, g t r = affineSeg b₀ v₀ δm δp t r)
    (hδ : ∑ c : Fin 6, δm c = ∑ c : Fin 6, δp c := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        rfl)
    (hne : δm ≠ δp := by
      apply ne_of_vec6_ne
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide)
    (hdisj : ∀ c : Fin 6, δm c = 0 ∨ δp c = 0 := by
      apply fin6_forall <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide))
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀ := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        rfl)
    (hv₀ : ∀ j : Fin 5, ∑ c : Fin 6, v₀ j c = w456 j := by
      apply fin5_forall <;>
        (simp only [Fin.sum_univ_six, w456, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> rfl))
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀ := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        rfl)
    (hv₁ : ∀ j : Fin 5, ∑ c : Fin 6, v₁ j c = w456 j := by
      apply fin5_forall <;>
        (simp only [Fin.sum_univ_six, w456, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> rfl))
    (hend : ∀ t : Fin 5 → ℕ, ∀ c : Fin 6,
      coneGap b₀ v₀ t c + ℓ t * δp c = coneGap b₁ v₁ t c + ℓ t * δm c := by
      intro t; apply fin6_forall <;>
        (simp only [coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          ring)) :
    toK6 (segSeries (paramIdx c₀ w456)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      openSegRat X6 δm δp b₀ b₁ v₀ v₁ := by
  rw [segSeries_congr (paramIdx c₀ w456) _ _ _
    (fun _ t s ↦ affineSeg b₀ v₀ δm δp (fun j ↦ (t j).val) s)
    (fun _ _ _ ↦ rfl) (fun _ t _ s hs ↦ hg _ s hs)]
  exact toK6_segSeries_param_open c₀ w456 w456_pos ℓ (affineSeg b₀ v₀ δm δp)
    δm δp b₀ b₁ v₀ v₁ hδ hne hb₀ hv₀ hb₁ hv₁
    (affineSeg_step b₀ b₁ v₀ v₁ δm δp ℓ hdisj hend)
    (fun t ↦ by ext c; simp [affineSeg])
    (affineSeg_end b₀ b₁ v₀ v₁ δm δp ℓ hend)

private lemma toK6_segSeries_param_closed_affine {c₀ : ℕ}
    (M : (Fin 5 → ℕ) → ℕ) (g : (Fin 5 → ℕ) → ℕ → Fin 6 → ℕ)
    {δm δp b₀ b₁ : Fin 6 → ℕ} {v₀ v₁ : Fin 5 → Fin 6 → ℕ}
    (hg : ∀ t : Fin 5 → ℕ, ∀ r < M t + 1, g t r = affineSeg b₀ v₀ δm δp t r)
    (hδ : ∑ c : Fin 6, δm c = ∑ c : Fin 6, δp c := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        rfl)
    (hne : δm ≠ δp := by
      apply ne_of_vec6_ne
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide)
    (hdisj : ∀ c : Fin 6, δm c = 0 ∨ δp c = 0 := by
      apply fin6_forall <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide))
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀ := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        rfl)
    (hv₀ : ∀ j : Fin 5, ∑ c : Fin 6, v₀ j c = w456 j := by
      apply fin5_forall <;>
        (simp only [Fin.sum_univ_six, w456, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> rfl))
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀ := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        rfl)
    (hv₁ : ∀ j : Fin 5, ∑ c : Fin 6, v₁ j c = w456 j := by
      apply fin5_forall <;>
        (simp only [Fin.sum_univ_six, w456, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> rfl))
    (hend : ∀ t : Fin 5 → ℕ, ∀ c : Fin 6,
      coneGap b₀ v₀ t c + M t * δp c = coneGap b₁ v₁ t c + M t * δm c := by
      intro t; apply fin6_forall <;>
        (simp only [coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          ring)) :
    toK6 (segSeries (paramIdx c₀ w456)
        (fun _ t ↦ M (fun j ↦ (t j).val) + 1)
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      closedSegRat X6 δm δp b₀ b₁ v₀ v₁ := by
  rw [segSeries_congr (paramIdx c₀ w456) _ _ _
    (fun _ t s ↦ affineSeg b₀ v₀ δm δp (fun j ↦ (t j).val) s)
    (fun _ _ _ ↦ rfl) (fun _ t _ s hs ↦ hg _ s hs)]
  exact toK6_segSeries_param_closed c₀ w456 w456_pos M (affineSeg b₀ v₀ δm δp)
    δm δp b₀ b₁ v₀ v₁ hδ hne hb₀ hv₀ hb₁ hv₁
    (affineSeg_step b₀ b₁ v₀ v₁ δm δp M hdisj hend)
    (fun t ↦ by ext c; simp [affineSeg])
    (affineSeg_end b₀ b₁ v₀ v₁ δm δp M hend)

/-- Reindex a family of `(2 * k + u + 1) × M` grids with parameter constraint
`2 * u + c₀ + 6 * j + 4 * k + 3 * i ≤ n` onto `paramIdx c₀ ![1, 3, 6, 2, 2]`. -/
private lemma gridFamilySeries_eq_paramSegSeries (c₀ : ℕ)
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (G : ∀ n (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)),
      g ∈ (Finset.univ.filter fun g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
        2 * g.1.val + c₀ + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n) →
      RectChainGrid 5 n (2 * g.2.2.2.val + g.1.val + 1)
        (M n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val))
    (ℓ : (Fin 5 → ℕ) → ℕ) (gap : (Fin 5 → ℕ) → ℕ → Fin 6 → ℕ)
    (hM : ∀ n u i j k L p q, u ≤ 1 →
      2 * u + c₀ + 6 * j + 4 * k + 3 * i + L = n → p + q = 2 * k + u →
      M n u i j k = ℓ ![L, i, j, p, q])
    (hG : ∀ n (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
      (hg : g ∈ (Finset.univ.filter fun g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
        2 * g.1.val + c₀ + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n))
      (p : Fin (2 * g.2.2.2.val + g.1.val + 1))
      (s : Fin (M n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val)) L q,
      2 * g.1.val + c₀ + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val + L = n →
      p.val + q = 2 * g.2.2.2.val + g.1.val →
      ((G n g hg).grid p s).gapTuple = gap ![L, g.2.1.val, g.2.2.1.val, p.val, q] s.val) :
    gridFamilySeries
        (fun n ↦ Finset.univ.filter fun g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
          2 * g.1.val + c₀ + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n)
        (fun _ g ↦ 2 * g.2.2.2.val + g.1.val + 1)
        (fun n g ↦ M n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) G =
      segSeries (paramIdx c₀ w456)
        (fun _ t ↦ ℓ (fun m ↦ (t m).val))
        (fun _ t s ↦ gap (fun m ↦ (t m).val) s) := by
  rw [gridFamilySeries_eq_segSeries]
  let P := fun n ↦ (Finset.univ.filter
    fun g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
      2 * g.1.val + c₀ + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n)
  let φ : ∀ n,
      (x : Σ g : {x // x ∈ P n}, Fin (2 * g.1.2.2.2.val + g.1.1.val + 1)) →
      x ∈ (P n).attach.sigma
        (fun g ↦ (Finset.univ : Finset (Fin (2 * g.1.2.2.2.val + g.1.1.val + 1)))) →
      (Fin 5 → Fin (n + 1)) := fun n x _ ↦
    have hle : 2 * x.1.1.1.val + c₀ + 6 * x.1.1.2.2.1.val + 4 * x.1.1.2.2.2.val +
        3 * x.1.1.2.1.val ≤ n := (Finset.mem_filter.mp x.1.2).2
    have hp : x.2.val < 2 * x.1.1.2.2.2.val + x.1.1.1.val + 1 := x.2.isLt
    ![⟨n - (2 * x.1.1.1.val + c₀ + 6 * x.1.1.2.2.1.val + 4 * x.1.1.2.2.2.val +
        3 * x.1.1.2.1.val), by omega⟩,
      x.1.1.2.1, x.1.1.2.2.1,
      ⟨x.2.val, by omega⟩,
      ⟨2 * x.1.1.2.2.2.val + x.1.1.1.val - x.2.val, by omega⟩]
  have hφ_val : ∀ n x hx,
      (fun m ↦ (φ n x hx m).val) =
        ![n - (2 * x.1.1.1.val + c₀ + 6 * x.1.1.2.2.1.val + 4 * x.1.1.2.2.2.val +
            3 * x.1.1.2.1.val),
          x.1.1.2.1.val, x.1.1.2.2.1.val, x.2.val,
          2 * x.1.1.2.2.2.val + x.1.1.1.val - x.2.val] := by
    intro n x hx; ext m; fin_cases m <;> rfl
  refine segSeries_congr_bij _ (paramIdx c₀ w456) _ _ _ _ φ ?_ ?_ ?_ ?_ ?_
  · intro n x hx
    rw [mem_paramIdx]
    have hsum : ∑ j : Fin 5, (φ n x hx j).val * w456 j =
        ∑ j : Fin 5, (fun m ↦ (φ n x hx m).val) j * w456 j := rfl
    rw [hsum, hφ_val n x hx, sum_w456]
    have hle := (Finset.mem_filter.mp x.1.2).2
    have hp := x.2.isLt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x₁ hx₁ x₂ hx₂ hEq
    rcases x₁ with ⟨⟨⟨u₁, i₁, j₁, k₁⟩, h₁⟩, p₁⟩
    rcases x₂ with ⟨⟨⟨u₂, i₂, j₂, k₂⟩, h₂⟩, p₂⟩
    have hv : ∀ m : Fin 5, (φ n ⟨⟨(u₁, i₁, j₁, k₁), h₁⟩, p₁⟩ hx₁ m).val =
        (φ n ⟨⟨(u₂, i₂, j₂, k₂), h₂⟩, p₂⟩ hx₂ m).val := fun m ↦
      congrArg Fin.val (congrFun hEq m)
    have h1 := hv 1; have h2 := hv 2; have h3 := hv 3; have h4 := hv 4
    dsimp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    have hu1 := u₁.isLt; have hu2 := u₂.isLt; have hp1 := p₁.isLt; have hp2 := p₂.isLt
    have huEq : u₁ = u₂ := Fin.ext (by omega)
    have hiEq : i₁ = i₂ := Fin.ext h1
    have hjEq : j₁ = j₂ := Fin.ext h2
    have hkEq : k₁ = k₂ := Fin.ext (by omega)
    subst huEq; subst hiEq; subst hjEq; subst hkEq
    congr 1
    exact Fin.ext h3
  · intro n t ht
    rw [mem_paramIdx, sum_w456] at ht
    let u : Fin 2 := ⟨((t 3).val + (t 4).val) % 2, Nat.mod_lt _ (by omega)⟩
    let k : Fin (n + 1) := ⟨((t 3).val + (t 4).val) / 2, by omega⟩
    let g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) := (u, t 1, t 2, k)
    have hg : g ∈ P n := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, g, u, k]
      omega
    let p : Fin (2 * k.val + u.val + 1) := ⟨(t 3).val, by dsimp [u, k]; omega⟩
    have hmem : (⟨⟨g, hg⟩, p⟩ :
        Σ g : {x // x ∈ P n}, Fin (2 * g.1.2.2.2.val + g.1.1.val + 1)) ∈
        (P n).attach.sigma (fun g ↦ Finset.univ) := by simp
    refine ⟨⟨⟨g, hg⟩, p⟩, hmem, ?_⟩
    apply fin5_ext
    · exact Fin.ext (by dsimp only [φ, g, u, k, p, Matrix.cons_val_zero]; omega)
    · rfl
    · rfl
    · rfl
    · exact Fin.ext (by dsimp only [φ, g, u, k, p, Matrix.cons_val]; omega)
  · intro n x hx
    rw [hφ_val n x hx]
    have hle := (Finset.mem_filter.mp x.1.2).2
    have hp := x.2.isLt
    have hu := x.1.1.1.isLt
    exact hM n _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · intro n x hx s hs
    simp only [hs, ↓reduceDIte]
    rw [hφ_val n x hx]
    have hle := (Finset.mem_filter.mp x.1.2).2
    have hp := x.2.isLt
    exact hG n x.1.1 x.1.2 x.2 ⟨s, hs⟩ _ _ (by omega) (by omega)

/-! ### Family $C_4$ -/

/-- Parameter finset of grids `(u, i, j, k)` for parallel chain family $C_4$ at degree `n`. -/
def fam4GridSet (n : ℕ) : Finset (Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    2 * g.1.val + 4 + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n

/-- The rectangular grid in `L(5, n)` associated to `g ∈ fam4GridSet n`. -/
def fam4GridOf (n : ℕ) (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam4GridSet n) :
    RectChainGrid 5 n (2 * g.2.2.2.val + g.1.val + 1)
      (chain4Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) :=
  chain4Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
    (Nat.lt_succ_iff.mp g.1.isLt) (Finset.mem_filter.mp hg).2

/-- Formal generating series of parallel chain family $C_4$. -/
noncomputable def fam4Series : PS6 :=
  gridFamilySeries fam4GridSet (fun _ g ↦ 2 * g.2.2.2.val + g.1.val + 1)
    (fun n g ↦ chain4Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) fam4GridOf

/-- Multiplicity extraction for `fam4Series`. -/
theorem coeff_fam4Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam4Series =
      (((fam4GridSet n).attach.filter fun g ↦ a ∈ (fam4GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam4GridSet _ _ fam4GridOf n a

private def fam4LenP (t : Fin 5 → ℕ) : ℕ :=
  (((((2 * t 1 + (t 0 + t 1)) + (1 + t 0 + t 3)) + (2 + t 0 + 2 * t 2)) +
    (1 + t 0 + t 4)) + t 0) + 1

private def fam4Gap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let L := t 0; let i := t 1; let j := t 2; let p := t 3; let q := t 4
  let s₁ := 2 * i; let s₂ := s₁ + (L + i); let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (2 + L + 2 * j); let s₅ := s₄ + (1 + L + q)
  if s < s₁ then
    ![1 + L + i + 2 * j, 1 + p + q, 1 + i + 2 * j - (s + 1) / 2,
      q + (s + 1) / 2, i + p - s / 2, 1 + 2 * j + s / 2]
  else if s < s₂ then
    ![1 + L + i + 2 * j - (s - s₁), 1 + p + q + (s - s₁),
      1 + 2 * j, i + q, p, 1 + i + 2 * j]
  else if s < s₃ then
    ![1 + 2 * j, 1 + L + i + p + q - (s - s₂),
      1 + 2 * j + (s - s₂), i + q, p, 1 + i + 2 * j]
  else if s < s₄ then
    ![1 + 2 * j, i + q, 2 + L + 2 * j + p - (s - s₃),
      i + q + (s - s₃), p, 1 + i + 2 * j]
  else if s < s₅ then
    ![1 + 2 * j, i + q, p, 2 + L + i + 2 * j + q - (s - s₄),
      p + (s - s₄), 1 + i + 2 * j]
  else
    ![1 + 2 * j, i + q, p, 1 + i + 2 * j,
      1 + L + p + q - (s - s₅), 1 + i + 2 * j + (s - s₅)]

private lemma chain4Elem_gapTuple_eq (n u i j k L p q s : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (hn : 2 * u + 4 + 6 * j + 4 * k + 3 * i + L = n)
    (hpq : p + q = 2 * k + u) (hp : p < 2 * k + u + 1) (hs : s < chain4Len n u i j k) :
    (chain4Elem n u i j k hu h ⟨p, hp⟩ ⟨s, hs⟩).gapTuple = fam4Gap ![L, i, j, p, q] s := by
  have hL : n - (2 * u + 4 + 6 * j + 4 * k + 3 * i) = L := by omega
  have hq : 2 * k + u - p = q := by omega
  have ha1 : n - 2 - 2 * i - 4 * j - 2 * k - u = 2 + L + i + 2 * j + p + q := by omega
  have ha2 : n - 1 - i - 2 * j - 2 * k - u = 3 + L + 2 * i + 4 * j + p + q := by omega
  have ha3 : n - 1 - i - 2 * j - 2 * k + p - u = 3 + L + 2 * i + 4 * j + 2 * p + q := by omega
  have ha4 : n - 1 - 2 * j = 3 + L + 3 * i + 4 * j + 2 * p + 2 * q := by omega
  rw [chain4Len_def] at hs
  let a := chain4Elem n u i j k hu h ⟨p, hp⟩ ⟨s, hs⟩
  let s₁ := 2 * i; let s₂ := s₁ + (L + i); let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (2 + L + 2 * j); let s₅ := s₄ + (1 + L + q)
  have hc0 : a.val 0 = if s ≤ s₁ then 1 + 2 * j + s / 2
      else if s ≤ s₅ then 1 + i + 2 * j else 1 + i + 2 * j + (s - s₅) := by
    rw [chain4Elem_val_zero, chain4Coord0_def]; simp only [hL, hq]; rfl
  have hc1 : a.val 1 = if s ≤ s₄ then 1 + i + 2 * j + p
      else if s ≤ s₅ then 1 + i + 2 * j + p + (s - s₄) else 2 + L + i + 2 * j + p + q := by
    rw [chain4Elem_val_one, chain4Coord1_def]; simp only [hL, hq, ha1]; rfl
  have hc2 : a.val 2 = if s ≤ s₁ then 1 + i + 2 * j + 2 * k + u + (s + 1) / 2
      else if s ≤ s₃ then 1 + 2 * i + 2 * j + 2 * k + u
      else if s ≤ s₄ then 1 + 2 * i + 2 * j + 2 * k + u + (s - s₃)
      else 3 + L + 2 * i + 4 * j + p + q := by
    rw [chain4Elem_val_two, chain4Coord2_def]; simp only [hL, ha2]; rfl
  have hc3 : a.val 3 = if s ≤ s₂ then 2 + 2 * i + 4 * j + 2 * k + u
      else if s ≤ s₃ then 2 + 2 * i + 4 * j + 2 * k + u + (s - s₂)
      else 3 + L + 2 * i + 4 * j + 2 * p + q := by
    rw [chain4Elem_val_three, chain4Coord3_def]; simp only [hL, ha3]; rfl
  have hc4 : a.val 4 = if s ≤ s₁ then 3 + 2 * i + 4 * j + 4 * k + 2 * u
      else if s ≤ s₂ then 3 + 2 * i + 4 * j + 4 * k + 2 * u + (s - s₁)
      else 3 + L + 3 * i + 4 * j + 2 * p + 2 * q := by
    rw [chain4Elem_val_four, chain4Coord4_def]; simp only [hL, ha4]; rfl
  change a.gapTuple = _
  clear_value a
  clear hL hq ha1 ha2 ha3 ha4
  have c0_mid : s₁ ≤ s → s ≤ s₅ → a.val 0 = 1 + i + 2 * j := fun h1 h5 ↦ by
    rw [hc0, ite_of_true h5, ite_le_right h1 (fun h ↦ by omega)]
  have c1_lo : s ≤ s₄ → a.val 1 = 1 + i + 2 * j + p := fun h4 ↦ by rw [hc1, ite_of_true h4]
  have c2_mid : s₁ ≤ s → s ≤ s₃ → a.val 2 = 1 + 2 * i + 2 * j + p + q := fun h1 h3 ↦ by
    rw [hc2, ite_of_true h3, ite_le_right h1 (fun h ↦ by omega)]; omega
  have c2_hi : s₄ ≤ s → a.val 2 = 3 + L + 2 * i + 4 * j + p + q := fun h4 ↦ by
    rw [hc2, ite_le_right h4 (fun h ↦ by omega),
      ite_le_right (a := s₃) (by omega) (fun h ↦ by omega),
      ite_le_right (a := s₁) (by omega) (fun h ↦ by omega)]
  have c3_hi : s₃ ≤ s → a.val 3 = 3 + L + 2 * i + 4 * j + 2 * p + q := fun h3 ↦ by
    rw [hc3, ite_le_right h3 (fun h ↦ by omega),
      ite_le_right (a := s₂) (by omega) (fun h ↦ by omega)]
  have c4_hi : s₂ ≤ s → a.val 4 = 3 + L + 3 * i + 4 * j + 2 * p + 2 * q := fun h2 ↦ by
    rw [hc4, ite_le_right h2 (fun h ↦ by omega),
      ite_le_right (a := s₁) (by omega) (fun h ↦ by omega)]
  simp only [fam4Gap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h1 : s < s₁
  · simp only [h1, ↓reduceIte, s₁]
    exact gapTuple_five_of_coords a
      (v0 := 1 + 2 * j + s / 2) (v1 := 1 + i + 2 * j + p)
      (v2 := 1 + i + 2 * j + p + q + (s + 1) / 2)
      (v3 := 2 + 2 * i + 4 * j + p + q) (v4 := 3 + 2 * i + 4 * j + 2 * p + 2 * q)
      (by rw [hc0, ite_of_true (by omega)]) (c1_lo (by omega))
      (by rw [hc2, ite_of_true (by omega)]; omega)
      (by rw [hc3, ite_of_true (by omega)]; omega) (by rw [hc4, ite_of_true (by omega)]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h2 : s < s₂
    · simp only [h1, h2, ↓reduceIte, s₁, s₂]
      exact gapTuple_five_of_coords a
        (v0 := 1 + i + 2 * j) (v1 := 1 + i + 2 * j + p)
        (v2 := 1 + 2 * i + 2 * j + p + q) (v3 := 2 + 2 * i + 4 * j + p + q)
        (v4 := 3 + 2 * i + 4 * j + 2 * p + 2 * q + (s - s₁))
        (c0_mid (by omega) (by omega)) (c1_lo (by omega)) (c2_mid (by omega) (by omega))
        (by rw [hc3, ite_of_true (by omega)]; omega)
        (by rw [hc4, ite_of_true (by omega : s ≤ s₂), ite_le_right (by omega) (fun h ↦ by omega)]
            omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases h3 : s < s₃
      · simp only [h1, h2, h3, ↓reduceIte, s₁, s₂, s₃]
        exact gapTuple_five_of_coords a
          (v0 := 1 + i + 2 * j) (v1 := 1 + i + 2 * j + p) (v2 := 1 + 2 * i + 2 * j + p + q)
          (v3 := 2 + 2 * i + 4 * j + p + q + (s - s₂))
          (v4 := 3 + L + 3 * i + 4 * j + 2 * p + 2 * q)
          (c0_mid (by omega) (by omega)) (c1_lo (by omega)) (c2_mid (by omega) (by omega))
          (by rw [hc3, ite_of_true (by omega : s ≤ s₃), ite_le_right (by omega) (fun h ↦ by omega)]
              omega)
          (c4_hi (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases h4 : s < s₄
        · simp only [h1, h2, h3, h4, ↓reduceIte, s₁, s₂, s₃, s₄]
          exact gapTuple_five_of_coords a
            (v0 := 1 + i + 2 * j) (v1 := 1 + i + 2 * j + p)
            (v2 := 1 + 2 * i + 2 * j + p + q + (s - s₃))
            (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q)
            (v4 := 3 + L + 3 * i + 4 * j + 2 * p + 2 * q)
            (c0_mid (by omega) (by omega)) (c1_lo (by omega))
            (by rw [hc2, ite_of_true (by omega : s ≤ s₄),
                  ite_le_right (a := s₃) (by omega) (fun h ↦ by omega),
                  ite_le_right (a := s₁) (by omega) (fun h ↦ by omega)]; omega)
            (c3_hi (by omega)) (c4_hi (by omega))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases h5 : s < s₅
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, s₁, s₂, s₃, s₄, s₅]
            exact gapTuple_five_of_coords a
              (v0 := 1 + i + 2 * j) (v1 := 1 + i + 2 * j + p + (s - s₄))
              (v2 := 3 + L + 2 * i + 4 * j + p + q)
              (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q)
              (v4 := 3 + L + 3 * i + 4 * j + 2 * p + 2 * q)
              (c0_mid (by omega) (by omega))
              (by rw [hc1, ite_of_true (by omega : s ≤ s₅),
                    ite_le_right (by omega) (fun h ↦ by omega)])
              (c2_hi (by omega)) (c3_hi (by omega)) (c4_hi (by omega))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, s₁, s₂, s₃, s₄, s₅]
            exact gapTuple_five_of_coords a
              (v0 := 1 + i + 2 * j + (s - s₅)) (v1 := 2 + L + i + 2 * j + p + q)
              (v2 := 3 + L + 2 * i + 4 * j + p + q)
              (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q)
              (v4 := 3 + L + 3 * i + 4 * j + 2 * p + 2 * q)
              (by rw [hc0, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₁) (by omega) (fun h ↦ by omega)])
              (by rw [hc1, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₄) (by omega) (fun h ↦ by omega)])
              (c2_hi (by omega)) (c3_hi (by omega)) (c4_hi (by omega))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma fam4Series_eq_param :
    fam4Series = segSeries (paramIdx 4 w456)
      (fun _ t ↦ fam4LenP (fun m ↦ (t m).val))
      (fun _ t s ↦ fam4Gap (fun m ↦ (t m).val) s) := by
  refine gridFamilySeries_eq_paramSegSeries 4 chain4Len fam4GridOf fam4LenP fam4Gap ?_ ?_
  · intro n u i j k L p q hu hn hpq
    rw [chain4Len_def, fam4LenP]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n g hg p s L q hn hpq
    dsimp only [fam4GridOf]
    rw [chain4Grid_grid]
    exact chain4Elem_gapTuple_eq n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val L p.val q s.val
      (Nat.lt_succ_iff.mp g.1.isLt) (Finset.mem_filter.mp hg).2 hn hpq p.isLt s.isLt

/-- Closed-form rational generating function of parallel chain family $C_4$ in `K6`. -/
theorem toK6_fam4Series : toK6 fam4Series = fam4Rat X6 := by
  rw [fam4Series_eq_param, fam4Rat_def]
  simp only [fam4LenP]
  rw [segSeries_add, segSeries_add, segSeries_add, segSeries_add, segSeries_add, segSeries_add,
    segSeries_one]
  rw [segSeries_param_shift 4 w456 w456_pos 1 (fun t ↦ 2 * t 1) fam4Gap
    (fun t h0 ↦ by simp [h0])]
  have hshift :
      segSeries (paramIdx (4 + w456 1) w456)
          (fun _ t ↦ 2 * Function.update (fun j ↦ (t j).val) 1 ((t 1).val + 1) 1)
          (fun _ t s ↦ fam4Gap (Function.update (fun j ↦ (t j).val) 1 ((t 1).val + 1)) s) =
        segSeries (paramIdx 7 w456) (fun _ t ↦ 2 * ((t 1).val + 1))
          (fun _ t s ↦ fam4Gap (Function.update (fun j ↦ (t j).val) 1 ((t 1).val + 1)) s) :=
    segSeries_congr (paramIdx 7 w456) _ _ _ _ (fun _ t _ ↦ by simp) (fun _ _ _ _ _ ↦ rfl)
  rw [hshift, segSeries_two_mul]
  simp only [map_add]
  apply add8_congr
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 1)
      (fun t r ↦ fam4Gap (Function.update t 1 (t 1 + 1)) (2 * r)) ?_
    intro t r hr
    obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := update1_apply t (t 1 + 1)
    have hlt : 2 * r < 2 * (t 1 + 1) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, hu0, hu1, hu2, hu3, hu4, hlt, ↓reduceIte, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 1)
      (fun t r ↦ fam4Gap (Function.update t 1 (t 1 + 1)) (2 * r + 1)) ?_
    intro t r hr
    obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := update1_apply t (t 1 + 1)
    have hlt : 2 * r + 1 < 2 * (t 1 + 1) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, hu0, hu1, hu2, hu3, hu4, hlt, ↓reduceIte, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ t 0 + t 1)
      (fun t r ↦ fam4Gap t (2 * t 1 + r)) ?_
    intro t r hr
    have h1 : ¬ 2 * t 1 + r < 2 * t 1 := by omega
    have h2 : 2 * t 1 + r < 2 * t 1 + (t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + t 3)
      (fun t r ↦ fam4Gap t (2 * t 1 + (t 0 + t 1) + r)) ?_
    intro t r hr
    have h1 : ¬ 2 * t 1 + (t 0 + t 1) + r < 2 * t 1 := by omega
    have h2 : ¬ 2 * t 1 + (t 0 + t 1) + r < 2 * t 1 + (t 0 + t 1) := by omega
    have h3 : 2 * t 1 + (t 0 + t 1) + r < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 2 + t 0 + 2 * t 2)
      (fun t r ↦ fam4Gap t (2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + r)) ?_
    intro t r hr
    have h1 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + r < 2 * t 1 := by omega
    have h2 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + r < 2 * t 1 + (t 0 + t 1) := by omega
    have h3 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + r <
        2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) := by omega
    have h4 : 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + r <
        2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + t 4)
      (fun t r ↦ fam4Gap t (2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + r)) ?_
    intro t r hr
    have h1 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        2 * t 1 := by omega
    have h2 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        2 * t 1 + (t 0 + t 1) := by omega
    have h3 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) := by omega
    have h4 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    have h5 : 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ t 0)
      (fun t r ↦ fam4Gap t (2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) +
        (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r)) ?_
    intro t r hr
    have h1 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + r < 2 * t 1 := by omega
    have h2 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + r < 2 * t 1 + (t 0 + t 1) := by omega
    have h3 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + r < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) := by omega
    have h4 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + r < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) +
        (2 + t 0 + 2 * t 2) := by omega
    have h5 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + r < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) +
        (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_gapSeries_param 4 w456 w456_pos
      (fun t ↦ fam4Gap t (2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) +
        (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + t 0 + 0))
      _ _ (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val])
      (by apply fin5_forall <;> simp only [Fin.sum_univ_six, w456, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) ?_
    intro t
    simp only [add_zero]
    have h1 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + t 0 < 2 * t 1 := by omega
    have h2 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + t 0 < 2 * t 1 + (t 0 + t 1) := by omega
    have h3 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + t 0 < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) := by omega
    have h4 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + t 0 < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) +
        (2 + t 0 + 2 * t 2) := by omega
    have h5 : ¬ 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + t 0 < 2 * t 1 + (t 0 + t 1) + (1 + t 0 + t 3) +
        (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    apply fin6_ext <;>
      · simp only [fam4Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega

/-! ### Family $C_5$ -/

/-- Parameter finset of grids `(u, i, j, k)` for parallel chain family $C_5$ at degree `n`. -/
def fam5GridSet (n : ℕ) : Finset (Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    2 * g.1.val + 4 + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n

/-- The rectangular grid in `L(5, n)` associated to `g ∈ fam5GridSet n`. -/
def fam5GridOf (n : ℕ) (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam5GridSet n) :
    RectChainGrid 5 n (2 * g.2.2.2.val + g.1.val + 1)
      (chain5Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) :=
  chain5Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
    (Nat.lt_succ_iff.mp g.1.isLt) (Finset.mem_filter.mp hg).2

/-- Formal generating series of parallel chain family $C_5$. -/
noncomputable def fam5Series : PS6 :=
  gridFamilySeries fam5GridSet (fun _ g ↦ 2 * g.2.2.2.val + g.1.val + 1)
    (fun n g ↦ chain5Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) fam5GridOf

/-- Multiplicity extraction for `fam5Series`. -/
theorem coeff_fam5Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam5Series =
      (((fam5GridSet n).attach.filter fun g ↦ a ∈ (fam5GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam5GridSet _ _ fam5GridOf n a

private def fam5LenP (t : Fin 5 → ℕ) : ℕ :=
  ((((t 0 + (1 + t 0 + t 3)) + (1 + t 0 + 2 * t 2)) + (1 + t 0 + t 4)) + (2 + t 0 + t 1)) +
    2 * (t 1 + 1)

private def fam5Gap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let L := t 0; let i := t 1; let j := t 2; let p := t 3; let q := t 4
  let s₁ := L; let s₂ := s₁ + (1 + L + p); let s₃ := s₂ + (1 + L + 2 * j)
  let s₄ := s₃ + (1 + L + q); let s₅ := s₄ + (2 + L + i)
  if s < s₁ then
    ![1 + L + i + 2 * j - s, 1 + p + q + s, 1 + i + 2 * j, q, 1 + i + p, 2 * j]
  else if s < s₂ then
    ![1 + i + 2 * j, 1 + L + p + q - (s - s₁), 1 + i + 2 * j + (s - s₁), q, 1 + i + p, 2 * j]
  else if s < s₃ then
    ![1 + i + 2 * j, q, 2 + L + i + 2 * j + p - (s - s₂), q + (s - s₂), 1 + i + p, 2 * j]
  else if s < s₄ then
    ![1 + i + 2 * j, q, 1 + i + p, 1 + L + 2 * j + q - (s - s₃), 1 + i + p + (s - s₃), 2 * j]
  else if s < s₅ then
    ![1 + i + 2 * j, q, 1 + i + p, 2 * j, 2 + L + i + p + q - (s - s₄), 2 * j + (s - s₄)]
  else
    ![1 + i + 2 * j - (s - s₅) / 2, q + (s - s₅) / 2,
      1 + i + p - (s - s₅ + 1) / 2, 2 * j + (s - s₅ + 1) / 2, p + q, 2 + L + i + 2 * j]

private lemma chain5Elem_gapTuple_eq (n u i j k L p q s : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (hn : 2 * u + 4 + 6 * j + 4 * k + 3 * i + L = n)
    (hpq : p + q = 2 * k + u) (hp : p < 2 * k + u + 1) (hs : s < chain5Len n u i j k) :
    (chain5Elem n u i j k hu h ⟨p, hp⟩ ⟨s, hs⟩).gapTuple = fam5Gap ![L, i, j, p, q] s := by
  have hL : n - (2 * u + 4 + 6 * j + 4 * k + 3 * i) = L := by omega
  have hq : 2 * k + u - p = q := by omega
  have ha0 : n - 2 - 2 * i - 4 * j - 4 * k - 2 * u = 2 + L + i + 2 * j := by omega
  have ha1 : n - 2 - 2 * i - 4 * j - 2 * k - u = 2 + L + i + 2 * j + p + q := by omega
  have ha2 : n - 2 - 2 * i - 2 * j - 2 * k - u = 2 + L + i + 4 * j + p + q := by omega
  have ha3 : n - 1 - i - 2 * j - 2 * k + p - u = 3 + L + 2 * i + 4 * j + 2 * p + q := by omega
  have ha4 : n - 1 - i - 2 * j = 3 + L + 2 * i + 4 * j + 2 * p + 2 * q := by omega
  rw [chain5Len_def] at hs
  let a := chain5Elem n u i j k hu h ⟨p, hp⟩ ⟨s, hs⟩
  let s₁ := L; let s₂ := s₁ + (1 + L + p); let s₃ := s₂ + (1 + L + 2 * j)
  let s₄ := s₃ + (1 + L + q); let s₅ := s₄ + (2 + L + i)
  have hc0 : a.val 0 = if s ≤ s₄ then 2 * j else if s ≤ s₅ then 2 * j + (s - s₄)
      else 2 + L + i + 2 * j := by
    rw [chain5Elem_val_zero, chain5Coord0_def]; simp only [hL, hq, ha0]; rfl
  have hc1 : a.val 1 = if s ≤ s₃ then 1 + i + 2 * j + p
      else if s ≤ s₄ then 1 + i + 2 * j + p + (s - s₃) else 2 + L + i + 2 * j + p + q := by
    rw [chain5Elem_val_one, chain5Coord1_def]; simp only [hL, hq, ha1]; rfl
  have hc2 : a.val 2 = if s ≤ s₂ then 1 + i + 2 * j + 2 * k + u
      else if s ≤ s₃ then 1 + i + 2 * j + 2 * k + u + (s - s₂)
      else if s ≤ s₅ then 2 + L + i + 4 * j + p + q
      else 2 + L + i + 4 * j + p + q + (s - s₅ + 1) / 2 := by
    rw [chain5Elem_val_two, chain5Coord2_def]; simp only [hL, hq, ha2]; rfl
  have hc3 : a.val 3 = if s ≤ s₁ then 2 + 2 * i + 4 * j + 2 * k + u
      else if s ≤ s₂ then 2 + 2 * i + 4 * j + 2 * k + u + (s - s₁)
      else 3 + L + 2 * i + 4 * j + 2 * p + q := by
    rw [chain5Elem_val_three, chain5Coord3_def]; simp only [hL, ha3]; rfl
  have hc4 : a.val 4 = if s ≤ s₁ then 3 + 2 * i + 4 * j + 4 * k + 2 * u + s
      else if s ≤ s₅ then 3 + L + 2 * i + 4 * j + 2 * p + 2 * q
      else 3 + L + 2 * i + 4 * j + 2 * p + 2 * q + (s - s₅) / 2 := by
    rw [chain5Elem_val_four, chain5Coord4_def]; simp only [hL, hq, ha4]; rfl
  change a.gapTuple = _
  clear_value a
  clear hL hq ha0 ha1 ha2 ha3 ha4
  have c0_lo : s ≤ s₄ → a.val 0 = 2 * j := fun h4 ↦ by rw [hc0, ite_of_true h4]
  have c1_lo : s ≤ s₃ → a.val 1 = 1 + i + 2 * j + p := fun h3 ↦ by rw [hc1, ite_of_true h3]
  have c1_hi : s₄ ≤ s → a.val 1 = 2 + L + i + 2 * j + p + q := fun h4 ↦ by
    rw [hc1, ite_le_right h4 (fun h ↦ by omega),
      ite_le_right (a := s₃) (by omega) (fun h ↦ by omega)]
  have c2_lo : s ≤ s₂ → a.val 2 = 1 + i + 2 * j + p + q := fun h2 ↦ by
    rw [hc2, ite_of_true h2]; omega
  have c2_mid : s₃ ≤ s → s ≤ s₅ → a.val 2 = 2 + L + i + 4 * j + p + q := fun h3 h5 ↦ by
    rw [hc2, ite_of_true h5, ite_le_right h3 (fun h ↦ by omega),
      ite_le_right (a := s₂) (by omega) (fun h ↦ by omega)]
  have c3_hi : s₂ ≤ s → a.val 3 = 3 + L + 2 * i + 4 * j + 2 * p + q := fun h2 ↦ by
    rw [hc3, ite_le_right h2 (fun h ↦ by omega),
      ite_le_right (a := s₁) (by omega) (fun h ↦ by omega)]
  have c4_mid : s₁ ≤ s → s ≤ s₅ → a.val 4 = 3 + L + 2 * i + 4 * j + 2 * p + 2 * q := fun h1 h5 ↦ by
    rw [hc4, ite_of_true h5, ite_le_right h1 (fun h ↦ by omega)]
  simp only [fam5Gap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h1 : s < s₁
  · simp only [h1, ↓reduceIte, s₁]
    exact gapTuple_five_of_coords a
      (v0 := 2 * j) (v1 := 1 + i + 2 * j + p) (v2 := 1 + i + 2 * j + p + q)
      (v3 := 2 + 2 * i + 4 * j + p + q) (v4 := 3 + 2 * i + 4 * j + 2 * p + 2 * q + s)
      (c0_lo (by omega)) (c1_lo (by omega)) (c2_lo (by omega))
      (by rw [hc3, ite_of_true (by omega)]; omega) (by rw [hc4, ite_of_true (by omega)]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h2 : s < s₂
    · simp only [h1, h2, ↓reduceIte, s₁, s₂]
      exact gapTuple_five_of_coords a
        (v0 := 2 * j) (v1 := 1 + i + 2 * j + p) (v2 := 1 + i + 2 * j + p + q)
        (v3 := 2 + 2 * i + 4 * j + p + q + (s - s₁))
        (v4 := 3 + L + 2 * i + 4 * j + 2 * p + 2 * q)
        (c0_lo (by omega)) (c1_lo (by omega)) (c2_lo (by omega))
        (by rw [hc3, ite_of_true (by omega : s ≤ s₂), ite_le_right (by omega) (fun h ↦ by omega)]
            omega)
        (c4_mid (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases h3 : s < s₃
      · simp only [h1, h2, h3, ↓reduceIte, s₁, s₂, s₃]
        exact gapTuple_five_of_coords a
          (v0 := 2 * j) (v1 := 1 + i + 2 * j + p) (v2 := 1 + i + 2 * j + p + q + (s - s₂))
          (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q) (v4 := 3 + L + 2 * i + 4 * j + 2 * p + 2 * q)
          (c0_lo (by omega)) (c1_lo (by omega))
          (by rw [hc2, ite_of_true (by omega : s ≤ s₃), ite_le_right (by omega) (fun h ↦ by omega)]
              omega)
          (c3_hi (by omega)) (c4_mid (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases h4 : s < s₄
        · simp only [h1, h2, h3, h4, ↓reduceIte, s₁, s₂, s₃, s₄]
          exact gapTuple_five_of_coords a
            (v0 := 2 * j) (v1 := 1 + i + 2 * j + p + (s - s₃))
            (v2 := 2 + L + i + 4 * j + p + q) (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q)
            (v4 := 3 + L + 2 * i + 4 * j + 2 * p + 2 * q)
            (c0_lo (by omega))
            (by rw [hc1, ite_of_true (by omega : s ≤ s₄),
                  ite_le_right (by omega) (fun h ↦ by omega)])
            (c2_mid (by omega) (by omega)) (c3_hi (by omega)) (c4_mid (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases h5 : s < s₅
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, s₁, s₂, s₃, s₄, s₅]
            exact gapTuple_five_of_coords a
              (v0 := 2 * j + (s - s₄)) (v1 := 2 + L + i + 2 * j + p + q)
              (v2 := 2 + L + i + 4 * j + p + q) (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q)
              (v4 := 3 + L + 2 * i + 4 * j + 2 * p + 2 * q)
              (by rw [hc0, ite_of_true (by omega : s ≤ s₅),
                    ite_le_right (by omega) (fun h ↦ by omega)])
              (c1_hi (by omega)) (c2_mid (by omega) (by omega)) (c3_hi (by omega))
              (c4_mid (by omega) (by omega))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, s₁, s₂, s₃, s₄, s₅]
            exact gapTuple_five_of_coords a
              (v0 := 2 + L + i + 2 * j) (v1 := 2 + L + i + 2 * j + p + q)
              (v2 := 2 + L + i + 4 * j + p + q + (s - s₅ + 1) / 2)
              (v3 := 3 + L + 2 * i + 4 * j + 2 * p + q)
              (v4 := 3 + L + 2 * i + 4 * j + 2 * p + 2 * q + (s - s₅) / 2)
              (by rw [hc0, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₄) (by omega) (fun h ↦ by omega)])
              (c1_hi (by omega))
              (by rw [hc2, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₃) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₂) (by omega) (fun h ↦ by omega)])
              (c3_hi (by omega))
              (by rw [hc4, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₁) (by omega) (fun h ↦ by omega)])
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma fam5Series_eq_param :
    fam5Series = segSeries (paramIdx 4 w456)
      (fun _ t ↦ fam5LenP (fun m ↦ (t m).val))
      (fun _ t s ↦ fam5Gap (fun m ↦ (t m).val) s) := by
  refine gridFamilySeries_eq_paramSegSeries 4 chain5Len fam5GridOf fam5LenP fam5Gap ?_ ?_
  · intro n u i j k L p q hu hn hpq
    rw [chain5Len_def, fam5LenP]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n g hg p s L q hn hpq
    dsimp only [fam5GridOf]
    rw [chain5Grid_grid]
    exact chain5Elem_gapTuple_eq n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val L p.val q s.val
      (Nat.lt_succ_iff.mp g.1.isLt) (Finset.mem_filter.mp hg).2 hn hpq p.isLt s.isLt

/-- Closed-form rational generating function of parallel chain family $C_5$ in `K6`. -/
theorem toK6_fam5Series : toK6 fam5Series = fam5Rat X6 := by
  rw [fam5Series_eq_param, fam5Rat_def]
  simp only [fam5LenP]
  rw [segSeries_add, segSeries_add, segSeries_add, segSeries_add, segSeries_add, segSeries_two_mul]
  simp only [map_add]
  rw [← add_assoc]
  apply add7_congr
  · refine toK6_segSeries_param_open_affine (fun t ↦ t 0) fam5Gap ?_
    intro t r hr
    apply fin6_ext <;>
      · simp only [fam5Gap, hr, ↓reduceIte, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + t 3)
      (fun t r ↦ fam5Gap t (t 0 + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + r < t 0 := by omega
    have h2 : t 0 + r < t 0 + (1 + t 0 + t 3) := by omega
    apply fin6_ext <;>
      · simp only [fam5Gap, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + 2 * t 2)
      (fun t r ↦ fam5Gap t (t 0 + (1 + t 0 + t 3) + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (1 + t 0 + t 3) + r < t 0 := by omega
    have h2 : ¬ t 0 + (1 + t 0 + t 3) + r < t 0 + (1 + t 0 + t 3) := by omega
    have h3 : t 0 + (1 + t 0 + t 3) + r < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) := by omega
    apply fin6_ext <;>
      · simp only [fam5Gap, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + t 4)
      (fun t r ↦ fam5Gap t (t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + r < t 0 := by omega
    have h2 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + r < t 0 + (1 + t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + r <
        t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) := by omega
    have h4 : t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + r <
        t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    apply fin6_ext <;>
      · simp only [fam5Gap, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 2 + t 0 + t 1)
      (fun t r ↦ fam5Gap t (t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 := by omega
    have h2 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (1 + t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) := by omega
    have h4 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    have h5 : t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + (2 + t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam5Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 1)
      (fun t r ↦ fam5Gap t (t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (2 + t 0 + t 1) + 2 * r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + 2 * r < t 0 := by omega
    have h2 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + 2 * r < t 0 + (1 + t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + 2 * r < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) := by omega
    have h4 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + 2 * r < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) := by omega
    have h5 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + 2 * r < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (2 + t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam5Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 1)
      (fun t r ↦ fam5Gap t (t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (2 + t 0 + t 1) + (2 * r + 1))) ?_
    intro t r hr
    have h1 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + (2 * r + 1) < t 0 := by omega
    have h2 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + (2 * r + 1) < t 0 + (1 + t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + (2 * r + 1) < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) := by omega
    have h4 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + (2 * r + 1) < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) := by omega
    have h5 : ¬ t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (2 + t 0 + t 1) + (2 * r + 1) < t 0 + (1 + t 0 + t 3) + (1 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (2 + t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam5Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega

/-! ### Family $C_6$ -/

/-- Parameter finset of grids `(u, i, j, k)` for parallel chain family $C_6$ at degree `n`. -/
def fam6GridSet (n : ℕ) : Finset (Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    2 * g.1.val + 7 + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n

/-- The rectangular grid in `L(5, n)` associated to `g ∈ fam6GridSet n`. -/
def fam6GridOf (n : ℕ) (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam6GridSet n) :
    RectChainGrid 5 n (2 * g.2.2.2.val + g.1.val + 1)
      (chain6Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) :=
  chain6Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
    (Nat.lt_succ_iff.mp g.1.isLt) (Finset.mem_filter.mp hg).2

/-- Formal generating series of parallel chain family $C_6$. -/
noncomputable def fam6Series : PS6 :=
  gridFamilySeries fam6GridSet (fun _ g ↦ 2 * g.2.2.2.val + g.1.val + 1)
    (fun n g ↦ chain6Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) fam6GridOf

/-- Multiplicity extraction for `fam6Series`. -/
theorem coeff_fam6Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam6Series =
      (((fam6GridSet n).attach.filter fun g ↦ a ∈ (fam6GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam6GridSet _ _ fam6GridOf n a

private def fam6LenP (t : Fin 5 → ℕ) : ℕ :=
  ((((t 0 + (t 0 + t 3)) + (2 + t 0 + 2 * t 2)) + (1 + t 0 + t 4)) + (1 + t 0 + t 1)) +
    2 * (t 1 + 1)

private def fam6Gap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let L := t 0; let i := t 1; let j := t 2; let p := t 3; let q := t 4
  let s₁ := L; let s₂ := s₁ + (L + p); let s₃ := s₂ + (2 + L + 2 * j)
  let s₄ := s₃ + (1 + L + q); let s₅ := s₄ + (1 + L + i)
  if s < s₁ then
    ![1 + L + i + 2 * j - s, 2 + p + q + s, 2 + i + 2 * j, q, 1 + i + p, 1 + 2 * j]
  else if s < s₂ then
    ![2 + i + 2 * j, L + p + q - (s - s₁), 3 + i + 2 * j + (s - s₁), q, 1 + i + p, 1 + 2 * j]
  else if s < s₃ then
    ![2 + i + 2 * j, q, 3 + L + i + 2 * j + p - (s - s₂), q + (s - s₂), 1 + i + p, 1 + 2 * j]
  else if s < s₄ then
    ![2 + i + 2 * j, q, 1 + i + p, 2 + L + 2 * j + q - (s - s₃), 1 + i + p + (s - s₃), 1 + 2 * j]
  else if s < s₅ then
    ![2 + i + 2 * j, q, 1 + i + p, 1 + 2 * j, 2 + L + i + p + q - (s - s₄), 1 + 2 * j + (s - s₄)]
  else
    ![2 + i + 2 * j - (s - s₅ + 1) / 2, q + (s - s₅ + 1) / 2,
      1 + i + p - (s - s₅) / 2, 1 + 2 * j + (s - s₅) / 2, 1 + p + q, 2 + L + i + 2 * j]

private lemma chain6Elem_gapTuple_eq (n u i j k L p q s : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (hn : 2 * u + 7 + 6 * j + 4 * k + 3 * i + L = n)
    (hpq : p + q = 2 * k + u) (hp : p < 2 * k + u + 1) (hs : s < chain6Len n u i j k) :
    (chain6Elem n u i j k hu h ⟨p, hp⟩ ⟨s, hs⟩).gapTuple = fam6Gap ![L, i, j, p, q] s := by
  have hL : n - (2 * u + 7 + 6 * j + 4 * k + 3 * i) = L := by omega
  have hq : 2 * k + u - p = q := by omega
  have ha0 : n - 5 - 2 * i - 4 * j - 4 * k - 2 * u = 2 + L + i + 2 * j := by omega
  have ha1 : n - 4 - 2 * i - 4 * j - 2 * k - u = 3 + L + i + 2 * j + p + q := by omega
  have ha2 : n - 3 - 2 * i - 2 * j - 2 * k - u = 4 + L + i + 4 * j + p + q := by omega
  have ha3 : n - 2 - i - 2 * j - 2 * k + p - u = 5 + L + 2 * i + 4 * j + 2 * p + q := by omega
  have ha4 : n - 2 - i - 2 * j = 5 + L + 2 * i + 4 * j + 2 * p + 2 * q := by omega
  rw [chain6Len_def] at hs
  let a := chain6Elem n u i j k hu h ⟨p, hp⟩ ⟨s, hs⟩
  let s₁ := L; let s₂ := s₁ + (L + p); let s₃ := s₂ + (2 + L + 2 * j)
  let s₄ := s₃ + (1 + L + q); let s₅ := s₄ + (1 + L + i)
  have hc0 : a.val 0 = if s ≤ s₄ then 1 + 2 * j else if s ≤ s₅ then 1 + 2 * j + (s - s₄)
      else 2 + L + i + 2 * j := by
    rw [chain6Elem_val_zero, chain6Coord0_def]; simp only [hL, hq, ha0]; rfl
  have hc1 : a.val 1 = if s ≤ s₃ then 2 + i + 2 * j + p
      else if s ≤ s₄ then 2 + i + 2 * j + p + (s - s₃) else 3 + L + i + 2 * j + p + q := by
    rw [chain6Elem_val_one, chain6Coord1_def]; simp only [hL, hq, ha1]; rfl
  have hc2 : a.val 2 = if s ≤ s₂ then 2 + i + 2 * j + 2 * k + u
      else if s ≤ s₃ then 2 + i + 2 * j + 2 * k + u + (s - s₂)
      else if s ≤ s₅ then 4 + L + i + 4 * j + p + q
      else 4 + L + i + 4 * j + p + q + (s - s₅) / 2 := by
    rw [chain6Elem_val_two, chain6Coord2_def]; simp only [hL, hq, ha2]; rfl
  have hc3 : a.val 3 = if s < s₁ then 4 + 2 * i + 4 * j + 2 * k + u
      else if s ≤ s₂ then 5 + 2 * i + 4 * j + 2 * k + u + (s - s₁)
      else 5 + L + 2 * i + 4 * j + 2 * p + q := by
    rw [chain6Elem_val_three, chain6Coord3_def]; simp only [hL, ha3]; rfl
  have hc4 : a.val 4 = if s < s₁ then 6 + 2 * i + 4 * j + 4 * k + 2 * u + s
      else if s ≤ s₅ then 5 + L + 2 * i + 4 * j + 2 * p + 2 * q
      else 5 + L + 2 * i + 4 * j + 2 * p + 2 * q + (s - s₅ + 1) / 2 := by
    rw [chain6Elem_val_four, chain6Coord4_def]; simp only [hL, hq, ha4]; rfl
  change a.gapTuple = _
  clear_value a
  clear hL hq ha0 ha1 ha2 ha3 ha4
  have c0_lo : s ≤ s₄ → a.val 0 = 1 + 2 * j := fun h4 ↦ by rw [hc0, ite_of_true h4]
  have c1_lo : s ≤ s₃ → a.val 1 = 2 + i + 2 * j + p := fun h3 ↦ by rw [hc1, ite_of_true h3]
  have c1_hi : s₄ ≤ s → a.val 1 = 3 + L + i + 2 * j + p + q := fun h4 ↦ by
    rw [hc1, ite_le_right h4 (fun h ↦ by omega),
      ite_le_right (a := s₃) (by omega) (fun h ↦ by omega)]
  have c2_lo : s ≤ s₂ → a.val 2 = 2 + i + 2 * j + p + q := fun h2 ↦ by
    rw [hc2, ite_of_true h2]; omega
  have c2_mid : s₃ ≤ s → s ≤ s₅ → a.val 2 = 4 + L + i + 4 * j + p + q := fun h3 h5 ↦ by
    rw [hc2, ite_of_true h5, ite_le_right h3 (fun h ↦ by omega),
      ite_le_right (a := s₂) (by omega) (fun h ↦ by omega)]
  have c3_hi : ¬ s < s₁ → s₂ ≤ s → a.val 3 = 5 + L + 2 * i + 4 * j + 2 * p + q := fun h1 h2 ↦ by
    rw [hc3, ite_of_false h1, ite_le_right h2 (fun h ↦ by omega)]
  have c4_mid : ¬ s < s₁ → s ≤ s₅ → a.val 4 = 5 + L + 2 * i + 4 * j + 2 * p + 2 * q :=
    fun h1 h5 ↦ by rw [hc4, ite_of_false h1, ite_of_true h5]
  simp only [fam6Gap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h1 : s < s₁
  · simp only [h1, ↓reduceIte, s₁]
    exact gapTuple_five_of_coords a
      (v0 := 1 + 2 * j) (v1 := 2 + i + 2 * j + p) (v2 := 2 + i + 2 * j + p + q)
      (v3 := 4 + 2 * i + 4 * j + p + q) (v4 := 6 + 2 * i + 4 * j + 2 * p + 2 * q + s)
      (c0_lo (by omega)) (c1_lo (by omega)) (c2_lo (by omega))
      (by rw [hc3, ite_of_true h1]; omega) (by rw [hc4, ite_of_true h1]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h2 : s < s₂
    · simp only [h1, h2, ↓reduceIte, s₁, s₂]
      exact gapTuple_five_of_coords a
        (v0 := 1 + 2 * j) (v1 := 2 + i + 2 * j + p) (v2 := 2 + i + 2 * j + p + q)
        (v3 := 5 + 2 * i + 4 * j + p + q + (s - s₁))
        (v4 := 5 + L + 2 * i + 4 * j + 2 * p + 2 * q)
        (c0_lo (by omega)) (c1_lo (by omega)) (c2_lo (by omega))
        (by rw [hc3, ite_of_false h1, ite_of_true (by omega)]; omega) (c4_mid h1 (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases h3 : s < s₃
      · simp only [h1, h2, h3, ↓reduceIte, s₁, s₂, s₃]
        exact gapTuple_five_of_coords a
          (v0 := 1 + 2 * j) (v1 := 2 + i + 2 * j + p) (v2 := 2 + i + 2 * j + p + q + (s - s₂))
          (v3 := 5 + L + 2 * i + 4 * j + 2 * p + q) (v4 := 5 + L + 2 * i + 4 * j + 2 * p + 2 * q)
          (c0_lo (by omega)) (c1_lo (by omega))
          (by rw [hc2, ite_of_true (by omega : s ≤ s₃), ite_le_right (by omega) (fun h ↦ by omega)]
              omega)
          (c3_hi h1 (by omega)) (c4_mid h1 (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases h4 : s < s₄
        · simp only [h1, h2, h3, h4, ↓reduceIte, s₁, s₂, s₃, s₄]
          exact gapTuple_five_of_coords a
            (v0 := 1 + 2 * j) (v1 := 2 + i + 2 * j + p + (s - s₃))
            (v2 := 4 + L + i + 4 * j + p + q) (v3 := 5 + L + 2 * i + 4 * j + 2 * p + q)
            (v4 := 5 + L + 2 * i + 4 * j + 2 * p + 2 * q)
            (c0_lo (by omega))
            (by rw [hc1, ite_of_true (by omega : s ≤ s₄),
                  ite_le_right (by omega) (fun h ↦ by omega)])
            (c2_mid (by omega) (by omega)) (c3_hi h1 (by omega)) (c4_mid h1 (by omega))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases h5 : s < s₅
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, s₁, s₂, s₃, s₄, s₅]
            exact gapTuple_five_of_coords a
              (v0 := 1 + 2 * j + (s - s₄)) (v1 := 3 + L + i + 2 * j + p + q)
              (v2 := 4 + L + i + 4 * j + p + q) (v3 := 5 + L + 2 * i + 4 * j + 2 * p + q)
              (v4 := 5 + L + 2 * i + 4 * j + 2 * p + 2 * q)
              (by rw [hc0, ite_of_true (by omega : s ≤ s₅),
                    ite_le_right (by omega) (fun h ↦ by omega)])
              (c1_hi (by omega)) (c2_mid (by omega) (by omega)) (c3_hi h1 (by omega))
              (c4_mid h1 (by omega))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, s₁, s₂, s₃, s₄, s₅]
            exact gapTuple_five_of_coords a
              (v0 := 2 + L + i + 2 * j) (v1 := 3 + L + i + 2 * j + p + q)
              (v2 := 4 + L + i + 4 * j + p + q + (s - s₅) / 2)
              (v3 := 5 + L + 2 * i + 4 * j + 2 * p + q)
              (v4 := 5 + L + 2 * i + 4 * j + 2 * p + 2 * q + (s - s₅ + 1) / 2)
              (by rw [hc0, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₄) (by omega) (fun h ↦ by omega)])
              (c1_hi (by omega))
              (by rw [hc2, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₃) (by omega) (fun h ↦ by omega),
                    ite_le_right (a := s₂) (by omega) (fun h ↦ by omega)])
              (c3_hi h1 (by omega))
              (by rw [hc4, ite_of_false h1, ite_le_right (a := s₅) (by omega) (fun h ↦ by omega)])
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma fam6Series_eq_param :
    fam6Series = segSeries (paramIdx 7 w456)
      (fun _ t ↦ fam6LenP (fun m ↦ (t m).val))
      (fun _ t s ↦ fam6Gap (fun m ↦ (t m).val) s) := by
  refine gridFamilySeries_eq_paramSegSeries 7 chain6Len fam6GridOf fam6LenP fam6Gap ?_ ?_
  · intro n u i j k L p q hu hn hpq
    rw [chain6Len_def, fam6LenP]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n g hg p s L q hn hpq
    dsimp only [fam6GridOf]
    rw [chain6Grid_grid]
    exact chain6Elem_gapTuple_eq n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val L p.val q s.val
      (Nat.lt_succ_iff.mp g.1.isLt) (Finset.mem_filter.mp hg).2 hn hpq p.isLt s.isLt

/-- Closed-form rational generating function of parallel chain family $C_6$ in `K6`. -/
theorem toK6_fam6Series : toK6 fam6Series = fam6Rat X6 := by
  rw [fam6Series_eq_param, fam6Rat_def]
  simp only [fam6LenP]
  rw [segSeries_add, segSeries_add, segSeries_add, segSeries_add, segSeries_add, segSeries_two_mul]
  rw [segSeries_param_shift 7 w456 w456_pos 0 (fun t ↦ t 0) fam6Gap (fun t h0 ↦ h0)]
  have hshift :
      segSeries (paramIdx (7 + w456 0) w456)
          (fun _ t ↦ Function.update (fun j ↦ (t j).val) 0 ((t 0).val + 1) 0)
          (fun _ t s ↦ fam6Gap (Function.update (fun j ↦ (t j).val) 0 ((t 0).val + 1)) s) =
        segSeries (paramIdx 8 w456) (fun _ t ↦ (t 0).val + 1)
          (fun _ t s ↦ fam6Gap (Function.update (fun j ↦ (t j).val) 0 ((t 0).val + 1)) s) :=
    segSeries_congr (paramIdx 8 w456) _ _ _ _ (fun _ t _ ↦ by simp) (fun _ _ _ _ _ ↦ rfl)
  rw [hshift]
  simp only [map_add]
  rw [← add_assoc]
  apply add7_congr
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 0)
      (fun t r ↦ fam6Gap (Function.update t 0 (t 0 + 1)) r) ?_
    intro t r hr
    obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := update0_apply t (t 0 + 1)
    apply fin6_ext <;>
      · simp only [fam6Gap, hu0, hu1, hu2, hu3, hu4, hr, ↓reduceIte, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ t 0 + t 3)
      (fun t r ↦ fam6Gap t (t 0 + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + r < t 0 := by omega
    have h2 : t 0 + r < t 0 + (t 0 + t 3) := by omega
    apply fin6_ext <;>
      · simp only [fam6Gap, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg, coneGap_fin5,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 2 + t 0 + 2 * t 2)
      (fun t r ↦ fam6Gap t (t 0 + (t 0 + t 3) + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (t 0 + t 3) + r < t 0 := by omega
    have h2 : ¬ t 0 + (t 0 + t 3) + r < t 0 + (t 0 + t 3) := by omega
    have h3 : t 0 + (t 0 + t 3) + r < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    apply fin6_ext <;>
      · simp only [fam6Gap, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + t 4)
      (fun t r ↦ fam6Gap t (t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + r < t 0 := by omega
    have h2 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + r < t 0 + (t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    have h4 : t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + r <
        t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    apply fin6_ext <;>
      · simp only [fam6Gap, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_open_affine (fun t ↦ 1 + t 0 + t 1)
      (fun t r ↦ fam6Gap t (t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r < t 0 := by omega
    have h2 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    have h4 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) := by omega
    have h5 : t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + r <
        t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) + (1 + t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam6Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 1)
      (fun t r ↦ fam6Gap t (t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (1 + t 0 + t 1) + 2 * r)) ?_
    intro t r hr
    have h1 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + 2 * r < t 0 := by omega
    have h2 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + 2 * r < t 0 + (t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + 2 * r < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    have h4 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + 2 * r < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) := by omega
    have h5 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + 2 * r < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (1 + t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam6Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  · refine toK6_segSeries_param_closed_affine (fun t ↦ t 1)
      (fun t r ↦ fam6Gap t (t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (1 + t 0 + t 1) + (2 * r + 1))) ?_
    intro t r hr
    have h1 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + (2 * r + 1) < t 0 := by omega
    have h2 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + (2 * r + 1) < t 0 + (t 0 + t 3) := by omega
    have h3 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + (2 * r + 1) < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) := by omega
    have h4 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + (2 * r + 1) < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) := by omega
    have h5 : ¬ t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) + (1 + t 0 + t 4) +
        (1 + t 0 + t 1) + (2 * r + 1) < t 0 + (t 0 + t 3) + (2 + t 0 + 2 * t 2) +
        (1 + t 0 + t 4) + (1 + t 0 + t 1) := by omega
    apply fin6_ext <;>
      · simp only [fam6Gap, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left, affineSeg,
          coneGap_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega

end Papers.arxiv_2212_02700
