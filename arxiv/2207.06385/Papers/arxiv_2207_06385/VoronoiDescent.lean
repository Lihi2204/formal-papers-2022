module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06385.PerfectForms
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-!
# Binary Reduced Forms and Ryshkov Descent for Unary Forms

This module develops two general tools used across the paper formalization under standard Lean
axioms:

1. **Reduced rational binary quadratic forms** (`TauCeti.BinaryQuadraticForm ℚ`): an elementary
   lower bound showing that a form `f(x₁, x₂) = a x₁² + b x₁ x₂ + c x₂²` satisfying
   `0 < a`, `|b| ≤ a`, and `a ≤ c` attains its nonzero integer minimum `a` at `(±1, 0)`, together
   with a characterization of all minimal vectors when `|b| = a` or `a = c`.
2. **Ryshkov descent** (`Papers.arxiv_2207_06385.ryshkov_step` and
   `Papers.arxiv_2207_06385.exists_isPerfectUnary_min_eq_subset`): every totally positive unary
   form `a` over a totally real number field `K` admits a perfect unary form `p` with
   `unaryMin p = unaryMin a` and `minimalVectors a ⊆ minimalVectors p`, proved by induction on
   `finrank ℚ K - finrank ℚ (span ℚ {x² | x ∈ minimalVectors b})` using Minkowski's lattice point
   theorem in `K ⊗ ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 2.1 (binary form
  reduction) and Section 4 (imperfection/Ryshkov step).

## Formalization Notes

None.
-/

public section

open NumberField InfinitePlace Module TauCeti
open scoped NumberField

namespace Papers.arxiv_2207_06385

section BinaryQuadraticLowerBound

private theorem int_sq_sub_abs_mul_add_sq_ge_one {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    1 ≤ (x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr rfl)
    have hysq : (1 : ℚ) ≤ (y : ℚ) ^ 2 := by
      exact_mod_cast (by simpa [sq_abs] using
        (by nlinarith [Int.one_le_abs hy] : (1 : ℤ) ≤ |y| ^ 2) : (1 : ℤ) ≤ y ^ 2)
    simpa using hysq
  · rcases eq_or_ne y 0 with rfl | hy
    · have hxsq : (1 : ℚ) ≤ (x : ℚ) ^ 2 := by
        exact_mod_cast (by simpa [sq_abs] using
          (by nlinarith [Int.one_le_abs hx] : (1 : ℤ) ≤ |x| ^ 2) : (1 : ℤ) ≤ x ^ 2)
      simpa using hxsq
    · have hx1 : (1 : ℚ) ≤ |(x : ℚ)| := by exact_mod_cast Int.one_le_abs hx
      have hy1 : (1 : ℚ) ≤ |(y : ℚ)| := by exact_mod_cast Int.one_le_abs hy
      have hxy1 : (1 : ℚ) ≤ |(x : ℚ)| * |(y : ℚ)| := by nlinarith
      have hsqx : (x : ℚ) ^ 2 = |(x : ℚ)| ^ 2 := (sq_abs _).symm
      have hsqy : (y : ℚ) ^ 2 = |(y : ℚ)| ^ 2 := (sq_abs _).symm
      rw [hsqx, hsqy]; nlinarith

/-- Lower bound for a reduced rational `BinaryQuadraticForm ℚ`: if `0 ≤ f.a`, `|f.b| ≤ f.a`, and
`f.a ≤ f.c`, then `f.a ≤ f.eval x y` for every nonzero `(x, y) : ℤ × ℤ`. -/
theorem bqr_le_eval {f : BinaryQuadraticForm ℚ} (ha : 0 ≤ f.a) (hba : |f.b| ≤ f.a)
    (hac : f.a ≤ f.c) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    f.a ≤ f.eval (x : ℚ) (y : ℚ) := by
  have hhex := int_sq_sub_abs_mul_add_sq_ge_one hxy
  have h1 : f.a ≤ f.a * ((x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2) :=
    le_mul_of_one_le_right ha hhex
  have hneg : -(f.a * (|(x : ℚ)| * |(y : ℚ)|)) ≤ f.b * (x : ℚ) * (y : ℚ) := by
    have h1' : -(|f.b| * |(x : ℚ)| * |(y : ℚ)|) ≤ f.b * (x : ℚ) * (y : ℚ) := by
      simpa [abs_mul, mul_assoc] using neg_abs_le (f.b * (x : ℚ) * (y : ℚ))
    have h2' : |f.b| * (|(x : ℚ)| * |(y : ℚ)|) ≤ f.a * (|(x : ℚ)| * |(y : ℚ)|) :=
      mul_le_mul_of_nonneg_right hba (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have h3 : 0 ≤ (f.c - f.a) * (y : ℚ) ^ 2 := mul_nonneg (sub_nonneg.mpr hac) (sq_nonneg _)
  have heq : f.eval (x : ℚ) (y : ℚ) =
      f.a * ((x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2) +
        (f.b * (x : ℚ) * (y : ℚ) + f.a * (|(x : ℚ)| * |(y : ℚ)|)) +
        (f.c - f.a) * (y : ℚ) ^ 2 := by
    rw [BinaryQuadraticForm.eval_def]; ring
  linarith

/-- Characterization of minimal vectors of a reduced rational `BinaryQuadraticForm ℚ` with
`0 < f.a`, `|f.b| ≤ f.a`, and `f.a ≤ f.c`. -/
theorem bqr_eval_eq_a_iff {f : BinaryQuadraticForm ℚ} (ha : 0 < f.a) (hba : |f.b| ≤ f.a)
    (hac : f.a ≤ f.c) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    f.eval (x : ℚ) (y : ℚ) = f.a ↔
      (x ^ 2 = 1 ∧ y = 0) ∨
        (y ^ 2 = 1 ∧ f.c = f.a ∧ (x = 0 ∨ (x ^ 2 = 1 ∧ f.b * (x : ℚ) * (y : ℚ) = -f.a))) := by
  constructor
  · intro heq
    have hhex := int_sq_sub_abs_mul_add_sq_ge_one hxy
    have hneg : -(f.a * (|(x : ℚ)| * |(y : ℚ)|)) ≤ f.b * (x : ℚ) * (y : ℚ) := by
      have h1' : -(|f.b| * |(x : ℚ)| * |(y : ℚ)|) ≤ f.b * (x : ℚ) * (y : ℚ) := by
        simpa [abs_mul, mul_assoc] using neg_abs_le (f.b * (x : ℚ) * (y : ℚ))
      have h2' : |f.b| * (|(x : ℚ)| * |(y : ℚ)|) ≤ f.a * (|(x : ℚ)| * |(y : ℚ)|) :=
        mul_le_mul_of_nonneg_right hba (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith
    have h3 : 0 ≤ (f.c - f.a) * (y : ℚ) ^ 2 := mul_nonneg (sub_nonneg.mpr hac) (sq_nonneg _)
    have hid : f.eval (x : ℚ) (y : ℚ) =
        f.a * ((x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2) +
          (f.b * (x : ℚ) * (y : ℚ) + f.a * (|(x : ℚ)| * |(y : ℚ)|)) +
          (f.c - f.a) * (y : ℚ) ^ 2 := by
      rw [BinaryQuadraticForm.eval_def]; ring
    have hhex_eq : (x : ℚ) ^ 2 - |(x : ℚ)| * |(y : ℚ)| + (y : ℚ) ^ 2 = 1 := by nlinarith
    rw [hhex_eq, mul_one] at hid
    have h2_eq : f.b * (x : ℚ) * (y : ℚ) + f.a * (|(x : ℚ)| * |(y : ℚ)|) = 0 := by linarith
    have h3_eq : (f.c - f.a) * (y : ℚ) ^ 2 = 0 := by linarith
    rcases eq_or_ne y 0 with rfl | hy
    · left; refine ⟨?_, rfl⟩
      have hxq : (x : ℚ) ^ 2 = 1 := by simpa using hhex_eq
      exact_mod_cast hxq
    · right
      have hca : f.c = f.a := by
        rcases mul_eq_zero.mp h3_eq with hca | hy0
        · exact sub_eq_zero.mp hca
        · exact absurd (by exact_mod_cast sq_eq_zero_iff.mp hy0 : y = 0) hy
      have hysq1 : y ^ 2 = 1 := by
        rcases eq_or_ne x 0 with rfl | hx
        · have hyq : (y : ℚ) ^ 2 = 1 := by simpa using hhex_eq
          exact_mod_cast hyq
        · have hax : |x| ≥ 1 := Int.one_le_abs hx
          have hay : |y| ≥ 1 := Int.one_le_abs hy
          have hhex_int : x ^ 2 - |x| * |y| + y ^ 2 = 1 := by exact_mod_cast hhex_eq
          have hay_eq : |y| = 1 := by
            have : |x| ^ 2 - |x| * |y| + |y| ^ 2 = 1 := by simpa [sq_abs] using hhex_int
            nlinarith
          rw [← sq_abs y, hay_eq, one_pow]
      refine ⟨hysq1, hca, ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · exact Or.inl rfl
      · right
        have hax : |x| ≥ 1 := Int.one_le_abs hx
        have hay : |y| ≥ 1 := Int.one_le_abs hy
        have hhex_int : x ^ 2 - |x| * |y| + y ^ 2 = 1 := by exact_mod_cast hhex_eq
        have hax_eq : |x| = 1 := by
          have : |x| ^ 2 - |x| * |y| + |y| ^ 2 = 1 := by simpa [sq_abs] using hhex_int
          nlinarith
        have hay_eq : |y| = 1 := by
          have : |x| ^ 2 - |x| * |y| + |y| ^ 2 = 1 := by simpa [sq_abs] using hhex_int
          nlinarith
        have hxsq1 : x ^ 2 = 1 := by rw [← sq_abs x, hax_eq, one_pow]
        have habs_xy : |(x : ℚ)| * |(y : ℚ)| = 1 := by
          have hq1 : |(x : ℚ)| = 1 := by exact_mod_cast hax_eq
          have hq2 : |(y : ℚ)| = 1 := by exact_mod_cast hay_eq
          rw [hq1, hq2, one_mul]
        rw [habs_xy, mul_one] at h2_eq
        exact ⟨hxsq1, by linarith⟩
  · rintro (⟨hx1, rfl⟩ | ⟨hy1, hca, hx0 | ⟨hx1, hbx⟩⟩)
    · have hxq : (x : ℚ) ^ 2 = 1 := by exact_mod_cast hx1
      rw [BinaryQuadraticForm.eval_def]; simp [hxq]
    · subst hx0
      have hyq : (y : ℚ) ^ 2 = 1 := by exact_mod_cast hy1
      rw [BinaryQuadraticForm.eval_def, hca]; simp [hyq]
    · have hxq : (x : ℚ) ^ 2 = 1 := by exact_mod_cast hx1
      have hyq : (y : ℚ) ^ 2 = 1 := by exact_mod_cast hy1
      rw [BinaryQuadraticForm.eval_def, hca, hxq, hyq]
      linarith

end BinaryQuadraticLowerBound

section RyshkovDescent

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

private theorem exists_trace_lt_of_norm_small {b ψ : K} {m : ℚ} (hm : 0 < m)
    {tcone : ℝ} (htcone : 0 < tcone)
    (htpos : ∀ t : ℝ, 0 ≤ t → t < tcone → ∀ σ : K →+* ℝ, 0 < σ b + t * σ ψ)
    {σ₁ : K →+* ℝ} (hσ₁ : σ₁ b + tcone * σ₁ ψ = 0) :
    ∃ t : ℚ, 0 < t ∧ (t : ℝ) < tcone ∧
      ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace (b + (t : K) * ψ) (x : K) < m := by
  classical
  let mk : ℝ := (ENNReal.toReal (mixedEmbedding.minkowskiBound K ↑1)) + 1
  have hmk_pos : 0 < mk := by positivity
  let U : ℝ := Finset.univ.sum (fun σ : K →+* ℝ ↦ |σ b| + tcone * |σ ψ|) + 1
  have hU_pos : 0 < U := by positivity
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hσ₁ψ_neg : σ₁ ψ < 0 := by
    have hσ₁b : 0 < σ₁ b := by simpa using htpos 0 le_rfl htcone σ₁
    nlinarith
  have hc_pos : 0 < (-σ₁ ψ) := neg_pos.mpr hσ₁ψ_neg
  let target : ℝ := ((m : ℝ) / n) ^ n / mk ^ 2
  have htarget_pos : 0 < target :=
    div_pos (pow_pos (div_pos (Rat.cast_pos.mpr hm) hn_pos) n) (pow_pos hmk_pos 2)
  let δ : ℝ := min (tcone / 2) (target / (2 * (-σ₁ ψ) * U ^ n))
  have hδ_pos : 0 < δ := lt_min (half_pos htcone) (div_pos htarget_pos (by positivity))
  obtain ⟨t, ht_lo, ht_hi⟩ := exists_rat_btwn (show tcone - δ < tcone by linarith)
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by
    have h1 : δ ≤ tcone / 2 := min_le_left _ _
    linarith
  have ht_pos : 0 < t := Rat.cast_pos (K := ℝ) |>.mp ht_rpos
  let c : K := b + (t : K) * ψ
  have hc_tp : IsTotallyPositive c := isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ by
    have hσc : σ c = σ b + (t : ℝ) * σ ψ := by simp [c, map_add, map_mul, map_ratCast]
    rw [hσc]
    exact htpos (t : ℝ) ht_rpos.le ht_hi σ
  let emb (w : InfinitePlace K) : K →+* ℝ := embedding_of_isReal (IsTotallyReal.isReal w)
  let f : InfinitePlace K → NNReal := fun w ↦
    ⟨Real.sqrt (((m : ℝ) / n) / emb w c), Real.sqrt_nonneg _⟩
  have hterm_le : ∀ σ : K →+* ℝ, σ c ≤ U := fun σ ↦ by
    have hσc : σ c = σ b + (t : ℝ) * σ ψ := by simp [c, map_add, map_mul, map_ratCast]
    have h1 : |σ c| ≤ |σ b| + tcone * |σ ψ| := by
      rw [hσc]
      calc |σ b + (t : ℝ) * σ ψ| ≤ |σ b| + |(t : ℝ) * σ ψ| := abs_add_le _ _
        _ = |σ b| + (t : ℝ) * |σ ψ| := by rw [abs_mul, abs_of_pos ht_rpos]
        _ ≤ |σ b| + tcone * |σ ψ| := by gcongr
    have h2 : |σ b| + tcone * |σ ψ| ≤
        Finset.univ.sum (fun τ : K →+* ℝ ↦ |τ b| + tcone * |τ ψ|) :=
      Finset.single_le_sum (f := fun τ : K →+* ℝ ↦ |τ b| + tcone * |τ ψ|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ σ)
    exact (le_abs_self _).trans (h1.trans (h2.trans (le_add_of_nonneg_right zero_le_one)))
  have hσ₁c : σ₁ c < δ * (-σ₁ ψ) := by
    have hσc : σ₁ c = σ₁ b + (t : ℝ) * σ₁ ψ := by simp [c, map_add, map_mul, map_ratCast]
    rw [hσc, show σ₁ b = -tcone * σ₁ ψ by linarith]
    have hdiff : tcone - (t : ℝ) < δ := by linarith
    nlinarith
  have hprod_σ : ∏ σ : K →+* ℝ, σ c < target := by
    have hsplit : ∏ σ : K →+* ℝ, σ c = σ₁ c * ∏ σ ∈ Finset.univ.erase σ₁, σ c :=
      (Finset.mul_prod_erase Finset.univ (fun σ : K →+* ℝ ↦ σ c) (Finset.mem_univ σ₁)).symm
    have herase_le : ∏ σ ∈ Finset.univ.erase σ₁, σ c ≤ U ^ (n - 1) := by
      calc ∏ σ ∈ Finset.univ.erase σ₁, σ c
          ≤ ∏ _σ ∈ Finset.univ.erase σ₁, U := Finset.prod_le_prod₀
              (fun σ _ ↦ (hc_tp.pos_of_ringHom_real σ).le) (fun σ _ ↦ hterm_le σ)
        _ = U ^ (Finset.univ.erase σ₁).card := Finset.prod_const U
        _ = U ^ (n - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ σ₁), Finset.card_univ, card_ringHom_real]
    have hmul_lt : σ₁ c * ∏ σ ∈ Finset.univ.erase σ₁, σ c < (δ * (-σ₁ ψ)) * U ^ (n - 1) := by
      calc σ₁ c * ∏ σ ∈ Finset.univ.erase σ₁, σ c
          < (δ * (-σ₁ ψ)) * ∏ σ ∈ Finset.univ.erase σ₁, σ c :=
            mul_lt_mul_of_pos_right hσ₁c
              (Finset.prod_pos fun σ _ ↦ hc_tp.pos_of_ringHom_real σ)
        _ ≤ (δ * (-σ₁ ψ)) * U ^ (n - 1) := mul_le_mul_of_nonneg_left herase_le (by positivity)
    have hbound : δ * (-σ₁ ψ) * U ^ (n - 1) < target := by
      have hδ_le : δ ≤ target / (2 * (-σ₁ ψ) * U ^ n) := min_le_right _ _
      have hU1 : U ^ (n - 1) ≤ U ^ n := by
        have : 1 ≤ U := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
        exact pow_le_pow_right₀ this (Nat.sub_le n 1)
      have hne1 : σ₁ ψ ≠ 0 := hσ₁ψ_neg.ne
      have hne2 : U ^ n ≠ 0 := pow_ne_zero _ hU_pos.ne'
      calc δ * (-σ₁ ψ) * U ^ (n - 1)
          ≤ (target / (2 * (-σ₁ ψ) * U ^ n)) * (-σ₁ ψ) * U ^ n := by gcongr
        _ = target / 2 := by field_simp
        _ < target := half_lt_self htarget_pos
    linarith
  have hemb_pos : ∀ w : InfinitePlace K, 0 < emb w c := fun w ↦
    hc_tp.pos_of_ringHom_real (emb w)
  have hprod_emb : ∏ w : InfinitePlace K, emb w c = ∏ σ : K →+* ℝ, σ c := by
    have h1 : ∏ w : InfinitePlace K, emb w c = ∏ w : InfinitePlace K, w c ^ w.mult := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [(IsTotallyReal.isReal w).mult_eq_one, pow_one, ← norm_embedding_of_isReal
        (IsTotallyReal.isReal w), Real.norm_eq_abs, abs_of_pos (hemb_pos w)]
    have hnorm_pos : (0 : ℝ) < ((Algebra.norm ℚ c : ℚ) : ℝ) := by
      rw [prod_ringHom_real_eq_norm]
      exact Finset.prod_pos fun σ _ ↦ hc_tp.pos_of_ringHom_real σ
    have hnorm_qpos : (0 : ℚ) < Algebra.norm ℚ c := Rat.cast_pos.mp hnorm_pos
    rw [h1, prod_eq_abs_norm, abs_of_pos hnorm_qpos, prod_ringHom_real_eq_norm]
  have hprod_f_sq : (∏ w : InfinitePlace K, (f w : ℝ)) ^ 2 =
      ((m : ℝ) / n) ^ n / ∏ σ : K →+* ℝ, σ c := by
    rw [← Finset.prod_pow]
    have hcard_w : (Finset.univ : Finset (InfinitePlace K)).card = n := by
      change Fintype.card (InfinitePlace K) = Module.finrank ℚ K
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
        add_zero, IsTotallyReal.finrank]
    have hterm : ∀ w ∈ (Finset.univ : Finset (InfinitePlace K)),
        (f w : ℝ) ^ 2 = ((m : ℝ) / n) / emb w c := fun w _ ↦
      Real.sq_sqrt (div_nonneg (div_nonneg (Rat.cast_nonneg.mpr hm.le) hn_pos.le) (hemb_pos w).le)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, hcard_w, hprod_emb]
  have hprod_gt : mk < ∏ w : InfinitePlace K, (f w : ℝ) := by
    have hpos_p : 0 < ∏ σ : K →+* ℝ, σ c := Finset.prod_pos fun σ _ ↦ hc_tp.pos_of_ringHom_real σ
    have hsq_gt : mk ^ 2 < (∏ w : InfinitePlace K, (f w : ℝ)) ^ 2 := by
      rw [hprod_f_sq, lt_div_iff₀ hpos_p]
      have : mk ^ 2 * ∏ σ : K →+* ℝ, σ c < mk ^ 2 * target :=
        mul_lt_mul_of_pos_left hprod_σ (pow_pos hmk_pos 2)
      rwa [show mk ^ 2 * target = ((m : ℝ) / n) ^ n by
        dsimp only [target]; have : mk ^ 2 ≠ 0 := (pow_pos hmk_pos 2).ne'; field_simp] at this
    exact (sq_lt_sq₀ hmk_pos.le (Finset.prod_nonneg fun w _ ↦ (f w).2)).mp hsq_gt
  have hvol : mixedEmbedding.minkowskiBound K ↑1 <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT K f) := by
    have hmb_eq : mixedEmbedding.minkowskiBound K ↑1 =
        ENNReal.ofReal (mixedEmbedding.minkowskiBound K ↑1).toReal :=
      (ENNReal.ofReal_toReal (mixedEmbedding.minkowskiBound_lt_top K ↑1).ne).symm
    have hlt_mk : mixedEmbedding.minkowskiBound K ↑1 < ENNReal.ofReal mk := by
      rw [hmb_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hmk_pos).mpr (lt_add_one _)
    have hprod_eq : (∏ w : InfinitePlace K, ((f w : ENNReal) ^ w.mult)) =
        ENNReal.ofReal (∏ w : InfinitePlace K, (f w : ℝ)) := by
      calc (∏ w : InfinitePlace K, ((f w : ENNReal) ^ w.mult))
          = ∏ w : InfinitePlace K, ENNReal.ofReal (f w : ℝ) :=
              Finset.prod_congr rfl fun w _ ↦ by
                rw [(IsTotallyReal.isReal w).mult_eq_one, pow_one, ENNReal.ofReal_coe_nnreal]
        _ = ENNReal.ofReal (∏ w : InfinitePlace K, (f w : ℝ)) :=
              (ENNReal.ofReal_prod_of_nonneg fun w _ ↦ (f w).2).symm
    have hle_prod : ENNReal.ofReal (∏ w : InfinitePlace K, (f w : ℝ)) ≤
        MeasureTheory.volume (mixedEmbedding.convexBodyLT K f) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfactor : (1 : ENNReal) ≤ (mixedEmbedding.convexBodyLTFactor K : ENNReal) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hcast_prod : ((∏ w : InfinitePlace K, f w ^ w.mult : NNReal) : ENNReal) =
          ∏ w : InfinitePlace K, (f w : ENNReal) ^ w.mult := by
        simp [ENNReal.ofNNReal_finsetProd]
      rw [hcast_prod, hprod_eq]
      exact le_mul_of_one_le_left' hfactor
    exact (hlt_mk.trans ((ENNReal.ofReal_lt_ofReal_iff
      (Finset.prod_pos fun w _ ↦
        Real.sqrt_pos.mpr (div_pos (div_pos (Rat.cast_pos.mpr hm) hn_pos) (hemb_pos w)))).mpr
      hprod_gt)).trans_le hle_prod
  obtain ⟨x, hxne, hxbdd⟩ := mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt K hvol
  refine ⟨t, ht_pos, ht_hi, x, hxne, ?_⟩
  rw [← Rat.cast_lt (K := ℝ), unaryTrace_eq_sum_real]
  have hterm_lt : ∀ σ : K →+* ℝ, σ c * (σ (x : K)) ^ 2 < (m : ℝ) / n := fun σ ↦ by
    let w : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp σ)
    have hwx : w (x : K) = |σ (x : K)| := by
      change ‖(Complex.ofRealHom.comp σ) (x : K)‖ = |σ (x : K)|
      simp [Complex.norm_real, Real.norm_eq_abs]
    have hwc : w c = σ c := by
      change ‖(Complex.ofRealHom.comp σ) c‖ = σ c
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc_tp.pos_of_ringHom_real σ)]
    have hemb_c : emb w c = σ c := by
      rw [← hwc, ← norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs,
        abs_of_pos (hemb_pos w)]
    have hlt_f := hxbdd w
    rw [hwx] at hlt_f
    have hsq_lt : (σ (x : K)) ^ 2 < ((m : ℝ) / n) / σ c := by
      have hsq : |σ (x : K)| ^ 2 < (f w : ℝ) ^ 2 :=
        sq_lt_sq' (lt_of_lt_of_le (neg_lt_zero.mpr (Real.sqrt_pos.mpr
          (div_pos (div_pos (Rat.cast_pos.mpr hm) hn_pos) (hemb_pos w)))) (abs_nonneg _)) hlt_f
      have hfw : (f w : ℝ) = Real.sqrt (((m : ℝ) / n) / σ c) := by
        change Real.sqrt (((m : ℝ) / n) / emb w c) = Real.sqrt (((m : ℝ) / n) / σ c)
        rw [hemb_c]
      rw [hfw, Real.sq_sqrt (div_nonneg (div_nonneg (Rat.cast_nonneg.mpr hm.le) hn_pos.le)
        (hc_tp.pos_of_ringHom_real σ).le), sq_abs] at hsq
      exact hsq
    calc σ c * (σ (x : K)) ^ 2 < σ c * (((m : ℝ) / n) / σ c) :=
          mul_lt_mul_of_pos_left hsq_lt (hc_tp.pos_of_ringHom_real σ)
      _ = (m : ℝ) / n := mul_div_cancel₀ _ (hc_tp.pos_of_ringHom_real σ).ne'
  have hsum_lt : ∑ σ : K →+* ℝ, σ c * (σ (x : K)) ^ 2 < ∑ _σ : K →+* ℝ, (m : ℝ) / n :=
    Finset.sum_lt_sum (fun σ _ ↦ (hterm_lt σ).le)
      (by obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
          exact ⟨σ₀, Finset.mem_univ σ₀, hterm_lt σ₀⟩)
  rwa [Finset.sum_const, Finset.card_univ, card_ringHom_real, nsmul_eq_mul,
    mul_div_cancel₀ _ hn_pos.ne'] at hsum_lt

/-- **Generalized Ryshkov step**: given a totally positive `b : K`, a direction `ψ : K` negative at
some real embedding with `0 ≤ Tr(ψ x²)` on all `x ∈ minimalVectors b`, and a kept minimal
vector `x_keep ∈ minimalVectors b` satisfying `Tr(ψ x_keep²) = 0`, produces a totally positive
`c = b + t* ψ` (`t* > 0`) with `unaryMin c = unaryMin b`, `x_keep ∈ minimalVectors c`,
`∀ x ∈ minimalVectors c, Tr(ψ x²) ≤ 0`, `minimalVectors b ∩ {x | Tr(ψ x²) = 0} ⊆ minimalVectors c`,
and a new minimal vector `xstar ∈ minimalVectors c` with `Tr(ψ xstar²) < 0`. -/
theorem ryshkov_step {b ψ : K} (hb : IsTotallyPositive b)
    (hψ_neg : ∃ σ₀ : K →+* ℝ, σ₀ ψ < 0)
    (hψ_nonneg : ∀ x ∈ minimalVectors b, 0 ≤ unaryTrace ψ (x : K))
    {x_keep : 𝓞 K} (hxk_mem : x_keep ∈ minimalVectors b)
    (hxk_orth : unaryTrace ψ (x_keep : K) = 0) :
    ∃ c : K, IsTotallyPositive c ∧ unaryMin c = unaryMin b ∧
      x_keep ∈ minimalVectors c ∧
      (∀ x ∈ minimalVectors b, unaryTrace ψ (x : K) = 0 → x ∈ minimalVectors c) ∧
      (∀ x ∈ minimalVectors c, unaryTrace ψ (x : K) ≤ 0) ∧
      ∃ xstar ∈ minimalVectors c, unaryTrace ψ (xstar : K) < 0 := by
  classical
  let negSet : Finset (K →+* ℝ) := Finset.univ.filter fun σ : K →+* ℝ ↦ σ ψ < 0
  have hneg_ne : negSet.Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := hψ_neg
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀⟩⟩
  let ratioCone : (K →+* ℝ) → ℝ := fun σ ↦ -σ b / σ ψ
  let tcone : ℝ := negSet.inf' hneg_ne ratioCone
  obtain ⟨σ₁, hσ₁_mem, hσ₁_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne ratioCone
  have hσ₁_neg : σ₁ ψ < 0 := (Finset.mem_filter.mp hσ₁_mem).2
  have htcone_pos : 0 < tcone := (Finset.lt_inf'_iff hneg_ne).mpr fun σ hσ ↦
    div_pos_of_neg_of_neg (neg_neg_of_pos (hb.pos_of_ringHom_real σ))
      (Finset.mem_filter.mp hσ).2
  have hσ₁ : σ₁ b + tcone * σ₁ ψ = 0 := by
    dsimp only [tcone]; rw [hσ₁_eq]; dsimp only [ratioCone]
    have hne : σ₁ ψ ≠ 0 := hσ₁_neg.ne
    field_simp; ring
  have htpos : ∀ t : ℝ, 0 ≤ t → t < tcone → ∀ σ : K →+* ℝ, 0 < σ b + t * σ ψ := by
    intro t ht0 htt σ
    have hσb : 0 < σ b := hb.pos_of_ringHom_real σ
    by_cases hσ : σ ψ < 0
    · have hle : tcone ≤ -σ b / σ ψ :=
        Finset.inf'_le ratioCone (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)
      have hlt : t < -σ b / σ ψ := htt.trans_le hle
      have hmul : -σ b < t * σ ψ := (lt_div_iff_of_neg hσ).mp hlt
      linarith
    · exact add_pos_of_pos_of_nonneg hσb (mul_nonneg ht0 (not_lt.mp hσ))
  obtain ⟨t_hi, ht_hi_pos, ht_hi_lt, x₀, hx₀ne, hx₀lt⟩ :=
    exists_trace_lt_of_norm_small (unaryMin_pos hb) htcone_pos htpos hσ₁
  let b_hi : K := b + (t_hi : K) * ψ
  have hb_hi : IsTotallyPositive b_hi := isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ by
    have hσ : σ b_hi = σ b + (t_hi : ℝ) * σ ψ := by simp [b_hi, map_add, map_mul, map_ratCast]
    rw [hσ]
    exact htpos (t_hi : ℝ) (Rat.cast_nonneg.mpr ht_hi_pos.le) ht_hi_lt σ
  have hfin : {x : 𝓞 K | unaryTrace b_hi (x : K) ≤ unaryMin b}.Finite :=
    finite_ringOfIntegers_unaryTrace_le hb_hi (unaryMin b)
  let S : Finset (𝓞 K) := hfin.toFinset.filter fun x ↦ x ≠ 0 ∧ x ∉ minimalVectors b
  have hx₀_not : x₀ ∉ minimalVectors b := by
    intro hx₀mem
    have h1 : unaryMin b ≤ unaryTrace b_hi (x₀ : K) := by
      have htr : unaryTrace b_hi (x₀ : K) = unaryMin b + t_hi * unaryTrace ψ (x₀ : K) := by
        simp [b_hi, unaryTrace_add_left, unaryTrace_ratCast_mul_left,
          (mem_minimalVectors_iff b x₀).mp hx₀mem]
      rw [htr]
      exact le_add_of_nonneg_right (mul_nonneg ht_hi_pos.le (hψ_nonneg x₀ hx₀mem))
    linarith
  have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset hfin).mpr hx₀lt.le, hx₀ne, hx₀_not⟩
  have hS_ne : S.Nonempty := ⟨x₀, hx₀S⟩
  have hS_props : ∀ x ∈ S, unaryMin b < unaryTrace b (x : K) ∧ unaryTrace ψ (x : K) < 0 := by
    intro x hx
    obtain ⟨hxhi, hxne, hxnot⟩ := Finset.mem_filter.mp hx
    have hxhi_le : unaryTrace b_hi (x : K) ≤ unaryMin b := (Set.Finite.mem_toFinset hfin).mp hxhi
    have hgt : unaryMin b < unaryTrace b (x : K) :=
      lt_of_le_of_ne (unaryMin_le hb hxne) (Ne.symm ((mem_minimalVectors_iff b x).not.mp hxnot))
    have hsum : unaryTrace b (x : K) + t_hi * unaryTrace ψ (x : K) ≤ unaryMin b := by
      simpa [b_hi, unaryTrace_add_left, unaryTrace_ratCast_mul_left] using hxhi_le
    exact ⟨hgt, by nlinarith⟩
  let tFun : 𝓞 K → ℚ := fun x ↦ (unaryTrace b (x : K) - unaryMin b) / (-unaryTrace ψ (x : K))
  let tstar : ℚ := S.inf' hS_ne tFun
  obtain ⟨xstar, hxstar_mem, hxstar_eq⟩ := Finset.exists_mem_eq_inf' hS_ne tFun
  have htstar_pos : 0 < tstar := (Finset.lt_inf'_iff hS_ne).mpr fun x hx ↦
    div_pos (sub_pos.mpr (hS_props x hx).1) (neg_pos.mpr (hS_props x hx).2)
  have htstar_le : tstar ≤ t_hi := by
    have hle : tstar ≤ tFun x₀ := Finset.inf'_le tFun hx₀S
    have hx₀_hi : unaryTrace b (x₀ : K) + t_hi * unaryTrace ψ (x₀ : K) < unaryMin b := by
      simpa [b_hi, unaryTrace_add_left, unaryTrace_ratCast_mul_left] using hx₀lt
    have hx₀ψ := (hS_props x₀ hx₀S).2
    have hfun_le : tFun x₀ ≤ t_hi := by
      dsimp only [tFun]
      rw [div_le_iff₀ (neg_pos.mpr hx₀ψ)]
      linarith
    exact hle.trans hfun_le
  let c : K := b + (tstar : K) * ψ
  have hc_tp : IsTotallyPositive c := isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ by
    have hσ : σ c = σ b + (tstar : ℝ) * σ ψ := by simp [c, map_add, map_mul, map_ratCast]
    rw [hσ]
    exact htpos (tstar : ℝ) (Rat.cast_nonneg.mpr htstar_pos.le)
      ((Rat.cast_le (K := ℝ) |>.mpr htstar_le).trans_lt ht_hi_lt) σ
  have hc_ge : ∀ x : 𝓞 K, x ≠ 0 → unaryMin b ≤ unaryTrace c (x : K) := fun x hxne ↦ by
    by_cases hxb : x ∈ minimalVectors b
    · have htr : unaryTrace c (x : K) = unaryMin b + tstar * unaryTrace ψ (x : K) := by
        simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left,
          (mem_minimalVectors_iff b x).mp hxb]
      rw [htr]
      exact le_add_of_nonneg_right (mul_nonneg htstar_pos.le (hψ_nonneg x hxb))
    · by_cases hxhi : unaryTrace b_hi (x : K) ≤ unaryMin b
      · have hxS : x ∈ S := Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hfin).mpr hxhi, hxne, hxb⟩
        have ht_le : tstar ≤ tFun x := Finset.inf'_le tFun hxS
        have hψx : unaryTrace ψ (x : K) < 0 := (hS_props x hxS).2
        have hmul := (le_div_iff₀ (neg_pos.mpr hψx)).mp ht_le
        have htr : unaryTrace c (x : K) = unaryTrace b (x : K) + tstar * unaryTrace ψ (x : K) := by
          simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
        linarith
      · have hxhi_gt : unaryMin b < unaryTrace b_hi (x : K) := lt_of_not_ge hxhi
        have hxb_gt : unaryMin b < unaryTrace b (x : K) :=
          lt_of_le_of_ne (unaryMin_le hb hxne) (Ne.symm ((mem_minimalVectors_iff b x).not.mp hxb))
        have htrc : unaryTrace c (x : K) = unaryTrace b (x : K) + tstar * unaryTrace ψ (x : K) := by
          simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
        have htrhi : unaryTrace b_hi (x : K) =
            unaryTrace b (x : K) + t_hi * unaryTrace ψ (x : K) := by
          simp [b_hi, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
        have hcalc : t_hi * unaryTrace c (x : K) =
            (t_hi - tstar) * unaryTrace b (x : K) + tstar * unaryTrace b_hi (x : K) := by
          rw [htrc, htrhi]; ring
        have hlt_mul : t_hi * unaryMin b < t_hi * unaryTrace c (x : K) := by
          rw [hcalc]
          nlinarith
        exact (mul_lt_mul_iff_right₀ ht_hi_pos).mp hlt_mul |>.le
  have hc_keep : unaryTrace c (x_keep : K) = unaryMin b := by
    simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left, hxk_orth,
      (mem_minimalVectors_iff b x_keep).mp hxk_mem]
  have hmin_c : unaryMin c = unaryMin b :=
    (unaryMin_isLeast hc_tp).unique ⟨⟨x_keep, ne_zero_of_mem_minimalVectors hb hxk_mem, hc_keep⟩,
      fun q ⟨x, hxne, hq⟩ ↦ hq ▸ hc_ge x hxne⟩
  have hxstar_ψ : unaryTrace ψ (xstar : K) < 0 := (hS_props xstar hxstar_mem).2
  have hxstar_min : xstar ∈ minimalVectors c := by
    rw [mem_minimalVectors_iff, hmin_c]
    have htr : unaryTrace c (xstar : K) =
        unaryTrace b (xstar : K) + tstar * unaryTrace ψ (xstar : K) := by
      simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
    have htstar_eq : tstar = tFun xstar := hxstar_eq
    rw [htr, htstar_eq]; dsimp only [tFun]
    have hne' : unaryTrace ψ (xstar : K) ≠ 0 := hxstar_ψ.ne
    field_simp; ring
  have hle_ψ : ∀ x ∈ minimalVectors c, unaryTrace ψ (x : K) ≤ 0 := fun x hx ↦ by
    have hxne := ne_zero_of_mem_minimalVectors hc_tp hx
    have hbx : unaryMin b ≤ unaryTrace b (x : K) := unaryMin_le hb hxne
    have hcx : unaryTrace c (x : K) = unaryMin b :=
      ((mem_minimalVectors_iff c x).mp hx).trans hmin_c
    have htr : unaryTrace c (x : K) = unaryTrace b (x : K) + tstar * unaryTrace ψ (x : K) := by
      simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
    nlinarith
  refine ⟨c, hc_tp, hmin_c,
    (mem_minimalVectors_iff c x_keep).mpr (hc_keep.trans hmin_c.symm),
    fun x hxb hψx ↦ (mem_minimalVectors_iff c x).mpr ?_, hle_ψ, xstar, hxstar_min, hxstar_ψ⟩
  simp [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left, hψx,
    (mem_minimalVectors_iff b x).mp hxb, hmin_c]

private theorem ryshkov_step_ne {b ψ : K} (hb : IsTotallyPositive b) (hψne : ψ ≠ 0)
    (hψ_orth : ∀ x ∈ minimalVectors b, unaryTrace ψ (x : K) = 0) :
    ∃ c : K, IsTotallyPositive c ∧ unaryMin c = unaryMin b ∧
      minimalVectors b ⊆ minimalVectors c ∧
      ∃ xstar ∈ minimalVectors c, unaryTrace ψ (xstar : K) ≠ 0 := by
  obtain ⟨x_keep, hxk⟩ := nonempty_minimalVectors hb
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  rcases lt_trichotomy (σ₀ ψ) 0 with hneg | h0 | hpos
  · obtain ⟨c, hc, hmin, _, hkeep, _, xstar, hxstar, hlt⟩ :=
      ryshkov_step hb ⟨σ₀, hneg⟩ (fun x hx ↦ (hψ_orth x hx).ge) hxk (hψ_orth x_keep hxk)
    exact ⟨c, hc, hmin, fun x hx ↦ hkeep x hx (hψ_orth x hx), xstar, hxstar, hlt.ne⟩
  · exact absurd (σ₀.injective (h0.trans (map_zero σ₀).symm)) hψne
  · obtain ⟨c, hc, hmin, _, hkeep, _, xstar, hxstar, hlt⟩ :=
      ryshkov_step (ψ := -ψ) hb ⟨σ₀, by simp [hpos]⟩
        (fun x hx ↦ by rw [unaryTrace_neg_left, hψ_orth x hx, neg_zero])
        hxk (by rw [unaryTrace_neg_left, hψ_orth x_keep hxk, neg_zero])
    rw [unaryTrace_neg_left] at hlt
    exact ⟨c, hc, hmin, fun x hx ↦ hkeep x hx (by rw [unaryTrace_neg_left, hψ_orth x hx, neg_zero]),
      xstar, hxstar, by linarith⟩

private theorem exists_isPerfectUnary_min_eq_subset_aux :
    ∀ k : ℕ, ∀ b : K, IsTotallyPositive b →
      Module.finrank ℚ K -
        Module.finrank ℚ (Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors b)) ≤ k →
      ∃ p : K, IsPerfectUnary p ∧ unaryMin p = unaryMin b ∧
        minimalVectors b ⊆ minimalVectors p
  | 0, b, hb, hk => by
    have hge : Module.finrank ℚ K ≤
        Module.finrank ℚ (Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors b)) := by
      omega
    have htop := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)
    exact ⟨b, (isPerfectUnary_iff_span_sq_eq_top b).mpr ⟨hb, htop⟩, rfl, Set.Subset.rfl⟩
  | k + 1, b, hb, hk => by
    let S : Submodule ℚ K :=
      Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors b)
    by_cases htop : S = ⊤
    · exact ⟨b, (isPerfectUnary_iff_span_sq_eq_top b).mpr ⟨hb, htop⟩, rfl, Set.Subset.rfl⟩
    · obtain ⟨φ, hφne, hφS⟩ :=
        Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr htop) inferInstance
      let hnondeg := traceForm_nondegenerate ℚ K
      let ψ : K := ((Algebra.traceForm ℚ K).toDual hnondeg).symm φ
      have hψne : ψ ≠ 0 := fun h0 ↦ hφne (by
        have := congrArg ((Algebra.traceForm ℚ K).toDual hnondeg) h0; simpa [ψ] using this)
      have hψ_orth : ∀ x ∈ minimalVectors b, unaryTrace ψ (x : K) = 0 := fun x hx ↦ by
        have hmap := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span ⟨x, hx, rfl⟩ : _ ∈ S)
        rw [hφS, Submodule.mem_bot] at hmap
        rw [unaryTrace_def, ← Algebra.traceForm_apply]
        dsimp only [ψ]; rwa [LinearMap.BilinForm.apply_toDual_symm_apply]
      obtain ⟨c, hc, hcmin, hsub, xstar, hxstar_c, hxstar_ne⟩ :=
        ryshkov_step_ne hb hψne hψ_orth
      let Sc : Submodule ℚ K :=
        Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors c)
      have hS_le : S ≤ Sc := Submodule.span_mono (Set.image_mono hsub)
      have hxstar_not_S : (xstar : K) ^ 2 ∉ S := by
        intro hxmem
        have hmap := Submodule.mem_map_of_mem (f := φ) hxmem
        rw [hφS, Submodule.mem_bot] at hmap
        have htr : unaryTrace ψ (xstar : K) = 0 := by
          rw [unaryTrace_def, ← Algebra.traceForm_apply]
          dsimp only [ψ]; rwa [LinearMap.BilinForm.apply_toDual_symm_apply]
        exact hxstar_ne htr
      have hS_lt : S < Sc := lt_of_le_of_ne hS_le fun hEq ↦
        hxstar_not_S (hEq ▸ Submodule.subset_span ⟨xstar, hxstar_c, rfl⟩)
      have hrank_lt : Module.finrank ℚ S < Module.finrank ℚ Sc :=
        Submodule.finrank_lt_finrank_of_lt hS_lt
      have hrank_le : Module.finrank ℚ Sc ≤ Module.finrank ℚ K := Submodule.finrank_le Sc
      dsimp only [S, Sc] at hrank_lt hrank_le
      obtain ⟨p, hp, hpmin, hpsub⟩ :=
        exists_isPerfectUnary_min_eq_subset_aux k c hc (by omega)
      exact ⟨p, hp, hpmin.trans hcmin, hsub.trans hpsub⟩

/-- **Ryshkov descent for unary forms**: every totally positive element `a : K` over a totally
real number field `K` admits a perfect unary form `p : K` with the same minimum
(`unaryMin p = unaryMin a`) and containing all minimal vectors of `a`
(`minimalVectors a ⊆ minimalVectors p`). -/
theorem exists_isPerfectUnary_min_eq_subset {a : K} (ha : IsTotallyPositive a) :
    ∃ p : K, IsPerfectUnary p ∧ unaryMin p = unaryMin a ∧
      minimalVectors a ⊆ minimalVectors p :=
  exists_isPerfectUnary_min_eq_subset_aux _ a ha le_rfl

end RyshkovDescent

end Papers.arxiv_2207_06385
