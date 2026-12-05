module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.SpatialDiscretization

/-!
# Consistency and Periodic Trapezoidal Quadrature on the 2D Periodic Mesh

Truncation-error and quadrature bounds on `ZMod M × ZMod M` over `Ω = (0, L) × (0, L)` for
`sESAV_MBP_rev1.tex`, Section 2.1.

## Main declarations

* **Five-point central-difference Laplacian consistency (`O(h²)`)**:
  `norm_discreteLaplacian_gridRestrict_sub_le`,
  `exists_discreteLaplacian_consistency_bound`.
* **Forward discrete gradient consistency (`O(h)`)**:
  `norm_discreteGrad_gridRestrict_sub_le`,
  `exists_discreteGrad_consistency_bound`.
* **2D periodic trapezoidal quadrature (`O(h²)`)**:
  `abs_discreteInner_gridRestrict_one_sub_integral_le`,
  `exists_periodic_trapezoidal_bound`.

## Source correspondence

* `sESAV_MBP_rev1.tex`, Section 2.1:
  `O(h²)` consistency of `Δ_h` for periodic `C⁴` functions and `O(h²)` periodic trapezoidal
  quadrature for periodic `C²` functions, together with the `O(h)` consistency of the forward
  discrete gradient `∇_h`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

section ConsistencyAndQuadrature

private lemma abs_sub_le_on_Icc {G G' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt G (G' r) r) (hC : ∀ r ∈ Set.Icc a b, |G' r| ≤ C) :
    |G b - G a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hC r hr)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma abs_pow_bound_of_hasDerivAt {G G' : ℝ → ℝ} {δ C : ℝ} {n : ℕ}
    (h0 : G 0 = 0)
    (hd : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G (G' r) r)
    (hB : ∀ r ∈ Set.Icc 0 δ, |G' r| ≤ C * r ^ n) :
    ∀ r ∈ Set.Icc 0 δ, |G r| ≤ C / ((n : ℝ) + 1) * r ^ (n + 1) := by
  intro t ht
  have hbound : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ C / ((n : ℝ) + 1) * y ^ (n + 1))
      (C * x ^ n) x := fun x ↦ by
    have hpow := hasDerivAt_pow (n + 1) x
    have hmul := hpow.const_mul (C / ((n : ℝ) + 1))
    convert hmul using 1
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hn1]
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := G) (f' := G') (B := fun y : ℝ ↦ C / ((n : ℝ) + 1) * y ^ (n + 1))
    (B' := fun y : ℝ ↦ C * y ^ n) (a := 0) (b := δ)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [h0]) hbound
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x (Set.Ico_subset_Icc_self hx))
    ht
  simpa only [Real.norm_eq_abs] using hres

private lemma hasDerivAt_comp_add_const {f f' : ℝ → ℝ} (s : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (s + t)) (f' (s + r)) r := by
  have h := (hf (s + r)).comp r ((hasDerivAt_id r).const_add s)
  exact h.congr_deriv (mul_one _)

private lemma hasDerivAt_comp_sub_const {f f' : ℝ → ℝ} (s : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (s - t)) (-f' (s - r)) r := by
  have h := (hf (s - r)).comp r ((hasDerivAt_const r s).sub (hasDerivAt_id r))
  exact h.congr_deriv (by ring)

private lemma abs_forwardDiff1_sub_le {g g₁ g₂ : ℝ → ℝ} {s δ B : ℝ} (hδ : 0 < δ)
    (h1 : ∀ r, HasDerivAt g (g₁ r) r) (h2 : ∀ r, HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r, |g₂ r| ≤ B) :
    |(g (s + δ) - g s) / δ - g₁ s| ≤ B * δ / 2 := by
  let G : ℝ → ℝ := fun r ↦ g (s + r) - g s - r * g₁ s
  have hdG : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G (g₁ (s + r) - g₁ s) r := fun r _ ↦ by
    have hcomp := hasDerivAt_comp_add_const s h1 r
    have hlin : HasDerivAt (fun t : ℝ ↦ t * g₁ s) (g₁ s) r :=
      ((hasDerivAt_id r).mul_const (g₁ s)).congr_deriv (one_mul _)
    exact (hcomp.sub_const (g s)).sub hlin
  have hbdG' : ∀ r ∈ Set.Icc 0 δ, |g₁ (s + r) - g₁ s| ≤ B * r ^ 1 := fun r hr ↦ by
    have hsub := abs_sub_le_on_Icc (by linarith [hr.1] : s ≤ s + r) (fun t _ ↦ h2 t)
      (fun t _ ↦ hB t)
    simpa [pow_one] using hsub
  have hGδ := abs_pow_bound_of_hasDerivAt (by simp [G]) hdG hbdG' δ ⟨hδ.le, le_rfl⟩
  have hrew : (g (s + δ) - g s) / δ - g₁ s = G δ / δ := by simp only [G]; field_simp [hδ.ne']
  rw [hrew, abs_div, abs_of_pos hδ]
  calc |G δ| / δ ≤ (B / ((1 : ℕ) + 1) * δ ^ (1 + 1)) / δ := div_le_div_of_nonneg_right hGδ hδ.le
    _ = B * δ / 2 := by push_cast; field_simp [hδ.ne']; ring

private lemma abs_centralDiff2_sub_le {g g₁ g₂ g₃ g₄ : ℝ → ℝ} {s δ B : ℝ} (hδ : 0 < δ)
    (h1 : ∀ r, HasDerivAt g (g₁ r) r) (h2 : ∀ r, HasDerivAt g₁ (g₂ r) r)
    (h3 : ∀ r, HasDerivAt g₂ (g₃ r) r) (h4 : ∀ r, HasDerivAt g₃ (g₄ r) r)
    (hB : ∀ r, |g₄ r| ≤ B) :
    |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - g₂ s| ≤ B * δ ^ 2 / 12 := by
  let G : ℝ → ℝ := fun r ↦ g (s + r) + g (s - r) - 2 * g s - r ^ 2 * g₂ s
  let G₁ : ℝ → ℝ := fun r ↦ g₁ (s + r) - g₁ (s - r) - 2 * r * g₂ s
  let G₂ : ℝ → ℝ := fun r ↦ g₂ (s + r) + g₂ (s - r) - 2 * g₂ s
  let G₃ : ℝ → ℝ := fun r ↦ g₃ (s + r) - g₃ (s - r)
  have hdG : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G (G₁ r) r := fun r _ ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 * g₂ s) (2 * r * g₂ s) r :=
      ((hasDerivAt_pow 2 r).mul_const (g₂ s)).congr_deriv (by ring)
    exact ((((hasDerivAt_comp_add_const s h1 r).add (hasDerivAt_comp_sub_const s h1 r)).sub_const
      (2 * g s)).sub hpow).congr_deriv (by simp [G₁]; ring)
  have hdG₁ : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G₁ (G₂ r) r := fun r _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t * g₂ s) (2 * g₂ s) r :=
      (((hasDerivAt_id r).const_mul 2).mul_const (g₂ s)).congr_deriv (by ring)
    exact (((hasDerivAt_comp_add_const s h2 r).sub (hasDerivAt_comp_sub_const s h2 r)).sub
      hlin).congr_deriv (by simp [G₂])
  have hdG₂ : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G₂ (G₃ r) r := fun r _ ↦
    (((hasDerivAt_comp_add_const s h3 r).add (hasDerivAt_comp_sub_const s h3 r)).sub_const
      (2 * g₂ s)).congr_deriv (by simp only [G₃]; ring)
  have hbdG₃ : ∀ r ∈ Set.Icc 0 δ, |G₃ r| ≤ (2 * B) * r ^ 1 := fun r hr ↦ by
    have hsub := abs_sub_le_on_Icc (by linarith [hr.1] : s - r ≤ s + r) (fun t _ ↦ h4 t)
      (fun t _ ↦ hB t)
    calc |G₃ r| = |g₃ (s + r) - g₃ (s - r)| := rfl
      _ ≤ B * ((s + r) - (s - r)) := hsub
      _ = (2 * B) * r ^ 1 := by ring
  have hbdG₂ := abs_pow_bound_of_hasDerivAt (by simp [G₂]; ring) hdG₂ hbdG₃
  have hbdG₁ := abs_pow_bound_of_hasDerivAt (by simp [G₁]) hdG₁ hbdG₂
  have hbdG := abs_pow_bound_of_hasDerivAt (by simp [G]; ring) hdG hbdG₁
  have hGδ := hbdG δ ⟨hδ.le, le_rfl⟩
  have hrew : (g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - g₂ s = G δ / δ ^ 2 := by
    simp only [G]; field_simp [hδ.ne']; ring
  rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
  calc |G δ| / δ ^ 2
      ≤ (2 * B / ((1 : ℕ) + 1) / ((1 + 1 : ℕ) + 1) / ((1 + 1 + 1 : ℕ) + 1) *
          δ ^ (1 + 1 + 1 + 1)) / δ ^ 2 :=
        div_le_div_of_nonneg_right hGδ (sq_nonneg δ)
    _ = B * δ ^ 2 / 12 := by push_cast; field_simp [hδ.ne']; ring

private lemma abs_trapezoid1_sub_integral_le {g g₁ g₂ : ℝ → ℝ} {a δ B : ℝ} (hδ : 0 < δ)
    (h1 : ∀ r, HasDerivAt g (g₁ r) r) (h2 : ∀ r, HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r, |g₂ r| ≤ B) :
    |(δ / 2) * (g a + g (a + δ)) - ∫ t in a..(a + δ), g t| ≤ B * δ ^ 3 / 12 := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (h1 t).continuousAt
  let G : ℝ → ℝ := fun r ↦ (r / 2) * (g a + g (a + r)) - ∫ t in a..(a + r), g t
  let G₁ : ℝ → ℝ := fun r ↦ (1 / 2) * (g a + g (a + r)) + (r / 2) * g₁ (a + r) - g (a + r)
  let G₂ : ℝ → ℝ := fun r ↦ (r / 2) * g₂ (a + r)
  have hdG : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G (G₁ r) r := fun r _ ↦ by
    have hcomp := hasDerivAt_comp_add_const a h1 r
    have hterm1 : HasDerivAt (fun t : ℝ ↦ (t / 2) * (g a + g (a + t)))
        ((1 / 2) * (g a + g (a + r)) + (r / 2) * g₁ (a + r)) r :=
      (((hasDerivAt_id r).div_const 2).mul (hcomp.const_add (g a))).congr_deriv (by simp)
    have hint_id : HasDerivAt (fun u : ℝ ↦ ∫ t in a..u, g t) (g (a + r)) (a + r) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a (a + r))
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hint : HasDerivAt (fun t : ℝ ↦ ∫ u in a..(a + t), g u) (g (a + r)) r :=
      (hint_id.comp r ((hasDerivAt_id r).const_add a)).congr_deriv (mul_one _)
    exact hterm1.sub hint
  have hdG₁ : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G₁ (G₂ r) r := fun r _ ↦ by
    have hcomp1 := hasDerivAt_comp_add_const a h1 r
    have hcomp2 := hasDerivAt_comp_add_const a h2 r
    have h1' : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (g a + g (a + t)))
        ((1 / 2 : ℝ) * g₁ (a + r)) r := (hcomp1.const_add (g a)).const_mul (1 / 2 : ℝ)
    have h2' : HasDerivAt (fun t : ℝ ↦ (t / 2) * g₁ (a + t))
        ((1 / 2) * g₁ (a + r) + (r / 2) * g₂ (a + r)) r :=
      (((hasDerivAt_id r).div_const 2).mul hcomp2).congr_deriv (by simp)
    exact ((h1'.add h2').sub hcomp1).congr_deriv (by simp [G₂]; ring)
  have hbdG₂ : ∀ r ∈ Set.Icc 0 δ, |G₂ r| ≤ (B / 2) * r ^ 1 := fun r hr ↦ by
    simp only [G₂, abs_mul, abs_div, abs_of_nonneg hr.1, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      pow_one]
    have := mul_le_mul_of_nonneg_left (hB (a + r)) (div_nonneg hr.1 (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hbdG₁ := abs_pow_bound_of_hasDerivAt (by simp [G₁]; ring) hdG₁ hbdG₂
  have hbdG := abs_pow_bound_of_hasDerivAt (by simp [G]) hdG hbdG₁
  have hGδ := hbdG δ ⟨hδ.le, le_rfl⟩
  calc |G δ| ≤ B / 2 / ((1 : ℕ) + 1) / ((1 + 1 : ℕ) + 1) * δ ^ (1 + 1 + 1) := hGδ
    _ = B * δ ^ 3 / 12 := by push_cast; ring

private lemma abs_periodic_trapezoid1D_sub_integral_le {L B : ℝ} {M : ℕ} [NeZero M]
    {g g₁ g₂ : ℝ → ℝ} (hL : 0 < L) (hper : ∀ x, g (x + L) = g x)
    (h1 : ∀ r, HasDerivAt g (g₁ r) r) (h2 : ∀ r, HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r, |g₂ r| ≤ B) :
    |meshStep L M * (∑ i : ZMod M, g ((i.val : ℝ) * meshStep L M)) - ∫ x in (0 : ℝ)..L, g x| ≤
      B * L * (meshStep L M) ^ 2 / 12 := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (h1 t).continuousAt
  let h : ℝ := meshStep L M
  have hsplit : ∫ x in (0 : ℝ)..L, g x =
      ∑ k ∈ Finset.range M, ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g x := by
    have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * h := by simp
    have hM : L = (M : ℝ) * h := (mul_meshStep L M).symm
    rw [h0, hM]
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) * h)
      fun k _ ↦ hg_cont.intervalIntegrable _ _).symm
  have htrap_sum : h * (∑ i : ZMod M, g ((i.val : ℝ) * h)) =
      ∑ k ∈ Finset.range M, (h / 2) * (g ((k : ℝ) * h) + g (((k + 1 : ℕ) : ℝ) * h)) := by
    rw [sum_zmod_eq_sum_range M (fun k : ℕ ↦ g ((k : ℝ) * h))]
    have hshift : ∑ k ∈ Finset.range M, g (((k + 1 : ℕ) : ℝ) * h) =
        ∑ k ∈ Finset.range M, g ((k : ℝ) * h) := by
      have hM : 1 ≤ M := NeZero.one_le
      have h1_sum : ∑ k ∈ Finset.range M, g (((k + 1 : ℕ) : ℝ) * h) =
          ∑ k ∈ Finset.Icc 1 M, g ((k : ℝ) * h) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ heq; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      rw [h1_sum, ← sum_zmod_periodic_eq_sum_Icc (L := L) (M := M) (g := g) (hper 0),
        sum_zmod_eq_sum_range M (fun k : ℕ ↦ g ((k : ℝ) * h))]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]; ring
  rw [show meshStep L M * (∑ i : ZMod M, g ((i.val : ℝ) * meshStep L M)) =
      h * (∑ i : ZMod M, g ((i.val : ℝ) * h)) from rfl, htrap_sum, hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range M,
      |(h / 2) * (g ((k : ℝ) * h) + g (((k + 1 : ℕ) : ℝ) * h)) -
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g x| ≤ B * h ^ 3 / 12 := fun k _ ↦ by
    have hstep : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    rw [hstep]
    exact abs_trapezoid1_sub_integral_le hh h1 h2 hB
  calc ∑ k ∈ Finset.range M,
          |(h / 2) * (g ((k : ℝ) * h) + g (((k + 1 : ℕ) : ℝ) * h)) -
            ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g x|
      ≤ ∑ _k ∈ Finset.range M, B * h ^ 3 / 12 := Finset.sum_le_sum hterm
    _ = ((M : ℝ) * h) * (B * h ^ 2 / 12) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = B * L * (meshStep L M) ^ 2 / 12 := by rw [mul_meshStep]; ring

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous (fun y ↦ ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hsum_eq : (fun y ↦ ∑ j ∈ insert i s, F j y) = fun y ↦ F i y + ∑ j ∈ s, F j y := by
      ext y; exact Finset.sum_insert hi
    rw [hsum_eq]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (a b : ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∑ i ∈ s, ∫ y in a..b, F i y) = ∫ y in a..b, ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hFs : ∀ j ∈ s, Continuous (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hcont_s : Continuous (fun y ↦ ∑ j ∈ s, F j y) := continuous_finset_sum_real s F hFs
    have hsum_ins : (fun y ↦ ∑ j ∈ insert i s, F j y) =
        fun y ↦ F i y + ∑ j ∈ s, F j y := by ext y; exact Finset.sum_insert hi
    rw [Finset.sum_insert hi, ih hFs, hsum_ins,
      intervalIntegral.integral_add ((hF i (Finset.mem_insert_self _ _)).intervalIntegrable a b)
        (hcont_s.intervalIntegrable a b)]

/-- Explicit 2D central-difference Laplacian consistency error bound (`O(h²)`, Section 2.1):
given pointwise `C⁴` partial derivatives in `x` and `y` bounded by `B`, the five-point Laplacian
satisfies `‖Δ_h (I_h φ) - I_h (φ_xx + φ_yy)‖_∞ ≤ B * h² / 6`. -/
theorem norm_discreteLaplacian_gridRestrict_sub_le {L B : ℝ} {M : ℕ} [NeZero M]
    {φ φx φxx φxxx φxxxx φy φyy φyyy φyyyy : ℝ × ℝ → ℝ}
    (hL : 0 < L)
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (hx1 : ∀ x y, HasDerivAt (fun t ↦ φ (t, y)) (φx (x, y)) x)
    (hx2 : ∀ x y, HasDerivAt (fun t ↦ φx (t, y)) (φxx (x, y)) x)
    (hx3 : ∀ x y, HasDerivAt (fun t ↦ φxx (t, y)) (φxxx (x, y)) x)
    (hx4 : ∀ x y, HasDerivAt (fun t ↦ φxxx (t, y)) (φxxxx (x, y)) x)
    (hy1 : ∀ x y, HasDerivAt (fun t ↦ φ (x, t)) (φy (x, y)) y)
    (hy2 : ∀ x y, HasDerivAt (fun t ↦ φy (x, t)) (φyy (x, y)) y)
    (hy3 : ∀ x y, HasDerivAt (fun t ↦ φyy (x, t)) (φyyy (x, y)) y)
    (hy4 : ∀ x y, HasDerivAt (fun t ↦ φyyy (x, t)) (φyyyy (x, y)) y)
    (hBx : ∀ x y, |φxxxx (x, y)| ≤ B) (hBy : ∀ x y, |φyyyy (x, y)| ≤ B) :
    ‖discreteLaplacian L M (gridRestrict L M φ) -
      gridRestrict L M (fun z ↦ φxx z + φyy z)‖ ≤ B * (meshStep L M) ^ 2 / 6 := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  refine norm_grid_le_iff.mpr fun ⟨i, j⟩ ↦ ?_
  rw [Pi.sub_apply, discreteLaplacian_apply]
  have hp1 := gridRestrict_add_one_fst hper (i, j)
  have hm1 := gridRestrict_sub_one_fst hper (i, j)
  have hp2 := gridRestrict_add_one_snd hper (i, j)
  have hm2 := gridRestrict_sub_one_snd hper (i, j)
  simp only [gridPoint_fst, gridPoint_snd] at hp1 hm1 hp2 hm2
  set x0 : ℝ := (i.val : ℝ) * meshStep L M
  set y0 : ℝ := (j.val : ℝ) * meshStep L M
  have h0 : gridRestrict L M φ (i, j) = φ (x0, y0) := rfl
  have hr : gridRestrict L M (fun z ↦ φxx z + φyy z) (i, j) = φxx (x0, y0) + φyy (x0, y0) := rfl
  have hsplit :
      (gridRestrict L M φ (i + 1, j) + gridRestrict L M φ (i - 1, j) +
          gridRestrict L M φ (i, j + 1) + gridRestrict L M φ (i, j - 1) -
          4 * gridRestrict L M φ (i, j)) / (meshStep L M) ^ 2 -
        gridRestrict L M (fun z ↦ φxx z + φyy z) (i, j) =
      ((φ (x0 + meshStep L M, y0) - 2 * φ (x0, y0) + φ (x0 - meshStep L M, y0)) /
          (meshStep L M) ^ 2 - φxx (x0, y0)) +
      ((φ (x0, y0 + meshStep L M) - 2 * φ (x0, y0) + φ (x0, y0 - meshStep L M)) /
          (meshStep L M) ^ 2 - φyy (x0, y0)) := by
    rw [hp1, hm1, hp2, hm2, h0, hr]; ring
  rw [hsplit]
  have hbx := abs_centralDiff2_sub_le (g := fun t ↦ φ (t, y0)) (g₁ := fun t ↦ φx (t, y0))
    (g₂ := fun t ↦ φxx (t, y0)) (g₃ := fun t ↦ φxxx (t, y0)) (g₄ := fun t ↦ φxxxx (t, y0))
    (s := x0) hh (fun t ↦ hx1 t y0) (fun t ↦ hx2 t y0) (fun t ↦ hx3 t y0) (fun t ↦ hx4 t y0)
    (fun t ↦ hBx t y0)
  have hby := abs_centralDiff2_sub_le (g := fun t ↦ φ (x0, t)) (g₁ := fun t ↦ φy (x0, t))
    (g₂ := fun t ↦ φyy (x0, t)) (g₃ := fun t ↦ φyyy (x0, t)) (g₄ := fun t ↦ φyyyy (x0, t))
    (s := y0) hh (fun t ↦ hy1 x0 t) (fun t ↦ hy2 x0 t) (fun t ↦ hy3 x0 t) (fun t ↦ hy4 x0 t)
    (fun t ↦ hBy x0 t)
  calc |((φ (x0 + meshStep L M, y0) - 2 * φ (x0, y0) + φ (x0 - meshStep L M, y0)) /
            (meshStep L M) ^ 2 - φxx (x0, y0)) +
          ((φ (x0, y0 + meshStep L M) - 2 * φ (x0, y0) + φ (x0, y0 - meshStep L M)) /
            (meshStep L M) ^ 2 - φyy (x0, y0))|
      ≤ _ + _ := abs_add_le _ _
    _ ≤ B * (meshStep L M) ^ 2 / 12 + B * (meshStep L M) ^ 2 / 12 := add_le_add hbx hby
    _ = B * (meshStep L M) ^ 2 / 6 := by ring

/-- Explicit 2D forward-gradient consistency error bound (`O(h)`):
given pointwise `C²` partial derivatives in `x` and `y` bounded by `B`, the forward discrete
gradient satisfies `‖∇_h (I_h φ) - I_h (φ_x, φ_y)‖_∞ ≤ B * h / 2`. -/
theorem norm_discreteGrad_gridRestrict_sub_le {L B : ℝ} {M : ℕ} [NeZero M]
    {φ φx φxx φy φyy : ℝ × ℝ → ℝ}
    (hL : 0 < L)
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (hx1 : ∀ x y, HasDerivAt (fun t ↦ φ (t, y)) (φx (x, y)) x)
    (hx2 : ∀ x y, HasDerivAt (fun t ↦ φx (t, y)) (φxx (x, y)) x)
    (hy1 : ∀ x y, HasDerivAt (fun t ↦ φ (x, t)) (φy (x, y)) y)
    (hy2 : ∀ x y, HasDerivAt (fun t ↦ φy (x, t)) (φyy (x, y)) y)
    (hBx : ∀ x y, |φxx (x, y)| ≤ B) (hBy : ∀ x y, |φyy (x, y)| ≤ B) :
    ‖discreteGrad L M (gridRestrict L M φ) -
      fun p ↦ (φx (gridPoint L M p), φy (gridPoint L M p))‖ ≤ B * meshStep L M / 2 := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBx 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨i, j⟩ ↦ ?_
  have hp1 := gridRestrict_add_one_fst hper (i, j)
  have hp2 := gridRestrict_add_one_snd hper (i, j)
  simp only [gridPoint_fst, gridPoint_snd] at hp1 hp2
  set x0 : ℝ := (i.val : ℝ) * meshStep L M
  set y0 : ℝ := (j.val : ℝ) * meshStep L M
  have hbx := abs_forwardDiff1_sub_le (g := fun t ↦ φ (t, y0)) (g₁ := fun t ↦ φx (t, y0))
    (g₂ := fun t ↦ φxx (t, y0)) (s := x0) hh (fun t ↦ hx1 t y0) (fun t ↦ hx2 t y0)
    (fun t ↦ hBx t y0)
  have hby := abs_forwardDiff1_sub_le (g := fun t ↦ φ (x0, t)) (g₁ := fun t ↦ φy (x0, t))
    (g₂ := fun t ↦ φyy (x0, t)) (s := y0) hh (fun t ↦ hy1 x0 t) (fun t ↦ hy2 x0 t)
    (fun t ↦ hBy x0 t)
  rw [Pi.sub_apply, Prod.norm_def, max_le_iff]
  constructor
  · simpa only [Prod.fst_sub, discreteGrad_fst, Real.norm_eq_abs, hp1, gridRestrict_apply,
      gridPoint_def] using hbx
  · simpa only [Prod.snd_sub, discreteGrad_snd, Real.norm_eq_abs, hp2, gridRestrict_apply,
      gridPoint_def] using hby

/-- Explicit 2D periodic trapezoidal quadrature bound (`O(h²)`, Section 2.1):
`|⟨I_h φ, 1⟩ - ∫_0^L ∫_0^L φ(x, y) dy dx| ≤ B * L² * h² / 6` under uniform second-derivative
bounds `|φ_xx|, |φ_yy| ≤ B`. -/
theorem abs_discreteInner_gridRestrict_one_sub_integral_le {L B : ℝ} {M : ℕ} [NeZero M]
    {φ φx φxx φy φyy : ℝ × ℝ → ℝ}
    (hL : 0 < L)
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (hcont : Continuous φ)
    (hx1 : ∀ x y, HasDerivAt (fun t ↦ φ (t, y)) (φx (x, y)) x)
    (hx2 : ∀ x y, HasDerivAt (fun t ↦ φx (t, y)) (φxx (x, y)) x)
    (hy1 : ∀ x y, HasDerivAt (fun t ↦ φ (x, t)) (φy (x, y)) y)
    (hy2 : ∀ x y, HasDerivAt (fun t ↦ φy (x, t)) (φyy (x, y)) y)
    (hBx : ∀ x y, |φxx (x, y)| ≤ B) (hBy : ∀ x y, |φyy (x, y)| ≤ B) :
    |discreteInner L M (gridRestrict L M φ) (fun _ ↦ 1) -
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, φ (x, y)| ≤
      B * L ^ 2 * (meshStep L M) ^ 2 / 6 := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  let h : ℝ := meshStep L M
  have hinner_rew : discreteInner L M (gridRestrict L M φ) (fun _ ↦ 1) =
      h * ∑ i : ZMod M, (h * ∑ j : ZMod M, φ ((i.val : ℝ) * h, (j.val : ℝ) * h)) := by
    rw [discreteInner_def, Fintype.sum_prod_type]
    simp only [mul_one, gridRestrict_apply, gridPoint_def, ← Finset.mul_sum]; ring
  let I_y : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..L, φ (x, y)
  have hstep1 : |h * ∑ i : ZMod M, (h * ∑ j : ZMod M, φ ((i.val : ℝ) * h, (j.val : ℝ) * h)) -
      h * ∑ i : ZMod M, I_y ((i.val : ℝ) * h)| ≤ B * L ^ 2 * h ^ 2 / 12 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hh]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh.le).trans ?_
    have hrow : ∀ i : ZMod M,
        |h * ∑ j : ZMod M, φ ((i.val : ℝ) * h, (j.val : ℝ) * h) - I_y ((i.val : ℝ) * h)| ≤
          B * L * h ^ 2 / 12 := fun i ↦
      abs_periodic_trapezoid1D_sub_integral_le (L := L) (M := M)
        (g := fun y ↦ φ ((i.val : ℝ) * h, y)) (g₁ := fun y ↦ φy ((i.val : ℝ) * h, y))
        (g₂ := fun y ↦ φyy ((i.val : ℝ) * h, y))
        hL (fun y ↦ (hper _ y).2) (fun y ↦ hy1 _ y) (fun y ↦ hy2 _ y) (fun y ↦ hBy _ y)
    calc h * ∑ i : ZMod M, |h * ∑ j : ZMod M, φ ((i.val : ℝ) * h, (j.val : ℝ) * h) -
            I_y ((i.val : ℝ) * h)|
        ≤ h * ∑ _i : ZMod M, B * L * h ^ 2 / 12 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) hh.le
      _ = ((M : ℝ) * h) * (B * L * h ^ 2 / 12) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
      _ = B * L ^ 2 * h ^ 2 / 12 := by rw [mul_meshStep]; ring
  have hstep2 : |h * ∑ i : ZMod M, I_y ((i.val : ℝ) * h) - ∫ x in (0 : ℝ)..L, I_y x| ≤
      B * L ^ 2 * h ^ 2 / 12 := by
    have hswap : ∫ x in (0 : ℝ)..L, I_y x = ∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, φ (x, y) :=
      MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun x y ↦ φ (x, y))
        ((hcont.continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
    have hcont_i : ∀ i ∈ (Finset.univ : Finset (ZMod M)),
        Continuous (fun y : ℝ ↦ φ ((i.val : ℝ) * h, y)) := fun _ _ ↦
      hcont.comp (continuous_const.prodMk continuous_id)
    have hsum_int : h * ∑ i : ZMod M, I_y ((i.val : ℝ) * h) =
        ∫ y in (0 : ℝ)..L, (h * ∑ i : ZMod M, φ ((i.val : ℝ) * h, y)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral_finset_sum_continuous Finset.univ
        (fun (i : ZMod M) (y : ℝ) ↦ φ ((i.val : ℝ) * h, y)) 0 L hcont_i
    have hdiff_int : h * ∑ i : ZMod M, I_y ((i.val : ℝ) * h) - ∫ x in (0 : ℝ)..L, I_y x =
        ∫ y in (0 : ℝ)..L, (h * ∑ i : ZMod M, φ ((i.val : ℝ) * h, y) -
          ∫ x in (0 : ℝ)..L, φ (x, y)) := by
      rw [hsum_int, hswap, ← intervalIntegral.integral_sub]
      · exact (continuous_const.mul (continuous_finset_sum_real Finset.univ
          (fun (i : ZMod M) (y : ℝ) ↦ φ ((i.val : ℝ) * h, y)) hcont_i)).intervalIntegrable 0 L
      · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun y x ↦ φ (x, y)) (hcont.comp continuous_swap) 0 L).intervalIntegrable 0 L
    rw [hdiff_int]
    have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) L,
        ‖h * ∑ i : ZMod M, φ ((i.val : ℝ) * h, y) - ∫ x in (0 : ℝ)..L, φ (x, y)‖ ≤
          B * L * h ^ 2 / 12 := fun y _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_periodic_trapezoid1D_sub_integral_le (L := L) (M := M) (g := fun x ↦ φ (x, y))
        (g₁ := fun x ↦ φx (x, y)) (g₂ := fun x ↦ φxx (x, y))
        hL (fun x ↦ (hper x y).1) (fun x ↦ hx1 x y) (fun x ↦ hx2 x y) (fun x ↦ hBx x y)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hbd
    exact hbd.trans_eq (by ring)
  rw [hinner_rew]
  calc |h * ∑ i : ZMod M, (h * ∑ j : ZMod M, φ ((i.val : ℝ) * h, (j.val : ℝ) * h)) -
          ∫ x in (0 : ℝ)..L, I_y x|
      = |(h * ∑ i : ZMod M, (h * ∑ j : ZMod M, φ ((i.val : ℝ) * h, (j.val : ℝ) * h)) -
            h * ∑ i : ZMod M, I_y ((i.val : ℝ) * h)) +
          (h * ∑ i : ZMod M, I_y ((i.val : ℝ) * h) - ∫ x in (0 : ℝ)..L, I_y x)| := by ring_nf
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ B * L ^ 2 * h ^ 2 / 12 + B * L ^ 2 * h ^ 2 / 12 := add_le_add hstep1 hstep2
    _ = B * L ^ 2 * (meshStep L M) ^ 2 / 6 := by ring

private lemma periodic2D_exists_bound {L : ℝ} (hL : 0 < L) {ψ : ℝ × ℝ → ℝ}
    (hcont : Continuous ψ)
    (hper : ∀ x y : ℝ, ψ (x + L, y) = ψ (x, y) ∧ ψ (x, y + L) = ψ (x, y)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, |ψ (x, y)| ≤ B := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩
  obtain ⟨z₀, _, hz₀⟩ := hcomp.exists_isMaxOn hne hcont.abs.continuousOn
  refine ⟨|ψ z₀|, abs_nonneg _, fun x y ↦ ?_⟩
  have hpx : Function.Periodic (fun t ↦ ψ (t, y)) L := fun t ↦ (hper t y).1
  obtain ⟨x', hx', hxeq⟩ := hpx.exists_mem_Ico₀ hL x
  have hpy : Function.Periodic (fun t ↦ ψ (x', t)) L := fun t ↦ (hper x' t).2
  obtain ⟨y', hy', hyeq⟩ := hpy.exists_mem_Ico₀ hL y
  have hmem : (x', y') ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L :=
    ⟨⟨hx'.1, hx'.2.le⟩, ⟨hy'.1, hy'.2.le⟩⟩
  calc |ψ (x, y)| = |ψ (x', y)| := congrArg abs hxeq
    _ = |ψ (x', y')| := congrArg abs hyeq
    _ ≤ |ψ z₀| := hz₀ hmem

private lemma hasDerivAt_fst_of_contDiff {k : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (k + 1) ψ) :
    ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ ψ (t, y)) (fderiv ℝ ψ (x, y) (1, 0)) x := fun x y ↦ by
  have hdiff : DifferentiableAt ℝ ψ (x, y) :=
    (hψ.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiable
      (by simp) (x, y)
  have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x hline

private lemma hasDerivAt_snd_of_contDiff {k : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (k + 1) ψ) :
    ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ ψ (x, t)) (fderiv ℝ ψ (x, y) (0, 1)) y := fun x y ↦ by
  have hdiff : DifferentiableAt ℝ ψ (x, y) :=
    (hψ.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiable
      (by simp) (x, y)
  have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hdiff.hasFDerivAt.comp_hasDerivAt y hline

private lemma contDiff_partial_of_contDiff {k : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (k + 1) ψ)
    (v : ℝ × ℝ) : ContDiff ℝ k (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hψ.fderiv_right (m := (k : ℕ)) (by norm_cast))

private lemma periodic2D_fderiv {L : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, ψ (x + L, y) = ψ (x, y) ∧ ψ (x, y + L) = ψ (x, y)) (v : ℝ × ℝ) :
    ∀ x y : ℝ, fderiv ℝ ψ (x + L, y) v = fderiv ℝ ψ (x, y) v ∧
      fderiv ℝ ψ (x, y + L) v = fderiv ℝ ψ (x, y) v := fun x y ↦ by
  have h1 : (fun z : ℝ × ℝ ↦ ψ (z + (L, 0))) = ψ := by
    ext ⟨a, b⟩; simpa using (hper a b).1
  have h2 : (fun z : ℝ × ℝ ↦ ψ (z + (0, L))) = ψ := by
    ext ⟨a, b⟩; simpa using (hper a b).2
  have hf1 : fderiv ℝ ψ ((x, y) + (L, 0)) = fderiv ℝ ψ (x, y) := by
    rw [← fderiv_comp_add_right (f := ψ) (x := (x, y)) (L, 0), h1]
  have hf2 : fderiv ℝ ψ ((x, y) + (0, L)) = fderiv ℝ ψ (x, y) := by
    rw [← fderiv_comp_add_right (f := ψ) (x := (x, y)) (0, L), h2]
  exact ⟨by simpa using congrArg (fun T ↦ T v) hf1, by simpa using congrArg (fun T ↦ T v) hf2⟩

/-- Mesh-independent `O(h²)` central-difference consistency for any `C⁴` `L`-periodic function
`φ : ℝ × ℝ → ℝ`: there exists `C ≥ 0` independent of `M` such that
`‖Δ_h (I_h φ) - I_h (∂_xx φ + ∂_yy φ)‖_∞ ≤ C * (meshStep L M)²` for all `M ≠ 0`. -/
theorem exists_discreteLaplacian_consistency_bound {L : ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hφ : ContDiff ℝ 4 φ)
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M],
      ‖discreteLaplacian L M (gridRestrict L M φ) -
        gridRestrict L M (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ φ w (1, 0)) z (1, 0) +
            fderiv ℝ (fun w ↦ fderiv ℝ φ w (0, 1)) z (0, 1))‖ ≤
        C * (meshStep L M) ^ 2 := by
  let φx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (1, 0)
  let φxx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φx z (1, 0)
  let φxxx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φxx z (1, 0)
  let φxxxx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φxxx z (1, 0)
  let φy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (0, 1)
  let φyy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φy z (0, 1)
  let φyyy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φyy z (0, 1)
  let φyyyy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φyyy z (0, 1)
  have hcx1 : ContDiff ℝ 3 φx := contDiff_partial_of_contDiff (k := 3) hφ (1, 0)
  have hcx2 : ContDiff ℝ 2 φxx := contDiff_partial_of_contDiff (k := 2) hcx1 (1, 0)
  have hcx3 : ContDiff ℝ 1 φxxx := contDiff_partial_of_contDiff (k := 1) hcx2 (1, 0)
  have hcx4 : ContDiff ℝ 0 φxxxx := contDiff_partial_of_contDiff (k := 0) hcx3 (1, 0)
  have hcy1 : ContDiff ℝ 3 φy := contDiff_partial_of_contDiff (k := 3) hφ (0, 1)
  have hcy2 : ContDiff ℝ 2 φyy := contDiff_partial_of_contDiff (k := 2) hcy1 (0, 1)
  have hcy3 : ContDiff ℝ 1 φyyy := contDiff_partial_of_contDiff (k := 1) hcy2 (0, 1)
  have hcy4 : ContDiff ℝ 0 φyyyy := contDiff_partial_of_contDiff (k := 0) hcy3 (0, 1)
  obtain ⟨Bx, hBx0, hBx⟩ := periodic2D_exists_bound hL hcx4.continuous
    (periodic2D_fderiv (periodic2D_fderiv (periodic2D_fderiv (periodic2D_fderiv hper _) _) _) _)
  obtain ⟨By, hBy0, hBy⟩ := periodic2D_exists_bound hL hcy4.continuous
    (periodic2D_fderiv (periodic2D_fderiv (periodic2D_fderiv (periodic2D_fderiv hper _) _) _) _)
  refine ⟨max Bx By / 6, by positivity, fun M _ ↦ ?_⟩
  have hle := norm_discreteLaplacian_gridRestrict_sub_le (L := L) (M := M) (B := max Bx By)
    hL hper (hasDerivAt_fst_of_contDiff (k := 3) hφ) (hasDerivAt_fst_of_contDiff (k := 2) hcx1)
    (hasDerivAt_fst_of_contDiff (k := 1) hcx2) (hasDerivAt_fst_of_contDiff (k := 0) hcx3)
    (hasDerivAt_snd_of_contDiff (k := 3) hφ) (hasDerivAt_snd_of_contDiff (k := 2) hcy1)
    (hasDerivAt_snd_of_contDiff (k := 1) hcy2) (hasDerivAt_snd_of_contDiff (k := 0) hcy3)
    (fun x y ↦ (hBx x y).trans (le_max_left _ _)) (fun x y ↦ (hBy x y).trans (le_max_right _ _))
  exact hle.trans_eq (by ring)

/-- Mesh-independent `O(h)` forward-gradient consistency for any `C²` `L`-periodic function
`φ : ℝ × ℝ → ℝ`: there exists `C ≥ 0` independent of `M` such that
`‖∇_h (I_h φ) - I_h (∂_x φ, ∂_y φ)‖_∞ ≤ C * meshStep L M` for all `M ≠ 0`. -/
theorem exists_discreteGrad_consistency_bound {L : ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M],
      ‖discreteGrad L M (gridRestrict L M φ) -
        fun p ↦ (fderiv ℝ φ (gridPoint L M p) (1, 0), fderiv ℝ φ (gridPoint L M p) (0, 1))‖ ≤
        C * meshStep L M := by
  let φx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (1, 0)
  let φxx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φx z (1, 0)
  let φy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (0, 1)
  let φyy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φy z (0, 1)
  have hcx1 : ContDiff ℝ 1 φx := contDiff_partial_of_contDiff (k := 1) hφ (1, 0)
  have hcx2 : ContDiff ℝ 0 φxx := contDiff_partial_of_contDiff (k := 0) hcx1 (1, 0)
  have hcy1 : ContDiff ℝ 1 φy := contDiff_partial_of_contDiff (k := 1) hφ (0, 1)
  have hcy2 : ContDiff ℝ 0 φyy := contDiff_partial_of_contDiff (k := 0) hcy1 (0, 1)
  obtain ⟨Bx, hBx0, hBx⟩ := periodic2D_exists_bound hL hcx2.continuous
    (periodic2D_fderiv (periodic2D_fderiv hper _) _)
  obtain ⟨By, hBy0, hBy⟩ := periodic2D_exists_bound hL hcy2.continuous
    (periodic2D_fderiv (periodic2D_fderiv hper _) _)
  refine ⟨max Bx By / 2, by positivity, fun M _ ↦ ?_⟩
  have hle := norm_discreteGrad_gridRestrict_sub_le (L := L) (M := M) (B := max Bx By)
    hL hper (hasDerivAt_fst_of_contDiff (k := 1) hφ) (hasDerivAt_fst_of_contDiff (k := 0) hcx1)
    (hasDerivAt_snd_of_contDiff (k := 1) hφ) (hasDerivAt_snd_of_contDiff (k := 0) hcy1)
    (fun x y ↦ (hBx x y).trans (le_max_left _ _)) (fun x y ↦ (hBy x y).trans (le_max_right _ _))
  exact hle.trans_eq (by ring)

/-- Mesh-independent `O(h²)` 2D periodic trapezoidal quadrature error for any `C²` `L`-periodic
function `φ : ℝ × ℝ → ℝ` (Section 2.1): there exists `C ≥ 0` independent of `M` such that
`|⟨I_h φ, 1⟩ - ∫_0^L ∫_0^L φ(x, y) dy dx| ≤ C * (meshStep L M)²` for all `M ≠ 0`. -/
theorem exists_periodic_trapezoidal_bound {L : ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M],
      |discreteInner L M (gridRestrict L M φ) (fun _ ↦ 1) -
          ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, φ (x, y)| ≤
        C * (meshStep L M) ^ 2 := by
  let φx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (1, 0)
  let φxx : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φx z (1, 0)
  let φy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (0, 1)
  let φyy : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φy z (0, 1)
  have hcx1 : ContDiff ℝ 1 φx := contDiff_partial_of_contDiff (k := 1) hφ (1, 0)
  have hcx2 : ContDiff ℝ 0 φxx := contDiff_partial_of_contDiff (k := 0) hcx1 (1, 0)
  have hcy1 : ContDiff ℝ 1 φy := contDiff_partial_of_contDiff (k := 1) hφ (0, 1)
  have hcy2 : ContDiff ℝ 0 φyy := contDiff_partial_of_contDiff (k := 0) hcy1 (0, 1)
  obtain ⟨Bx, hBx0, hBx⟩ := periodic2D_exists_bound hL hcx2.continuous
    (periodic2D_fderiv (periodic2D_fderiv hper _) _)
  obtain ⟨By, hBy0, hBy⟩ := periodic2D_exists_bound hL hcy2.continuous
    (periodic2D_fderiv (periodic2D_fderiv hper _) _)
  refine ⟨max Bx By * L ^ 2 / 6, by positivity, fun M _ ↦ ?_⟩
  have hle := abs_discreteInner_gridRestrict_one_sub_integral_le (L := L) (M := M)
    (B := max Bx By) hL hper hφ.continuous
    (hasDerivAt_fst_of_contDiff (k := 1) hφ) (hasDerivAt_fst_of_contDiff (k := 0) hcx1)
    (hasDerivAt_snd_of_contDiff (k := 1) hφ) (hasDerivAt_snd_of_contDiff (k := 0) hcy1)
    (fun x y ↦ (hBx x y).trans (le_max_left _ _)) (fun x y ↦ (hBy x y).trans (le_max_right _ _))
  exact hle.trans_eq (by ring)

end ConsistencyAndQuadrature

end Papers.arxiv_2203_06829
