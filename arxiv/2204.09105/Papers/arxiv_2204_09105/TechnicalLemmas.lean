module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.DualNormBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chain-Rule Difference Estimates and **Lemma 4.6** (`Lemma:technical1`)

Formalization of **Lemma 4.6** (, `sinkhornFINAL.tex:674–746`) and its
Laplace-kernel and logarithmic chain-rule machinery in Section 4.2 of `arXiv:2204.09105v1`.

## Main declarations

- `potential_partialDeriv_diff_sq_le`: **Lemma 4.6** across all compact supports $\Omega \subset
  \mathbb{R}^d$, with
  verbatim pure $D_\Omega^{2 |\alpha|}$ in the first inequality and $(1 + D_\Omega)$ powers in the
  second.
- `Papers.arxiv_2204_09105.potential_partialDeriv_diff_sq_le_diam_ge_one`: verbatim
  **Lemma 4.6** when $D_\Omega \ge 1$.

## Source correspondence

-  (`sinkhornFINAL.tex:674–746`):
  `potential_partialDeriv_diff_sq_le`, `potential_partialDeriv_diff_sq_le_diam_ge_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Chain-Rule Difference Lemma and **Lemma 4.6** (`Lemma:technical1`) -/

private lemma continuous_finsetProd {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_abs_inner_le {d j : ℕ} (v : Fin j → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) {B : ℝ} (hu : ‖u‖ ≤ B) :
    (∏ r : Fin j, |⟪v r, u⟫|) ≤ B ^ j * ∏ r : Fin j, ‖v r‖ := by
  calc (∏ r : Fin j, |⟪v r, u⟫|)
    _ ≤ ∏ r : Fin j, (‖v r‖ * B) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
          (abs_real_inner_le_norm (v r) u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    _ = B ^ j * ∏ r : Fin j, ‖v r‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_comm]

private lemma eqOn_iteratedDeriv_inv :
    ∀ n : ℕ, EqOn (iteratedDeriv n (fun t : ℝ ↦ t⁻¹))
      (fun t : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (t⁻¹) ^ (n + 1)) (Ioi 0)
  | 0 => fun _ _ ↦ by simp
  | n + 1 => fun t ht ↦ by
    have ht0 : t ≠ 0 := (mem_Ioi.1 ht).ne'
    have hev : iteratedDeriv n (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (u⁻¹) ^ (n + 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) (eqOn_iteratedDeriv_inv n)
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_inv : HasDerivAt (fun u : ℝ ↦ (u⁻¹) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (t⁻¹) ^ n * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht0).pow (n + 1)
    rw [(hd_inv.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))).deriv,
      show (t ^ 2)⁻¹ = (t⁻¹) ^ 2 from (inv_pow t 2).symm, Nat.factorial_succ]
    push_cast; ring

private lemma norm_iteratedFDeriv_neg_log_sub_le {d : ℕ} (s : ℕ) :
    ∃ K_s : ℝ, 0 < K_s ∧
      ∀ {W₁ W₂ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) W₁ → ContDiff ℝ (⊤ : ℕ∞) W₂ →
      (∀ x, 0 < W₁ x) → (∀ x, 0 < W₂ x) → W₁ 0 = 1 → W₂ 0 = 1 →
      ∀ {A Δ : ℝ}, 0 ≤ A → 0 ≤ Δ →
      (∀ j : ℕ, 1 ≤ j → j ≤ s →
        ‖iteratedFDeriv ℝ j W₁ 0‖ ≤ A ^ j ∧ ‖iteratedFDeriv ℝ j W₂ 0‖ ≤ A ^ j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ s → ‖iteratedFDeriv ℝ j (W₁ - W₂) 0‖ ≤ A ^ j * Δ) →
      ∀ k : ℕ, 1 ≤ k → k ≤ s →
        ‖iteratedFDeriv ℝ k ((fun x ↦ -Real.log (W₁ x)) - (fun x ↦ -Real.log (W₂ x))) 0‖ ≤
          K_s * A ^ k * Δ := by
  let E := EuclideanSpace ℝ (Fin d)
  let C_inv : ℝ := ((s.factorial : ℝ) ^ 2)
  let C_prod : ℝ := (2 : ℝ) ^ s * C_inv ^ 2
  let C_diff_inv : ℝ := (2 : ℝ) ^ s * C_prod
  let K_s : ℝ := (2 : ℝ) ^ s * (C_diff_inv + C_inv) + 1
  refine ⟨K_s, by dsimp only [K_s, C_diff_inv, C_prod, C_inv]; positivity,
    fun {W₁ W₂} hW₁_c hW₂_c hW₁_p hW₂_p hW₁_0 hW₂_0 {A Δ} hA hΔ hW_der hdiff_der k hk1 hks ↦ ?_⟩
  have hinv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t⁻¹) (Ioi 0) :=
    contDiff_id.contDiffOn.inv fun _ ht ↦ (mem_Ioi.1 ht).ne'
  have hinv_1_bd : ∀ i : ℕ, i ≤ s →
      ‖iteratedFDerivWithin ℝ i (fun t : ℝ ↦ t⁻¹) (Ioi (0 : ℝ)) 1‖ ≤ (s.factorial : ℝ) := by
    intro i his
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 zero_lt_one),
      eqOn_iteratedDeriv_inv i (mem_Ioi.2 zero_lt_one)]
    simp only [inv_one, one_pow, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_mul,
      Real.norm_natCast]
    exact_mod_cast Nat.factorial_le his
  have hinv_W_bd : ∀ {W : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) W → (∀ x, 0 < W x) → W 0 = 1 →
      (∀ j, 1 ≤ j → j ≤ s → ‖iteratedFDeriv ℝ j W 0‖ ≤ A ^ j) →
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (W x)⁻¹) ∧
      ∀ m : ℕ, m ≤ s → ‖iteratedFDeriv ℝ m (fun x ↦ (W x)⁻¹) 0‖ ≤ C_inv * A ^ m := by
    intro W hWc hWp hW0 hWd
    refine ⟨hWc.inv fun x ↦ (hWp x).ne', fun m hms ↦ ?_⟩
    have hcomp := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (N := (⊤ : ℕ∞))
      (f := W) (g := fun t : ℝ ↦ t⁻¹) (t := Ioi 0)
      (by rintro _ ⟨x, rfl⟩; exact hWp x) isOpen_Ioi.uniqueDiffOn hinv_smooth hWc
      (WithTop.coe_le_coe.2 le_top) 0 (C := (s.factorial : ℝ)) (D := A)
      (fun i him ↦ by rw [hW0]; exact hinv_1_bd i (him.trans hms))
      (fun j hj1 hjm ↦ hWd j hj1 (hjm.trans hms))
    change ‖iteratedFDeriv ℝ m ((fun t : ℝ ↦ t⁻¹) ∘ W) 0‖ ≤ _
    refine hcomp.trans ?_
    have hm_fac : (m.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hms
    calc (m.factorial : ℝ) * (s.factorial : ℝ) * A ^ m
      _ ≤ (s.factorial : ℝ) * (s.factorial : ℝ) * A ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_fac (by positivity))
            (pow_nonneg hA m)
      _ = C_inv * A ^ m := by dsimp only [C_inv]; ring
  obtain ⟨hinv1_c, hinv1_bd⟩ := hinv_W_bd hW₁_c hW₁_p hW₁_0 (fun j h1 h2 ↦ (hW_der j h1 h2).1)
  obtain ⟨hinv2_c, hinv2_bd⟩ := hinv_W_bd hW₂_c hW₂_p hW₂_0 (fun j h1 h2 ↦ (hW_der j h1 h2).2)
  let P_inv : E → ℝ := fun x ↦ (W₁ x)⁻¹ * (W₂ x)⁻¹
  have hP_inv_c : ContDiff ℝ (⊤ : ℕ∞) P_inv := hinv1_c.mul hinv2_c
  have hP_inv_bd : ∀ r : ℕ, r ≤ s → ‖iteratedFDeriv ℝ r P_inv 0‖ ≤ C_prod * A ^ r := by
    intro r hrs
    have hleib := norm_iteratedFDeriv_mul_le hinv1_c hinv2_c (0 : E)
      (n := r) (WithTop.coe_le_coe.2 le_top)
    have hsum_c : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) ≤ (2 : ℝ) ^ s := by
      have h1 : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      rw [h1]; exact pow_le_pow_right₀ one_le_two hrs
    calc ‖iteratedFDeriv ℝ r P_inv 0‖
      _ ≤ ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * (C_inv * A ^ i) * (C_inv * A ^ (r - i)) :=
          hleib.trans <| Finset.sum_le_sum fun i hi ↦ by
            have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hinv1_bd i (hir.trans hrs))
                (Nat.cast_nonneg _))
              (hinv2_bd (r - i) (by omega)) (norm_nonneg _)
              (by dsimp only [C_inv]; positivity)
      _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * (C_inv ^ 2 * A ^ r) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          calc (r.choose i : ℝ) * (C_inv * A ^ i) * (C_inv * A ^ (r - i))
            _ = (r.choose i : ℝ) * C_inv ^ 2 * (A ^ i * A ^ (r - i)) := by ring
            _ = (r.choose i : ℝ) * (C_inv ^ 2 * A ^ r) := by
                rw [← pow_add, Nat.add_sub_of_le hir]; ring
      _ ≤ C_prod * A ^ r := by
          dsimp only [C_prod]
          exact (mul_le_mul_of_nonneg_right hsum_c (by positivity)).trans_eq (by ring)
  let D_inv : E → ℝ := fun x ↦ (W₂ x)⁻¹ - (W₁ x)⁻¹
  have hD_inv_eq : D_inv = fun x ↦ P_inv x * (W₁ - W₂) x := funext fun x ↦ by
    dsimp only [D_inv, P_inv, Pi.sub_apply]
    field_simp [(hW₁_p x).ne', (hW₂_p x).ne']
  have hD_inv_bd : ∀ r : ℕ, r ≤ s → ‖iteratedFDeriv ℝ r D_inv 0‖ ≤ C_diff_inv * A ^ r * Δ := by
    intro r hrs
    rw [hD_inv_eq]
    have hleib := norm_iteratedFDeriv_mul_le hP_inv_c (hW₁_c.sub hW₂_c) (0 : E)
      (n := r) (WithTop.coe_le_coe.2 le_top)
    have hterm : ∀ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i P_inv 0‖ *
          ‖iteratedFDeriv ℝ (r - i) (W₁ - W₂) 0‖ ≤
          (r.choose i : ℝ) * (C_prod * A ^ r * Δ) := fun i hi ↦ by
      have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      by_cases hri0 : r - i = 0
      · rw [hri0, norm_iteratedFDeriv_zero, Pi.sub_apply, hW₁_0, hW₂_0, sub_self, norm_zero,
          mul_zero]
        dsimp only [C_prod, C_inv]; positivity
      · have hri1 : 1 ≤ r - i := Nat.pos_of_ne_zero hri0
        have h1 := hP_inv_bd i (hir.trans hrs)
        have h2 := hdiff_der (r - i) hri1 (by omega)
        calc (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i P_inv 0‖ *
              ‖iteratedFDeriv ℝ (r - i) (W₁ - W₂) 0‖
          _ ≤ (r.choose i : ℝ) * (C_prod * A ^ i) * (A ^ (r - i) * Δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by dsimp only [C_prod, C_inv]; positivity)
          _ = (r.choose i : ℝ) * C_prod * (A ^ i * A ^ (r - i)) * Δ := by ring
          _ = (r.choose i : ℝ) * (C_prod * A ^ r * Δ) := by
              rw [← pow_add, Nat.add_sub_of_le hir]; ring
    have hsum_c : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) ≤ (2 : ℝ) ^ s := by
      have h1 : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      rw [h1]; exact pow_le_pow_right₀ one_le_two hrs
    calc _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (C_prod * A ^ r * Δ) :=
          hleib.trans (Finset.sum_le_sum hterm)
      _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * (C_prod * A ^ r * Δ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_diff_inv * A ^ r * Δ := by
          dsimp only [C_diff_inv]
          exact (mul_le_mul_of_nonneg_right hsum_c
            (by dsimp only [C_prod, C_inv]; positivity)).trans_eq (by ring)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hms : m < s := hks
  let φ_diff : EuclideanSpace ℝ (Fin d) → ℝ :=
    (fun x ↦ -Real.log (W₁ x)) - (fun x ↦ -Real.log (W₂ x))
  have hfderiv_eq : fderiv ℝ φ_diff =
      fun x ↦ D_inv x • fderiv ℝ W₁ x - (W₂ x)⁻¹ • fderiv ℝ (W₁ - W₂) x := by
    ext x v
    have hd1 := ((Real.hasDerivAt_log (hW₁_p x).ne').comp_hasFDerivAt x
      (hW₁_c.differentiable (by simp) x).hasFDerivAt).neg
    have hd2 := ((Real.hasDerivAt_log (hW₂_p x).ne').comp_hasFDerivAt x
      (hW₂_c.differentiable (by simp) x).hasFDerivAt).neg
    have hd_sub : HasFDerivAt (W₁ - W₂) (fderiv ℝ W₁ x - fderiv ℝ W₂ x) x :=
      (hW₁_c.differentiable (by simp) x).hasFDerivAt.sub
        (hW₂_c.differentiable (by simp) x).hasFDerivAt
    have hφ_eq : φ_diff = (-Real.log ∘ W₁) - (-Real.log ∘ W₂) := rfl
    rw [hφ_eq, (hd1.sub hd2).fderiv, hd_sub.fderiv]
    simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, D_inv]
    ring
  rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
  have hc_t1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ D_inv x • fderiv ℝ W₁ x) :=
    (hinv2_c.sub hinv1_c).smul (hW₁_c.fderiv_right (by simp))
  have hc_t2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (W₂ x)⁻¹ • fderiv ℝ (W₁ - W₂) x) :=
    hinv2_c.smul ((hW₁_c.sub hW₂_c).fderiv_right (by simp))
  have hsub_norm : ‖iteratedFDeriv ℝ m
      (fun x ↦ D_inv x • fderiv ℝ W₁ x - (W₂ x)⁻¹ • fderiv ℝ (W₁ - W₂) x) 0‖ ≤
      ‖iteratedFDeriv ℝ m (fun x ↦ D_inv x • fderiv ℝ W₁ x) 0‖ +
        ‖iteratedFDeriv ℝ m (fun x ↦ (W₂ x)⁻¹ • fderiv ℝ (W₁ - W₂) x) 0‖ := by
    change ‖iteratedFDeriv ℝ m ((fun x ↦ D_inv x • fderiv ℝ W₁ x) -
      (fun x ↦ (W₂ x)⁻¹ • fderiv ℝ (W₁ - W₂) x)) 0‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hc_t1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (hc_t2.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
    exact norm_sub_le _ _
  have hsmul1 := norm_iteratedFDeriv_smul_le (hinv2_c.sub hinv1_c)
    (hW₁_c.fderiv_right (by simp)) (0 : E) (n := m) (WithTop.coe_le_coe.2 le_top)
  have hsmul2 := norm_iteratedFDeriv_smul_le hinv2_c
    ((hW₁_c.sub hW₂_c).fderiv_right (by simp)) (0 : E) (n := m) (WithTop.coe_le_coe.2 le_top)
  have hsum_c : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) ≤ (2 : ℝ) ^ s := by
    have h1 : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [h1]; exact pow_le_pow_right₀ one_le_two hms.le
  have hb_t1 : ‖iteratedFDeriv ℝ m (fun x ↦ D_inv x • fderiv ℝ W₁ x) 0‖ ≤
      (2 : ℝ) ^ s * C_diff_inv * A ^ (m + 1) * Δ := by
    refine hsmul1.trans ?_
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i D_inv 0‖ *
          ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ W₁) 0‖ ≤
          (m.choose i : ℝ) * (C_diff_inv * A ^ (m + 1) * Δ) := fun i hi ↦ by
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_iteratedFDeriv_fderiv]
      have h1 := hD_inv_bd i (him.trans hms.le)
      have h2 := (hW_der (m - i + 1) (by omega) (by omega)).1
      calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i D_inv 0‖ *
            ‖iteratedFDeriv ℝ (m - i + 1) W₁ 0‖
        _ ≤ (m.choose i : ℝ) * (C_diff_inv * A ^ i * Δ) * A ^ (m - i + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (by dsimp only [C_diff_inv, C_prod, C_inv]; positivity)
        _ = (m.choose i : ℝ) * C_diff_inv * (A ^ i * A ^ (m - i + 1)) * Δ := by ring
        _ = (m.choose i : ℝ) * (C_diff_inv * A ^ (m + 1) * Δ) := by
            rw [← pow_add, show i + (m - i + 1) = m + 1 by omega]; ring
    calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C_diff_inv * A ^ (m + 1) * Δ) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_diff_inv * A ^ (m + 1) * Δ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ s * C_diff_inv * A ^ (m + 1) * Δ := by
          exact (mul_le_mul_of_nonneg_right hsum_c
            (by dsimp only [C_diff_inv, C_prod, C_inv]; positivity)).trans_eq (by ring)
  have hb_t2 : ‖iteratedFDeriv ℝ m (fun x ↦ (W₂ x)⁻¹ • fderiv ℝ (W₁ - W₂) x) 0‖ ≤
      (2 : ℝ) ^ s * C_inv * A ^ (m + 1) * Δ := by
    refine hsmul2.trans ?_
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ (W₂ x)⁻¹) 0‖ *
          ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ (W₁ - W₂)) 0‖ ≤
          (m.choose i : ℝ) * (C_inv * A ^ (m + 1) * Δ) := fun i hi ↦ by
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_iteratedFDeriv_fderiv]
      have h1 := hinv2_bd i (him.trans hms.le)
      have h2 := hdiff_der (m - i + 1) (by omega) (by omega)
      calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ (W₂ x)⁻¹) 0‖ *
            ‖iteratedFDeriv ℝ (m - i + 1) (W₁ - W₂) 0‖
        _ ≤ (m.choose i : ℝ) * (C_inv * A ^ i) * (A ^ (m - i + 1) * Δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (by dsimp only [C_inv]; positivity)
        _ = (m.choose i : ℝ) * C_inv * (A ^ i * A ^ (m - i + 1)) * Δ := by ring
        _ = (m.choose i : ℝ) * (C_inv * A ^ (m + 1) * Δ) := by
            rw [← pow_add, show i + (m - i + 1) = m + 1 by omega]; ring
    calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C_inv * A ^ (m + 1) * Δ) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_inv * A ^ (m + 1) * Δ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ s * C_inv * A ^ (m + 1) * Δ := by
          exact (mul_le_mul_of_nonneg_right hsum_c
            (by dsimp only [C_inv]; positivity)).trans_eq (by ring)
  refine hsub_norm.trans ((add_le_add hb_t1 hb_t2).trans ?_)
  dsimp only [K_s]
  have hnn : 0 ≤ A ^ (m + 1) * Δ := mul_nonneg (pow_nonneg hA _) hΔ
  nlinarith

private lemma abs_exp_sub_exp_le_add_mul (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ (Real.exp a + Real.exp b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp a), add_comm (Real.exp a), abs_sub_comm a]
    exact this b a (le_of_not_ge hab)
  have ht : 0 ≤ b - a := sub_nonneg.2 hab
  rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)),
    abs_sub_comm a, abs_of_nonneg ht]
  have h1 := Real.add_one_le_exp (-(b - a))
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg b)
  have hexp_can : Real.exp (-(b - a)) * Real.exp b = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  rw [add_mul, one_mul, hexp_can] at hmul
  have h2 : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by linarith
  linarith [mul_nonneg (Real.exp_nonneg a) ht]

private lemma exp_min_mul_abs_le_abs_exp_sub_exp (a b : ℝ) :
    Real.exp (min a b) * |a - b| ≤ |Real.exp a - Real.exp b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [min_comm, abs_sub_comm a, abs_sub_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  rw [min_eq_left hab, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab),
    abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab))]
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_nonneg a)
  have hexp_can : Real.exp a * Real.exp (b - a) = Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add, mul_one, hexp_can] at h1
  linarith

private lemma abs_exp_sub_exp_le_exp_max_mul_abs (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [max_comm, abs_sub_comm a, abs_sub_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  rw [max_eq_right hab, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab),
    abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab))]
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(b - a))) (Real.exp_nonneg b)
  have hexp_can : Real.exp (-(b - a)) * Real.exp b = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  rw [add_mul, one_mul, hexp_can] at h1
  linarith

private lemma laplace_kernel_smooth_at_zero {d : ℕ}
    {M : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure M]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hMΩ : M Ωᶜ = 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_c : Continuous φ) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∫ y, φ y * Real.exp ⟪z, y - x₀⟫ ∂M;
    ContDiff ℝ (⊤ : ℕ∞) W ∧
    (∀ (j : ℕ) (v : Fin j → EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ j W 0 v = ∫ y, φ y * (∏ r : Fin j, ⟪v r, y - x₀⟫) ∂M) ∧
    (∀ α : Fin d → ℕ, Analysis.euclideanPartialDeriv α W 0 =
      ∫ y, φ y * multiIndexMonomial α (y - x₀) ∂M) := by
  let E := EuclideanSpace ℝ (Fin d)
  let W : E → ℝ := fun z ↦ ∫ y, φ y * Real.exp ⟪z, y - x₀⟫ ∂M
  let F : E → E → ℝ := fun z y ↦ φ y • Real.exp ⟪y - x₀, z⟫
  have hW_F : W = fun z ↦ ∫ y, F z y ∂M := funext fun z ↦
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [F, smul_eq_mul]; rw [real_inner_comm])
  have hM_ae : ∀ᵐ y ∂M, y ∈ Ω := by rwa [ae_iff]
  obtain ⟨R_b, hR_b⟩ := Metric.isBounded_iff_subset_closedBall x₀ |>.1 hΩ.isBounded
  let R₀ := max 0 R_b
  have hR₀_nn : 0 ≤ R₀ := le_max_left 0 R_b
  let M_φ := max 0 (sSup ((fun y ↦ |φ y|) '' Ω))
  have hMφ_nn : 0 ≤ M_φ := le_max_left 0 _
  have hy_bd : ∀ᵐ y ∂M, |φ y| ≤ M_φ ∧ ‖y - x₀‖ ≤ R₀ :=
    hM_ae.mono fun y hy ↦ ⟨(le_csSup (hΩ.image hφ_c.abs).bddAbove ⟨y, hy, rfl⟩).trans
      (le_max_right _ _),
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR_b hy : ‖y - x₀‖ ≤ R_b).trans
        (le_max_right _ _)⟩
  have hexp_der : ∀ (u z : E) (j : ℕ) (v : Fin j → E),
      iteratedFDeriv ℝ j (fun w : E ↦ Real.exp ⟪u, w⟫) z v =
        Real.exp ⟪u, z⟫ * ∏ r : Fin j, ⟪u, v r⟫ := by
    intro u z j
    induction j generalizing z with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      have hfun : (fun w : E ↦ iteratedFDeriv ℝ m (fun q : E ↦ Real.exp ⟪u, q⟫) w (Fin.tail v)) =
          fun w ↦ (∏ r : Fin m, ⟪u, Fin.tail v r⟫) * Real.exp ⟪u, w⟫ := by
        ext w; rw [ih w (Fin.tail v), mul_comm]
      have h_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : E ↦ Real.exp ⟪u, q⟫) :=
        Real.contDiff_exp.comp (innerSL ℝ u).contDiff
      have hdiff : DifferentiableAt ℝ
          (iteratedFDeriv ℝ m (fun q : E ↦ Real.exp ⟪u, q⟫)) z :=
        h_sm.differentiable_iteratedFDeriv (m := m)
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)) z
      rw [hdiff.iteratedFDeriv_succ_apply_left', hfun]
      have hd_in : HasFDerivAt (fun w : E ↦ Real.exp ⟪u, w⟫)
          (Real.exp ⟪u, z⟫ • innerSL ℝ u) z :=
        (Real.hasDerivAt_exp ((innerSL ℝ u) z)).comp_hasFDerivAt z (innerSL ℝ u).hasFDerivAt
      rw [(hd_in.const_mul (∏ r : Fin m, ⟪u, Fin.tail v r⟫)).fderiv]
      simp [Fin.prod_univ_succ, Fin.tail, mul_assoc, mul_left_comm, mul_comm]
  have hp_eq : ∀ (z y : E) (j : ℕ),
      iteratedFDeriv ℝ j (F · y) z =
        (φ y * Real.exp ⟪y - x₀, z⟫) •
          ContinuousMultilinearMap.compContinuousLinearMapLRight
            (ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (1 : ℝ))
            (fun _ ↦ innerSL ℝ (y - x₀)) := fun z y j ↦ by
    have hc_at : ContDiffAt ℝ j (fun w : E ↦ Real.exp ⟪y - x₀, w⟫) z :=
      ((Real.contDiff_exp.comp (innerSL ℝ (y - x₀)).contDiff :
        ContDiff ℝ (⊤ : ℕ∞) _).contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
    ext v
    rw [show (F · y) = φ y • (fun w ↦ Real.exp ⟪y - x₀, w⟫) from rfl,
      iteratedFDeriv_const_smul_apply (a := φ y) hc_at, smul_apply, smul_apply,
      hexp_der (y - x₀) z j v, ContinuousMultilinearMap.compContinuousLinearMapLRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply]
    simp only [smul_eq_mul, innerSL_apply_apply, mul_one]
    ring
  have hp_cont : ∀ (z : E) (j : ℕ), Continuous (fun y ↦ ftaylorSeries ℝ (F · y) z j) :=
    fun z j ↦ by
      change Continuous (fun y ↦ iteratedFDeriv ℝ j (F · y) z)
      exact ((hφ_c.mul (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).inner continuous_const))).smul
        ((map_continuous (ContinuousMultilinearMap.compContinuousLinearMapLRight _)).comp
          (continuous_pi fun _ ↦ (innerSL ℝ).continuous.comp
            (continuous_id.sub continuous_const)))).congr fun y ↦ (hp_eq z y j).symm
  have hp_norm : ∀ (z y : E) (j : ℕ),
      ‖ftaylorSeries ℝ (F · y) z j‖ ≤
        |φ y| * Real.exp (‖z‖ * ‖y - x₀‖) * ‖y - x₀‖ ^ j := fun z y j ↦ by
    change ‖iteratedFDeriv ℝ j (F · y) z‖ ≤ _
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hc_at : ContDiffAt ℝ j (fun w : E ↦ Real.exp ⟪y - x₀, w⟫) z :=
      ((Real.contDiff_exp.comp (innerSL ℝ (y - x₀)).contDiff :
        ContDiff ℝ (⊤ : ℕ∞) _).contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
    rw [show (F · y) = φ y • (fun w ↦ Real.exp ⟪y - x₀, w⟫) from rfl,
      iteratedFDeriv_const_smul_apply (a := φ y) hc_at, smul_apply,
      hexp_der (y - x₀) z j v, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _), Finset.abs_prod]
    have hexp_le : Real.exp ⟪y - x₀, z⟫ ≤ Real.exp (‖z‖ * ‖y - x₀‖) :=
      Real.exp_le_exp.2 ((real_inner_comm (y - x₀) z) ▸ real_inner_le_norm z (y - x₀))
    have hprod_le : (∏ r : Fin j, |⟪y - x₀, v r⟫|) ≤ ‖y - x₀‖ ^ j * ∏ r : Fin j, ‖v r‖ := by
      calc (∏ r : Fin j, |⟪y - x₀, v r⟫|)
        _ ≤ ∏ r : Fin j, (‖y - x₀‖ * ‖v r‖) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              (fun r _ ↦ abs_real_inner_le_norm (y - x₀) (v r))
        _ = ‖y - x₀‖ ^ j * ∏ r : Fin j, ‖v r‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc |φ y| * (Real.exp ⟪y - x₀, z⟫ * ∏ r : Fin j, |⟪y - x₀, v r⟫|)
      _ ≤ |φ y| * (Real.exp (‖z‖ * ‖y - x₀‖) * (‖y - x₀‖ ^ j * ∏ r : Fin j, ‖v r‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_le hprod_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              (Real.exp_nonneg _)) (abs_nonneg _)
      _ = |φ y| * Real.exp (‖z‖ * ‖y - x₀‖) * ‖y - x₀‖ ^ j * ∏ r : Fin j, ‖v r‖ := by ring
  have hball_ft : ∀ z₀ : E,
      HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ ∫ y, F z y ∂M)
        (fun z j ↦ ∫ y, ftaylorSeries ℝ (F · y) z j ∂M) (Metric.ball z₀ 1) := fun z₀ ↦ by
    let bound : ℕ → E → ℝ := fun j _ ↦ M_φ * Real.exp ((‖z₀‖ + 1) * R₀) * R₀ ^ j
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound) Metric.isOpen_ball
      (fun z _ j _ ↦ (hp_cont z j).aestronglyMeasurable)
      (hy_bd.mono fun y ⟨hyφ, hyR⟩ z hz j _ ↦ ?_)
      (fun j _ ↦ integrable_const _)
      (ae_of_all _ fun y ↦ ((Real.contDiff_exp.comp (innerSL ℝ (y - x₀)).contDiff).const_smul
        (φ y)).ftaylorSeries.hasFTaylorSeriesUpToOn _)
    have hz_n : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      linarith [norm_sub_norm_le z z₀]
    refine (hp_norm z y j).trans ?_
    have hexp_le : Real.exp (‖z‖ * ‖y - x₀‖) ≤ Real.exp ((‖z₀‖ + 1) * R₀) :=
      Real.exp_le_exp.2 (mul_le_mul hz_n hyR (norm_nonneg _) (by positivity))
    exact mul_le_mul (mul_le_mul hyφ hexp_le (Real.exp_nonneg _) hMφ_nn)
      (pow_le_pow_left₀ (norm_nonneg _) hyR j) (pow_nonneg (norm_nonneg _) j)
      (mul_nonneg hMφ_nn (Real.exp_nonneg _))
  have hW_c : ContDiff ℝ (⊤ : ℕ∞) W := by
    rw [hW_F, contDiff_iff_contDiffAt]; intro z₀
    have hz₀_m : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self zero_lt_one
    have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ ∫ y, F z y ∂M) (Metric.ball z₀ 1) :=
      fun z hz _ _ ↦ ⟨Metric.ball z₀ 1,
        (insert_eq_of_mem hz).symm ▸ self_mem_nhdsWithin, _, (hball_ft z₀).of_le (by simp)⟩
    exact (hcd_on z₀ hz₀_m).contDiffAt (Metric.isOpen_ball.mem_nhds hz₀_m)
  have hder0 : ∀ (j : ℕ) (v : Fin j → E),
      iteratedFDeriv ℝ j W 0 v = ∫ y, φ y * (∏ r : Fin j, ⟪v r, y - x₀⟫) ∂M := fun j v ↦ by
    have h0_m : (0 : E) ∈ Metric.ball (0 : E) 1 := Metric.mem_ball_self zero_lt_one
    have hft_eq : (∫ y, ftaylorSeries ℝ (F · y) 0 j ∂M) = iteratedFDeriv ℝ j W 0 := by
      rw [hW_F]
      exact ((hball_ft 0).eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp)
        Metric.isOpen_ball.uniqueDiffOn h0_m).trans
        (iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball h0_m)
    have hint_ft : Integrable (fun y ↦ ftaylorSeries ℝ (F · y) 0 j) M :=
      (integrable_const (M_φ * Real.exp (0 * R₀) * R₀ ^ j)).mono'
        (hp_cont 0 j).aestronglyMeasurable
        (hy_bd.mono fun y ⟨hyφ, hyR⟩ ↦ (hp_norm 0 y j).trans <| by
          simp only [norm_zero, zero_mul, Real.exp_zero, mul_one]
          exact mul_le_mul hyφ (pow_le_pow_left₀ (norm_nonneg _) hyR j)
            (pow_nonneg (norm_nonneg _) j) hMφ_nn)
    let ev_v : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) ℝ v
    have hcomm := ev_v.integral_comp_comm hint_ft
    rw [hft_eq] at hcomm
    refine hcomm.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    change iteratedFDeriv ℝ j (F · y) 0 v = _
    rw [hp_eq 0 y j, smul_apply, inner_zero_right, Real.exp_zero, mul_one,
      ContinuousMultilinearMap.compContinuousLinearMapLRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply]
    simp only [smul_eq_mul, mul_one, innerSL_apply_apply]
    exact congr_arg (φ y * ·) (Finset.prod_congr rfl fun r _ ↦ real_inner_comm (v r) (y - x₀))
  refine ⟨hW_c, hder0, fun α ↦ ?_⟩
  rw [Analysis.euclideanPartialDeriv_def, hder0 (∑ i, α i)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ congr_arg (φ y * ·) ?_)
  rw [multiIndexMonomial_eq_prod_tuple]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [PiLp.inner_apply, Finset.sum_eq_single (Analysis.multiIndexTuple α r)]
  · simp [EuclideanSpace.single]
  · intro j _ hj; simp [EuclideanSpace.single, hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma shifted_gibbsMonomial_smoothNorm_le {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {β : Fin d → ℕ}, ∑ i, β i ≤ s →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsZeroMeanOptimalPotentialPair P Q f g →
      ∀ y₀ ∈ Ω,
        holderSmoothNorm s Ω
          (fun x ↦ multiIndexMonomial β (x - y₀) * Real.exp (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2)) ≤
          c_ds * Real.exp (Metric.diam Ω ^ 2) *
            (1 + Metric.diam Ω ^ (s + ∑ i, β i)) := by
  obtain ⟨c_ds, hc_pos, hc_bd⟩ := gibbsMonomial_smoothNormOn_le_of_le (d := d) s
  refine ⟨c_ds, hc_pos, fun {β} hβs {Ω} hΩ {P Q} _ _ hPΩ hQΩ {f g} hfg y₀ hy₀ ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let T : E → E := fun x ↦ x - y₀
  let T_inv : E → E := fun u ↦ u + y₀
  have hT_m : Measurable T := (continuous_id.sub continuous_const).measurable
  let Ω' : Set E := T '' Ω
  have hΩ' : IsCompact Ω' := hΩ.image (continuous_id.sub continuous_const)
  have h0Ω' : (0 : E) ∈ Ω' := ⟨y₀, hy₀, sub_self y₀⟩
  have hT_iso : Isometry T := fun u v ↦ by simp [T, edist_dist, dist_eq_norm]
  have hdiam' : Metric.diam Ω' = Metric.diam Ω := hT_iso.diam_image Ω
  let P' : Measure E := P.map T
  let Q' : Measure E := Q.map T
  have : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff hT_m.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff hT_m.aemeasurable).2 inferInstance
  have hpre_compl : T ⁻¹' Ω'ᶜ = Ωᶜ := by
    ext x; simp only [mem_preimage, mem_compl_iff, mem_image, Ω', T]
    exact not_congr ⟨fun ⟨z, hz, hzx⟩ ↦ by rwa [sub_left_inj.1 hzx] at hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hP'Ω : P' Ω'ᶜ = 0 := by
    rw [Measure.map_apply hT_m hΩ'.isClosed.measurableSet.compl, hpre_compl]; exact hPΩ
  have hQ'Ω : Q' Ω'ᶜ = 0 := by
    rw [Measure.map_apply hT_m hΩ'.isClosed.measurableSet.compl, hpre_compl]; exact hQΩ
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨_, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg.1
  let f' : E → ℝ := fun u ↦ f (u + y₀)
  let g' : E → ℝ := fun v ↦ g (v + y₀)
  have hf'_c : ContDiff ℝ (⊤ : ℕ∞) f' := hf_c.comp (contDiff_id.add contDiff_const)
  have hg'_c : ContDiff ℝ (⊤ : ℕ∞) g' := hg_c.comp (contDiff_id.add contDiff_const)
  have hcomp_f : f' ∘ T = f := funext fun x ↦ by simp [f', T]
  have hcomp_g : g' ∘ T = g := funext fun y ↦ by simp [g', T]
  have hfg' : IsZeroMeanOptimalPotentialPair P' Q' f' g' := by
    have hopt := (isOptimalPotentialPair_iff 1 P Q f g).1 hfg.1
    refine ⟨(isOptimalPotentialPair_iff 1 P' Q' f' g').2
      ⟨hf'_c.continuous.measurable, hg'_c.continuous.measurable, ?_, ?_,
        fun u ↦ ?_, fun v ↦ ?_⟩, ?_⟩
    · rw [integrable_map_measure hf'_c.continuous.aestronglyMeasurable hT_m.aemeasurable, hcomp_f]
      exact hopt.2.2.1
    · rw [integrable_map_measure hg'_c.continuous.aestronglyMeasurable hT_m.aemeasurable, hcomp_g]
      exact hopt.2.2.2.1
    · have hr := hopt.2.2.2.2.1 (u + y₀)
      have hfn_eq : (fun v ↦ Real.exp ((f' u + g' v - ‖u - v‖ ^ 2 / 2) / (1 : ℝ≥0))) ∘ T =
          fun y ↦ Real.exp ((f (u + y₀) + g y - ‖(u + y₀) - y‖ ^ 2 / 2) / (1 : ℝ≥0)) :=
        funext fun y ↦ by
          dsimp only [Function.comp_apply, f', g', T]
          have hn : u - (y - y₀) = (u + y₀) - y := by abel
          rw [sub_add_cancel, hn]
      have hsm : AEStronglyMeasurable
          (fun v ↦ Real.exp ((f' u + g' v - ‖u - v‖ ^ 2 / 2) / (1 : ℝ≥0))) Q' :=
        (Real.continuous_exp.comp (((continuous_const.add hg'_c.continuous).sub
          (((continuous_const.sub continuous_id).norm.pow 2).div_const 2)).div_const _))
          |>.aestronglyMeasurable
      refine ⟨(integrable_map_measure hsm hT_m.aemeasurable).2 (hfn_eq ▸ hr.1), ?_⟩
      rw [integral_map hT_m.aemeasurable hsm]
      exact (congr_arg (fun h ↦ ∫ y, h y ∂Q) hfn_eq).trans hr.2
    · have hc := hopt.2.2.2.2.2 (v + y₀)
      have hfn_eq : (fun u ↦ Real.exp ((f' u + g' v - ‖u - v‖ ^ 2 / 2) / (1 : ℝ≥0))) ∘ T =
          fun x ↦ Real.exp ((f x + g (v + y₀) - ‖x - (v + y₀)‖ ^ 2 / 2) / (1 : ℝ≥0)) :=
        funext fun x ↦ by
          dsimp only [Function.comp_apply, f', g', T]
          have hn : (x - y₀) - v = x - (v + y₀) := by abel
          rw [sub_add_cancel, hn]
      have hsm : AEStronglyMeasurable
          (fun u ↦ Real.exp ((f' u + g' v - ‖u - v‖ ^ 2 / 2) / (1 : ℝ≥0))) P' :=
        (Real.continuous_exp.comp (((hf'_c.continuous.add continuous_const).sub
          (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)).div_const _))
          |>.aestronglyMeasurable
      refine ⟨(integrable_map_measure hsm hT_m.aemeasurable).2 (hfn_eq ▸ hc.1), ?_⟩
      rw [integral_map hT_m.aemeasurable hsm]
      exact (congr_arg (fun h ↦ ∫ x, h x ∂P) hfn_eq).trans hc.2
    · rw [integral_map hT_m.aemeasurable hg'_c.continuous.aestronglyMeasurable]
      exact (congr_arg (fun h ↦ ∫ y, h y ∂Q) hcomp_g).trans hfg.2
  have hmain := hc_bd hβs hΩ' h0Ω' hP'Ω hQ'Ω hfg' 0 (subset_convexHull ℝ Ω' h0Ω')
  rw [hdiam'] at hmain
  let Φ' : E → ℝ := fun u ↦ multiIndexMonomial β u * Real.exp (f' u + g' 0 - ‖u - 0‖ ^ 2 / 2)
  have hnorm_eq : holderSmoothNorm s Ω
      (fun x ↦ multiIndexMonomial β (x - y₀) * Real.exp (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2)) =
      holderSmoothNorm s Ω' Φ' := by
    have hfn : (fun x ↦ multiIndexMonomial β (x - y₀) * Real.exp (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2)) =
        fun x ↦ Φ' (x - y₀) := funext fun x ↦ by
      dsimp only [Φ', f', g']; simp [sub_add_cancel]
    rw [hfn, holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
      Analysis.smoothNormOn_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hder : ∀ x : E, Analysis.euclideanPartialDeriv α (fun z ↦ Φ' (z - y₀)) x =
        Analysis.euclideanPartialDeriv α Φ' (x - y₀) := fun x ↦ by
      rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
        iteratedFDeriv_comp_sub (f := Φ') (∑ i, α i) y₀ x]
    have himg : ((fun x ↦ |Analysis.euclideanPartialDeriv α (fun z ↦ Φ' (z - y₀)) x|) '' Ω) =
        ((fun u ↦ |Analysis.euclideanPartialDeriv α Φ' u|) '' Ω') := by
      ext t; simp only [Ω', T, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x - y₀, ⟨x, hx, rfl⟩, congr_arg abs (hder x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, congr_arg abs (hder x)⟩
    rw [himg]
  rwa [hnorm_eq]

/-- **Lemma 4.6** (, `sinkhornFINAL.tex:674–746`), valid across all
compact supports $\Omega \subset \mathbb{R}^d$: the first inequality holds verbatim with pure
$D_\Omega^{2 |\alpha|}$, and the second holds with $(1 + D_\Omega)$ powers across all
$D_\Omega \ge 0$. -/
theorem potential_partialDeriv_diff_sq_le {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
      ∀ {α : Fin d → ℕ}, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
        let M_h := sSup ((fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) '' (Ω ×ˢ Ω));
        (sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α f x -
            Analysis.euclideanPartialDeriv α fn x|) '' Ω)) ^ 2 ≤
          c_ds * Metric.diam Ω ^ (2 * ∑ i, α i) * M_h ^ 2 ∧
        (sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α g y -
            Analysis.euclideanPartialDeriv α gn y|) '' Ω)) ^ 2 ≤
          c_ds * (1 + Metric.diam Ω) ^ (2 * ∑ i, α i) * Real.exp (2 * Metric.diam Ω ^ 2) *
            (M_h ^ 2 + (1 + Metric.diam Ω) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨K_s, hKs_pos, hlog_diff⟩ := norm_iteratedFDeriv_neg_log_sub_le (d := d) s
  obtain ⟨c_mon, hc_mon_pos, hmon_bd⟩ := shifted_gibbsMonomial_smoothNorm_le (d := d) s
  let B_f : ℝ := 2 * K_s
  let B_g : ℝ := K_s * ((d : ℝ) ^ s * (2 + 2 * c_mon) + 1)
  let c_ds : ℝ := max (B_f ^ 2) (2 * B_g ^ 2) + 1
  refine ⟨c_ds, by dsimp only [c_ds]; positivity,
    fun {Ω} hΩ {P Q Pn} _ _ _ hPΩ hQΩ hPnΩ {f g fn gn} hfg hfgn {α} hα1 hαs ↦ ?_⟩
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg.1
  obtain ⟨-, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hQΩ hfgn.1
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  let M_h := sSup ((fun z : E × E ↦ |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) '' (Ω ×ˢ Ω))
  have hdiff_c : Continuous (fun z : E × E ↦ |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) :=
    (((hfn_c.continuous.comp continuous_fst).add (hgn_c.continuous.comp continuous_snd)).sub
      ((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd))).abs
  have hMh_nn : 0 ≤ M_h := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    exact (abs_nonneg _).trans
      (le_csSup ((hΩ.prod hΩ).image hdiff_c).bddAbove ⟨(u₀, u₀), ⟨hu₀, hu₀⟩, rfl⟩)
  have hMh_le : ∀ x ∈ Ω, ∀ y ∈ Ω, |(fn x + gn y) - (f x + g y)| ≤ M_h := fun x hx y hy ↦
    le_csSup ((hΩ.prod hΩ).image hdiff_c).bddAbove ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  have hPn_ae : ∀ᵐ x ∂Pn, x ∈ Ω := by rwa [ae_iff]
  have hopt_s := (isOptimalPotentialPair_iff 1 P Q f g).1 hfg.1
  have hopt_n := (isOptimalPotentialPair_iff 1 Pn Q fn gn).1 hfgn.1
  let k := ∑ i, α i
  -- Part 1: Pointwise bound on `|D^α f(x₀) - D^α fn(x₀)|` for `x₀ ∈ Ω`
  have hpt_f : ∀ x₀ ∈ Ω, |Analysis.euclideanPartialDeriv α f x₀ -
      Analysis.euclideanPartialDeriv α fn x₀| ≤ B_f * D ^ k * M_h := fun x₀ hx₀ ↦ by
    let φ₁ : E → ℝ := fun y ↦ Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2)
    let φ₂ : E → ℝ := fun y ↦ Real.exp (fn x₀ + gn y - ‖x₀ - y‖ ^ 2 / 2)
    have hφ₁_c : Continuous φ₁ :=
      Real.continuous_exp.comp ((continuous_const.add hg_c.continuous).sub
        (((continuous_const.sub continuous_id).norm.pow 2).div_const 2))
    have hφ₂_c : Continuous φ₂ :=
      Real.continuous_exp.comp ((continuous_const.add hgn_c.continuous).sub
        (((continuous_const.sub continuous_id).norm.pow 2).div_const 2))
    obtain ⟨hW₁_c, hW₁_der, _⟩ := laplace_kernel_smooth_at_zero hΩ hQΩ x₀ hφ₁_c
    obtain ⟨hW₂_c, hW₂_der, _⟩ := laplace_kernel_smooth_at_zero hΩ hQΩ x₀ hφ₂_c
    let W₁ : E → ℝ := fun z ↦ ∫ y, φ₁ y * Real.exp ⟪z, y - x₀⟫ ∂Q
    let W₂ : E → ℝ := fun z ↦ ∫ y, φ₂ y * Real.exp ⟪z, y - x₀⟫ ∂Q
    have hW_id : ∀ (u v : E → ℝ), Continuous v →
        (∀ x, Integrable (fun y ↦ Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0))) Q ∧
          ∫ y, Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) ∂Q = 1) →
        ∀ z : E, 0 < ∫ y, Real.exp (u x₀ + v y - ‖x₀ - y‖ ^ 2 / 2) * Real.exp ⟪z, y - x₀⟫ ∂Q ∧
          ∫ y, Real.exp (u x₀ + v y - ‖x₀ - y‖ ^ 2 / 2) * Real.exp ⟪z, y - x₀⟫ ∂Q =
            Real.exp (u x₀ - u (x₀ + z) + ‖z‖ ^ 2 / 2) := by
      intro u v _ hrow z
      have hr := hrow (x₀ + z)
      simp only [NNReal.coe_one, div_one] at hr
      have halg : ∀ y : E,
          Real.exp (u x₀ + v y - ‖x₀ - y‖ ^ 2 / 2) * Real.exp ⟪z, y - x₀⟫ =
            Real.exp (u x₀ - u (x₀ + z) + ‖z‖ ^ 2 / 2) *
              Real.exp (u (x₀ + z) + v y - ‖(x₀ + z) - y‖ ^ 2 / 2) := fun y ↦ by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        have hnorm : ‖(x₀ + z) - y‖ ^ 2 = ‖z - (y - x₀)‖ ^ 2 :=
          congr_arg (· ^ 2) (congr_arg norm (show (x₀ + z) - y = z - (y - x₀) by abel))
        rw [hnorm, norm_sub_sq_real z (y - x₀), norm_sub_rev x₀ y]; ring
      have heq : ∫ y, Real.exp (u x₀ + v y - ‖x₀ - y‖ ^ 2 / 2) * Real.exp ⟪z, y - x₀⟫ ∂Q =
          Real.exp (u x₀ - u (x₀ + z) + ‖z‖ ^ 2 / 2) := by
        rw [integral_congr_ae (ae_of_all _ halg), integral_const_mul, hr.2, mul_one]
      exact ⟨by rw [heq]; exact Real.exp_pos _, heq⟩
    have hW₁_spec := hW_id f g hg_c.continuous hopt_s.2.2.2.2.1
    have hW₂_spec := hW_id fn gn hgn_c.continuous hopt_n.2.2.2.2.1
    have hW₁_0 : W₁ 0 = 1 := (hW₁_spec 0).2.trans (by simp)
    have hW₂_0 : W₂ 0 = 1 := (hW₂_spec 0).2.trans (by simp)
    have hlog_eq : ((fun z ↦ -Real.log (W₁ z)) - (fun z ↦ -Real.log (W₂ z))) =
        fun z ↦ (f - fn) (x₀ + z) - (f x₀ - fn x₀) := funext fun z ↦ by
      dsimp only [Pi.sub_apply, W₁, W₂, φ₁, φ₂]
      rw [(hW₁_spec z).2, (hW₂_spec z).2, Real.log_exp, Real.log_exp]; ring
    have hW_jbds : ∀ j : ℕ, 1 ≤ j → j ≤ s →
        ‖iteratedFDeriv ℝ j W₁ 0‖ ≤ D ^ j ∧ ‖iteratedFDeriv ℝ j W₂ 0‖ ≤ D ^ j := fun j _ _ ↦ by
      have hsingle : ∀ {φ : E → ℝ}, Continuous φ → (∀ y, 0 ≤ φ y) → ∫ y, φ y ∂Q = 1 →
          ‖iteratedFDeriv ℝ j (fun z ↦ ∫ y, φ y * Real.exp ⟪z, y - x₀⟫ ∂Q) 0‖ ≤ D ^ j := by
        intro φ hφc hφnn hφ1
        obtain ⟨_, hd0, _⟩ := laplace_kernel_smooth_at_zero hΩ hQΩ x₀ hφc
        refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hD_nn j) fun v ↦ ?_
        rw [hd0 j v, Real.norm_eq_abs]
        have hint : Integrable (fun y ↦ φ y * ∏ r : Fin j, ⟪v r, y - x₀⟫) Q := by
          let B_v := (sSup ((fun y ↦ |φ y|) '' Ω)) * (D ^ j * ∏ r : Fin j, ‖v r‖)
          exact (integrable_const B_v).mono'
            (hφc.mul (continuous_finsetProd _ fun r _ ↦
              continuous_const.inner (continuous_id.sub continuous_const))).aestronglyMeasurable
            (hQ_ae.mono fun y hy ↦ by
              rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
              have hyD : ‖y - x₀‖ ≤ D := by
                rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hy hx₀
              exact mul_le_mul (le_csSup (hΩ.image hφc.abs).bddAbove ⟨y, hy, rfl⟩)
                (prod_abs_inner_le v (y - x₀) hyD)
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                ((abs_nonneg (φ y)).trans (le_csSup (hΩ.image hφc.abs).bddAbove ⟨y, hy, rfl⟩)))
        have hφ_int : Integrable φ Q :=
          (integrable_const (sSup ((fun y ↦ |φ y|) '' Ω))).mono' hφc.aestronglyMeasurable
            (hQ_ae.mono fun y hy ↦ by
              rw [Real.norm_eq_abs]
              exact le_csSup (hΩ.image hφc.abs).bddAbove ⟨y, hy, rfl⟩)
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ y, |φ y * ∏ r : Fin j, ⟪v r, y - x₀⟫| ∂Q
          _ ≤ ∫ y, φ y * (D ^ j * ∏ r : Fin j, ‖v r‖) ∂Q :=
              integral_mono_ae hint.abs (hφ_int.mul_const _) (hQ_ae.mono fun y hy ↦ by
                dsimp only
                rw [abs_mul, abs_of_nonneg (hφnn y), Finset.abs_prod]
                have hyD : ‖y - x₀‖ ≤ D := by
                  rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hy hx₀
                exact mul_le_mul_of_nonneg_left (prod_abs_inner_le v (y - x₀) hyD) (hφnn y))
          _ = D ^ j * ∏ r : Fin j, ‖v r‖ := by rw [integral_mul_const, hφ1, one_mul]
      have hr1 := hopt_s.2.2.2.2.1 x₀
      have hr2 := hopt_n.2.2.2.2.1 x₀
      simp only [NNReal.coe_one, div_one] at hr1 hr2
      exact ⟨hsingle hφ₁_c (fun _ ↦ Real.exp_nonneg _) hr1.2,
        hsingle hφ₂_c (fun _ ↦ Real.exp_nonneg _) hr2.2⟩
    have hdiff_j : ∀ j : ℕ, 1 ≤ j → j ≤ s →
        ‖iteratedFDeriv ℝ j (W₁ - W₂) 0‖ ≤ D ^ j * (2 * M_h) := fun j _ _ ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      rw [iteratedFDeriv_sub_apply (hW₁_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        (hW₂_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        sub_apply, hW₁_der j v, hW₂_der j v, Real.norm_eq_abs]
      have hint1 : Integrable (fun y ↦ φ₁ y * ∏ r : Fin j, ⟪v r, y - x₀⟫) Q :=
        (integrable_const ((sSup ((fun y ↦ |φ₁ y|) '' Ω)) * (D ^ j * ∏ r, ‖v r‖))).mono'
          (hφ₁_c.mul (continuous_finsetProd _ fun r _ ↦
            continuous_const.inner (continuous_id.sub continuous_const))).aestronglyMeasurable
          (hQ_ae.mono fun y hy ↦ by
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            have hyD : ‖y - x₀‖ ≤ D := by
              rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hy hx₀
            exact mul_le_mul (le_csSup (hΩ.image hφ₁_c.abs).bddAbove ⟨y, hy, rfl⟩)
              (prod_abs_inner_le v (y - x₀) hyD)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              ((abs_nonneg _).trans (le_csSup (hΩ.image hφ₁_c.abs).bddAbove ⟨y, hy, rfl⟩)))
      have hint2 : Integrable (fun y ↦ φ₂ y * ∏ r : Fin j, ⟪v r, y - x₀⟫) Q :=
        (integrable_const ((sSup ((fun y ↦ |φ₂ y|) '' Ω)) * (D ^ j * ∏ r, ‖v r‖))).mono'
          (hφ₂_c.mul (continuous_finsetProd _ fun r _ ↦
            continuous_const.inner (continuous_id.sub continuous_const))).aestronglyMeasurable
          (hQ_ae.mono fun y hy ↦ by
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            have hyD : ‖y - x₀‖ ≤ D := by
              rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hy hx₀
            exact mul_le_mul (le_csSup (hΩ.image hφ₂_c.abs).bddAbove ⟨y, hy, rfl⟩)
              (prod_abs_inner_le v (y - x₀) hyD)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              ((abs_nonneg _).trans (le_csSup (hΩ.image hφ₂_c.abs).bddAbove ⟨y, hy, rfl⟩)))
      rw [← integral_sub hint1 hint2]
      have hr1 := hopt_s.2.2.2.2.1 x₀
      have hr2 := hopt_n.2.2.2.2.1 x₀
      simp only [NNReal.coe_one, div_one] at hr1 hr2
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ y, |φ₁ y * (∏ r : Fin j, ⟪v r, y - x₀⟫) - φ₂ y * ∏ r : Fin j, ⟪v r, y - x₀⟫| ∂Q
        _ ≤ ∫ y, (φ₁ y + φ₂ y) * (M_h * (D ^ j * ∏ r : Fin j, ‖v r‖)) ∂Q :=
            integral_mono_ae (hint1.sub hint2).abs ((hr1.1.add hr2.1).mul_const _)
              (hQ_ae.mono fun y hy ↦ by
                dsimp only
                rw [← sub_mul, abs_mul, Finset.abs_prod]
                have hyD : ‖y - x₀‖ ≤ D := by
                  rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hy hx₀
                have hexp_d : |φ₁ y - φ₂ y| ≤ (φ₁ y + φ₂ y) * M_h := by
                  dsimp only [φ₁, φ₂]
                  refine (abs_exp_sub_exp_le_add_mul _ _).trans
                    (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  have hsub : (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) -
                      (fn x₀ + gn y - ‖x₀ - y‖ ^ 2 / 2) = -((fn x₀ + gn y) - (f x₀ + g y)) := by
                    ring
                  rw [hsub, abs_neg]; exact hMh_le x₀ hx₀ y hy
                exact (mul_le_mul hexp_d (prod_abs_inner_le v (y - x₀) hyD)
                  (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                  (mul_nonneg (by dsimp only [φ₁, φ₂]; positivity) hMh_nn)).trans_eq (by ring))
        _ = D ^ j * (2 * M_h) * ∏ r : Fin j, ‖v r‖ := by
            rw [integral_mul_const, integral_add hr1.1 hr2.1, hr1.2, hr2.2]; ring
    have hk_bound := hlog_diff hW₁_c hW₂_c (fun z ↦ (hW₁_spec z).1) (fun z ↦ (hW₂_spec z).1)
      hW₁_0 hW₂_0 hD_nn (by positivity) hW_jbds hdiff_j k hα1 hαs
    rw [hlog_eq] at hk_bound
    have hshift_der : iteratedFDeriv ℝ k (fun z ↦ (f - fn) (x₀ + z) - (f x₀ - fn x₀)) 0 =
        iteratedFDeriv ℝ k (f - fn) x₀ := by
      have hc_sh : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (f - fn) (x₀ + z)) :=
        (hf_c.sub hfn_c).comp (contDiff_const.add contDiff_id)
      ext v
      rw [show (fun z ↦ (f - fn) (x₀ + z) - (f x₀ - fn x₀)) =
          (fun z ↦ (f - fn) (x₀ + z)) - fun _ ↦ (f x₀ - fn x₀) from rfl,
        iteratedFDeriv_sub_apply (hc_sh.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          contDiffAt_const,
        congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (f x₀ - fn x₀)) 0,
        sub_apply, Pi.zero_apply, zero_apply, sub_zero,
        show (fun z ↦ (f - fn) (x₀ + z)) = fun z ↦ (f - fn) (z - (-x₀)) from
          funext fun z ↦ by simp [sub_neg_eq_add, add_comm],
        iteratedFDeriv_comp_sub (f := f - fn) k (-x₀) 0, zero_sub, neg_neg]
    rw [hshift_der] at hk_bound
    have hder_sub : Analysis.euclideanPartialDeriv α f x₀ -
        Analysis.euclideanPartialDeriv α fn x₀ =
        Analysis.euclideanPartialDeriv α (f - fn) x₀ := by
      rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
        Analysis.euclideanPartialDeriv_def,
        iteratedFDeriv_sub_apply (hf_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hfn_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        sub_apply]
    rw [hder_sub]
    exact (Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α (f - fn) x₀).trans
      (hk_bound.trans_eq (by dsimp only [B_f]; ring))
  -- Part 2: Pointwise bound on `|D^α g(y₀) - D^α gn(y₀)|` for `y₀ ∈ Ω`
  have hpt_g : ∀ y₀ ∈ Ω, |Analysis.euclideanPartialDeriv α g y₀ -
      Analysis.euclideanPartialDeriv α gn y₀| ≤
      B_g * (1 + D) ^ k * Real.exp (D ^ 2) *
        (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn) := fun y₀ hy₀ ↦ by
    let ψ₁ : E → ℝ := fun x ↦ Real.exp (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2)
    let ψ₂ : E → ℝ := fun x ↦ Real.exp (fn x + gn y₀ - ‖x - y₀‖ ^ 2 / 2)
    have hψ₁_c : Continuous ψ₁ :=
      Real.continuous_exp.comp ((hf_c.continuous.add continuous_const).sub
        (((continuous_id.sub continuous_const).norm.pow 2).div_const 2))
    have hψ₂_c : Continuous ψ₂ :=
      Real.continuous_exp.comp ((hfn_c.continuous.add continuous_const).sub
        (((continuous_id.sub continuous_const).norm.pow 2).div_const 2))
    obtain ⟨hW₁_c, hW₁_der, hW₁_pder⟩ := laplace_kernel_smooth_at_zero hΩ hPΩ y₀ hψ₁_c
    obtain ⟨hW₂_c, hW₂_der, hW₂_pder⟩ := laplace_kernel_smooth_at_zero hΩ hPnΩ y₀ hψ₂_c
    let W₁ : E → ℝ := fun z ↦ ∫ x, ψ₁ x * Real.exp ⟪z, x - y₀⟫ ∂P
    let W₂ : E → ℝ := fun z ↦ ∫ x, ψ₂ x * Real.exp ⟪z, x - y₀⟫ ∂Pn
    have hW_id : ∀ (M : Measure E) [IsProbabilityMeasure M] (u v : E → ℝ),
        (∀ y, Integrable (fun x ↦ Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0))) M ∧
          ∫ x, Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) ∂M = 1) →
        ∀ z : E, 0 < ∫ x, Real.exp (u x + v y₀ - ‖x - y₀‖ ^ 2 / 2) * Real.exp ⟪z, x - y₀⟫ ∂M ∧
          ∫ x, Real.exp (u x + v y₀ - ‖x - y₀‖ ^ 2 / 2) * Real.exp ⟪z, x - y₀⟫ ∂M =
            Real.exp (v y₀ - v (y₀ + z) + ‖z‖ ^ 2 / 2) := by
      intro M _ u v hcol z
      have hc := hcol (y₀ + z)
      simp only [NNReal.coe_one, div_one] at hc
      have halg : ∀ x : E,
          Real.exp (u x + v y₀ - ‖x - y₀‖ ^ 2 / 2) * Real.exp ⟪z, x - y₀⟫ =
            Real.exp (v y₀ - v (y₀ + z) + ‖z‖ ^ 2 / 2) *
              Real.exp (u x + v (y₀ + z) - ‖x - (y₀ + z)‖ ^ 2 / 2) := fun x ↦ by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        have hnorm : ‖x - (y₀ + z)‖ ^ 2 = ‖(x - y₀) - z‖ ^ 2 :=
          congr_arg (· ^ 2) (congr_arg norm (show x - (y₀ + z) = (x - y₀) - z by abel))
        rw [hnorm, norm_sub_sq_real (x - y₀) z, real_inner_comm (x - y₀) z]; ring
      have heq : ∫ x, Real.exp (u x + v y₀ - ‖x - y₀‖ ^ 2 / 2) * Real.exp ⟪z, x - y₀⟫ ∂M =
          Real.exp (v y₀ - v (y₀ + z) + ‖z‖ ^ 2 / 2) := by
        rw [integral_congr_ae (ae_of_all _ halg), integral_const_mul, hc.2, mul_one]
      exact ⟨by rw [heq]; exact Real.exp_pos _, heq⟩
    have hW₁_spec := hW_id P f g hopt_s.2.2.2.2.2
    have hW₂_spec := hW_id Pn fn gn hopt_n.2.2.2.2.2
    have hW₁_0 : W₁ 0 = 1 := (hW₁_spec 0).2.trans (by simp)
    have hW₂_0 : W₂ 0 = 1 := (hW₂_spec 0).2.trans (by simp)
    have hlog_eq : ((fun z ↦ -Real.log (W₁ z)) - (fun z ↦ -Real.log (W₂ z))) =
        fun z ↦ (g - gn) (y₀ + z) - (g y₀ - gn y₀) := funext fun z ↦ by
      dsimp only [Pi.sub_apply, W₁, W₂, ψ₁, ψ₂]
      rw [(hW₁_spec z).2, (hW₂_spec z).2, Real.log_exp, Real.log_exp]; ring
    have h1D_nn : 0 ≤ 1 + D := by positivity
    have hW_jbds : ∀ j : ℕ, 1 ≤ j → j ≤ s →
        ‖iteratedFDeriv ℝ j W₁ 0‖ ≤ (1 + D) ^ j ∧ ‖iteratedFDeriv ℝ j W₂ 0‖ ≤ (1 + D) ^ j :=
      fun j _ _ ↦ by
        have hsingle : ∀ (M : Measure E) [IsProbabilityMeasure M], M Ωᶜ = 0 →
            ∀ {ψ : E → ℝ}, Continuous ψ → (∀ x, 0 ≤ ψ x) → ∫ x, ψ x ∂M = 1 →
            ‖iteratedFDeriv ℝ j (fun z ↦ ∫ x, ψ x * Real.exp ⟪z, x - y₀⟫ ∂M) 0‖ ≤ (1 + D) ^ j := by
          intro M _ hMΩ ψ hψc hψnn hψ1
          have hM_ae : ∀ᵐ x ∂M, x ∈ Ω := by rwa [ae_iff]
          obtain ⟨_, hd0, _⟩ := laplace_kernel_smooth_at_zero hΩ hMΩ y₀ hψc
          refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg h1D_nn j) fun v ↦ ?_
          rw [hd0 j v, Real.norm_eq_abs]
          have hint : Integrable (fun x ↦ ψ x * ∏ r : Fin j, ⟪v r, x - y₀⟫) M :=
            (integrable_const ((sSup ((fun x ↦ |ψ x|) '' Ω)) * ((1 + D) ^ j * ∏ r, ‖v r‖))).mono'
              (hψc.mul (continuous_finsetProd _ fun r _ ↦
                continuous_const.inner (continuous_id.sub continuous_const))).aestronglyMeasurable
              (hM_ae.mono fun x hx ↦ by
                rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
                have hxD : ‖x - y₀‖ ≤ 1 + D := by
                  have h1 : ‖x - y₀‖ ≤ D := by
                    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hx hy₀
                  linarith
                exact mul_le_mul (le_csSup (hΩ.image hψc.abs).bddAbove ⟨x, hx, rfl⟩)
                  (prod_abs_inner_le v (x - y₀) hxD)
                  (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                  ((abs_nonneg _).trans (le_csSup (hΩ.image hψc.abs).bddAbove ⟨x, hx, rfl⟩)))
          have hψ_int : Integrable ψ M :=
            (integrable_const (sSup ((fun x ↦ |ψ x|) '' Ω))).mono' hψc.aestronglyMeasurable
              (hM_ae.mono fun x hx ↦ by
                rw [Real.norm_eq_abs]
                exact le_csSup (hΩ.image hψc.abs).bddAbove ⟨x, hx, rfl⟩)
          refine (abs_integral_le_integral_abs).trans ?_
          calc ∫ x, |ψ x * ∏ r : Fin j, ⟪v r, x - y₀⟫| ∂M
            _ ≤ ∫ x, ψ x * ((1 + D) ^ j * ∏ r : Fin j, ‖v r‖) ∂M :=
                integral_mono_ae hint.abs (hψ_int.mul_const _) (hM_ae.mono fun x hx ↦ by
                  dsimp only
                  rw [abs_mul, abs_of_nonneg (hψnn x), Finset.abs_prod]
                  have hxD : ‖x - y₀‖ ≤ 1 + D := by
                    have h1 : ‖x - y₀‖ ≤ D := by
                      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hx hy₀
                    linarith
                  exact mul_le_mul_of_nonneg_left (prod_abs_inner_le v (x - y₀) hxD) (hψnn x))
            _ = (1 + D) ^ j * ∏ r : Fin j, ‖v r‖ := by rw [integral_mul_const, hψ1, one_mul]
        have hc1 := hopt_s.2.2.2.2.2 y₀
        have hc2 := hopt_n.2.2.2.2.2 y₀
        simp only [NNReal.coe_one, div_one] at hc1 hc2
        exact ⟨hsingle P hPΩ hψ₁_c (fun _ ↦ Real.exp_nonneg _) hc1.2,
          hsingle Pn hPnΩ hψ₂_c (fun _ ↦ Real.exp_nonneg _) hc2.2⟩
    let Δ_g : ℝ := ((d : ℝ) ^ s * (2 + 2 * c_mon) + 1) * Real.exp (D ^ 2) *
      (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn)
    have hdual_nn := (holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).1
    have hΔg_nn : 0 ≤ Δ_g := by dsimp only [Δ_g]; positivity
    have hdiff_j : ∀ j : ℕ, 1 ≤ j → j ≤ s →
        ‖iteratedFDeriv ℝ j (W₁ - W₂) 0‖ ≤ (1 + D) ^ j * Δ_g := fun j hj1 hjs ↦ by
      have hsup_β : ∀ β : Fin d → ℕ, ∑ i, β i = j →
          |Analysis.euclideanPartialDeriv β (W₁ - W₂) 0| ≤
            (2 + 2 * c_mon) * (1 + D) ^ j * Real.exp (D ^ 2) *
              (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn) := fun β hβj ↦ by
        have hβ_sub : Analysis.euclideanPartialDeriv β (W₁ - W₂) 0 =
            Analysis.euclideanPartialDeriv β W₁ 0 - Analysis.euclideanPartialDeriv β W₂ 0 := by
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply (hW₁_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
              (hW₂_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply]
        rw [hβ_sub, hW₁_pder β, hW₂_pder β]
        -- Split `∫ ψ₁ m_β dP - ∫ ψ₂ m_β dPn = (∫ ψ₁ m_β dP - ∫ ψ₁ m_β dPn) + ∫ (ψ₁ - ψ₂) m_β dPn`
        let m_β : E → ℝ := fun x ↦ multiIndexMonomial β (x - y₀)
        have hm_β_c : ContDiff ℝ (⊤ : ℕ∞) m_β :=
          (multiIndexMonomial_eq_prod_tuple β |> fun _ ↦
            (by
              rw [show m_β = fun x ↦ ∏ i : Fin d, ((x - y₀) i) ^ (β i) from rfl]
              exact contDiff_prod fun i _ ↦
                ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff.comp
                  (contDiff_id.sub contDiff_const) |> fun h ↦
                  ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp h).pow (β i))))
        have hΦ₁_c : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ m_β x * ψ₁ x) :=
          hm_β_c.mul (Real.contDiff_exp.comp ((hf_c.add contDiff_const).sub
            (((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const))))
        have h1_emp : |∫ x, ψ₁ x * m_β x ∂P - ∫ x, ψ₁ x * m_β x ∂Pn| ≤
            holderDualNorm s Ω P Pn *
              (c_mon * Real.exp (D ^ 2) * (1 + D ^ (s + j))) := by
          have hcomm_fn : (fun x ↦ ψ₁ x * m_β x) = fun x ↦ m_β x * ψ₁ x :=
            funext fun _ ↦ mul_comm _ _
          rw [hcomm_fn, abs_sub_comm]
          exact ((holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).2.2.2
            (hΦ₁_c.of_le (WithTop.coe_le_coe.2 le_top))).trans
            (mul_le_mul_of_nonneg_left
              (by
                have hm := hmon_bd (hβj.le.trans hjs) hΩ hPΩ hQΩ hfg y₀ hy₀
                rw [hβj] at hm; exact hm) hdual_nn)
        have hpow_split : 1 + D ^ (s + j) ≤ 2 * (1 + D) ^ j * (1 + D) ^ s := by
          have h1 : 1 ≤ (1 + D) ^ (s + j) := one_le_pow₀ (by linarith)
          have h2 : D ^ (s + j) ≤ (1 + D) ^ (s + j) :=
            pow_le_pow_left₀ hD_nn (by linarith) (s + j)
          have h3 : (1 + D) ^ (s + j) = (1 + D) ^ j * (1 + D) ^ s := by
            rw [pow_add, mul_comm]
          linarith
        have h1_emp' : |∫ x, ψ₁ x * m_β x ∂P - ∫ x, ψ₁ x * m_β x ∂Pn| ≤
            2 * c_mon * (1 + D) ^ j * Real.exp (D ^ 2) *
              ((1 + D) ^ s * holderDualNorm s Ω P Pn) :=
          h1_emp.trans <|
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_split (by positivity)) hdual_nn).trans_eq (by ring)
        -- Second piece: `|∫ (ψ₁ - ψ₂) * m_β dPn| ≤ 2 * (1 + D)^j * exp(D^2) * M_h`
        have hint_1n : Integrable (fun x ↦ ψ₁ x * m_β x) Pn :=
          (integrable_const (sSup ((fun x ↦ |ψ₁ x * m_β x|) '' Ω))).mono'
            (hψ₁_c.mul hm_β_c.continuous).aestronglyMeasurable
            (hPn_ae.mono fun x hx ↦ by
              rw [Real.norm_eq_abs]
              exact le_csSup (hΩ.image (hψ₁_c.mul hm_β_c.continuous).abs).bddAbove ⟨x, hx, rfl⟩)
        have hint_2n : Integrable (fun x ↦ ψ₂ x * m_β x) Pn :=
          (integrable_const (sSup ((fun x ↦ |ψ₂ x * m_β x|) '' Ω))).mono'
            (hψ₂_c.mul hm_β_c.continuous).aestronglyMeasurable
            (hPn_ae.mono fun x hx ↦ by
              rw [Real.norm_eq_abs]
              exact le_csSup (hΩ.image (hψ₂_c.mul hm_β_c.continuous).abs).bddAbove ⟨x, hx, rfl⟩)
        have h2_diff : |∫ x, ψ₁ x * m_β x ∂Pn - ∫ x, ψ₂ x * m_β x ∂Pn| ≤
            2 * (1 + D) ^ j * Real.exp (D ^ 2) * M_h := by
          rw [← integral_sub hint_1n hint_2n]
          refine (abs_integral_le_integral_abs).trans ?_
          refine (integral_mono_ae (hint_1n.sub hint_2n).abs
            (integrable_const (2 * (1 + D) ^ j * Real.exp (D ^ 2) * M_h))
            (hPn_ae.mono fun x hx ↦ ?_)).trans_eq (by simp)
          dsimp only [Pi.sub_apply]
          rw [← sub_mul, abs_mul]
          have hm_bd : |m_β x| ≤ (1 + D) ^ j := by
            dsimp only [m_β]; rw [multiIndexMonomial_eq_prod_tuple, Finset.abs_prod]
            have hxD : ‖x - y₀‖ ≤ 1 + D := by
              have h1 : ‖x - y₀‖ ≤ D := by
                rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hx hy₀
              linarith
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              (fun r _ ↦ (PiLp.norm_apply_le (x - y₀) _).trans hxD)).trans_eq
              (by simp [hβj])
          have hψ_bd : |ψ₁ x - ψ₂ x| ≤ 2 * Real.exp (D ^ 2) * M_h := by
            dsimp only [ψ₁, ψ₂]
            have h1_le : Real.exp (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2) ≤ Real.exp (D ^ 2) :=
              Real.exp_le_exp.2 <| by
                have hs := zeroMean_sum_sup_le hΩ hPΩ hQΩ hfg
                  (subset_convexHull ℝ Ω hx) (subset_convexHull ℝ Ω hy₀)
                linarith [(abs_le.1 hs).2, sq_nonneg ‖x - y₀‖]
            have h2_le : Real.exp (fn x + gn y₀ - ‖x - y₀‖ ^ 2 / 2) ≤ Real.exp (D ^ 2) :=
              Real.exp_le_exp.2 <| by
                have hs := zeroMean_sum_sup_le hΩ hPnΩ hQΩ hfgn
                  (subset_convexHull ℝ Ω hx) (subset_convexHull ℝ Ω hy₀)
                linarith [(abs_le.1 hs).2, sq_nonneg ‖x - y₀‖]
            have hsub : (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2) - (fn x + gn y₀ - ‖x - y₀‖ ^ 2 / 2) =
                -((fn x + gn y₀) - (f x + g y₀)) := by ring
            have hsum_e : Real.exp (f x + g y₀ - ‖x - y₀‖ ^ 2 / 2) +
                Real.exp (fn x + gn y₀ - ‖x - y₀‖ ^ 2 / 2) ≤ 2 * Real.exp (D ^ 2) := by
              linarith
            refine (abs_exp_sub_exp_le_add_mul _ _).trans ?_
            rw [hsub, abs_neg]
            exact mul_le_mul hsum_e (hMh_le x hx y₀ hy₀) (abs_nonneg _) (by positivity)
          exact (mul_le_mul hψ_bd hm_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have htri := abs_sub_le (∫ x, ψ₁ x * m_β x ∂P) (∫ x, ψ₁ x * m_β x ∂Pn)
          (∫ x, ψ₂ x * m_β x ∂Pn)
        have hpos_f : 0 ≤ (1 + D) ^ j * Real.exp (D ^ 2) := by positivity
        nlinarith [mul_nonneg hpos_f hMh_nn,
          mul_nonneg hpos_f (mul_nonneg (pow_nonneg h1D_nn s) hdual_nn),
          mul_nonneg hc_mon_pos.le (mul_nonneg hpos_f hMh_nn),
          mul_nonneg hpos_f (mul_nonneg (pow_nonneg h1D_nn s) hdual_nn)]
      have hnorm_β := Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv
        (by positivity) ((hW₁_c.sub hW₂_c).of_le (WithTop.coe_le_coe.2 le_top)) (x := 0)
        (fun β hβj ↦ hsup_β β hβj)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
      have hdj : (d : ℝ) ^ j ≤ (d : ℝ) ^ s := pow_le_pow_right₀ hd1 hjs
      refine hnorm_β.trans ?_
      have hfac_nn : 0 ≤ (1 + D) ^ j * Real.exp (D ^ 2) *
          (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn) := by positivity
      dsimp only [Δ_g]
      calc (d : ℝ) ^ j * ((2 + 2 * c_mon) * (1 + D) ^ j * Real.exp (D ^ 2) *
              (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn))
        _ = ((d : ℝ) ^ j * (2 + 2 * c_mon)) * ((1 + D) ^ j * Real.exp (D ^ 2) *
              (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn)) := by ring
        _ ≤ ((d : ℝ) ^ s * (2 + 2 * c_mon) + 1) * ((1 + D) ^ j * Real.exp (D ^ 2) *
              (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn)) :=
            mul_le_mul_of_nonneg_right
              (by linarith [mul_le_mul_of_nonneg_right hdj (by positivity : 0 ≤ 2 + 2 * c_mon)])
              hfac_nn
        _ = (1 + D) ^ j * Δ_g := by dsimp only [Δ_g]; ring
    have hk_bound := hlog_diff hW₁_c hW₂_c (fun z ↦ (hW₁_spec z).1) (fun z ↦ (hW₂_spec z).1)
      hW₁_0 hW₂_0 h1D_nn hΔg_nn hW_jbds hdiff_j k hα1 hαs
    rw [hlog_eq] at hk_bound
    have hshift_der : iteratedFDeriv ℝ k (fun z ↦ (g - gn) (y₀ + z) - (g y₀ - gn y₀)) 0 =
        iteratedFDeriv ℝ k (g - gn) y₀ := by
      have hc_sh : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (g - gn) (y₀ + z)) :=
        (hg_c.sub hgn_c).comp (contDiff_const.add contDiff_id)
      ext v
      rw [show (fun z ↦ (g - gn) (y₀ + z) - (g y₀ - gn y₀)) =
          (fun z ↦ (g - gn) (y₀ + z)) - fun _ ↦ (g y₀ - gn y₀) from rfl,
        iteratedFDeriv_sub_apply (hc_sh.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          contDiffAt_const,
        congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (g y₀ - gn y₀)) 0,
        sub_apply, Pi.zero_apply, zero_apply, sub_zero,
        show (fun z ↦ (g - gn) (y₀ + z)) = fun z ↦ (g - gn) (z - (-y₀)) from
          funext fun z ↦ by simp [sub_neg_eq_add, add_comm],
        iteratedFDeriv_comp_sub (f := g - gn) k (-y₀) 0, zero_sub, neg_neg]
    rw [hshift_der] at hk_bound
    have hder_sub : Analysis.euclideanPartialDeriv α g y₀ -
        Analysis.euclideanPartialDeriv α gn y₀ =
        Analysis.euclideanPartialDeriv α (g - gn) y₀ := by
      rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
        Analysis.euclideanPartialDeriv_def,
        iteratedFDeriv_sub_apply (hg_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hgn_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        sub_apply]
    rw [hder_sub]
    exact (Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α (g - gn) y₀).trans
      (hk_bound.trans_eq (by dsimp only [B_g, Δ_g]; ring))
  -- Square the two supremum bounds
  have hsup_f_le : sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α f x -
      Analysis.euclideanPartialDeriv α fn x|) '' Ω) ≤ B_f * D ^ k * M_h :=
    csSup_le (hΩ_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hpt_f x hx)
  have hsup_f_nn : 0 ≤ sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α f x -
      Analysis.euclideanPartialDeriv α fn x|) '' Ω) := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    have hc : Continuous (fun x ↦ |Analysis.euclideanPartialDeriv α f x -
        Analysis.euclideanPartialDeriv α fn x|) :=
      ((Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (hf_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous.sub
        (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (hfn_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous).abs
    exact (abs_nonneg _).trans (le_csSup (hΩ.image hc).bddAbove ⟨u₀, hu₀, rfl⟩)
  have hsup_g_le : sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α g y -
      Analysis.euclideanPartialDeriv α gn y|) '' Ω) ≤
      B_g * (1 + D) ^ k * Real.exp (D ^ 2) *
        (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn) :=
    csSup_le (hΩ_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hpt_g y hy)
  have hsup_g_nn : 0 ≤ sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α g y -
      Analysis.euclideanPartialDeriv α gn y|) '' Ω) := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    have hc : Continuous (fun y ↦ |Analysis.euclideanPartialDeriv α g y -
        Analysis.euclideanPartialDeriv α gn y|) :=
      ((Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (hg_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous.sub
        (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (hgn_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous).abs
    exact (abs_nonneg _).trans (le_csSup (hΩ.image hc).bddAbove ⟨u₀, hu₀, rfl⟩)
  refine ⟨?_, ?_⟩
  · have hsq := pow_le_pow_left₀ hsup_f_nn hsup_f_le 2
    have hBf_le : B_f ^ 2 ≤ c_ds := by
      dsimp only [c_ds]; linarith [le_max_left (B_f ^ 2) (2 * B_g ^ 2)]
    calc _ ≤ (B_f * D ^ k * M_h) ^ 2 := hsq
      _ = B_f ^ 2 * (D ^ (2 * k) * M_h ^ 2) := by rw [mul_comm 2 k, pow_mul]; ring
      _ ≤ c_ds * (D ^ (2 * k) * M_h ^ 2) :=
          mul_le_mul_of_nonneg_right hBf_le (by positivity)
      _ = c_ds * D ^ (2 * k) * M_h ^ 2 := by ring
  · have hsq := pow_le_pow_left₀ hsup_g_nn hsup_g_le 2
    have hBg_le : 2 * B_g ^ 2 ≤ c_ds := by
      dsimp only [c_ds]; linarith [le_max_right (B_f ^ 2) (2 * B_g ^ 2)]
    let S2 := M_h ^ 2 + (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2
    have h2ab : (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn) ^ 2 ≤ 2 * S2 := by
      dsimp only [S2]
      have hpow_s : ((1 + D) ^ s) ^ 2 = (1 + D) ^ (2 * s) := by rw [mul_comm 2 s, pow_mul]
      nlinarith [sq_nonneg (M_h - (1 + D) ^ s * holderDualNorm s Ω P Pn)]
    have hexp2 : (Real.exp (D ^ 2)) ^ 2 = Real.exp (2 * D ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc _ ≤ (B_g * (1 + D) ^ k * Real.exp (D ^ 2) *
            (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn)) ^ 2 := hsq
      _ = B_g ^ 2 * ((1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2)) *
            (M_h + (1 + D) ^ s * holderDualNorm s Ω P Pn) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hexp2, mul_comm 2 k, pow_mul]; ring
      _ ≤ B_g ^ 2 * ((1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2)) * (2 * S2) :=
            mul_le_mul_of_nonneg_left h2ab (by positivity)
      _ = (2 * B_g ^ 2) * ((1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2) * S2) := by ring
      _ ≤ c_ds * ((1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2) * S2) :=
            mul_le_mul_of_nonneg_right hBg_le (by dsimp only [S2]; positivity)
      _ = c_ds * (1 + D) ^ (2 * k) * Real.exp (2 * D ^ 2) * S2 := by ring

/-- Verbatim **Lemma 4.6** (, `sinkhornFINAL.tex:676–680`) when
$D_\Omega \ge 1$. -/
theorem potential_partialDeriv_diff_sq_le_diam_ge_one {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → 1 ≤ Metric.diam Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
      ∀ {α : Fin d → ℕ}, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
        let M_h := sSup ((fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) '' (Ω ×ˢ Ω));
        (sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α f x -
            Analysis.euclideanPartialDeriv α fn x|) '' Ω)) ^ 2 ≤
          c_ds * Metric.diam Ω ^ (2 * ∑ i, α i) * M_h ^ 2 ∧
        (sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α g y -
            Analysis.euclideanPartialDeriv α gn y|) '' Ω)) ^ 2 ≤
          c_ds * Metric.diam Ω ^ (2 * ∑ i, α i) * Real.exp (2 * Metric.diam Ω ^ 2) *
            (M_h ^ 2 + Metric.diam Ω ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by
  obtain ⟨c₀, hc₀_pos, hbd⟩ := potential_partialDeriv_diff_sq_le (d := d) s
  refine ⟨c₀ * (2 : ℝ) ^ (4 * s), by positivity,
    fun {Ω} hΩ hD1 {P Q Pn} _ _ _ hPΩ hQΩ hPnΩ {f g fn gn} hfg hfgn {α} hα1 hαs ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd hΩ hPΩ hQΩ hPnΩ hfg hfgn hα1 hαs
  let D := Metric.diam Ω
  have h1_4s : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * s) := one_le_pow₀ one_le_two
  refine ⟨h1.trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc₀_pos.le h1_4s) (by positivity))
    (sq_nonneg _)).trans_eq (by ring), ?_⟩
  have h2k : (1 + D) ^ (2 * ∑ i, α i) ≤ (2 : ℝ) ^ (2 * s) * D ^ (2 * ∑ i, α i) := by
    calc (1 + D) ^ (2 * ∑ i, α i)
      _ ≤ (2 * D) ^ (2 * ∑ i, α i) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = (2 : ℝ) ^ (2 * ∑ i, α i) * D ^ (2 * ∑ i, α i) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 * s) * D ^ (2 * ∑ i, α i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
  have h2s : (1 + D) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * D ^ (2 * s) :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + D ≤ 2 * D) (2 * s)).trans_eq
      (mul_pow _ _ _)
  refine h2.trans ?_
  let M_h := sSup ((fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) '' (Ω ×ˢ Ω))
  have hS_le : M_h ^ 2 + (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 ≤
      (2 : ℝ) ^ (2 * s) * (M_h ^ 2 + D ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by
    have h1_2s : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := one_le_pow₀ one_le_two
    calc M_h ^ 2 + (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2
      _ ≤ (2 : ℝ) ^ (2 * s) * M_h ^ 2 +
            ((2 : ℝ) ^ (2 * s) * D ^ (2 * s)) * (holderDualNorm s Ω P Pn) ^ 2 :=
          add_le_add (le_mul_of_one_le_left (sq_nonneg _) h1_2s)
            (mul_le_mul_of_nonneg_right h2s (sq_nonneg _))
      _ = (2 : ℝ) ^ (2 * s) * (M_h ^ 2 + D ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by ring
  calc c₀ * (1 + D) ^ (2 * ∑ i, α i) * Real.exp (2 * D ^ 2) *
          (M_h ^ 2 + (1 + D) ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2)
    _ ≤ c₀ * ((2 : ℝ) ^ (2 * s) * D ^ (2 * ∑ i, α i)) * Real.exp (2 * D ^ 2) *
          ((2 : ℝ) ^ (2 * s) * (M_h ^ 2 + D ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2k hc₀_pos.le)
            (Real.exp_nonneg _))
          hS_le (by positivity) (by positivity)
    _ = (c₀ * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s))) * D ^ (2 * ∑ i, α i) *
          Real.exp (2 * D ^ 2) * (M_h ^ 2 + D ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by
        ring
    _ = c₀ * (2 : ℝ) ^ (4 * s) * D ^ (2 * ∑ i, α i) * Real.exp (2 * D ^ 2) *
          (M_h ^ 2 + D ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by
        rw [← pow_add, show 2 * s + 2 * s = 4 * s by omega]

end Papers.arxiv_2204_09105
