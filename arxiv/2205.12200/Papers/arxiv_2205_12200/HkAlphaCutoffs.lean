module

public import Papers.arxiv_2205_12200.Defs
public import Papers.arxiv_2205_12200.HkInterpolation
public import TauCeti.Analysis.Normed.Interpolation.RealMethod

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Density and Hermite Boundary Cutoffs in `H^k_α(I)`

Boundary-adapted smooth density, canonical compatible couple `(L²(I), H^5_α(I))`, and scaled
Hermite boundary cutoff functions on `I = (0, 1)` for the fifth-order Kawahara interpolation
scale `H^k_α(I)` (`0 ≤ k ≤ 5`).

## Main declarations

* `iteratedDeriv_comp_one_sub`, `intervalIntegral_eq_setIntegral_Ioo'`, `mkSmooth`: shared
  reflection, interval-integral, and `smoothSubmodule` helpers for `H^k_α(I)` interpolation.
* `isClosed_hkAlphaSubmodule`, `exists_contDiff_infty_mem_hkAlpha_dist_lt`: closedness of
  `hkAlphaSubmodule α k` and density of `C^∞(ℝ)` functions satisfying the `H^k_α(I)` traces.
* `hkAlphaCouple`: canonical boundary-adapted compatible couple `(L²(I), H^5_α(I))` inside `L²(I)`.
* `hermiteCut`, `hermitePhiL`, `hermitePhiR`: scaled `O(h)` Hermite boundary cutoffs matching
  traces of order `j ∈ {0, 1, 2}` at `x = 0` and `x = 1` with sharp `L²` and `H⁵` bounds.

Every declaration in this module uses only standard Lean axioms.

## Source correspondence

* Section 2.2 (`main.tex` L364–370): boundary-adapted Sobolev
  interpolation prerequisites between `L²(I)` and `D(A) = H^5_α(I)`.

## Formalization Notes

None in this module.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace Papers.arxiv_2205_12200

/-! ### 1. Reflection, Interval Integral, and Smooth Core Helpers -/

/-- Derivative of `y ↦ g (1 - y)` for smooth `g : ℝ → ℝ`. -/
theorem iteratedDeriv_comp_one_sub (j : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : ℝ) :
    iteratedDeriv j (fun y ↦ g (1 - y)) x = (-1 : ℝ) ^ j * iteratedDeriv j g (1 - x) := by
  simpa [sub_eq_neg_add] using iteratedDeriv_comp_affine j (-1) 1 hg x

/-- Rewrites an interval integral `∫ x in a..b, g x` (`a ≤ b`) as a set integral on `Ioo a b`. -/
theorem intervalIntegral_eq_setIntegral_Ioo' {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in a..b, g x = ∫ x in Ioo a b, g x := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

/-- Constructor packaging a `C^∞(ℝ)` function into `smoothSubmodule`. -/
def mkSmooth (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) : smoothSubmodule :=
  ⟨f, (mem_smoothSubmodule_iff f).mpr hf⟩

@[simp]
theorem coe_mkSmooth (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ((mkSmooth f hf : smoothSubmodule) : ℝ → ℝ) = f := by rfl

theorem smoothToHkₗ_mkSmooth (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    smoothToHkₗ k (mkSmooth f hf) =
      ofContDiffHk k f (hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) :=
  smoothToHkₗ_apply k (mkSmooth f hf)

/-! ### 2. Smooth Density in `H^k_α(I)` and Boundary-Adapted Compatible Couple -/

private def hermiteGlobal₀ (x : ℝ) : ℝ := (1 + 3 * x + 6 * x ^ 2) * (1 - x) ^ 3
private def hermiteGlobal₁ (x : ℝ) : ℝ := x * (1 + 3 * x) * (1 - x) ^ 3
private def hermiteGlobal₂ (x : ℝ) : ℝ := (x ^ 2 / 2) * (1 - x) ^ 3

private lemma contDiff_hermiteGlobal₀ : ContDiff ℝ (⊤ : ℕ∞) hermiteGlobal₀ := by
  unfold hermiteGlobal₀; fun_prop
private lemma contDiff_hermiteGlobal₁ : ContDiff ℝ (⊤ : ℕ∞) hermiteGlobal₁ := by
  unfold hermiteGlobal₁; fun_prop
private lemma contDiff_hermiteGlobal₂ : ContDiff ℝ (⊤ : ℕ∞) hermiteGlobal₂ := by
  unfold hermiteGlobal₂; fun_prop

private lemma hermiteGlobal_traces :
    (iteratedDeriv 0 hermiteGlobal₀ 0 = 1 ∧ iteratedDeriv 0 hermiteGlobal₀ 1 = 0 ∧
     iteratedDeriv 1 hermiteGlobal₀ 0 = 0 ∧ iteratedDeriv 1 hermiteGlobal₀ 1 = 0 ∧
     iteratedDeriv 2 hermiteGlobal₀ 0 = 0 ∧ iteratedDeriv 2 hermiteGlobal₀ 1 = 0) ∧
    (iteratedDeriv 0 hermiteGlobal₁ 0 = 0 ∧ iteratedDeriv 0 hermiteGlobal₁ 1 = 0 ∧
     iteratedDeriv 1 hermiteGlobal₁ 0 = 1 ∧ iteratedDeriv 1 hermiteGlobal₁ 1 = 0 ∧
     iteratedDeriv 2 hermiteGlobal₁ 0 = 0 ∧ iteratedDeriv 2 hermiteGlobal₁ 1 = 0) ∧
    (iteratedDeriv 0 hermiteGlobal₂ 0 = 0 ∧ iteratedDeriv 0 hermiteGlobal₂ 1 = 0 ∧
     iteratedDeriv 1 hermiteGlobal₂ 0 = 0 ∧ iteratedDeriv 1 hermiteGlobal₂ 1 = 0 ∧
     iteratedDeriv 2 hermiteGlobal₂ 0 = 1 ∧ iteratedDeriv 2 hermiteGlobal₂ 1 = 0) := by
  have h0 : hermiteGlobal₀ = fun y ↦ ∑ i : Fin 6, (![1, 0, 0, -10, 15, -6] : Fin 6 → ℝ) i *
      y ^ i.1 := funext fun y ↦ by unfold hermiteGlobal₀; simp [Fin.sum_univ_six]; ring
  have h1 : hermiteGlobal₁ = fun y ↦ ∑ i : Fin 6, (![0, 1, 0, -6, 8, -3] : Fin 6 → ℝ) i *
      y ^ i.1 := funext fun y ↦ by unfold hermiteGlobal₁; simp [Fin.sum_univ_six]; ring
  have h2 : hermiteGlobal₂ = fun y ↦ ∑ i : Fin 6,
      (![0, 0, 1 / 2, -3 / 2, 3 / 2, -1 / 2] : Fin 6 → ℝ) i * y ^ i.1 :=
    funext fun y ↦ by unfold hermiteGlobal₂; simp [Fin.sum_univ_six]; ring
  rw [h0, h1, h2]; simp_rw [iteratedDeriv_fin_poly]; simp [Fin.sum_univ_six, Nat.descFactorial]
  norm_num

/-- Closedness of the boundary-adapted subspace `hkAlphaSubmodule α k` inside `HkSpace k`. -/
theorem isClosed_hkAlphaSubmodule (α : ℝ) (k : ℕ) :
    IsClosed (hkAlphaSubmodule α k : Set (HkSpace k)) := by
  have hEq : (hkAlphaSubmodule α k : Set (HkSpace k)) =
      (⋂ (i : ℕ) (h0 : 5 * i < k),
        {u | traceZeroL (5 * i) k h0 u = 0} ∩ {u | traceOneL (5 * i) k h0 u = 0}) ∩
      ((⋂ (i : ℕ) (h1 : 5 * i + 1 < k),
        {u | traceZeroL (5 * i + 1) k h1 u = 0} ∩ {u | traceOneL (5 * i + 1) k h1 u = 0}) ∩
       (⋂ (i : ℕ) (h2 : 5 * i + 2 < k),
        {u | traceOneL (5 * i + 2) k h2 u = α * traceZeroL (5 * i + 2) k h2 u})) := by
    ext u; simp [SetLike.mem_coe, mem_hkAlphaSubmodule_iff]
  rw [hEq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun h0 ↦
    (isClosed_eq (traceZeroL _ k h0).continuous continuous_const).inter
      (isClosed_eq (traceOneL _ k h0).continuous continuous_const)).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun h1 ↦
      (isClosed_eq (traceZeroL _ k h1).continuous continuous_const).inter
        (isClosed_eq (traceOneL _ k h1).continuous continuous_const)).inter
     (isClosed_iInter fun i ↦ isClosed_iInter fun h2 ↦
      isClosed_eq (traceOneL _ k h2).continuous
        (continuous_const.mul (traceZeroL _ k h2).continuous)))

/-- Smooth functions on `ℝ` satisfying the `H^k_α(I)` boundary traces are dense in
`HkAlphaSpace α k` for every `k ≤ 5`. -/
theorem exists_contDiff_infty_mem_hkAlpha_dist_lt (α : ℝ) (k : ℕ) (_hk : k ≤ 5)
    (u : HkAlphaSpace α k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ofContDiffHk k f (hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) ∈
          hkAlphaSubmodule α k ∧
        ‖ofContDiffHk k f (hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) -
          (u : HkSpace k)‖ < ε := by
  let p : Fin 5 → smoothSubmodule :=
    ![mkSmooth hermiteGlobal₀ contDiff_hermiteGlobal₀,
      mkSmooth (fun x ↦ hermiteGlobal₀ (1 - x))
        (contDiff_hermiteGlobal₀.comp (contDiff_const.sub contDiff_id)),
      mkSmooth hermiteGlobal₁ contDiff_hermiteGlobal₁,
      mkSmooth (fun x ↦ -(hermiteGlobal₁ (1 - x)))
        (contDiff_hermiteGlobal₁.comp (contDiff_const.sub contDiff_id)).neg,
      mkSmooth (fun x ↦ hermiteGlobal₂ (1 - x))
        (contDiff_hermiteGlobal₂.comp (contDiff_const.sub contDiff_id))]
  let B : ℝ := 1 + 2 * (1 + |α|) * ∑ r : Fin 5, ‖smoothToHkₗ k (p r)‖
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ r : Fin 5, ‖smoothToHkₗ k (p r)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  let δ : ℝ := ε / (2 * B)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hB_pos)
  obtain ⟨g₀, hg₀, hdist⟩ := exists_contDiff_infty_ofContDiffHk_dist_lt k (u : HkSpace k) hδ_pos
  let g : smoothSubmodule := mkSmooth g₀ hg₀
  let c : Fin 5 → ℝ :=
    ![if 0 < k then g₀ 0 else 0, if 0 < k then g₀ 1 else 0,
      if 1 < k then iteratedDeriv 1 g₀ 0 else 0, if 1 < k then iteratedDeriv 1 g₀ 1 else 0,
      if 2 < k then iteratedDeriv 2 g₀ 1 - α * iteratedDeriv 2 g₀ 0 else 0]
  let f : smoothSubmodule := g - ∑ r : Fin 5, c r • p r
  refine ⟨f.1, contDiff_smoothSubmodule f, ?_, ?_⟩
  · obtain ⟨ht0, ht1, ht2⟩ := hermiteGlobal_traces
    simp only [iteratedDeriv_zero] at ht0 ht1 ht2
    have hlin : ∀ j x, iteratedDeriv j f.1 x =
        iteratedDeriv j g₀ x - ∑ r : Fin 5, c r * iteratedDeriv j (p r).1 x := fun j x ↦ by
      have hle_j : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
      have hs_top : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∑ r : Fin 5, c r * (p r).1 y) :=
        ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_smoothSubmodule (p r))
      have hf_eq : f.1 = g₀ - fun y ↦ ∑ r : Fin 5, c r * (p r).1 y := by
        ext y; simp [f, g, mkSmooth, Fin.sum_univ_five]
      rw [hf_eq, iteratedDeriv_sub (hg₀.of_le hle_j).contDiffAt (hs_top.of_le hle_j).contDiffAt,
        iteratedDeriv_sum_contDiff (g := fun r y ↦ c r * (p r).1 y) Finset.univ
          (fun r _ ↦ contDiff_const.mul (contDiff_smoothSubmodule (p r))) j x]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (fun y ↦ c r * (p r).1 y) = c r • (p r).1 from by ext y; simp [smul_eq_mul],
        iteratedDeriv_const_smul_field, smul_eq_mul]
    rw [mem_hkAlphaSubmodule_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0; rw [traceZeroL_ofContDiffHk, traceOneL_ofContDiffHk, hlin 0 0, hlin 0 1]
      simp [Fin.sum_univ_five, p, c, mkSmooth, hi, ht0, ht1, ht2]
    · have hi0 : i = 0 := by omega
      subst hi0; rw [traceZeroL_ofContDiffHk, traceOneL_ofContDiffHk, hlin 1 0, hlin 1 1]
      simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, p, mkSmooth, iteratedDeriv_fun_neg,
        iteratedDeriv_comp_one_sub 1 contDiff_hermiteGlobal₀,
        iteratedDeriv_comp_one_sub 1 contDiff_hermiteGlobal₁,
        iteratedDeriv_comp_one_sub 1 contDiff_hermiteGlobal₂, sub_zero, sub_self, pow_one, mul_neg]
      simp [c, hi, ht0, ht1, ht2]
    · have hi0 : i = 0 := by omega
      subst hi0; rw [traceZeroL_ofContDiffHk, traceOneL_ofContDiffHk, hlin 2 0, hlin 2 1]
      simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, p, mkSmooth, iteratedDeriv_fun_neg,
        iteratedDeriv_comp_one_sub 2 contDiff_hermiteGlobal₀,
        iteratedDeriv_comp_one_sub 2 contDiff_hermiteGlobal₁,
        iteratedDeriv_comp_one_sub 2 contDiff_hermiteGlobal₂]
      simp [c, hi, ht0, ht1, ht2]
  · have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    have hu_mem := mem_hkAlphaSubmodule_iff.mp u.2
    let e : HkSpace k := smoothToHkₗ k g - (u : HkSpace k)
    have he_lt : ‖e‖ < δ := by
      dsimp only [e, g]; rw [smoothToHkₗ_mkSmooth]; exact hdist
    have hd2 : Real.sqrt 2 * ‖e‖ ≤ 2 * δ := by nlinarith [he_lt.le, norm_nonneg e]
    have hdα : 2 * δ ≤ 2 * (1 + |α|) * δ := by nlinarith [abs_nonneg α, hδ_pos.le]
    have hc0 : |c 0| ≤ 2 * (1 + |α|) * δ := by
      dsimp [c]; split_ifs with hlt
      · have htr : g₀ 0 = traceZeroL 0 k hlt e := by
          rw [map_sub, traceZeroL_smoothToHkₗ, (hu_mem.1 0 hlt).1, sub_zero,
            iteratedDeriv_zero]; rfl
        exact (htr ▸ abs_traceZeroL_le 0 k hlt e).trans (hd2.trans hdα)
      · rw [abs_zero]; positivity
    have hc1 : |c 1| ≤ 2 * (1 + |α|) * δ := by
      dsimp [c]; split_ifs with hlt
      · have htr : g₀ 1 = traceOneL 0 k hlt e := by
          rw [map_sub, traceOneL_smoothToHkₗ, (hu_mem.1 0 hlt).2, sub_zero,
            iteratedDeriv_zero]; rfl
        exact (htr ▸ abs_traceOneL_le 0 k hlt e).trans (hd2.trans hdα)
      · rw [abs_zero]; positivity
    have hc2 : |c 2| ≤ 2 * (1 + |α|) * δ := by
      dsimp [c]; split_ifs with hlt
      · have htr : iteratedDeriv 1 g₀ 0 = traceZeroL 1 k hlt e := by
          rw [map_sub, traceZeroL_smoothToHkₗ, (hu_mem.2.1 0 hlt).1, sub_zero]; rfl
        exact (htr ▸ abs_traceZeroL_le 1 k hlt e).trans (hd2.trans hdα)
      · rw [abs_zero]; positivity
    have hc3 : |c 3| ≤ 2 * (1 + |α|) * δ := by
      dsimp [c]; split_ifs with hlt
      · have htr : iteratedDeriv 1 g₀ 1 = traceOneL 1 k hlt e := by
          rw [map_sub, traceOneL_smoothToHkₗ, (hu_mem.2.1 0 hlt).2, sub_zero]; rfl
        exact (htr ▸ abs_traceOneL_le 1 k hlt e).trans (hd2.trans hdα)
      · rw [abs_zero]; positivity
    have hc4 : |c 4| ≤ 2 * (1 + |α|) * δ := by
      dsimp [c]; split_ifs with hlt
      · have htr : iteratedDeriv 2 g₀ 1 - α * iteratedDeriv 2 g₀ 0 =
            traceOneL 2 k hlt e - α * traceZeroL 2 k hlt e := by
          rw [map_sub, map_sub, traceOneL_smoothToHkₗ, traceZeroL_smoothToHkₗ,
            hu_mem.2.2 0 hlt]; dsimp [g, mkSmooth]; ring
        rw [htr]
        exact ((abs_sub _ _).trans_eq (by rw [abs_mul])).trans
          ((add_le_add (abs_traceOneL_le 2 k hlt e)
            (mul_le_mul_of_nonneg_left (abs_traceZeroL_le 2 k hlt e) (abs_nonneg α))).trans
            (by nlinarith [abs_nonneg α, hd2]))
      · rw [abs_zero]; positivity
    have hc_le : ∀ r : Fin 5, |c r| ≤ 2 * (1 + |α|) * δ := fun r ↦ by
      fin_cases r <;> assumption
    have hmap : ofContDiffHk k f.1 ((contDiff_smoothSubmodule f).of_le
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) - (u : HkSpace k) =
        e - ∑ r : Fin 5, c r • smoothToHkₗ k (p r) := by
      rw [← smoothToHkₗ_apply]; dsimp only [f, e]; rw [map_sub, map_sum]
      simp only [map_smul]; abel
    have hsum_le : ‖∑ r : Fin 5, c r • smoothToHkₗ k (p r)‖ ≤
        2 * (1 + |α|) * δ * ∑ r : Fin 5, ‖smoothToHkₗ k (p r)‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc_le r) (norm_nonneg _)
    rw [hmap]
    calc ‖e - ∑ r : Fin 5, c r • smoothToHkₗ k (p r)‖
        ≤ ‖e‖ + ‖∑ r : Fin 5, c r • smoothToHkₗ k (p r)‖ := norm_sub_le _ _
      _ < δ + 2 * (1 + |α|) * δ * ∑ r : Fin 5, ‖smoothToHkₗ k (p r)‖ :=
          add_lt_add_of_lt_of_le he_lt hsum_le
      _ = ε / 2 := by dsimp only [δ, B]; field_simp [hB_pos.ne']
      _ < ε := half_lt_self hε

/-- Canonical boundary-adapted compatible couple `(L²(I), H^5_α(I))` inside `L²(I)`. -/
def hkAlphaCouple (α : ℝ) : TauCeti.CompatibleCouple ℝ L2Space (HkAlphaSpace α 5) L2Space where
  embed₀ := ContinuousLinearMap.id ℝ L2Space
  embed₁ := (valueHkL 5).comp (hkAlphaSubmodule α 5).subtypeL
  embed₀_injective := Function.injective_id
  embed₁_injective := (valueHkL_injective 5).comp Subtype.val_injective

theorem hkAlphaCouple_embed₀ (α : ℝ) :
    (hkAlphaCouple α).embed₀ = ContinuousLinearMap.id ℝ L2Space := by rfl
theorem hkAlphaCouple_embed₁ (α : ℝ) :
    (hkAlphaCouple α).embed₁ = (valueHkL 5).comp (hkAlphaSubmodule α 5).subtypeL := by rfl
@[simp] theorem hkAlphaCouple_embed₀_apply (α : ℝ) (f : L2Space) :
    (hkAlphaCouple α).embed₀ f = f := by rfl
theorem hkAlphaCouple_embed₁_apply (α : ℝ) (u : HkAlphaSpace α 5) :
    (hkAlphaCouple α).embed₁ u = valueHkL 5 (u : HkSpace 5) := by rfl

/-! ### 3. Scaled `O(h)` Hermite Boundary Cutoffs -/

private def hermiteCut (j : ℕ) (y : ℝ) : ℝ :=
  (y ^ j / (j.factorial : ℝ)) * Real.smoothTransition (2 - 3 * y)

private lemma contDiff_hermiteCut (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hermiteCut j) :=
  ((contDiff_id.pow j).div_const _).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma hermiteCut_eventuallyEq_poly (j : ℕ) :
    hermiteCut j =ᶠ[𝓝 (0 : ℝ)] fun y ↦ y ^ j / (j.factorial : ℝ) := by
  refine Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)) fun y hy ↦ ?_
  have hge : 1 ≤ 2 - 3 * y := by linarith [mem_Iio.mp hy]
  rw [hermiteCut, Real.smoothTransition.one_of_one_le (x := 2 - 3 * y) hge, mul_one]

private lemma iteratedDeriv_hermiteCut_zero (m j : ℕ) :
    iteratedDeriv m (hermiteCut j) 0 = if m = j then 1 else 0 := by
  rw [(hermiteCut_eventuallyEq_poly j).iteratedDeriv_eq m,
    show (fun y : ℝ ↦ y ^ j / (j.factorial : ℝ)) = (j.factorial : ℝ)⁻¹ • fun y : ℝ ↦ y ^ j from
      funext fun y ↦ by simp [smul_eq_mul, div_eq_inv_mul],
    iteratedDeriv_const_smul_field, iteratedDeriv_pow, smul_eq_mul]
  rcases lt_trichotomy m j with hlt | rfl | hgt
  · simp [show j - m ≠ 0 by omega, hlt.ne]
  · simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte, Nat.descFactorial_self]
    exact inv_mul_cancel₀ (by positivity)
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, hgt.ne']

private lemma hermiteCut_eq_zero_of_two_thirds_lt {j : ℕ} {y : ℝ} (hy : 2 / 3 < y) :
    ∀ m : ℕ, iteratedDeriv m (hermiteCut j) y = 0 := fun m ↦ by
  have hev : hermiteCut j =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ by
      have hle : 2 - 3 * z ≤ 0 := by linarith [mem_Ioi.mp hz]
      rw [hermiteCut, Real.smoothTransition.zero_of_nonpos (x := 2 - 3 * z) hle, mul_zero]
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_const]; split_ifs <;> rfl

private def hermiteCutTermBound (j : Fin 3) (m : Fin 6) : ℝ :=
  max 0 ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((contDiff_hermiteCut j.1).continuous_iteratedDeriv m.1
      (by exact_mod_cast (le_top : (m.1 : ℕ∞) ≤ ⊤))).continuousOn)).choose

/-- Uniform bound on `|iteratedDeriv m (hermiteCut j) y|` over `j < 3`, `m ≤ 5`, `y ∈ [0, 1]`. -/
def hermiteCutBound : ℝ := ∑ j : Fin 3, ∑ m : Fin 6, hermiteCutTermBound j m

theorem hermiteCutBound_nonneg : 0 ≤ hermiteCutBound :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

private lemma abs_iteratedDeriv_hermiteCut_le {j m : ℕ} (hj : j < 3) (hm : m ≤ 5) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : |iteratedDeriv m (hermiteCut j) y| ≤ hermiteCutBound := by
  let j' : Fin 3 := ⟨j, hj⟩; let m' : Fin 6 := ⟨m, Nat.lt_succ_of_le hm⟩
  have hb := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((contDiff_hermiteCut j'.1).continuous_iteratedDeriv m'.1
      (by exact_mod_cast (le_top : (m'.1 : ℕ∞) ≤ ⊤))).continuousOn)).choose_spec y hy
  rw [Real.norm_eq_abs] at hb
  exact (hb.trans (le_max_right 0 _)).trans <|
    (Finset.single_le_sum (f := hermiteCutTermBound j') (fun _ _ ↦ le_max_left _ _)
      (Finset.mem_univ m')).trans <|
    Finset.single_le_sum (f := fun j₀ : Fin 3 ↦ ∑ m₀ : Fin 6, hermiteCutTermBound j₀ m₀)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Finset.mem_univ j')

/-- Left-endpoint scaled `O(h)` Hermite cutoff in `smoothSubmodule`. -/
def hermitePhiL (j : ℕ) (h : ℝ) : smoothSubmodule :=
  mkSmooth (fun x ↦ h ^ j * hermiteCut j (x / h))
    (contDiff_const.mul ((contDiff_hermiteCut j).comp (contDiff_id.div_const h)))

/-- Right-endpoint scaled `O(h)` Hermite cutoff in `smoothSubmodule`. -/
def hermitePhiR (j : ℕ) (h : ℝ) : smoothSubmodule :=
  mkSmooth (fun x ↦ (-1 : ℝ) ^ j * h ^ j * hermiteCut j ((1 - x) / h))
    (contDiff_const.mul ((contDiff_hermiteCut j).comp
      ((contDiff_const.sub contDiff_id).div_const h)))

theorem hermitePhiL_traces {j m : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    iteratedDeriv m (hermitePhiL j h).1 0 = (if m = j then 1 else 0) ∧
      iteratedDeriv m (hermitePhiL j h).1 1 = 0 := by
  have heq : (hermitePhiL j h).1 = (h ^ j) • fun x ↦ hermiteCut j (h⁻¹ * x + 0) := by
    ext x; simp [hermitePhiL, mkSmooth, div_eq_inv_mul, smul_eq_mul]
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, smul_eq_mul,
    smul_eq_mul, iteratedDeriv_comp_affine m h⁻¹ 0 (contDiff_hermiteCut j) 0,
    iteratedDeriv_comp_affine m h⁻¹ 0 (contDiff_hermiteCut j) 1]
  simp only [mul_zero, mul_one, add_zero, iteratedDeriv_hermiteCut_zero, inv_pow]
  have h1 : 2 / 3 < h⁻¹ := by rw [lt_inv_comm₀ (by positivity) hh0]; linarith
  rw [hermiteCut_eq_zero_of_two_thirds_lt h1 m, mul_zero, mul_zero]
  refine ⟨?_, rfl⟩; split_ifs with hmj
  · subst hmj; rw [mul_one, mul_inv_cancel₀ (pow_ne_zero _ hh0.ne')]
  · simp

theorem hermitePhiR_traces {j m : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    iteratedDeriv m (hermitePhiR j h).1 0 = 0 ∧
      iteratedDeriv m (hermitePhiR j h).1 1 = (if m = j then 1 else 0) := by
  have heq : (hermitePhiR j h).1 =
      ((-1 : ℝ) ^ j * h ^ j) • fun x ↦ hermiteCut j ((-h⁻¹) * x + h⁻¹) := by
    ext x; simp only [hermitePhiR, mkSmooth, Pi.smul_apply, smul_eq_mul]
    rw [show (-h⁻¹) * x + h⁻¹ = (1 - x) / h by ring, mul_assoc]
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, smul_eq_mul,
    smul_eq_mul, iteratedDeriv_comp_affine m (-h⁻¹) h⁻¹ (contDiff_hermiteCut j) 0,
    iteratedDeriv_comp_affine m (-h⁻¹) h⁻¹ (contDiff_hermiteCut j) 1]
  simp only [mul_zero, zero_add, mul_one, neg_add_cancel, iteratedDeriv_hermiteCut_zero]
  have h1 : 2 / 3 < h⁻¹ := by rw [lt_inv_comm₀ (by positivity) hh0]; linarith
  rw [hermiteCut_eq_zero_of_two_thirds_lt h1 m, mul_zero, mul_zero]
  refine ⟨rfl, ?_⟩; split_ifs with hmj
  · subst hmj; rw [mul_one, mul_assoc, ← mul_pow, show h * -h⁻¹ = -1 by field_simp [hh0.ne'],
      ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow]
  · simp

theorem norm_hermitePhiL_le {j : ℕ} (hj : j < 3) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    ‖valueHkL 5 (smoothToHkₗ 5 (hermitePhiL j h))‖ ≤
        hermiteCutBound * h ^ ((j : ℝ) + 1 / 2) ∧
      ‖smoothToHkₗ 5 (hermitePhiL j h)‖ ≤
        Real.sqrt 6 * hermiteCutBound * h ^ ((j : ℝ) + 1 / 2) / h ^ 5 := by
  have hlt1 : h < 1 := by linarith
  have hc := contDiff_smoothSubmodule (hermitePhiL j h)
  have hint_m : ∀ (m : ℕ) (a b : ℝ),
      IntervalIntegrable (fun x ↦ (iteratedDeriv m (hermitePhiL j h).1 x) ^ 2) volume a b :=
    fun m a b ↦ ((hc.continuous_iteratedDeriv m
      (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).pow 2).intervalIntegrable a b
  have hterm : ∀ m ≤ 5, ∫ x in Ioo (0 : ℝ) 1, (iteratedDeriv m (hermitePhiL j h).1 x) ^ 2 ≤
      hermiteCutBound ^ 2 * h ^ (2 * j + 1) / h ^ (2 * m) := fun m hm ↦ by
    rw [← intervalIntegral_eq_setIntegral_Ioo' zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_m m 0 h) (hint_m m h 1)]
    have heq : (hermitePhiL j h).1 = (h ^ j) • fun y ↦ hermiteCut j (h⁻¹ * y + 0) := by
      ext y; simp [hermitePhiL, mkSmooth, div_eq_inv_mul, smul_eq_mul]
    have hz : ∫ x in h..1, (iteratedDeriv m (hermitePhiL j h).1 x) ^ 2 = 0 := by
      rw [intervalIntegral_eq_setIntegral_Ioo' hlt1.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hgt : 2 / 3 < h⁻¹ * x + 0 := by
        rw [add_zero, inv_mul_eq_div, lt_div_iff₀ hh0]; linarith [hx.1]
      rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_affine m h⁻¹ 0
        (contDiff_hermiteCut j) x, hermiteCut_eq_zero_of_two_thirds_lt hgt m]; simp
    rw [hz, add_zero]
    refine (intervalIntegral.integral_mono_on hh0.le (hint_m m 0 h)
      (intervalIntegrable_const (c := (h ^ j / h ^ m * hermiteCutBound) ^ 2)) fun x hx ↦ ?_).trans
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          refine le_of_eq ?_; field_simp [hh0.ne']; ring)
    rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul,
      iteratedDeriv_comp_affine m h⁻¹ 0 (contDiff_hermiteCut j) x, inv_pow, add_zero,
      ← sq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh0.le j),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hh0.le m))]
    have hcut := abs_iteratedDeriv_hermiteCut_le hj hm
      ⟨div_nonneg hx.1 hh0.le, (div_le_one hh0).mpr hx.2⟩
    rw [← inv_mul_eq_div] at hcut
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc h ^ j * ((h ^ m)⁻¹ * |iteratedDeriv m (hermiteCut j) (h⁻¹ * x)|)
        ≤ h ^ j * ((h ^ m)⁻¹ * hermiteCutBound) := by gcongr
      _ = h ^ j / h ^ m * hermiteCutBound := by rw [div_eq_mul_inv, mul_assoc]
  have hpow : (h ^ ((j : ℝ) + 1 / 2)) ^ 2 = h ^ (2 * j + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh0.le, show ((j : ℝ) + 1 / 2) * (2 : ℕ) =
      ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hcb := hermiteCutBound_nonneg
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_,
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  · rw [valueHkL_smoothToHkₗ, norm_smoothToHkₗ_sq 0, Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_zero, mul_pow, hpow]
    simpa using hterm 0 (Nat.zero_le 5)
  · rw [norm_smoothToHkₗ_sq 5, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hpow,
      show (h ^ 5) ^ 2 = h ^ 10 by ring]
    have hle10 : ∀ k : Fin 6, hermiteCutBound ^ 2 * h ^ (2 * j + 1) / h ^ (2 * k.1) ≤
        hermiteCutBound ^ 2 * h ^ (2 * j + 1) / h ^ 10 := fun k ↦
      div_le_div_of_nonneg_left (by positivity) (pow_pos hh0 10)
        (pow_le_pow_of_le_one hh0.le hlt1.le (by omega))
    refine (Finset.sum_le_sum fun k _ ↦
      (hterm k.1 (Nat.lt_succ_iff.mp k.2)).trans (hle10 k)).trans_eq ?_
    simp; ring

theorem norm_hermitePhiR_eq {j : ℕ} (h : ℝ) :
    ‖valueHkL 5 (smoothToHkₗ 5 (hermitePhiR j h))‖ =
        ‖valueHkL 5 (smoothToHkₗ 5 (hermitePhiL j h))‖ ∧
      ‖smoothToHkₗ 5 (hermitePhiR j h)‖ = ‖smoothToHkₗ 5 (hermitePhiL j h)‖ := by
  have hnorm_m : ∀ m : ℕ, ‖smoothToHkₗ m (hermitePhiR j h)‖ = ‖smoothToHkₗ m (hermitePhiL j h)‖ :=
    fun m ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_smoothToHkₗ_sq m, norm_smoothToHkₗ_sq m]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← intervalIntegral_eq_setIntegral_Ioo' zero_le_one,
        ← intervalIntegral_eq_setIntegral_Ioo' zero_le_one]
      have heq : (hermitePhiR j h).1 = ((-1 : ℝ) ^ j) • fun x ↦ (hermitePhiL j h).1 (1 - x) := by
        ext x; simp [hermitePhiR, hermitePhiL, mkSmooth, smul_eq_mul]; ring
      have hderiv : ∀ x : ℝ, (iteratedDeriv k.1 (hermitePhiR j h).1 x) ^ 2 =
          (iteratedDeriv k.1 (hermitePhiL j h).1 (1 - x)) ^ 2 := fun x ↦ by
        rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul,
          iteratedDeriv_comp_one_sub k.1 (contDiff_smoothSubmodule (hermitePhiL j h)) x,
          mul_pow, mul_pow, ← pow_mul, ← pow_mul, Even.neg_one_pow ⟨j, by ring⟩,
          Even.neg_one_pow ⟨k.1, by ring⟩, one_mul, one_mul]
      simp_rw [hderiv, intervalIntegral.integral_comp_sub_left
        (fun z ↦ (iteratedDeriv k.1 (hermitePhiL j h).1 z) ^ 2) 1, sub_self, sub_zero]
  refine ⟨?_, hnorm_m 5⟩; rw [valueHkL_smoothToHkₗ, valueHkL_smoothToHkₗ]; exact hnorm_m 0

theorem norm_hermitePhiR_le {j : ℕ} (hj : j < 3) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    ‖valueHkL 5 (smoothToHkₗ 5 (hermitePhiR j h))‖ ≤
        hermiteCutBound * h ^ ((j : ℝ) + 1 / 2) ∧
      ‖smoothToHkₗ 5 (hermitePhiR j h)‖ ≤
        Real.sqrt 6 * hermiteCutBound * h ^ ((j : ℝ) + 1 / 2) / h ^ 5 := by
  have hR := norm_hermitePhiR_eq (j := j) h
  rw [hR.1, hR.2]
  exact norm_hermitePhiL_le hj hh0 hh1

end Papers.arxiv_2205_12200
