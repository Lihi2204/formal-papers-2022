module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.IteratedVolterra
public import Papers.arxiv_2209_05169.LaplaceBorel

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Convergence, Shuffle Powers, and Volterra Series Bridge

Establishes the analytic convergence, continuity, linearity, higher-order shuffle power, Cauchy
repeated-integration, and full Volterra series results for Sections 2.2, 2.3, 4, and 5 of
Gowdridge, Dervilis, and Worden (`arXiv:2209.05169v1`), proven under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Exponential bounds and Fliess shuffle powers (Section 2.2)**: `exp_bound_one`, `exp_bound_X`,
  `exp_bound_smul`, `exp_bound_add`, `exp_bound_finset_sum`, `exp_bound_mul`, `exp_bound_X_mul`,
  `exp_bound_X_pow_mul`, `exp_bound_shufflePow`, `fliessFunctional_one`,
  `fliessFunctional_pow_eq_shufflePow`, `continuous_fliessFunctional`, `fliessFunctional_add`,
  `fliessFunctional_smul`, and `fliessFunctional_finset_sum`.
- **Full Volterra series bridge (Section 2.3, Eq. 10)**: `volterraFullSeries`,
  `summable_volterraFullTerm_iff_stationaryVolterraTerm`, and
  `volterraFullSeries_eq_stationaryVolterraSeries`.
- **Analytic integration helpers**: `intervalIntegral_tsum_of_summable_norm` and Cauchy's repeated
  integration formula `iteratedIntOp_succ_eq_integral`.
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators TauCeti.WordSeries Papers.arxiv_2209_05169
open MeasureTheory intervalIntegral

/-! ### 1. Exponential Bounds, Continuity, Linearity, and Shuffle Powers (Section 2.2) -/

section ExponentialBoundsAndPowers

variable {X : Type*}

/-- Exponential coefficient bound for the unit series `1`. -/
theorem exp_bound_one (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (1 : TauCeti.WordSeries X ℝ)| ≤
      (1 : ℝ) * (0 : ℝ) ^ w.toList.length := by
  rw [TauCeti.WordSeries.coeff_one]
  by_cases hw : w = 1
  · subst hw; simp
  · have hlen : w.toList.length ≠ 0 := fun h ↦
      hw (FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp h))
    simp [hw, hlen]

/-- Exponential coefficient bound for a single letter `X x₀`. -/
theorem exp_bound_X (x₀ : X) (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X ℝ)| ≤
      (1 : ℝ) * (1 : ℝ) ^ w.toList.length := by
  rw [TauCeti.WordSeries.coeff_X]
  split_ifs <;> norm_num

/-- Exponential coefficient bound under scalar multiplication. -/
theorem exp_bound_smul (c : ℝ) (g : TauCeti.WordSeries X ℝ) {C K : ℝ}
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (c • g)| ≤ (|c| * C) * K ^ w.toList.length := by
  rw [TauCeti.WordSeries.coeff_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg w) (abs_nonneg c)

/-- Exponential coefficient bound under addition. -/
theorem exp_bound_add {g₁ g₂ : TauCeti.WordSeries X ℝ} {C₁ K₁ C₂ K₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁) (hC₂ : 0 ≤ C₂) (hK₂ : 0 ≤ K₂)
    (hg₁ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₁| ≤ C₁ * K₁ ^ w.toList.length)
    (hg₂ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₂| ≤ C₂ * K₂ ^ w.toList.length)
    (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (g₁ + g₂)| ≤
      (C₁ + C₂) * (max K₁ K₂) ^ w.toList.length := by
  rw [TauCeti.WordSeries.coeff_add]
  have h1 : |TauCeti.WordSeries.coeff w g₁| ≤ C₁ * (max K₁ K₂) ^ w.toList.length :=
    (hg₁ w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hK₁ (le_max_left K₁ K₂) _) hC₁)
  have h2 : |TauCeti.WordSeries.coeff w g₂| ≤ C₂ * (max K₁ K₂) ^ w.toList.length :=
    (hg₂ w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hK₂ (le_max_right K₁ K₂) _) hC₂)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [← add_mul]))

/-- Exponential coefficient bound for a finite sum of exponentially bounded series. -/
theorem exp_bound_finset_sum {ι : Type*} (S : Finset ι)
    (f : ι → TauCeti.WordSeries X ℝ)
    (hf : ∀ i ∈ S, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w (f i)| ≤ C * K ^ w.toList.length) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ w : FreeMonoid X,
        |TauCeti.WordSeries.coeff w (∑ i ∈ S, f i)| ≤ C * K ^ w.toList.length := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, le_rfl, le_rfl, fun w ↦ ?_⟩
    simp
  | @insert a S' ha ih =>
    obtain ⟨Ca, Ka, hCa, hKa, hfa⟩ := hf a (Finset.mem_insert_self a S')
    obtain ⟨CS, KS, hCS, hKS, hfS⟩ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Ca + CS, max Ka KS, add_nonneg hCa hCS, le_max_of_le_left hKa, fun w ↦ ?_⟩
    rw [Finset.sum_insert ha]
    exact exp_bound_add hCa hKa hCS hKS hfa hfS w

private lemma card_mulAntidiagonal_le (w : FreeMonoid X) :
    (Finset.mulAntidiagonal w).card ≤ 2 ^ w.toList.length := by
  have hinj : Set.InjOn (fun p : FreeMonoid X × FreeMonoid X ↦ p.1.toList.length)
      (Finset.mulAntidiagonal w : Set (FreeMonoid X × FreeMonoid X)) := by
    intro p hp q hq hlen
    have hp' := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
    have hq' := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hq)
    rw [FreeMonoid.toList_mul] at hp' hq'
    obtain ⟨h1, h2⟩ := List.append_inj (hp'.trans hq'.symm) hlen
    exact Prod.ext (FreeMonoid.toListEquiv.injective h1) (FreeMonoid.toListEquiv.injective h2)
  have hmaps : ∀ p ∈ Finset.mulAntidiagonal w,
      p.1.toList.length ∈ Finset.range (w.toList.length + 1) := by
    intro p hp
    have hp' := congrArg (fun u : FreeMonoid X ↦ u.toList.length)
      (Finset.mem_mulAntidiagonal.mp hp)
    simp only [FreeMonoid.toList_mul, List.length_append] at hp'
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  exact hcard.trans Nat.lt_two_pow_self

/-- Exponential coefficient bound under Cauchy multiplication in `TauCeti.WordSeries X ℝ`. -/
theorem exp_bound_mul {g₁ g₂ : TauCeti.WordSeries X ℝ} {C₁ K₁ C₂ K₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁) (hC₂ : 0 ≤ C₂) (hK₂ : 0 ≤ K₂)
    (hg₁ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₁| ≤ C₁ * K₁ ^ w.toList.length)
    (hg₂ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₂| ≤ C₂ * K₂ ^ w.toList.length)
    (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (g₁ * g₂)| ≤
      (C₁ * C₂) * (2 * max K₁ K₂) ^ w.toList.length := by
  rw [TauCeti.WordSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p ∈ Finset.mulAntidiagonal w,
      |TauCeti.WordSeries.coeff p.1 g₁ * TauCeti.WordSeries.coeff p.2 g₂| ≤
        (C₁ * C₂) * (max K₁ K₂) ^ w.toList.length := by
    intro p hp
    have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
      simpa only [FreeMonoid.toList_mul, List.length_append] using
        congrArg (fun u : FreeMonoid X ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
    rw [abs_mul]
    have h1 := (hg₁ p.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hK₁ (le_max_left K₁ K₂) _) hC₁)
    have h2 := (hg₂ p.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hK₂ (le_max_right K₁ K₂) _) hC₂)
    calc |TauCeti.WordSeries.coeff p.1 g₁| * |TauCeti.WordSeries.coeff p.2 g₂|
        ≤ (C₁ * (max K₁ K₂) ^ p.1.toList.length) *
            (C₂ * (max K₁ K₂) ^ p.2.toList.length) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁ (pow_nonneg (le_max_of_le_left hK₁) _))
      _ = (C₁ * C₂) * (max K₁ K₂) ^ w.toList.length := by
          rw [← hlen, pow_add]; ring
  have hnonneg : 0 ≤ (C₁ * C₂) * (max K₁ K₂) ^ w.toList.length :=
    mul_nonneg (mul_nonneg hC₁ hC₂) (pow_nonneg (le_max_of_le_left hK₁) _)
  have hcard : ((Finset.mulAntidiagonal w).card : ℝ) ≤ ((2 ^ w.toList.length : ℕ) : ℝ) := by
    exact_mod_cast card_mulAntidiagonal_le w
  calc ∑ p ∈ Finset.mulAntidiagonal w,
          |TauCeti.WordSeries.coeff p.1 g₁ * TauCeti.WordSeries.coeff p.2 g₂|
      ≤ ∑ _p ∈ Finset.mulAntidiagonal w, (C₁ * C₂) * (max K₁ K₂) ^ w.toList.length :=
        Finset.sum_le_sum hterm
    _ = ((Finset.mulAntidiagonal w).card : ℝ) * ((C₁ * C₂) * (max K₁ K₂) ^ w.toList.length) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ w.toList.length : ℕ) : ℝ) * ((C₁ * C₂) * (max K₁ K₂) ^ w.toList.length) :=
        mul_le_mul_of_nonneg_right hcard hnonneg
    _ = (C₁ * C₂) * (2 * max K₁ K₂) ^ w.toList.length := by
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow]; ring

/-- Exponential coefficient bound under left multiplication by `X x₀`. -/
theorem exp_bound_X_mul (x₀ : X) {g : TauCeti.WordSeries X ℝ} {C K : ℝ}
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w (TauCeti.WordSeries.X x₀ * g)| ≤
      C * (max K 1) ^ w.toList.length := by
  classical
  rw [coeff_X_mul]
  cases hw : w.toList with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one, abs_zero]
    exact hC0
  | cons y rest =>
    by_cases hy : y = x₀
    · subst hy
      simp only [↓reduceIte, List.length_cons]
      have h1 : |TauCeti.WordSeries.coeff (FreeMonoid.ofList rest) g| ≤
          C * (max K 1) ^ rest.length := by
        simpa only [FreeMonoid.toList_ofList] using (hg (FreeMonoid.ofList rest)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 (le_max_left K 1) _) hC0)
      have hpow : (max K 1) ^ rest.length ≤ (max K 1) ^ (rest.length + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right
          (pow_nonneg (le_max_of_le_right zero_le_one) _) (le_max_right K 1)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow hC0)
    · simp only [hy, ↓reduceIte, abs_zero]
      exact mul_nonneg hC0 (pow_nonneg (le_max_of_le_right zero_le_one) _)

/-- Exponential coefficient bound under left multiplication by `(X x₀) ^ k`. -/
theorem exp_bound_X_pow_mul (x₀ : X) {g : TauCeti.WordSeries X ℝ} {C K : ℝ}
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length) :
    ∀ (k : ℕ) (w : FreeMonoid X),
      |TauCeti.WordSeries.coeff w ((TauCeti.WordSeries.X x₀) ^ k * g)| ≤
        C * (max K 1) ^ w.toList.length
  | 0, w => by
    rw [pow_zero, one_mul]
    exact (hg w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 (le_max_left K 1) _) hC0)
  | k + 1, w => by
    rw [pow_succ', mul_assoc]
    have hmax : max (max K 1) 1 = max K 1 := by simp
    simpa only [hmax] using
      exp_bound_X_mul x₀ hC0 (le_max_of_le_right zero_le_one)
        (exp_bound_X_pow_mul x₀ hC0 hK0 hg k) w

/-- Exponential growth bound is preserved under `TauCeti.WordSeries.shufflePow` (Section 2.2). -/
theorem exp_bound_shufflePow (g : TauCeti.WordSeries X ℝ) {C K : ℝ}
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length) :
    ∀ (j : ℕ) (w : FreeMonoid X),
      |TauCeti.WordSeries.coeff w (TauCeti.WordSeries.shufflePow g j)| ≤
        C ^ j * ((j : ℝ) * K) ^ w.toList.length
  | 0, w => by
    rw [TauCeti.WordSeries.shufflePow_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact exp_bound_one w
  | j + 1, w => by
    rw [TauCeti.WordSeries.shufflePow_succ]
    have ih := exp_bound_shufflePow g hC0 hK0 hg j
    have hbound := exp_bound_shuffleMul (TauCeti.WordSeries.shufflePow g j) g
      (pow_nonneg hC0 j) (mul_nonneg (Nat.cast_nonneg j) hK0) ih hg w
    have hCeq : C ^ j * C = C ^ (j + 1) := by rw [pow_succ]
    have hKeq : (j : ℝ) * K + K = ((j + 1 : ℕ) : ℝ) * K := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rwa [hCeq, hKeq] at hbound

/-- Evaluating `fliessFunctional` on the unit series `1` gives `1`. -/
@[simp] theorem fliessFunctional_one [Fintype X] (ξ : X → ℝ → ℝ) (t : ℝ) :
    fliessFunctional (1 : TauCeti.WordSeries X ℝ) ξ t = 1 := by
  rw [fliessFunctional_def, tsum_eq_single 0]
  · have hw0 : TauCeti.WordSeries.wordsOfLength (ι := X) 0 = {(1 : FreeMonoid X)} := by
      ext w
      simp only [TauCeti.WordSeries.mem_wordsOfLength, Finset.mem_singleton]
      exact ⟨fun h ↦ FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp h),
        fun h ↦ by subst h; simp⟩
    simp [hw0]
  · intro n hn
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hlen : w.toList.length = n := TauCeti.WordSeries.mem_wordsOfLength.mp hw
    have hne : w ≠ 1 := fun h ↦ hn (by subst h; simpa using hlen.symm)
    simp [TauCeti.WordSeries.coeff_one, hne]

/-- Higher-order Fliess shuffle-power theorem (Section 2.2, lines 248–250):
$(F_g[\xi](t))^j = F_{g^{\shuffle j}}[\xi](t)$ for all $j : \mathbb{N}$. -/
theorem fliessFunctional_pow_eq_shufflePow [Fintype X]
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (t : ℝ) :
    ∀ j : ℕ, (fliessFunctional g ξ t) ^ j =
      fliessFunctional (TauCeti.WordSeries.shufflePow g j) ξ t
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, fliessFunctional_pow_eq_shufflePow g ξ hξ hM0 hM hC0 hK0 hg t j,
      TauCeti.WordSeries.shufflePow_succ]
    exact fliessFunctional_mul_eq_shuffleMul (TauCeti.WordSeries.shufflePow g j) g ξ hξ hM0 hM
      (pow_nonneg hC0 j) (mul_nonneg (Nat.cast_nonneg j) hK0) hC0 hK0
      (exp_bound_shufflePow g hC0 hK0 hg j) hg t

private lemma card_wordsOfLength_eq [Fintype X] (n : ℕ) :
    (TauCeti.WordSeries.wordsOfLength (ι := X) n).card = (Fintype.card X) ^ n := by
  classical
  have heq : TauCeti.WordSeries.wordsOfLength (ι := X) n =
      (Finset.univ : Finset (Fin n → X)).image (fun f ↦ FreeMonoid.ofList (List.ofFn f)) := by
    ext u
    simp only [TauCeti.WordSeries.mem_wordsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hk ↦ ⟨fun j ↦ u.toList[j.1]'(by omega), FreeMonoid.ext ?_⟩,
      by rintro ⟨f, rfl⟩; simp⟩
    rw [FreeMonoid.toList_ofList]
    exact List.ext_getElem (by simp [hk]) (fun _ _ _ ↦ by simp)
  rw [heq, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  exact fun _ _ h ↦ List.ofFn_injective (congrArg FreeMonoid.toList h)

/-- Uniform norm bound on homogeneous slices of `fliessFunctional` over `|t| ≤ T`. -/
theorem norm_slice_le_of_abs_le [Fintype X] (g : TauCeti.WordSeries X ℝ)
    (ξ : X → ℝ → ℝ) (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    {T : ℝ} {t : ℝ} (ht : |t| ≤ T) (n : ℕ) :
    ‖∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
      TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t‖ ≤
      C * (((Fintype.card X : ℝ) * K * M * T) ^ n / (n.factorial : ℝ)) := by
  calc ‖∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
          TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t‖
      ≤ ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
          ‖TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ TauCeti.WordSeries.wordsOfLength n,
          (C * K ^ n) * ((M * T) ^ n / (n.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hlen : w.toList.length = n := TauCeti.WordSeries.mem_wordsOfLength.mp hw
        rw [Real.norm_eq_abs, abs_mul, ← hlen]
        have hI : |wordIteratedIntegral ξ w t| ≤
            (M * T) ^ w.toList.length / (w.toList.length.factorial : ℝ) :=
          (abs_wordIteratedIntegral_le ξ hξ hM0 hM w t).trans (by gcongr)
        exact mul_le_mul (hg w) hI (abs_nonneg _) (mul_nonneg hC0 (pow_nonneg hK0 _))
    _ = C * (((Fintype.card X : ℝ) * K * M * T) ^ n / (n.factorial : ℝ)) := by
        rw [Finset.sum_const, card_wordsOfLength_eq, nsmul_eq_mul, Nat.cast_pow, mul_pow,
          mul_pow, mul_pow]
        ring

/-- Continuity of `t ↦ wordIteratedIntegral ξ w t` when each driving derivative is continuous. -/
theorem continuous_wordIteratedIntegral (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (w : FreeMonoid X) :
    Continuous (wordIteratedIntegral ξ w) := by
  have heq : wordIteratedIntegral ξ w = listIteratedIntegral ξ w.toList :=
    funext fun t ↦ wordIteratedIntegral_def ξ w t
  rw [heq]
  exact continuous_listIteratedIntegral ξ hξ w.toList

private lemma continuous_sum_finset_real {ι Y : Type*} [TopologicalSpace Y]
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `t ↦ fliessFunctional g ξ t` for exponentially bounded series `g`. -/
theorem continuous_fliessFunctional [Fintype X] (g : TauCeti.WordSeries X ℝ)
    (ξ : X → ℝ → ℝ) (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length) :
    Continuous (fliessFunctional g ξ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
      TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t
  let u : ℕ → ℝ := fun n ↦ C * (((Fintype.card X : ℝ) * K * M * R) ^ n / (n.factorial : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial _).mul_left C
  have hfu : ∀ n t, t ∈ Set.Icc (-R) R → ‖F n t‖ ≤ u n := fun n t ht ↦
    norm_slice_le_of_abs_le g ξ hξ hM0 hM hC0 hK0 hg (abs_le.mpr ht) n
  have htend := tendstoUniformlyOn_tsum hu hfu
  have hcont_F : ∀ S : Finset ℕ, ContinuousOn (fun t ↦ ∑ n ∈ S, F n t) (Set.Icc (-R) R) := by
    intro S
    refine Continuous.continuousOn ?_
    exact continuous_sum_finset_real S F fun n _ ↦
      continuous_sum_finset_real _ _ fun w _ ↦
        continuous_const.mul (continuous_wordIteratedIntegral ξ hξ w)
  have hcont_on : ContinuousOn (fun t ↦ ∑' n : ℕ, F n t) (Set.Icc (-R) R) :=
    htend.continuousOn (Filter.Frequently.of_forall hcont_F)
  have hmem : Set.Icc (-R) R ∈ nhds t₀ :=
    Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀])
  have heq : fliessFunctional g ξ = fun t ↦ ∑' n : ℕ, F n t :=
    funext fun t ↦ fliessFunctional_def g ξ t
  rw [heq]
  exact hcont_on.continuousAt hmem

/-- Fliess's Rule 1 (Section 4, line 478): additivity of `fliessFunctional`. -/
theorem fliessFunctional_add [Fintype X] (g₁ g₂ : TauCeti.WordSeries X ℝ)
    (ξ : X → ℝ → ℝ) (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C₁ K₁ C₂ K₂ : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁) (hC₂ : 0 ≤ C₂) (hK₂ : 0 ≤ K₂)
    (hg₁ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₁| ≤ C₁ * K₁ ^ w.toList.length)
    (hg₂ : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g₂| ≤ C₂ * K₂ ^ w.toList.length)
    (t : ℝ) :
    fliessFunctional (g₁ + g₂) ξ t = fliessFunctional g₁ ξ t + fliessFunctional g₂ ξ t := by
  have hs₁ := summable_fliessFunctional g₁ ξ hξ hM0 hM hC₁ hK₁ hg₁ t
  have hs₂ := summable_fliessFunctional g₂ ξ hξ hM0 hM hC₂ hK₂ hg₂ t
  simp only [fliessFunctional_def, TauCeti.WordSeries.coeff_add, add_mul, Finset.sum_add_distrib]
  exact hs₁.tsum_add hs₂

/-- Fliess's Rule 1 (Section 4, line 478): scalar homogeneity of `fliessFunctional`. -/
theorem fliessFunctional_smul [Fintype X] (c : ℝ) (g : TauCeti.WordSeries X ℝ)
    (ξ : X → ℝ → ℝ) (t : ℝ) :
    fliessFunctional (c • g) ξ t = c * fliessFunctional g ξ t := by
  simp only [fliessFunctional_def, TauCeti.WordSeries.coeff_smul, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  exact tsum_mul_left

/-- Finite-sum linearity of `fliessFunctional` for exponentially bounded summands. -/
theorem fliessFunctional_finset_sum [Fintype X] {ι : Type*} (S : Finset ι)
    (f : ι → TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hf : ∀ i ∈ S, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w (f i)| ≤ C * K ^ w.toList.length)
    (t : ℝ) :
    fliessFunctional (∑ i ∈ S, f i) ξ t = ∑ i ∈ S, fliessFunctional (f i) ξ t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [fliessFunctional_def]
  | @insert a S' ha ih =>
    obtain ⟨Ca, Ka, hCa, hKa, hfa⟩ := hf a (Finset.mem_insert_self a S')
    obtain ⟨CS, KS, hCS, hKS, hfS⟩ :=
      exp_bound_finset_sum S' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, fliessFunctional_add (f a) (∑ i ∈ S', f i) ξ hξ hM0 hM
      hCa hKa hCS hKS hfa hfS t, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end ExponentialBoundsAndPowers

/-! ### 2. Full Volterra Series Bridge (Section 2.3, Eq. 10) -/

section VolterraFullBridge

/-- Full infinite Volterra series $y(t) = y_0(t) + y_1(t) + y_2(t) + \dots$
(Section 2.3, Eq. 10). -/
@[expose] noncomputable def volterraFullSeries (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, volterraFullTerm h x n t

theorem volterraFullSeries_def (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) :
    volterraFullSeries h x = fun t ↦ ∑' n : ℕ, volterraFullTerm h x n t := rfl

@[simp] theorem volterraFullSeries_apply (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    volterraFullSeries h x t = ∑' n : ℕ, volterraFullTerm h x n t := rfl

/-- Summability equivalence between `volterraFullTerm` and `stationaryVolterraTerm`
for causal kernels and causal inputs. -/
theorem summable_volterraFullTerm_iff_stationaryVolterraTerm
    (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ)
    (hh : ∀ (k : ℕ) (args : Fin k → ℝ), (∃ i, args i < 0) → h k args = 0)
    (hx : ∀ s < 0, x s = 0) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ volterraFullTerm h x n t) ↔
      Summable (fun n : ℕ ↦ stationaryVolterraTerm (n + 1) (h (n + 1)) x t) := by
  rw [← summable_nat_add_iff 1]
  refine summable_congr fun n ↦ ?_
  exact volterraFullTerm_eq_stationaryVolterraTerm (n + 1) h x hh hx ht

/-- Full Volterra series bridge (Section 2.3, Eq. 10 `\label{eq:volt}`): for causal kernels and
causal inputs at `0 ≤ t`, `volterraFullSeries h x t` equals `h 0 Fin.elim0 +
stationaryVolterraSeries h x t` whenever the series is summable. -/
theorem volterraFullSeries_eq_stationaryVolterraSeries
    (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ)
    (hh : ∀ (k : ℕ) (args : Fin k → ℝ), (∃ i, args i < 0) → h k args = 0)
    (hx : ∀ s < 0, x s = 0) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable (fun n : ℕ ↦ volterraFullTerm h x n t)) :
    volterraFullSeries h x t =
      h 0 Fin.elim0 + stationaryVolterraSeries (fun n args ↦ h n args) x t := by
  rw [volterraFullSeries_apply, hs.tsum_eq_zero_add, volterraFullTerm_zero,
    stationaryVolterraSeries_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  exact volterraFullTerm_eq_stationaryVolterraTerm (n + 1) h x hh hx ht

/-- When `h 0 Fin.elim0 = 0`, the causal full Volterra series bridge holds without a separate
summability assumption (both sides equal `0` if non-summable). -/
theorem volterraFullSeries_eq_stationaryVolterraSeries_of_zero
    (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ)
    (h0 : h 0 Fin.elim0 = 0)
    (hh : ∀ (k : ℕ) (args : Fin k → ℝ), (∃ i, args i < 0) → h k args = 0)
    (hx : ∀ s < 0, x s = 0) {t : ℝ} (ht : 0 ≤ t) :
    volterraFullSeries h x t =
      stationaryVolterraSeries (fun n args ↦ h n args) x t := by
  by_cases hs : Summable (fun n : ℕ ↦ volterraFullTerm h x n t)
  · rw [volterraFullSeries_eq_stationaryVolterraSeries h x hh hx ht hs, h0, zero_add]
  · have hs' : ¬ Summable (fun n : ℕ ↦
        stationaryVolterraTerm (n + 1) (h (n + 1)) x t) := by
      rwa [← summable_volterraFullTerm_iff_stationaryVolterraTerm h x hh hx ht]
    rw [volterraFullSeries_apply, stationaryVolterraSeries_def,
      tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

end VolterraFullBridge

/-! ### 3. Infinite-Series and Triangular Interval-Integral Helpers -/

section AnalyticIntegralHelpers

/-- Linearity of `intervalIntegral` over finite sums of continuous functions. -/
theorem intervalIntegral_finset_sum_continuous {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) (a b : ℝ) :
    (∫ τ in a..b, ∑ i ∈ S, f i τ) = ∑ i ∈ S, ∫ τ in a..b, f i τ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S' hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add
      ((hf x (Finset.mem_insert_self x S')).intervalIntegrable a b)
      ((continuous_sum_finset_real S' f
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Term-by-term interval integration under uniform norm summability on `Set.uIoc a b`. -/
theorem intervalIntegral_tsum_of_summable_norm {F : ℕ → ℝ → ℝ} (a b : ℝ)
    (hF_cont : ∀ n : ℕ, Continuous (F n))
    (hF_sum : Summable fun n : ℕ ↦ ∫ τ in Set.uIoc a b, ‖F n τ‖) :
    (∫ τ in a..b, ∑' n : ℕ, F n τ) = ∑' n : ℕ, ∫ τ in a..b, F n τ := by
  have hint : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.uIoc a b)) := fun n ↦
    ((hF_cont n).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab] at hint hF_sum
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hab]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint hF_sum).symm
  · rw [Set.uIoc_of_ge hba] at hint hF_sum
    rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le hba]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le hba]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hF_sum, tsum_neg]

private lemma intervalIntegral_integral_swap_triangle {g : ℝ → ℝ → ℝ}
    (hg : Continuous g.uncurry) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, g s τ) =
      ∫ τ in (0 : ℝ)..t, ∫ s in τ..t, g s τ := by
  rcases le_total 0 t with ht | ht
  · have hcont : ContinuousOn g.uncurry (Set.Icc 0 t ×ˢ Set.Icc 0 t) := hg.continuousOn
    have hint_box : IntegrableOn g.uncurry (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) volume :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    let F : ℝ → ℝ → ℝ := fun s τ ↦ if τ ≤ s then g s τ else 0
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have hFun : Function.uncurry F = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator g.uncurry := by
      ext ⟨s, τ⟩
      simp [F, Set.indicator]
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
      rw [hFun, Measure.prod_restrict]
      exact hint_box.indicator hS
    have hswap := MeasureTheory.integral_integral_swap hint
    have hlhs : (∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, g s τ) =
        ∫ s in Set.Ioc 0 t, ∫ τ in Set.Ioc 0 t, F s τ := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [intervalIntegral.integral_of_le hs.1.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      ext τ
      by_cases hτ : τ ∈ Set.Ioc 0 t
      · simp only [Set.indicator_of_mem hτ, F]
        by_cases hle : τ ≤ s
        · have hmem : τ ∈ Set.Ioc 0 s := ⟨hτ.1, hle⟩
          simp [hmem, hle]
        · have hnot : τ ∉ Set.Ioc 0 s := fun h ↦ hle h.2
          simp [hnot, hle]
      · have hnot : τ ∉ Set.Ioc 0 s := fun h ↦ hτ ⟨h.1, h.2.trans hs.2⟩
        simp [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hnot]
    have hrhs : (∫ τ in (0 : ℝ)..t, ∫ s in τ..t, g s τ) =
        ∫ τ in Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, F s τ := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      rw [intervalIntegral.integral_of_le hτ.2,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := {τ}) (fun s hs ↦ ?_) (measure_singleton τ)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hs ⊢
      by_contra hne
      apply hs
      by_cases hsmem : s ∈ Set.Ioc τ t
      · have hs0 : s ∈ Set.Ioc 0 t := ⟨hτ.1.trans hsmem.1, hsmem.2⟩
        simp [Set.indicator_of_mem hsmem, Set.indicator_of_mem hs0, F, hsmem.1.le]
      · rw [Set.indicator_of_notMem hsmem]
        by_cases hs0 : s ∈ Set.Ioc 0 t
        · simp only [Set.indicator_of_mem hs0, F]
          have hnot : ¬(τ ≤ s) := fun hle ↦
            hsmem ⟨lt_of_le_of_ne hle (Ne.symm hne), hs0.2⟩
          simp [hnot]
        · simp [Set.indicator_of_notMem hs0]
    rw [hlhs, hswap, hrhs]
  · have hcont : ContinuousOn g.uncurry (Set.Icc t 0 ×ˢ Set.Icc t 0) := hg.continuousOn
    have hint_box : IntegrableOn g.uncurry (Set.Ioc t 0 ×ˢ Set.Ioc t 0) volume :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    let F : ℝ → ℝ → ℝ := fun s τ ↦ if s < τ then g s τ else 0
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hFun : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator g.uncurry := by
      ext ⟨s, τ⟩
      simp [F, Set.indicator]
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc t 0)).prod (volume.restrict (Set.Ioc t 0))) := by
      rw [hFun, Measure.prod_restrict]
      exact hint_box.indicator hS
    have hswap := MeasureTheory.integral_integral_swap hint
    have hlhs : (∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, g s τ) =
        ∫ s in Set.Ioc t 0, ∫ τ in Set.Ioc t 0, F s τ := by
      rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht]
      have hneg : (-∫ s in Set.Ioc t 0, ∫ τ in (0 : ℝ)..s, g s τ) =
          ∫ s in Set.Ioc t 0, -(∫ τ in (0 : ℝ)..s, g s τ) :=
        (MeasureTheory.integral_neg _).symm
      rw [hneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [intervalIntegral.integral_symm s 0, neg_neg, intervalIntegral.integral_of_le hs.2,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      ext τ
      by_cases hτ : τ ∈ Set.Ioc t 0
      · simp only [Set.indicator_of_mem hτ, F]
        by_cases hlt : s < τ
        · have hmem : τ ∈ Set.Ioc s 0 := ⟨hlt, hτ.2⟩
          simp [hmem, hlt]
        · have hnot : τ ∉ Set.Ioc s 0 := fun h ↦ hlt h.1
          simp [hnot, hlt]
      · have hnot : τ ∉ Set.Ioc s 0 := fun h ↦ hτ ⟨hs.1.trans h.1, h.2⟩
        simp [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hnot]
    have hrhs : (∫ τ in (0 : ℝ)..t, ∫ s in τ..t, g s τ) =
        ∫ τ in Set.Ioc t 0, ∫ s in Set.Ioc t 0, F s τ := by
      rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht]
      have hneg : (-∫ τ in Set.Ioc t 0, ∫ s in τ..t, g s τ) =
          ∫ τ in Set.Ioc t 0, -(∫ s in τ..t, g s τ) :=
        (MeasureTheory.integral_neg _).symm
      rw [hneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      rw [intervalIntegral.integral_symm t τ, neg_neg, intervalIntegral.integral_of_le hτ.1.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := {τ}) (fun s hs ↦ ?_) (measure_singleton τ)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hs ⊢
      by_contra hne
      apply hs
      by_cases hsmem : s ∈ Set.Ioc t τ
      · have hst : s ∈ Set.Ioc t 0 := ⟨hsmem.1, hsmem.2.trans hτ.2⟩
        have hlt : s < τ := lt_of_le_of_ne hsmem.2 hne
        simp [Set.indicator_of_mem hsmem, Set.indicator_of_mem hst, F, hlt]
      · rw [Set.indicator_of_notMem hsmem]
        by_cases hst : s ∈ Set.Ioc t 0
        · simp only [Set.indicator_of_mem hst, F]
          have hnot : ¬(s < τ) := fun hlt ↦ hsmem ⟨hst.1, hlt.le⟩
          simp [hnot]
        · simp [Set.indicator_of_notMem hst]
    rw [hlhs, hswap, hrhs]

/-- Cauchy's repeated integration formula: for any continuous `f : ℝ → ℝ`,
`iteratedIntOp (k + 1) f t = ∫ τ in 0..t, ((t - τ) ^ k / k!) * f τ` for all `k : ℕ`, `t : ℝ`. -/
theorem iteratedIntOp_succ_eq_integral (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedIntOp (k + 1) f t =
        ∫ τ in (0 : ℝ)..t, ((t - τ) ^ k / (k.factorial : ℝ)) * f τ := by
  intro k
  induction k with
  | zero =>
    intro t
    simp
  | succ k ih =>
    intro t
    rw [iteratedIntOp_succ]
    have h1 : (∫ s in (0 : ℝ)..t, iteratedIntOp (k + 1) f s) =
        ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, ((s - τ) ^ k / (k.factorial : ℝ)) * f τ :=
      intervalIntegral.integral_congr fun s _ ↦ ih s
    let g : ℝ → ℝ → ℝ := fun s τ ↦ ((s - τ) ^ k / (k.factorial : ℝ)) * f τ
    have hg : Continuous g.uncurry :=
      (((continuous_fst.sub continuous_snd).pow k).div_const _).mul (hf.comp continuous_snd)
    rw [h1, intervalIntegral_integral_swap_triangle hg t]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change (∫ s in τ..t, ((s - τ) ^ k / (k.factorial : ℝ)) * f τ) =
      ((t - τ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * f τ
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ u ^ k) τ, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

end AnalyticIntegralHelpers

end Papers.arxiv_2209_05169
