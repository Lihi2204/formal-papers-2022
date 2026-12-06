module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fouad Maouche, "An hybrid
   deterministic-stochastic iterative procedure to solve the heat equation", arXiv:2210.02536 (v1),
   https://arxiv.org/abs/2210.02536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_02536.PreliminaryDecay

import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexample for Corollary 1 (Eq. (23)) Convergence Rate Exponent

This module provides a compiling counterexample on genuine Hilbert-space and probability carriers
demonstrating that the literal convergence rate $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-2p})$ with
$p > 1/2$ claimed in Corollary 1 (Eq. (23), `articlef.tex:628-632`) of Fouad Maouche, *An hybrid
deterministic-stochastic iterative procedure to solve the heat equation* (`arXiv:2210.02536v1`),
does not hold in general (neither almost surely nor in probability / almost completely, and for
**no** exponent $p' > 1/2$).

## Counterexample construction

Take the one-dimensional real Hilbert space $H = \mathbb{R}$, the identity operator
$A = \mathrm{Id}_{\mathbb{R}}$ (whose complexification has spectrum $\{1\}$, so
$\inf\{\mathrm{Re}(\lambda) : \lambda \in \sigma(A)\} = 1 > 0$), right-hand side $\mathrm{rhs} = 0$,
exact solution $X_{(ex)} = 0$, initial iterate $X_{(1)} = 0$, and i.i.d.\ symmetric Rademacher
noise $(\xi_{(k)})_{k \ge 1}$ taking values in $\{-1, +1\}$ with probability $1/2$ each (so
$\xi_{(k)}$ are independent and identically distributed with $\mathbb{E}[\xi_{(k)}] = 0$ and
$\|\xi_{(k)}\| = 1 < 2 = b$).

1. Lemma 1 (Eq. (7), `articlef.tex:354-364`) holds with $\gamma = 1$ and $p = 1 > 1/2$, since for
   $1 \le i \le k$, $\prod_{j=i+1}^k (1 - 1/j) = i / k \le (i + 1)/(k + 1) = ((i + 1)/(k + 1))^1$.
2. The Robbins–Monro recursion (Eq. (4), `articlef.tex:294-308`) gives
   $X_{(k+1)} = \frac{1}{k} \sum_{i=1}^k \xi_{(i)}$ for every $k \ge 1$.
3. At every odd step $k = 2m + 1$, the sum $\sum_{i=1}^{2m+1} \xi_{(i)}(\omega)$ is a sum of
   $2m + 1$ odd integers in $\{-1, +1\}$ and is therefore odd, hence nonzero, so
   $|X_{(2m+2)}(\omega) - X_{(ex)}| \ge \frac{1}{2m + 1}$ for **every** $\omega \in \Omega$.
4. Consequently, for **every** $p' > 1/2$,
   $|X_{(2m+2)}(\omega) - X_{(ex)}| / (2m + 1)^{-2p'} \ge (2m + 1)^{2p' - 1} \to +\infty$,
   refuting $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-2p'})$ for **all** $p' > 1/2$ everywhere on $\Omega$
   and causing $\sum_{k=1}^\infty \mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > A_0 k^{-2p'}) = +\infty$
   for every $p' > 1/2$ and every $A_0 > 0$.

## Main declarations

- `Papers.arxiv_2210_02536.robbinsMonroSeq_id_real_eq_average`: exact sample-mean formula
  $X_{(k+1)} = k^{-1} \sum_{i=1}^k \xi_{(i)}$ when $A = \mathrm{Id}_{\mathbb{R}}$,
  $\mathrm{rhs} = 0$, and $X_{(1)} = 0$.
- `Papers.arxiv_2210_02536.abs_sum_rademacher_odd_ge_one`: deterministic lower bound
  $1 \le |\sum_{i=1}^{2m+1} \varepsilon_i|$ for every odd-length tuple
  $\varepsilon_i \in \{-1, +1\}$.
- `Papers.arxiv_2210_02536.corollaryOne_vcon_literal_rate_counterexample`: full genuine-carrier
  counterexample satisfying all standing and local hypotheses of Theorem 1 and Corollary 1
  (including identical distribution `IdentDistrib`) while refuting
  $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-2p'})$ and tail summability for **every** $p' > 1/2$.

## Source correspondence

Corresponds to `articlef.tex` (`arXiv:2210.02536v1`), Corollary 1
(Eq. (23), `articlef.tex:628-632`, and proof `articlef.tex:655-660`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2210_02536

section CorollaryOneCounterexample

/-- For $A = \mathrm{Id}_{\mathbb{R}}$, $\mathrm{rhs} = 0$, and $X_{(1)} = 0$, the Robbins–Monro
recursion (Eq. (4), `articlef.tex:294-308`) simplifies for every $k \ge 1$ to the empirical mean
$X_{(k+1)} = \frac{1}{k} \sum_{i=1}^k \xi_{(i)}$. -/
theorem robbinsMonroSeq_id_real_eq_average (ξ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    robbinsMonroSeq (ContinuousLinearMap.id ℝ ℝ) 0 0 ξ (k + 1) =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, ξ i := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [robbinsMonroSeq_succ_of_one_le]
  | succ k hk ih =>
    rw [robbinsMonroSeq_succ_of_one_le _ _ _ _ (by omega), ih]
    simp only [ContinuousLinearMap.id_apply, sub_zero, smul_eq_mul]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk_ne, hk1_ne]
    ring

/-- The sum of $2m + 1$ signs in $\{-1, +1\}$ is an odd integer and therefore has absolute value
at least $1$. -/
theorem abs_sum_rademacher_odd_ge_one (m : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i ∈ Finset.Icc 1 (2 * m + 1), ε i = 1 ∨ ε i = -1) :
    (1 : ℝ) ≤ |∑ i ∈ Finset.Icc 1 (2 * m + 1), ε i| := by
  have hparity : ∀ k : ℕ, ∀ f : ℕ → ℝ,
      (∀ i ∈ Finset.Icc 1 k, f i = 1 ∨ f i = -1) →
      ∃ z : ℤ, ∑ i ∈ Finset.Icc 1 k, f i = (z : ℝ) ∧ (z ≡ (k : ℤ) [ZMOD 2]) := by
    intro k f hf
    induction k with
    | zero =>
      refine ⟨0, ?_, rfl⟩
      simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      obtain ⟨z, hz_eq, hz_mod⟩ := ih fun i hi ↦ hf i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩)
      rcases hf (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩) with h1 | hm1
      · refine ⟨z + 1, ?_, ?_⟩
        · rw [hIcc, Finset.sum_insert hnotmem, h1, hz_eq, Int.cast_add, Int.cast_one, add_comm]
        · push_cast
          exact hz_mod.add rfl
      · refine ⟨z - 1, ?_, ?_⟩
        · rw [hIcc, Finset.sum_insert hnotmem, hm1, hz_eq, Int.cast_sub, Int.cast_one]
          ring
        · rw [Int.ModEq] at hz_mod ⊢
          push_cast
          omega
  obtain ⟨S_int, hsum_cast, hmod⟩ := hparity (2 * m + 1) ε hε
  have hne_zero : S_int ≠ 0 := by
    intro h0
    rw [h0, Int.ModEq] at hmod
    omega
  have habs_int : (1 : ℤ) ≤ |S_int| := Int.one_le_abs hne_zero
  rw [hsum_cast, ← Int.cast_abs]
  exact_mod_cast habs_int

/-- **Counterexample to Corollary 1 (Eq. (23), `articlef.tex:628-632`):** On $H = \mathbb{R}$ with
$A = \mathrm{Id}_{\mathbb{R}}$, $\mathrm{rhs} = 0$, $X_{(ex)} = 0$, $X_{(1)} = 0$, and i.i.d.\
symmetric Rademacher noise $(\xi_{(k)})_{k \ge 1}$ on $\Omega = \mathbb{N} \to \mathrm{Bool}$
with product Rademacher measure $P$:
1. All standing and local hypotheses of Theorem 1 and Corollary 1 hold: $\mathrm{Re}(z) \ge 1 > 0$
   on $\sigma_{\mathbb{C}}(A_{\mathbb{C}})$, Lemma 1 (Eq. (7), `articlef.tex:354-364`) holds with
   $\gamma = 1$ and $p = 1 > 1/2$, $(\xi_{(k)})$ are mutually independent (`iIndepFun`) and
   identically distributed (`IdentDistrib`), centered, with $\|\xi_{(k)}\| = 1 < 2$, and
   $X_{(1)} = 0$.
2. Yet for **every** $\omega$ and every $m \ge 0$ ($k = 2m + 1$),
   $\|X_{(2m+2)}(\omega) - X_{(ex)}\| \ge (2m + 1)^{-1}$, so for **every** $p' > 1/2$ and
   **every** $\omega \in \Omega$, $\neg \bigl(\|X_{(k+1)}(\omega) - X_{(ex)}\| = O(k^{-2p'})\bigr)$,
   and for **every** $p' > 1/2$ and **every** $A_0 > 0$,
   $\sum_{k=1}^\infty \mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > A_0 k^{-2p'}) = +\infty$. -/
theorem corollaryOne_vcon_literal_rate_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (A : ℝ →L[ℝ] ℝ) (rhs xEx x₁ : ℝ) (ξ : ℕ → Ω → ℝ) (γ p b : ℝ),
      IsProbabilityMeasure P ∧
      (∀ z ∈ spectrum ℂ A.complexify, (1 : ℝ) ≤ z.re) ∧
      A xEx = rhs ∧
      0 < γ ∧ 1 / 2 < p ∧
      (∀ i k : ℕ, 1 ≤ i → i ≤ k →
        ‖eulerProd A i k‖ ≤ γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) ∧
      iIndepFun ξ P ∧
      (∀ k : ℕ, IdentDistrib (ξ k) (ξ 0) P P) ∧
      (∀ k : ℕ, AEStronglyMeasurable (ξ k) P) ∧
      (∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0) ∧
      0 < b ∧ (∀ k : ℕ, ∀ ω : Ω, ‖ξ k ω‖ < b) ∧
      (∀ ω : Ω, ∀ m : ℕ,
        ((2 * m + 1 : ℕ) : ℝ)⁻¹ ≤
          ‖robbinsMonroSeq A rhs x₁ (fun j ↦ ξ j ω) (2 * m + 2) - xEx‖) ∧
      (∀ p' : ℝ, 1 / 2 < p' → ∀ ω : Ω, ¬Asymptotics.IsBigO atTop
        (fun k : ℕ ↦ robbinsMonroSeq A rhs x₁ (fun j ↦ ξ j ω) (k + 1) - xEx)
        (fun k : ℕ ↦ (k : ℝ) ^ (-2 * p'))) ∧
      (∀ p' : ℝ, 1 / 2 < p' → ∀ A₀ : ℝ, 0 < A₀ →
        ¬Summable fun k : ℕ ↦
          P.real {ω | A₀ * (k : ℝ) ^ (-2 * p') <
            ‖robbinsMonroSeq A rhs x₁ (fun j ↦ ξ j ω) (k + 1) - xEx‖}) := by
  let Ω := ℕ → Bool
  let μBool : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμBool_prob : IsProbabilityMeasure μBool := by
    refine ⟨?_⟩
    simp [μBool, ENNReal.inv_two_add_inv_two]
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μBool)
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ if ω k then (1 : ℝ) else (-1 : ℝ)
  have hspec : ∀ z ∈ spectrum ℂ A.complexify, (1 : ℝ) ≤ z.re := by
    intro z hz
    rw [ContinuousLinearMap.complexify_id, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one] at hz
    by_cases hz1 : z = 1
    · simp [hz1]
    · exfalso
      apply hz
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      let u : (TauCeti.Complexification ℝ →L[ℂ] TauCeti.Complexification ℝ)ˣ :=
        { val := (z - 1) • 1
          inv := (z - 1)⁻¹ • 1
          val_inv := ContinuousLinearMap.ext fun v ↦ by simp [smul_smul, hne]
          inv_val := ContinuousLinearMap.ext fun v ↦ by simp [smul_smul, hne] }
      have hunit : IsUnit ((z - 1) • (1 : TauCeti.Complexification ℝ →L[ℂ]
          TauCeti.Complexification ℝ)) := ⟨u, rfl⟩
      rwa [sub_smul, one_smul] at hunit
  have h_euler1 : ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖eulerProd A i k‖ ≤ (1 : ℝ) * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ (1 : ℝ) := by
    intro i k hi hik
    have h_telescope : ∏ j ∈ Finset.Ioc i k, (1 - (j : ℝ)⁻¹) = (i : ℝ) / (k : ℝ) := by
      induction k, hik using Nat.le_induction with
      | base =>
        have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [div_self hi_ne]
      | succ k hik ih =>
        rw [Finset.prod_Ioc_succ_top hik, ih]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hk_ne, hk1_ne]
        ring
    have hprod_id : eulerProd A i k =
        (∏ j ∈ Finset.Ioc i k, (1 - (j : ℝ)⁻¹)) • ContinuousLinearMap.id ℝ ℝ :=
      eulerProd_id_eq_prod_smul ℝ i k hik
    rw [hprod_id, norm_smul, ContinuousLinearMap.norm_id, mul_one, h_telescope,
      Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_one]
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hk_pos hk1_pos]
    have hik_real : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
    nlinarith
  have h_indep : iIndepFun ξ P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μBool)
      (X := fun _ b ↦ if b then (1 : ℝ) else (-1 : ℝ)) (fun _ ↦ measurable_of_countable _)
  have h_meas : ∀ k : ℕ, AEStronglyMeasurable (ξ k) P := fun k ↦
    ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ))).comp
      (measurable_pi_apply k)).aestronglyMeasurable
  have h_eval (k : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω k) P μBool :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μBool) k
  have h_ident : ∀ k : ℕ, IdentDistrib (ξ k) (ξ 0) P P := by
    intro k
    let φ : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else (-1 : ℝ)
    have hφ : Measurable φ := measurable_of_countable φ
    have h_law (j : ℕ) : HasLaw (ξ j) (μBool.map φ) P :=
      { aemeasurable := (h_meas j).aemeasurable
        map_eq := by
          have hcomp : ξ j = φ ∘ fun ω : Ω ↦ ω j := rfl
          rw [hcomp, ← Measure.map_map hφ (h_eval j).measurable, (h_eval j).map_eq] }
    exact (h_law k).identDistrib (h_law 0)
  have h_mean : ∀ k : ℕ, ∫ ω, ξ k ω ∂P = 0 := by
    intro k
    have h_meas_f : AEStronglyMeasurable
        (fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ)) μBool :=
      (measurable_of_countable _).aestronglyMeasurable
    have h_int : ∫ ω, ξ k ω ∂P = ∫ b : Bool, (if b then (1 : ℝ) else (-1 : ℝ)) ∂μBool := by
      rw [← (h_eval k).map_eq]
      exact (integral_map (h_eval k).measurable.aemeasurable
        ((h_eval k).map_eq.symm ▸ h_meas_f)).symm
    have h_fin : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ)) μBool :=
      Integrable.of_finite
    rw [h_int, integral_fintype h_fin]
    have ht : μBool.real {true} = 1 / 2 := by
      simp [μBool, Measure.real]
    have hf : μBool.real {false} = 1 / 2 := by
      simp [μBool, Measure.real]
    simp [ht, hf]
  have h_strict_bound : ∀ k : ℕ, ∀ ω : Ω, ‖ξ k ω‖ < (2 : ℝ) := by
    intro k ω
    dsimp [ξ]
    split_ifs <;> norm_num
  have h_odd_lb : ∀ ω : Ω, ∀ m : ℕ,
      ((2 * m + 1 : ℕ) : ℝ)⁻¹ ≤
        ‖robbinsMonroSeq A 0 0 (fun j ↦ ξ j ω) (2 * m + 2) - 0‖ := by
    intro ω m
    rw [sub_zero, robbinsMonroSeq_id_real_eq_average (fun j ↦ ξ j ω) (by omega),
      Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have h_abs := abs_sum_rademacher_odd_ge_one m (fun j ↦ ξ j ω) fun i _ ↦ by
      dsimp [ξ]
      split_ifs with hb
      · exact Or.inl rfl
      · exact Or.inr rfl
    nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ))]
  have h_not_bigo : ∀ p' : ℝ, 1 / 2 < p' → ∀ ω : Ω, ¬Asymptotics.IsBigO atTop
      (fun k : ℕ ↦ robbinsMonroSeq A 0 0 (fun j ↦ ξ j ω) (k + 1) - 0)
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 * p')) := by
    intro p' hp' ω hO
    rw [Asymptotics.isBigO_iff] at hO
    rcases hO with ⟨C₀, hC₀⟩
    rcases eventually_atTop.mp hC₀ with ⟨N, hN⟩
    have hexp_pos : 0 < 2 * p' - 1 := by linarith
    have h_tendsto : Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p' - 1))
        atTop atTop :=
      (tendsto_rpow_atTop hexp_pos).comp
        (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩))
    have h_ev := h_tendsto.eventually (Filter.eventually_gt_atTop |C₀|)
    rcases eventually_atTop.mp h_ev with ⟨M₁, hM₁⟩
    let m : ℕ := max N M₁
    have hk_ge : N ≤ 2 * m + 1 := by
      have : N ≤ m := le_max_left _ _
      omega
    have h_bound_m := hN (2 * m + 1) hk_ge
    have h_lb := h_odd_lb ω m
    have hk_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at h_bound_m
    have h_inv_le : ((2 * m + 1 : ℕ) : ℝ)⁻¹ ≤
        C₀ * ((2 * m + 1 : ℕ) : ℝ) ^ (-2 * p') := h_lb.trans h_bound_m
    have h_mul : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p' - 1) ≤ C₀ := by
      have h1 := mul_le_mul_of_nonneg_left h_inv_le
        (Real.rpow_nonneg hk_pos.le (2 * p'))
      have h_lhs : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p') * ((2 * m + 1 : ℕ) : ℝ)⁻¹ =
          ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p' - 1) := by
        rw [← Real.rpow_neg_one ((2 * m + 1 : ℕ) : ℝ), ← Real.rpow_add hk_pos, sub_eq_add_neg]
      have h_rhs : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p') *
          (C₀ * ((2 * m + 1 : ℕ) : ℝ) ^ (-2 * p')) = C₀ := by
        calc
          ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p') * (C₀ * ((2 * m + 1 : ℕ) : ℝ) ^ (-2 * p'))
            = C₀ * (((2 * m + 1 : ℕ) : ℝ) ^ (2 * p') *
                ((2 * m + 1 : ℕ) : ℝ) ^ (-2 * p')) := by ring
          _ = C₀ * ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p' + -2 * p') := by
                rw [← Real.rpow_add hk_pos]
          _ = C₀ := by simp
      linarith
    have hm_gt : |C₀| < ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p' - 1) :=
      hM₁ m (le_max_right N M₁)
    linarith [le_abs_self C₀]
  have h_not_summ : ∀ p' : ℝ, 1 / 2 < p' → ∀ A₀ : ℝ, 0 < A₀ →
      ¬Summable fun k : ℕ ↦
        P.real {ω | A₀ * (k : ℝ) ^ (-2 * p') <
          ‖robbinsMonroSeq A 0 0 (fun j ↦ ξ j ω) (k + 1) - 0‖} := by
    intro p' hp' A₀ hA₀ h_summ
    have h_lim := h_summ.tendsto_atTop_zero
    have hexp_pos : 0 < 2 * p' - 1 := by linarith
    have h_tendsto : Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ (2 * p' - 1))
        atTop atTop :=
      (tendsto_rpow_atTop hexp_pos).comp
        (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩))
    have h_ev1 := h_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h_ev2 := h_tendsto.eventually (Filter.eventually_gt_atTop A₀)
    rcases eventually_atTop.mp (h_ev1.and h_ev2) with ⟨N, hN⟩
    have hk_ge : N ≤ 2 * N + 1 := by omega
    have hk_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    have hA₀_lt : A₀ < ((2 * N + 1 : ℕ) : ℝ) ^ (2 * p' - 1) := (hN N le_rfl).2
    have h_lt_all : ∀ ω : Ω,
        A₀ * ((2 * N + 1 : ℕ) : ℝ) ^ (-2 * p') <
          ‖robbinsMonroSeq A 0 0 (fun j ↦ ξ j ω) (2 * N + 2) - 0‖ := by
      intro ω
      have h_lb := h_odd_lb ω N
      have h_step : A₀ * ((2 * N + 1 : ℕ) : ℝ) ^ (-2 * p') <
          ((2 * N + 1 : ℕ) : ℝ)⁻¹ := by
        have hrpow_pos : 0 < ((2 * N + 1 : ℕ) : ℝ) ^ (2 * p') :=
          Real.rpow_pos_of_pos hk_pos _
        have h1 := mul_lt_mul_of_pos_right hA₀_lt (inv_pos.mpr hrpow_pos)
        have h_lhs : A₀ * (((2 * N + 1 : ℕ) : ℝ) ^ (2 * p'))⁻¹ =
            A₀ * ((2 * N + 1 : ℕ) : ℝ) ^ (-2 * p') := by
          rw [← Real.rpow_neg hk_pos.le]
          ring_nf
        have h_rhs : ((2 * N + 1 : ℕ) : ℝ) ^ (2 * p' - 1) *
            (((2 * N + 1 : ℕ) : ℝ) ^ (2 * p'))⁻¹ = ((2 * N + 1 : ℕ) : ℝ)⁻¹ := by
          rw [← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos,
            show 2 * p' - 1 + -(2 * p') = -1 by ring, Real.rpow_neg_one]
        linarith
      exact h_step.trans_le h_lb
    have h_univ :
        {ω : Ω | A₀ * ((2 * N + 1 : ℕ) : ℝ) ^ (-2 * p') <
          ‖robbinsMonroSeq A 0 0 (fun j ↦ ξ j ω) (2 * N + 2) - 0‖} = Set.univ := by
      ext ω
      exact ⟨fun _ ↦ trivial, fun _ ↦ h_lt_all ω⟩
    have h_prob1 :
        P.real {ω | A₀ * ((2 * N + 1 : ℕ) : ℝ) ^ (-2 * p') <
          ‖robbinsMonroSeq A 0 0 (fun j ↦ ξ j ω) (2 * N + 2) - 0‖} = 1 := by
      rw [h_univ, probReal_univ]
    have h_small := (hN (2 * N + 1) hk_ge).1
    rw [show (2 * N + 1) + 1 = 2 * N + 2 by omega] at h_small
    rw [h_prob1] at h_small
    norm_num at h_small
  exact ⟨Ω, inferInstance, P, A, 0, 0, 0, ξ, 1, 1, 2,
    inferInstance, hspec, rfl, zero_lt_one, by norm_num, h_euler1,
    h_indep, h_ident, h_meas, h_mean, by norm_num, h_strict_bound,
    h_odd_lb, h_not_bigo, h_not_summ⟩

end CorollaryOneCounterexample

end Papers.arxiv_2210_02536
