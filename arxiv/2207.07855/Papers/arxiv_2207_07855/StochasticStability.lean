module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Fradkov, "Dynamics and Stability under Iterated Sanctions and
   Counter-sanctions", arXiv:2207.07855 (2022-07-16), https://arxiv.org/abs/2207.07855.
   Copyright (c) 2022 Alexander Fradkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2207_07855.Stochastic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Mean-Square Recurrence, Stability Dichotomy, and Boundary Analysis

Formalization of Section 3 of Alexander Fradkov, *Dynamics and Stability under Iterated Sanctions
and Counter-sanctions*, `arXiv:2207.07855` (`main.tex`,
lines 192–221): two-step second-moment recurrence (Eq. (8)), mean-square asymptotic stability
($\bar q < 1$), mean-square divergence ($\bar q > 1$), and boundary behavior ($\bar q = 1$).

## Main declarations

- **Single-step factorization and two-step moment recurrence (Eq. (8))**:
  - `Papers.arxiv_2207_07855.integral_sq_add_mul_add_eq_averagedGain`,
    `Papers.arxiv_2207_07855.memLp_two_of_isStochasticIncrementSystem`,
    `Papers.arxiv_2207_07855.integral_sq_twoStep_of_isStochasticIncrementSystem`,
    `Papers.arxiv_2207_07855.integral_sq_two_mul_add_one`,
    `Papers.arxiv_2207_07855.integral_sq_two_mul_add_two`.
- **Mean-square stability dichotomy and boundary $\bar q = 1$**:
  - `Papers.arxiv_2207_07855.meanSquare_stability_of_averagedGain_lt_one`,
    `Papers.arxiv_2207_07855.meanSquare_divergence_of_one_lt_averagedGain`,
    `Papers.arxiv_2207_07855.meanSquare_stability_iff`,
    `Papers.arxiv_2207_07855.meanSquare_periodic_two_of_averagedGain_eq_one`,
    `Papers.arxiv_2207_07855.meanSquare_lyapunovStable_of_averagedGain_eq_one`,
    `Papers.arxiv_2207_07855.volume_averagedGain_eq_one_curve`,
    `Papers.arxiv_2207_07855.volume_averagedGain_eq_one`.
-/

public section

namespace Papers.arxiv_2207_07855

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section MomentRecurrence

private lemma indepFun_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ X ω * Y ω) 2 μ := by
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) μ :=
    (hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
      hX.integrable_sq hY.integrable_sq
  have heq : (fun ω ↦ (X * Y) ω ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := by
    ext ω; simp only [Pi.mul_apply]; ring
  change MemLp (X * Y) 2 μ
  rw [memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable), heq]
  exact hint_sq

private lemma indepFun_integral_sq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, (X ω * Y ω) ^ 2 ∂μ = (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, Y ω ^ 2 ∂μ := by
  have heq : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := by ext ω; ring
  have hind := hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [heq]
  exact hind.integral_fun_mul_eq_mul_integral
    hX.integrable_sq.aestronglyMeasurable hY.integrable_sq.aestronglyMeasurable

private lemma integral_const_add_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a σSq : ℝ} {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (hsq : ∫ ω, X ω ^ 2 ∂μ = σSq) :
    ∫ ω, (a + X ω) ^ 2 ∂μ = a ^ 2 + σSq := by
  have h1 : Integrable (fun _ : Ω ↦ a ^ 2) μ := integrable_const (a ^ 2)
  have h2 : Integrable (fun ω ↦ 2 * a * X ω) μ := (hX.integrable one_le_two).const_mul (2 * a)
  have h12 : Integrable (fun ω ↦ a ^ 2 + 2 * a * X ω) μ := h1.add h2
  have h3 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have heq : (fun ω ↦ (a + X ω) ^ 2) = fun ω ↦ (a ^ 2 + 2 * a * X ω) + X ω ^ 2 := by
    ext ω; ring
  rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const, integral_const_mul,
    probReal_univ, smul_eq_mul, one_mul, hmean, mul_zero, add_zero, hsq]

/-- Single-step $L^2$ factorization: for independent zero-mean $L^2$ random errors
`X, Y` with second moments `σxSq, σySq`, `(α + X) * (β + Y)` lies in `L^2` and has second moment
equal to `averagedGain α β σxSq σySq`. -/
theorem integral_sq_add_mul_add_eq_averagedGain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α β σxSq σySq : ℝ} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hmeanX : ∫ ω, X ω ∂μ = 0) (hmeanY : ∫ ω, Y ω ∂μ = 0)
    (hsqX : ∫ ω, X ω ^ 2 ∂μ = σxSq) (hsqY : ∫ ω, Y ω ^ 2 ∂μ = σySq) :
    MemLp (fun ω ↦ (α + X ω) * (β + Y ω)) 2 μ ∧
    ∫ ω, ((α + X ω) * (β + Y ω)) ^ 2 ∂μ = averagedGain α β σxSq σySq := by
  have hαX : MemLp (fun ω ↦ α + X ω) 2 μ := (memLp_const α).add hX
  have hβY : MemLp (fun ω ↦ β + Y ω) 2 μ := (memLp_const β).add hY
  have hind : IndepFun (fun ω ↦ α + X ω) (fun ω ↦ β + Y ω) μ :=
    hXY.comp (measurable_const.add measurable_id) (measurable_const.add measurable_id)
  refine ⟨indepFun_memLp_two_mul hind hαX hβY, ?_⟩
  rw [indepFun_integral_sq_mul hind hαX hβY, integral_const_add_sq hX hmeanX hsqX,
    integral_const_add_sq hY hmeanY hsqY, averagedGain_def]

private lemma iIndepFun_stochasticStateNoiseFamily_symm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η v₁ w₁) μ) :
    iIndepFun (stochasticStateNoiseFamily η ξ w₁ v₁) μ := by
  let e₁ : Option (Bool × ℕ) → Option (Bool × ℕ) := Option.map (Prod.map Bool.not id)
  let e₂ : (ℝ × ℝ) ⊕ ℝ → (ℝ × ℝ) ⊕ ℝ := Sum.map Prod.swap id
  have he₁_inv : Function.LeftInverse e₁ e₁ := by
    intro i; cases i with
    | none => rfl
    | some p => rcases p with ⟨b, k⟩; cases b <;> rfl
  have he₂_meas : Measurable e₂ := measurable_swap.sumMap measurable_id
  have hcomp : (fun i ↦ e₂ ∘ stochasticStateNoiseFamily ξ η v₁ w₁ (e₁ i)) =
      stochasticStateNoiseFamily η ξ w₁ v₁ := by
    ext i ω; cases i with
    | none => simp [e₁, e₂]
    | some p => rcases p with ⟨b, k⟩; cases b <;> simp [e₁, e₂]
  rw [← hcomp]
  exact (hindep.precomp he₁_inv.injective).comp (fun _ ↦ e₂) (fun _ ↦ he₂_meas)

private lemma measurable_stochasticStateNoiseFamily {Ω : Type*} [MeasurableSpace Ω]
    {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    (hv₁ : Measurable v₁) (hw₁ : Measurable w₁)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (i : Option (Bool × ℕ)) :
    Measurable (stochasticStateNoiseFamily ξ η v₁ w₁ i) := by
  cases i with
  | none =>
    have heq : stochasticStateNoiseFamily ξ η v₁ w₁ none =
        Sum.inl ∘ fun ω ↦ (v₁ ω, w₁ ω) := by ext ω; simp
    rw [heq]; exact (measurable_inl (β := ℝ)).comp (hv₁.prodMk hw₁)
  | some p =>
    rcases p with ⟨b, k⟩
    cases b
    · have heq : stochasticStateNoiseFamily ξ η v₁ w₁ (some (false, k)) =
          Sum.inr ∘ η (k + 1) := by ext ω; simp
      rw [heq]; exact (measurable_inr (α := ℝ × ℝ)).comp (hη (k + 1) (by omega))
    · have heq : stochasticStateNoiseFamily ξ η v₁ w₁ (some (true, k)) =
          Sum.inr ∘ ξ (k + 1) := by ext ω; simp
      rw [heq]; exact (measurable_inr (α := ℝ × ℝ)).comp (hξ (k + 1) (by omega))

private def initNoiseBlock (n : ℕ) : Set (Option (Bool × ℕ)) :=
  {i | i.elim True (fun p ↦ p.2 + 1 < n)}

private lemma initNoiseBlock_mono {m n : ℕ} (hmn : m ≤ n) :
    initNoiseBlock m ⊆ initNoiseBlock n := by
  intro i hi; cases i with
  | none => trivial
  | some p => exact lt_of_lt_of_le hi hmn

private lemma measurable_init_blockSigma {Ω : Type*} {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    {S : Set (Option (Bool × ℕ))} (h : none ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (stochasticStateNoiseFamily ξ η v₁ w₁) S] v₁ ∧
    Measurable[TauCeti.Probability.blockSigma (stochasticStateNoiseFamily ξ η v₁ w₁) S] w₁ := by
  have hm := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := stochasticStateNoiseFamily ξ η v₁ w₁) h
  have hc : Measurable (fun _ : ℝ ↦ (0 : ℝ)) := measurable_const
  have hv_eq : (Sum.elim Prod.fst fun _ : ℝ ↦ (0 : ℝ)) ∘
      stochasticStateNoiseFamily ξ η v₁ w₁ none = v₁ := by ext ω; simp
  have hw_eq : (Sum.elim Prod.snd fun _ : ℝ ↦ (0 : ℝ)) ∘
      stochasticStateNoiseFamily ξ η v₁ w₁ none = w₁ := by ext ω; simp
  refine ⟨?_, ?_⟩
  · convert (measurable_fst.sumElim hc).comp hm using 1
    exact hv_eq.symm
  · convert (measurable_snd.sumElim hc).comp hm using 1
    exact hw_eq.symm

private lemma measurable_xi_blockSigma {Ω : Type*} {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {S : Set (Option (Bool × ℕ))} (h : some (true, n - 1) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (stochasticStateNoiseFamily ξ η v₁ w₁) S]
      (ξ n) := by
  have hsub : n - 1 + 1 = n := by omega
  have heq : ξ n = Sum.elim (fun _ : ℝ × ℝ ↦ (0 : ℝ)) id ∘
      stochasticStateNoiseFamily ξ η v₁ w₁ (some (true, n - 1)) := by ext ω; simp [hsub]
  rw [heq]
  exact ((measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ)).sumElim measurable_id).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem h)

private lemma measurable_eta_blockSigma {Ω : Type*} {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {S : Set (Option (Bool × ℕ))} (h : some (false, n - 1) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (stochasticStateNoiseFamily ξ η v₁ w₁) S]
      (η n) := by
  have hsub : n - 1 + 1 = n := by omega
  have heq : η n = Sum.elim (fun _ : ℝ × ℝ ↦ (0 : ℝ)) id ∘
      stochasticStateNoiseFamily ξ η v₁ w₁ (some (false, n - 1)) := by ext ω; simp [hsub]
  rw [heq]
  exact ((measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ)).sumElim measurable_id).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem h)

private lemma measurable_blockSigma_of_isStochasticIncrementSystem {Ω : Type*}
    {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w) :
    ∀ k : ℕ,
      Measurable[TauCeti.Probability.blockSigma
        (stochasticStateNoiseFamily ξ η (v 1) (w 1)) (initNoiseBlock (k + 1))] (v (k + 1)) ∧
      Measurable[TauCeti.Probability.blockSigma
        (stochasticStateNoiseFamily ξ η (v 1) (w 1)) (initNoiseBlock (k + 1))] (w (k + 1)) := by
  intro k
  induction k with
  | zero => exact measurable_init_blockSigma trivial
  | succ k ih =>
    have hmono := TauCeti.Probability.blockSigma_mono
      (Z := stochasticStateNoiseFamily ξ η (v 1) (w 1))
      (initNoiseBlock_mono (m := k + 1) (n := k + 2) (by omega))
    have hv_eq : v (k + 2) = fun ω ↦ (α + ξ (k + 1) ω) * w (k + 1) ω :=
      funext fun ω ↦ h.v_step (by omega) ω
    have hw_eq : w (k + 2) = fun ω ↦ (β + η (k + 1) ω) * v (k + 1) ω :=
      funext fun ω ↦ h.w_step (by omega) ω
    have hξm := measurable_xi_blockSigma (ξ := ξ) (η := η) (v₁ := v 1) (w₁ := w 1)
      (n := k + 1) (by omega) (S := initNoiseBlock (k + 2)) (by simp [initNoiseBlock])
    have hηm := measurable_eta_blockSigma (ξ := ξ) (η := η) (v₁ := v 1) (w₁ := w 1)
      (n := k + 1) (by omega) (S := initNoiseBlock (k + 2)) (by simp [initNoiseBlock])
    rw [hv_eq, hw_eq]
    exact ⟨(hξm.const_add α).mul (ih.2.mono hmono le_rfl),
      (hηm.const_add β).mul (ih.1.mono hmono le_rfl)⟩

private lemma indepFun_xi_w_of_isStochasticIncrementSystem {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    IndepFun (ξ n) (w n) μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdisj : Disjoint ({some (true, k)} : Set (Option (Bool × ℕ))) (initNoiseBlock (k + 1)) := by
    rw [Set.disjoint_singleton_left]; simp [initNoiseBlock]
  have hξm := measurable_xi_blockSigma (ξ := ξ) (η := η) (v₁ := v 1) (w₁ := w 1)
    hn (S := {some (true, k)}) (by simp)
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hindep.precomp Subtype.val_injective)
    (fun i _ ↦ measurable_stochasticStateNoiseFamily hv₁ hw₁ hξ hη i)
    hdisj hξm (measurable_blockSigma_of_isStochasticIncrementSystem h k).2

private lemma indepFun_stepFactor_v_pred {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ)
    {n : ℕ} (hn : 2 ≤ n) :
    IndepFun (fun ω ↦ (α + ξ n ω) * (β + η (n - 1) ω)) (v (n - 1)) μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  let S : Set (Option (Bool × ℕ)) := {some (true, k + 1), some (false, k)}
  have hdisj : Disjoint S (initNoiseBlock (k + 1)) := by
    rw [Set.disjoint_left]
    intro i hiS hiB
    rcases hiS with rfl | rfl <;> exact absurd hiB (by simp [initNoiseBlock])
  have hξm := measurable_xi_blockSigma (ξ := ξ) (η := η) (v₁ := v 1) (w₁ := w 1)
    (n := k + 2) (by omega) (S := S) (by simp [S])
  have hηm := measurable_eta_blockSigma (ξ := ξ) (η := η) (v₁ := v 1) (w₁ := w 1)
    (n := k + 1) (by omega) (S := S) (by simp [S])
  have hmU : Measurable[TauCeti.Probability.blockSigma
      (stochasticStateNoiseFamily ξ η (v 1) (w 1)) S]
      (fun ω ↦ (α + ξ (k + 2) ω) * (β + η (k + 2 - 1) ω)) := by
    rw [hsub1]; exact (hξm.const_add α).mul (hηm.const_add β)
  have hmV := (measurable_blockSigma_of_isStochasticIncrementSystem h k).1
  rw [hsub1]
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hindep.precomp Subtype.val_injective)
    (fun i _ ↦ measurable_stochasticStateNoiseFamily hv₁ hw₁ hξ hη i)
    hdisj hmU (by simpa only [Nat.add_comm 1 k] using hmV)

private lemma indepFun_xi_eta_pred {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η v₁ w₁) μ)
    {n : ℕ} (hn : 2 ≤ n) :
    IndepFun (ξ n) (η (n - 1)) μ := by
  have hne : (some (true, n - 1) : Option (Bool × ℕ)) ≠ some (false, n - 2) := by simp
  have hφ : Measurable (Sum.elim (fun _ : ℝ × ℝ ↦ (0 : ℝ)) id) :=
    measurable_const.sumElim measurable_id
  have hsub1 : n - 1 + 1 = n := by omega
  have hsub2 : n - 2 + 1 = n - 1 := by omega
  have heq1 : ξ n = Sum.elim (fun _ : ℝ × ℝ ↦ (0 : ℝ)) id ∘
      stochasticStateNoiseFamily ξ η v₁ w₁ (some (true, n - 1)) := by ext ω; simp [hsub1]
  have heq2 : η (n - 1) = Sum.elim (fun _ : ℝ × ℝ ↦ (0 : ℝ)) id ∘
      stochasticStateNoiseFamily ξ η v₁ w₁ (some (false, n - 2)) := by ext ω; simp [hsub2]
  rw [heq1, heq2]
  exact (hindep.indepFun hne).comp hφ hφ

/-- Square-integrability of every state `(v n, w n)` (`n ≥ 1`) solving
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem` from $L^2$ initial data and independent
$L^2$ errors. -/
theorem memLp_two_of_isStochasticIncrementSystem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    MemLp (v n) 2 μ ∧ MemLp (w n) 2 μ := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact ⟨hv₁_mem, hw₁_mem⟩
  | succ k ih =>
    have hv_eq : v (k + 2) = fun ω ↦ (α + ξ (k + 1) ω) * w (k + 1) ω :=
      funext fun ω ↦ h.v_step (by omega) ω
    have hw_eq : w (k + 2) = fun ω ↦ (β + η (k + 1) ω) * v (k + 1) ω :=
      funext fun ω ↦ h.w_step (by omega) ω
    have hind_vw : IndepFun (fun ω ↦ α + ξ (k + 1) ω) (w (k + 1)) μ :=
      (indepFun_xi_w_of_isStochasticIncrementSystem h hv₁ hw₁ hξ hη hindep
        (n := k + 1) (by omega)).comp (measurable_id.const_add α) measurable_id
    have hind_wv : IndepFun (fun ω ↦ β + η (k + 1) ω) (v (k + 1)) μ :=
      (indepFun_xi_w_of_isStochasticIncrementSystem h.symm hw₁ hv₁ hη hξ
        (iIndepFun_stochasticStateNoiseFamily_symm hindep)
        (n := k + 1) (by omega)).comp (measurable_id.const_add β) measurable_id
    rw [hv_eq, hw_eq]
    exact ⟨indepFun_memLp_two_mul hind_vw ((memLp_const α).add (hξ_mem (k + 1) (by omega))) ih.2,
      indepFun_memLp_two_mul hind_wv ((memLp_const β).add (hη_mem (k + 1) (by omega))) ih.1⟩

/-- Two-step mean-square recurrence: for every `n ≥ 2`,
`∫ v (n + 1) ^ 2 = averagedGain α β σxSq σySq * ∫ v (n - 1) ^ 2` and symmetrically for `w`. -/
theorem integral_sq_twoStep_of_isStochasticIncrementSystem {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β σxSq σySq : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, v (n + 1) ω ^ 2 ∂μ = averagedGain α β σxSq σySq * ∫ ω, v (n - 1) ω ^ 2 ∂μ ∧
    ∫ ω, w (n + 1) ω ^ 2 ∂μ = averagedGain α β σxSq σySq * ∫ ω, w (n - 1) ω ^ 2 ∂μ := by
  have hhalf : ∀ {α' β' σx' σy' : ℝ} {ξ' η' v' w' : ℕ → Ω → ℝ},
      IsStochasticIncrementSystem α' β' ξ' η' v' w' → Measurable (v' 1) → Measurable (w' 1) →
      MemLp (v' 1) 2 μ → MemLp (w' 1) 2 μ →
      (∀ m ≥ 1, Measurable (ξ' m)) → (∀ m ≥ 1, Measurable (η' m)) →
      (∀ m ≥ 1, MemLp (ξ' m) 2 μ) → (∀ m ≥ 1, MemLp (η' m) 2 μ) →
      (∀ m ≥ 1, ∫ ω, ξ' m ω ∂μ = 0) → (∀ m ≥ 1, ∫ ω, η' m ω ∂μ = 0) →
      (∀ m ≥ 1, ∫ ω, ξ' m ω ^ 2 ∂μ = σx') → (∀ m ≥ 1, ∫ ω, η' m ω ^ 2 ∂μ = σy') →
      iIndepFun (stochasticStateNoiseFamily ξ' η' (v' 1) (w' 1)) μ →
      ∫ ω, v' (n + 1) ω ^ 2 ∂μ = averagedGain α' β' σx' σy' * ∫ ω, v' (n - 1) ω ^ 2 ∂μ := by
    intro α' β' σx' σy' ξ' η' v' w' h' hv' hw' hv'm hw'm hξ' hη' hξ'm hη'm hξ'0 hη'0 hξ'2 hη'2 hi'
    have hprob : IsProbabilityMeasure μ := hi'.isProbabilityMeasure
    have hstep : ∀ ω, v' (n + 1) ω = ((α' + ξ' n ω) * (β' + η' (n - 1) ω)) * v' (n - 1) ω :=
      fun ω ↦ (isStochasticIncrementSystem_twoStep h' hn ω).1
    have hfac := integral_sq_add_mul_add_eq_averagedGain (α := α') (β := β')
      (indepFun_xi_eta_pred hi' hn) (hξ'm n (by omega)) (hη'm (n - 1) (by omega))
      (hξ'0 n (by omega)) (hη'0 (n - 1) (by omega)) (hξ'2 n (by omega)) (hη'2 (n - 1) (by omega))
    have hv_mem := (memLp_two_of_isStochasticIncrementSystem h' hv' hw' hv'm hw'm
      hξ' hη' hξ'm hη'm hi' (n := n - 1) (by omega)).1
    simp_rw [hstep]
    rw [indepFun_integral_sq_mul (indepFun_stepFactor_v_pred h' hv' hw' hξ' hη' hi' hn)
      hfac.1 hv_mem, hfac.2]
  exact ⟨hhalf h hv₁ hw₁ hv₁_mem hw₁_mem hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep,
    by simpa only [averagedGain_symm] using
      hhalf h.symm hw₁ hv₁ hw₁_mem hv₁_mem hη hξ hη_mem hξ_mem hη_mean hξ_mean hη_sq hξ_sq
        (iIndepFun_stochasticStateNoiseFamily_symm hindep)⟩

/-- Explicit odd-index mean-square power formula for
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem integral_sq_two_mul_add_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β σxSq σySq : ℝ} {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ) (k : ℕ) :
    ∫ ω, v (2 * k + 1) ω ^ 2 ∂μ = averagedGain α β σxSq σySq ^ k * ∫ ω, v 1 ω ^ 2 ∂μ ∧
    ∫ ω, w (2 * k + 1) ω ^ 2 ∂μ = averagedGain α β σxSq σySq ^ k * ∫ ω, w 1 ω ^ 2 ∂μ := by
  induction k with
  | zero => simp only [mul_zero, zero_add, pow_zero, one_mul, and_self]
  | succ k ih =>
    have hstep := integral_sq_twoStep_of_isStochasticIncrementSystem h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep (n := 2 * k + 2) (by omega)
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have hadd : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by omega
    rw [hadd, hstep.1, hstep.2, hsub, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

/-- Explicit even-index mean-square power formula for
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem integral_sq_two_mul_add_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β σxSq σySq : ℝ} {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ) (k : ℕ) :
    ∫ ω, v (2 * k + 2) ω ^ 2 ∂μ =
      averagedGain α β σxSq σySq ^ k * (α ^ 2 + σxSq) * ∫ ω, w 1 ω ^ 2 ∂μ ∧
    ∫ ω, w (2 * k + 2) ω ^ 2 ∂μ =
      averagedGain α β σxSq σySq ^ k * (β ^ 2 + σySq) * ∫ ω, v 1 ω ^ 2 ∂μ := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hv2 : ∀ ω, v 2 ω = (α + ξ 1 ω) * w 1 ω := fun ω ↦ h.v_step le_rfl ω
  have hw2 : ∀ ω, w 2 ω = (β + η 1 ω) * v 1 ω := fun ω ↦ h.w_step le_rfl ω
  have hind_vw : IndepFun (fun ω ↦ α + ξ 1 ω) (w 1) μ :=
    (indepFun_xi_w_of_isStochasticIncrementSystem h hv₁ hw₁ hξ hη hindep
      (n := 1) le_rfl).comp (measurable_id.const_add α) measurable_id
  have hind_wv : IndepFun (fun ω ↦ β + η 1 ω) (v 1) μ :=
    (indepFun_xi_w_of_isStochasticIncrementSystem h.symm hw₁ hv₁ hη hξ
      (iIndepFun_stochasticStateNoiseFamily_symm hindep)
      (n := 1) le_rfl).comp (measurable_id.const_add β) measurable_id
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_zero, one_mul]
    refine ⟨?_, ?_⟩
    · simp_rw [hv2]
      rw [indepFun_integral_sq_mul hind_vw ((memLp_const α).add (hξ_mem 1 le_rfl)) hw₁_mem,
        integral_const_add_sq (hξ_mem 1 le_rfl) (hξ_mean 1 le_rfl) (hξ_sq 1 le_rfl)]
    · simp_rw [hw2]
      rw [indepFun_integral_sq_mul hind_wv ((memLp_const β).add (hη_mem 1 le_rfl)) hv₁_mem,
        integral_const_add_sq (hη_mem 1 le_rfl) (hη_mean 1 le_rfl) (hη_sq 1 le_rfl)]
  | succ k ih =>
    have hstep := integral_sq_twoStep_of_isStochasticIncrementSystem h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep (n := 2 * k + 3) (by omega)
    have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
    have hadd : 2 * (k + 1) + 2 = 2 * k + 3 + 1 := by omega
    rw [hadd, hstep.1, hstep.2, hsub, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

end MomentRecurrence

section StabilityAndBoundary

private lemma tendsto_atTop_of_odd_even_succ_stoch {α : Type*} {f : ℕ → α} {l : Filter α}
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l)
    (heven : Tendsto (fun k ↦ f (2 * k + 2)) atTop l) :
    Tendsto f atTop l := by
  rw [← tendsto_add_atTop_iff_nat 1, Filter.tendsto_iff_eventually]
  intro p hp
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hodd.eventually hp)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (heven.eventually hp)
  refine Filter.eventually_atTop.mpr ⟨2 * max K₁ K₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hk1 : K₁ ≤ k := by omega
    have heq : n + 1 = 2 * k + 1 := by omega
    rw [heq]; exact hK₁ k hk1
  · have hk2 : K₂ ≤ k := by omega
    have heq : n + 1 = 2 * k + 2 := by omega
    rw [heq]; exact hK₂ k hk2

/-- Mean-square stability: when `averagedGain α β σxSq σySq < 1`, every solution `(v, w)` with
$L^2$ initial conditions and independent zero-mean $L^2$ errors satisfies
`∫ v n ^ 2 → 0` and `∫ w n ^ 2 → 0`. -/
theorem meanSquare_stability_of_averagedGain_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β σxSq σySq : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (hq : averagedGain α β σxSq σySq < 1) (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ) :
    Tendsto (fun n ↦ ∫ ω, v n ω ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ ω, w n ω ^ 2 ∂μ) atTop (𝓝 0) := by
  have hσx : 0 ≤ σxSq := by rw [← hξ_sq 1 le_rfl]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hσy : 0 ≤ σySq := by rw [← hη_sq 1 le_rfl]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hpow : Tendsto (fun k : ℕ ↦ averagedGain α β σxSq σySq ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (averagedGain_nonneg α β hσx hσy) hq
  refine ⟨tendsto_atTop_of_odd_even_succ_stoch ?_ ?_,
      tendsto_atTop_of_odd_even_succ_stoch ?_ ?_⟩
  · have h1 := fun k ↦ (integral_sq_two_mul_add_one h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k).1
    simpa only [h1, zero_mul] using hpow.mul_const (∫ ω, v 1 ω ^ 2 ∂μ)
  · have h2 := fun k ↦ (integral_sq_two_mul_add_two h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k).1
    simpa only [h2, zero_mul] using (hpow.mul_const (α ^ 2 + σxSq)).mul_const (∫ ω, w 1 ω ^ 2 ∂μ)
  · have h1 := fun k ↦ (integral_sq_two_mul_add_one h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k).2
    simpa only [h1, zero_mul] using hpow.mul_const (∫ ω, w 1 ω ^ 2 ∂μ)
  · have h2 := fun k ↦ (integral_sq_two_mul_add_two h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k).2
    simpa only [h2, zero_mul] using (hpow.mul_const (β ^ 2 + σySq)).mul_const (∫ ω, v 1 ω ^ 2 ∂μ)

/-- Mean-square divergence: when `1 < averagedGain α β σxSq σySq` and
`0 < ∫ ω, v 1 ω ^ 2 ∂μ + ∫ ω, w 1 ω ^ 2 ∂μ`, both the total mean-square energy
`∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂μ` and `max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ)`
diverge to `+∞`. -/
theorem meanSquare_divergence_of_one_lt_averagedGain {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β σxSq σySq : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (hq : 1 < averagedGain α β σxSq σySq) (hinit : 0 < ∫ ω, v 1 ω ^ 2 ∂μ + ∫ ω, w 1 ω ^ 2 ∂μ)
    (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ) :
    Tendsto (fun n ↦ ∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂μ) atTop atTop ∧
    Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ)) atTop atTop := by
  have hσx : 0 ≤ σxSq := by rw [← hξ_sq 1 le_rfl]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hσy : 0 ≤ σySq := by rw [← hη_sq 1 le_rfl]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hαx_pos : 0 < α ^ 2 + σxSq := lt_of_le_of_ne (add_nonneg (sq_nonneg α) hσx) fun h0 ↦ by
    rw [averagedGain_def, ← h0, zero_mul] at hq; linarith
  have hβy_pos : 0 < β ^ 2 + σySq := lt_of_le_of_ne (add_nonneg (sq_nonneg β) hσy) fun h0 ↦ by
    rw [averagedGain_def, ← h0, mul_zero] at hq; linarith
  have hV_nn : 0 ≤ ∫ ω, v 1 ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hW_nn : 0 ≤ ∫ ω, w 1 ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hceven_pos :
      0 < (α ^ 2 + σxSq) * ∫ ω, w 1 ω ^ 2 ∂μ + (β ^ 2 + σySq) * ∫ ω, v 1 ω ^ 2 ∂μ := by
    rcases lt_or_eq_of_le hV_nn with hV | hV0
    · linarith [mul_nonneg hαx_pos.le hW_nn, mul_pos hβy_pos hV]
    · have hW : 0 < ∫ ω, w 1 ω ^ 2 ∂μ := by linarith
      linarith [mul_pos hαx_pos hW, mul_nonneg hβy_pos.le hV_nn]
  have hpow : Tendsto (fun k : ℕ ↦ averagedGain α β σxSq σySq ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hsum_int : ∀ n ≥ 1,
      ∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂μ = (∫ ω, v n ω ^ 2 ∂μ) + ∫ ω, w n ω ^ 2 ∂μ := fun n hn ↦
    let hm := memLp_two_of_isStochasticIncrementSystem h hv₁ hw₁ hv₁_mem hw₁_mem
      hξ hη hξ_mem hη_mem hindep hn
    integral_add hm.1.integrable_sq hm.2.integrable_sq
  have hsum_lim : Tendsto (fun n ↦ ∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂μ) atTop atTop := by
    refine tendsto_atTop_of_odd_even_succ_stoch ?_ ?_
    · have heq : (fun k ↦ ∫ ω, (v (2 * k + 1) ω ^ 2 + w (2 * k + 1) ω ^ 2) ∂μ) =
          fun k ↦ averagedGain α β σxSq σySq ^ k *
            ((∫ ω, v 1 ω ^ 2 ∂μ) + ∫ ω, w 1 ω ^ 2 ∂μ) := by
        ext k; have h1 := integral_sq_two_mul_add_one h hv₁ hw₁ hv₁_mem hw₁_mem
          hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k
        rw [hsum_int (2 * k + 1) (by omega), h1.1, h1.2]; ring
      rw [heq]; exact hpow.atTop_mul_const hinit
    · have heq : (fun k ↦ ∫ ω, (v (2 * k + 2) ω ^ 2 + w (2 * k + 2) ω ^ 2) ∂μ) =
          fun k ↦ averagedGain α β σxSq σySq ^ k *
            ((α ^ 2 + σxSq) * ∫ ω, w 1 ω ^ 2 ∂μ + (β ^ 2 + σySq) * ∫ ω, v 1 ω ^ 2 ∂μ) := by
        ext k; have h2 := integral_sq_two_mul_add_two h hv₁ hw₁ hv₁_mem hw₁_mem
          hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k
        rw [hsum_int (2 * k + 2) (by omega), h2.1, h2.2]; ring
      rw [heq]; exact hpow.atTop_mul_const hceven_pos
  refine ⟨hsum_lim, tendsto_atTop_mono' atTop ?_ (by
    simpa only [div_eq_mul_inv] using hsum_lim.atTop_mul_const (by positivity : (0 : ℝ) < 2⁻¹))⟩
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  dsimp only; rw [hsum_int n hn]
  linarith [le_max_left (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ),
    le_max_right (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ)]

private lemma lt_one_of_pow_tendsto_zero_stoch {q : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0)) : q < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hle : (1 : ℝ) ≤ q ^ K := one_le_pow₀ hge
  linarith [hK K le_rfl]

/-- Mean-square stability criterion for deterministic initial data: every solution `(v, w)` with
deterministic initial condition converges to `0` in mean square if and only if
`averagedGain α β σxSq σySq < 1`. -/
theorem meanSquare_stability_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β σxSq σySq : ℝ} {ξ η : ℕ → Ω → ℝ}
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hnoise : iIndepFun (stochasticNoiseFamily ξ η) μ) :
    (∀ v₁ w₁ : ℝ, ∀ v w : ℕ → Ω → ℝ,
      v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) → IsStochasticIncrementSystem α β ξ η v w →
      Tendsto (fun n ↦ ∫ ω, v n ω ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω, w n ω ^ 2 ∂μ) atTop (𝓝 0)) ↔
      averagedGain α β σxSq σySq < 1 := by
  have hprob : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  constructor
  · intro hstab
    let v := stochasticIncV α β ξ η (fun _ ↦ 1) (fun _ ↦ 0)
    let w := stochasticIncW α β ξ η (fun _ ↦ 1) (fun _ ↦ 0)
    have hv1 : v 1 = (fun _ ↦ 1) :=
      funext fun ω ↦ stochasticIncV_one α β ξ η (fun _ ↦ 1) (fun _ ↦ 0) ω
    have hw1 : w 1 = (fun _ ↦ 0) :=
      funext fun ω ↦ stochasticIncW_one α β ξ η (fun _ ↦ 1) (fun _ ↦ 0) ω
    have hv_lim := (hstab 1 0 v w hv1 hw1
      (isStochasticIncrementSystem_stochasticInc α β ξ η _ _)).1
    have hind := iIndepFun_stochasticStateNoiseFamily_const 1 0 hnoise
    have hpow : (fun k : ℕ ↦ averagedGain α β σxSq σySq ^ k) =
        fun k ↦ ∫ ω, v (2 * k + 1) ω ^ 2 ∂μ := by
      ext k
      have h1 := (integral_sq_two_mul_add_one
        (isStochasticIncrementSystem_stochasticInc α β ξ η (fun _ ↦ 1) (fun _ ↦ 0))
        (by change Measurable (v 1); rw [hv1]; exact measurable_const)
        (by change Measurable (w 1); rw [hw1]; exact measurable_const)
        (by change MemLp (v 1) 2 μ; rw [hv1]; exact memLp_const (1 : ℝ))
        (by change MemLp (w 1) 2 μ; rw [hw1]; exact memLp_const (0 : ℝ))
        hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq
        (by change iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ
            rw [hv1, hw1]; exact hind) k).1
      have hunit : ∫ ω, v 1 ω ^ 2 ∂μ = 1 := by simp [hv1, probReal_univ]
      rw [h1, hunit, mul_one]
    refine lt_one_of_pow_tendsto_zero_stoch ?_
    rw [hpow]
    exact hv_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  · intro hq v₁ w₁ v w hv₁ hw₁ hsys
    have hind := iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ hnoise
    rw [← hv₁, ← hw₁] at hind
    exact meanSquare_stability_of_averagedGain_lt_one hq hsys
      (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
      (by rw [hv₁]; exact memLp_const v₁) (by rw [hw₁]; exact memLp_const w₁)
      hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hind

/-- On the boundary `averagedGain α β σxSq σySq = 1`, the second moments of every solution
`(v, w)` with $L^2$ initial conditions and independent zero-mean $L^2$ errors are `2`-periodic
for all `n ≥ 1`. -/
theorem meanSquare_periodic_two_of_averagedGain_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β σxSq σySq : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (hq : averagedGain α β σxSq σySq = 1) (h : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : Measurable (v 1)) (hw₁ : Measurable (w 1))
    (hv₁_mem : MemLp (v 1) 2 μ) (hw₁_mem : MemLp (w 1) 2 μ)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hindep : iIndepFun (stochasticStateNoiseFamily ξ η (v 1) (w 1)) μ) (k : ℕ) :
    (∫ ω, v (2 * k + 1) ω ^ 2 ∂μ = ∫ ω, v 1 ω ^ 2 ∂μ ∧
      ∫ ω, w (2 * k + 1) ω ^ 2 ∂μ = ∫ ω, w 1 ω ^ 2 ∂μ) ∧
    (∫ ω, v (2 * k + 2) ω ^ 2 ∂μ = (α ^ 2 + σxSq) * ∫ ω, w 1 ω ^ 2 ∂μ ∧
      ∫ ω, w (2 * k + 2) ω ^ 2 ∂μ = (β ^ 2 + σySq) * ∫ ω, v 1 ω ^ 2 ∂μ) := by
  have h1 := integral_sq_two_mul_add_one h hv₁ hw₁ hv₁_mem hw₁_mem
    hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k
  have h2 := integral_sq_two_mul_add_two h hv₁ hw₁ hv₁_mem hw₁_mem
    hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hindep k
  rw [hq, one_pow, one_mul, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- On the boundary `averagedGain α β σxSq σySq = 1`, the zero equilibrium of
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem` is mean-square Lyapunov stable for
deterministic initial data. -/
theorem meanSquare_lyapunovStable_of_averagedGain_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β σxSq σySq : ℝ} {ξ η : ℕ → Ω → ℝ}
    (hq : averagedGain α β σxSq σySq = 1)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n))
    (hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ) (hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ)
    (hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0) (hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0)
    (hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq) (hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq)
    (hnoise : iIndepFun (stochasticNoiseFamily ξ η) μ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (v₁ w₁ : ℝ), max (v₁ ^ 2) (w₁ ^ 2) < δ →
      ∀ v w : ℕ → Ω → ℝ,
        v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) → IsStochasticIncrementSystem α β ξ η v w →
        ∀ n ≥ 1, max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ) < ε := by
  intro ε hε
  have hprob : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  have hσx : 0 ≤ σxSq := by rw [← hξ_sq 1 le_rfl]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hσy : 0 ≤ σySq := by rw [← hη_sq 1 le_rfl]; exact integral_nonneg fun _ ↦ sq_nonneg _
  let M : ℝ := max 1 (max (α ^ 2 + σxSq) (β ^ 2 + σySq))
  have hM : 1 ≤ M := le_max_left 1 _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨ε / M, div_pos hε hMpos, fun v₁ w₁ hinit v w hv₁ hw₁ hsys n hn ↦ ?_⟩
  have hind := iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ hnoise
  rw [← hv₁, ← hw₁] at hind
  have hv1_sq : ∫ ω, v 1 ω ^ 2 ∂μ = v₁ ^ 2 := by simp [hv₁, probReal_univ]
  have hw1_sq : ∫ ω, w 1 ω ^ 2 ∂μ = w₁ ^ 2 := by simp [hw₁, probReal_univ]
  have hper := meanSquare_periodic_two_of_averagedGain_eq_one hq hsys
    (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
    (by rw [hv₁]; exact memLp_const v₁) (by rw [hw₁]; exact memLp_const w₁)
    hξ hη hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hind
  have hbound : max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ) ≤ M * max (v₁ ^ 2) (w₁ ^ 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · have hm : m + 1 = 2 * k + 1 := by omega
      rw [hm, (hper k).1.1, (hper k).1.2, hv1_sq, hw1_sq]
      exact le_mul_of_one_le_left (le_max_of_le_left (sq_nonneg v₁)) hM
    · have hm : m + 1 = 2 * k + 2 := by omega
      rw [hm, (hper k).2.1, (hper k).2.2, hv1_sq, hw1_sq]
      have hαM : α ^ 2 + σxSq ≤ M := (le_max_left _ _).trans (le_max_right 1 _)
      have hβM : β ^ 2 + σySq ≤ M := (le_max_right _ _).trans (le_max_right 1 _)
      exact max_le
        (mul_le_mul hαM (le_max_right _ _) (sq_nonneg w₁) hMpos.le)
        (mul_le_mul hβM (le_max_left _ _) (sq_nonneg v₁) hMpos.le)
  calc
    max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ) ≤ M * max (v₁ ^ 2) (w₁ ^ 2) := hbound
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hinit hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- The full boundary curve `{p : ℝ × ℝ | averagedGain p.1 p.2 σxSq σySq = 1}` has zero
two-dimensional Lebesgue measure. -/
theorem volume_averagedGain_eq_one_curve (σxSq σySq : ℝ) :
    MeasureTheory.volume {p : ℝ × ℝ | averagedGain p.1 p.2 σxSq σySq = 1} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | averagedGain p.1 p.2 σxSq σySq = 1} := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ averagedGain p.1 p.2 σxSq σySq := by
      simp only [averagedGain_def]
      exact ((continuous_fst.pow 2).add continuous_const).mul
        ((continuous_snd.pow 2).add continuous_const)
    exact (isClosed_eq hcont continuous_const).measurableSet
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.measure_prod_null hs]
  refine Filter.Eventually.of_forall fun a ↦ ?_
  dsimp only [Pi.zero_apply]
  let c : ℝ := (a ^ 2 + σxSq)⁻¹ - σySq
  have hsub : Prod.mk a ⁻¹' {p : ℝ × ℝ | averagedGain p.1 p.2 σxSq σySq = 1} ⊆
      {Real.sqrt c, -Real.sqrt c} := by
    intro b hb
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, averagedGain_def] at hb
    have ha0 : a ^ 2 + σxSq ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hb
      exact zero_ne_one hb
    have hb_eq : b ^ 2 + σySq = (a ^ 2 + σxSq)⁻¹ := by
      apply mul_left_cancel₀ ha0
      rw [hb, mul_inv_cancel₀ ha0]
    have hsq : b ^ 2 = c := by
      dsimp only [c]
      linarith
    have hc_nonneg : 0 ≤ c := by
      rw [← hsq]
      exact sq_nonneg b
    have hsq_eq : b ^ 2 = Real.sqrt c ^ 2 := by
      rw [hsq, Real.sq_sqrt hc_nonneg]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
  refine MeasureTheory.measure_mono_null hsub ?_
  exact (Set.toFinite ({Real.sqrt c, -Real.sqrt c} : Set ℝ)).measure_zero MeasureTheory.volume

/-- The stochastic stability boundary
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ averagedGain p.1 p.2 σxSq σySq = 1}` in the positive parameter
quadrant has zero two-dimensional Lebesgue measure. -/
theorem volume_averagedGain_eq_one (σxSq σySq : ℝ) :
    MeasureTheory.volume
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ averagedGain p.1 p.2 σxSq σySq = 1} = 0 :=
  MeasureTheory.measure_mono_null (fun _ hp ↦ hp.2.2)
    (volume_averagedGain_eq_one_curve σxSq σySq)

end StabilityAndBoundary

end Papers.arxiv_2207_07855

end
