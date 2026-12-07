module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.PoissonTelescoping

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Poisson Remainder Telescoping Bound

Establishes the uniform `O(a(n₀))` bound on the Poisson telescoping remainder `poissonRem n₀ m`
both algebraically on bounded trajectories and almost surely under any deterministic threshold
norm bound `R_N` on `x_N`.

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.maxWeight`: maximum weight `max_ℓ v(ℓ)`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.abs_markovMDS_succ_apply_le`: coordinatewise bound
  `|markovMDS (r + 1) ω ℓ| ≤ 2 * maxWeight v * M_V` when `x_r ∈ closedBall 0 R`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_poissonRem_le`: algebraic `O(a(n₀))` bound
  on `poissonRem n₀ m` whenever fast iterates up to `m + 1` lie in `closedBall 0 R` and
  `n₀ ≥ N`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_norm_poissonRem_le`: almost-sure uniform
  `O(a(n₀))` bound on `poissonRem n₀ m` from any deterministic threshold bound `R_N` on `‖x_N‖`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.integrable_and_condExp_markovMDS_succ_apply`:
  coordinatewise integrability and conditional-mean vanishing of `markovMDS (r + 1)` given `ℱ_r`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 4.1 (`\label{chandak_th}`, lines 281–300): remainder bound for Theorem 2.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators MeasureTheory Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section WeightBounds

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum coordinate weight `max_ℓ v(ℓ)` on the finite index set `ι`. -/
noncomputable def maxWeight (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

lemma maxWeight_def (v : ι → ℝ) :
    maxWeight v = Finset.univ.sup' Finset.univ_nonempty v :=
  rfl

lemma weight_le_maxWeight (v : ι → ℝ) (ℓ : ι) :
    v ℓ ≤ maxWeight v :=
  Finset.le_sup' v (Finset.mem_univ ℓ)

lemma maxWeight_pos (v : ι → ℝ) [MeasureTheory.IsPosWeight v] : 0 < maxWeight v := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (MeasureTheory.isPosWeight_pos v ℓ₀) (weight_le_maxWeight v ℓ₀)

end WeightBounds

section SumHelpers

private lemma sum_apply_eq {S ι : Type*} {v : ι → ℝ}
    (t : Finset S) (g : S → WeightedSupFun ι v) (ℓ : ι) :
    (∑ j ∈ t, g j) ℓ = ∑ j ∈ t, g j ℓ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, WeightedSupFun.coe_add, Finset.sum_insert hat, ih]

private lemma sum_Ico_weight_diff_sub_eq {ι : Type*} {v : ι → ℝ}
    {m n₀ : ℕ} (hm : n₀ ≤ m)
    (w : ℕ → ℝ) (g : ℕ → WeightedSupFun ι v) :
    ∑ k ∈ Finset.Icc n₀ m, w k • (g k - g (k + 1)) =
      w n₀ • g n₀ - w m • g (m + 1) +
        ∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • g k := by
  have h1 : ∑ k ∈ Finset.Icc n₀ m, w k • (g k - g (k + 1)) =
      (∑ k ∈ Finset.Icc n₀ m, w k • g k) - ∑ k ∈ Finset.Icc n₀ m, w k • g (k + 1) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hIco : Finset.Icc n₀ m = Finset.Ico n₀ (m + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hIco1 : Finset.Icc (n₀ + 1) m = Finset.Ico (n₀ + 1) (m + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h1, hIco, hIco1]
  have hleft : ∑ k ∈ Finset.Ico n₀ (m + 1), w k • g k =
      w n₀ • g n₀ + ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w k • g k :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : n₀ < m + 1) (fun k ↦ w k • g k)
  have hright : ∑ k ∈ Finset.Ico n₀ (m + 1), w k • g (k + 1) =
      (∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w (k - 1) • g k) + w m • g (m + 1) := by
    rw [Finset.sum_Ico_succ_top hm]
    congr 1
    have hid : ∑ k ∈ Finset.Ico n₀ m, w k • g (k + 1) =
        ∑ k ∈ Finset.range (m - n₀), w (n₀ + k) • g (n₀ + k + 1) :=
      Finset.sum_Ico_eq_sum_range (fun k ↦ w k • g (k + 1)) n₀ m
    have hid2 : ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w (k - 1) • g k =
        ∑ k ∈ Finset.range (m - n₀), w (n₀ + k) • g (n₀ + k + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, show m + 1 - (n₀ + 1) = m - n₀ by omega]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : n₀ + 1 + k - 1 = n₀ + k := by omega
      have hk2 : n₀ + 1 + k = n₀ + k + 1 := by omega
      rw [hk1, hk2]
    rw [hid, hid2]
  rw [hleft, hright]
  have hsub_sum :
      (∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w k • g k) -
        ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w (k - 1) • g k =
      ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), (w k - w (k - 1)) • g k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
  calc (w n₀ • g n₀ + ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w k • g k) -
        ((∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w (k - 1) • g k) + w m • g (m + 1))
      = w n₀ • g n₀ - w m • g (m + 1) +
          ((∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w k • g k) -
            ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), w (k - 1) • g k) := by abel
    _ = w n₀ • g n₀ - w m • g (m + 1) +
          ∑ k ∈ Finset.Ico (n₀ + 1) (m + 1), (w k - w (k - 1)) • g k := by rw [hsub_sum]

end SumHelpers

section MeasurablePoissonHelpers

private lemma stronglyMeasurable_poisson_apply_aux {Ω ι S : Type*}
    [Finite ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (mFr : MeasurableSpace Ω)
    (P : WeightedSupFun ι v → Matrix S S ℝ)
    (V : WeightedSupFun ι v → WeightedSupFun ι v → S → ℝ → WeightedSupFun ι v)
    (xr : Ω → WeightedSupFun ι v) (lamr : Ω → ℝ) (Yr : Ω → S) (ℓ : ι)
    (hP_cont : ∀ i j, Continuous (fun w ↦ P w i j))
    (hV_cont : ∀ s, Continuous (fun p : (WeightedSupFun ι v × WeightedSupFun ι v) × ℝ ↦
      V p.1.1 p.1.2 s p.2))
    (hxr : @Measurable Ω (WeightedSupFun ι v) mFr _ xr)
    (hlamr : @Measurable Ω ℝ mFr _ lamr)
    (hYr : @Measurable Ω S mFr _ Yr) :
    (∀ j : S, @Measurable Ω ℝ mFr _ (fun ω ↦ V (xr ω) (xr ω) j (lamr ω) ℓ)) ∧
    (∀ j : S, @StronglyMeasurable Ω ℝ _ mFr (fun ω ↦ V (xr ω) (xr ω) j (lamr ω) ℓ)) ∧
    (∀ j : S, @Measurable Ω ℝ mFr _ (fun ω ↦ P (xr ω) (Yr ω) j)) ∧
    @StronglyMeasurable Ω ℝ _ mFr
      (fun ω ↦ ∑ j : S, P (xr ω) (Yr ω) j * V (xr ω) (xr ω) j (lamr ω) ℓ) := by
  classical
  let _instSC : SecondCountableTopology (WeightedSupFun ι v) :=
    UniformSpace.secondCountable_of_separable (WeightedSupFun ι v)
  let _instProdOM : OpensMeasurableSpace (WeightedSupFun ι v × WeightedSupFun ι v) :=
    inferInstance
  let _instProdOM3 :
      OpensMeasurableSpace ((WeightedSupFun ι v × WeightedSupFun ι v) × ℝ) :=
    inferInstance
  let _mΩ' : MeasurableSpace Ω := mFr
  have hg_meas : ∀ j : S, Measurable (fun ω ↦ V (xr ω) (xr ω) j (lamr ω) ℓ) := fun j ↦
    (WeightedSupFun.continuous_apply ℓ).measurable.comp
      ((hV_cont j).measurable.comp ((hxr.prodMk hxr).prodMk hlamr))
  have hPj_meas : ∀ j : S, Measurable (fun ω ↦ P (xr ω) (Yr ω) j) := fun j ↦ by
    have heq : (fun ω ↦ P (xr ω) (Yr ω) j) =
        fun ω ↦ ∑ s : S, if Yr ω = s then P (xr ω) s j else 0 := by
      ext ω
      rw [Finset.sum_eq_single (Yr ω)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [heq]
    refine (Finset.univ : Finset S).induction_on measurable_const fun s u hsu ih ↦ ?_
    simp_rw [Finset.sum_insert hsu]
    exact (Measurable.ite (hYr (measurableSet_singleton s))
      ((hP_cont s j).measurable.comp hxr) measurable_const).add ih
  have hsum_meas : Measurable
      (fun ω ↦ ∑ j : S, P (xr ω) (Yr ω) j * V (xr ω) (xr ω) j (lamr ω) ℓ) := by
    refine (Finset.univ : Finset S).induction_on measurable_const fun j u hju ih ↦ ?_
    simp_rw [Finset.sum_insert hju]
    exact ((hPj_meas j).mul (hg_meas j)).add ih
  exact ⟨hg_meas, fun j ↦ (hg_meas j).stronglyMeasurable, hPj_meas,
    hsum_meas.stronglyMeasurable⟩

end MeasurablePoissonHelpers

section PoissonRemainder

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Coordinatewise `ℓ`-component bound on `markovMDS (r + 1)` whenever `x_r ∈ closedBall 0 R`. -/
lemma abs_markovMDS_succ_apply_le {R M_V : ℝ} (hM_V : 0 ≤ M_V)
    (hV_bd : ∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
        ‖sys.poissonPotential w x i lam‖ ≤ M_V)
    {r : ℕ} (hr1 : 1 ≤ r) (ω : Ω)
    (hx_mem : sys.fastIter r ω ∈ Metric.closedBall (0 : WeightedSupFun ι v) R) (ℓ : ι) :
    |sys.markovMDS (r + 1) ω ℓ| ≤ 2 * maxWeight v * M_V := by
  set x := sys.fastIter r ω
  set lam := sys.slowIter r ω
  have hlam_mem : lam ∈ Set.Icc (-sys.g) sys.g := sys.slowIter_mem_Icc hr1 ω
  have hP_stoch := (sys.hP_uni x).isStochasticMatrix
  have hmax_nn : 0 ≤ maxWeight v := (maxWeight_pos v).le
  have hpt : ∀ s : S, |sys.poissonPotential x x s lam ℓ| ≤ maxWeight v * M_V := fun s ↦ by
    calc |sys.poissonPotential x x s lam ℓ|
        ≤ ‖sys.poissonPotential x x s lam‖ * v ℓ := WeightedSupFun.abs_apply_le_norm_mul _ ℓ
      _ ≤ M_V * maxWeight v :=
          mul_le_mul (hV_bd x hx_mem x hx_mem lam hlam_mem s)
            (weight_le_maxWeight v ℓ) (MeasureTheory.isPosWeight_pos v ℓ).le hM_V
      _ = maxWeight v * M_V := mul_comm _ _
  have hsum_bd :
      |(∑ j : S, sys.P x (sys.Y r ω) j • sys.poissonPotential x x j lam) ℓ| ≤
        maxWeight v * M_V := by
    rw [sum_apply_eq]
    have h_eq : ∑ j : S, (sys.P x (sys.Y r ω) j • sys.poissonPotential x x j lam) ℓ =
        ∑ j : S, sys.P x (sys.Y r ω) j * sys.poissonPotential x x j lam ℓ :=
      Finset.sum_congr rfl fun j _ ↦ WeightedSupFun.coe_smul _ _ _
    rw [h_eq]
    calc |∑ j : S, sys.P x (sys.Y r ω) j * sys.poissonPotential x x j lam ℓ|
        ≤ ∑ j : S, |sys.P x (sys.Y r ω) j * sys.poissonPotential x x j lam ℓ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : S, sys.P x (sys.Y r ω) j * |sys.poissonPotential x x j lam ℓ| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP_stoch.nonneg (sys.Y r ω) j)]
      _ ≤ ∑ j : S, sys.P x (sys.Y r ω) j * (maxWeight v * M_V) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hpt j) (hP_stoch.nonneg (sys.Y r ω) j)
      _ = (∑ j : S, sys.P x (sys.Y r ω) j) * (maxWeight v * M_V) :=
          (Finset.sum_mul _ _ _).symm
      _ = maxWeight v * M_V := by rw [hP_stoch.row_sum (sys.Y r ω), one_mul]
  dsimp only [markovMDS]
  rw [WeightedSupFun.coe_sub]
  calc |sys.poissonPotential x x (sys.Y (r + 1) ω) lam ℓ -
          (∑ j : S, sys.P x (sys.Y r ω) j • sys.poissonPotential x x j lam) ℓ|
      ≤ |sys.poissonPotential x x (sys.Y (r + 1) ω) lam ℓ| +
          |(∑ j : S, sys.P x (sys.Y r ω) j • sys.poissonPotential x x j lam) ℓ| := abs_sub _ _
    _ ≤ maxWeight v * M_V + maxWeight v * M_V := add_le_add (hpt (sys.Y (r + 1) ω)) hsum_bd
    _ = 2 * maxWeight v * M_V := by ring

/-- Algebraic `O(a(n₀))` bound on `poissonRem n₀ m` whenever `n₀ ≥ N` and all iterates
`x_k` (`n₀ ≤ k ≤ m`) satisfy `‖x_k‖ ≤ R`. -/
theorem norm_poissonRem_le {R M_V L_Vw L_Vx L_Vlam : ℝ}
    (hMV : 0 ≤ M_V) (hLVw : 0 ≤ L_Vw) (hLVx : 0 ≤ L_Vx) (hLVlam : 0 ≤ L_Vlam)
    (hV_bd : ∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
        ‖sys.poissonPotential w x i lam‖ ≤ M_V)
    (hV_lip_w : ∀ w₁ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ w₂ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
        ‖sys.poissonPotential w₁ x i lam - sys.poissonPotential w₂ x i lam‖ ≤
          L_Vw * ‖w₁ - w₂‖)
    (hV_lip_x : ∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x₁ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x₂ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam : ℝ, ∀ i : S,
        ‖sys.poissonPotential w x₁ i lam - sys.poissonPotential w x₂ i lam‖ ≤
          L_Vx * ‖x₁ - x₂‖)
    (hV_lip_lam : ∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x : WeightedSupFun ι v, ∀ lam₁ lam₂ : ℝ, ∀ i : S,
        ‖sys.poissonPotential w x i lam₁ - sys.poissonPotential w x i lam₂‖ ≤
          L_Vlam * |lam₁ - lam₂|)
  {n₀ m : ℕ} (hn₀N : sys.threshold ≤ n₀) (hn₀m : n₀ ≤ m) (ω : Ω)
    (hx_ball : ∀ k ∈ Finset.Icc n₀ (m + 1),
      sys.fastIter k ω ∈ Metric.closedBall (0 : WeightedSupFun ι v) R)
    (hstep_bd : ∀ k ∈ Finset.Icc n₀ m,
      ‖sys.fastIter (k + 1) ω - sys.fastIter k ω‖ ≤
        sys.a k * (sys.K + (1 + sys.α) * R))
    (hlam_bd : ∀ k ∈ Finset.Icc n₀ m,
      |sys.slowIter (k + 1) ω - sys.slowIter k ω| ≤
        sys.a' k * (|sys.f 0| + sys.L₄ * R)) :
    ‖sys.poissonRem n₀ m ω‖ ≤
      sys.a n₀ * (4 * M_V + (L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
        sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)) := by
  have hn₀1 : 1 ≤ n₀ := sys.one_le_threshold.trans hn₀N
  have hR_nn : 0 ≤ R := by
    have hx₀ := hx_ball n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn₀m.trans (Nat.le_succ m)⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀
    exact (norm_nonneg _).trans hx₀
  set w : ℕ → ℝ := fun k ↦ saDamping sys.a m (k + 1) * sys.a k
  set V : ℕ → WeightedSupFun ι v := fun k ↦
    sys.poissonPotential (sys.fastIter k ω) (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω)
  set V_next : ℕ → WeightedSupFun ι v := fun k ↦
    sys.poissonPotential (sys.fastIter k ω) (sys.fastIter k ω) (sys.Y (k + 1) ω) (sys.slowIter k ω)
  have hrem_eq : sys.poissonRem n₀ m ω =
      ∑ k ∈ Finset.Icc n₀ m, w k • (V k - V_next k) := by
    dsimp only [poissonRem]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_sub, sys.noise_sub_markovMDS_succ_eq k ω]
  have htele : sys.poissonRem n₀ m ω =
      (w n₀ • V n₀ - w m • V_next m +
        ∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k) +
      ∑ k ∈ Finset.Icc n₀ (m - 1),
        w k • (V (k + 1) - V_next k) := by
    have hsplit : ∑ k ∈ Finset.Icc n₀ m, w k • (V k - V_next k) =
        (∑ k ∈ Finset.Icc n₀ m, w k • (V k - V (k + 1))) +
        ∑ k ∈ Finset.Icc n₀ m, w k • (V (k + 1) - V_next k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_add, sub_add_sub_cancel]
    have hsplit_clean :
        ∑ k ∈ Finset.Icc n₀ m, w k • (V k - V_next k) =
          (w n₀ • V n₀ - w m • V_next m +
            ∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k) +
          ∑ k ∈ Finset.Icc n₀ (m - 1), w k • (V (k + 1) - V_next k) := by
      rcases eq_or_lt_of_le hn₀m with rfl | hlt
      · have hIcc2 : Finset.Icc n₀ (n₀ - 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
        simp [hIcc2, smul_sub]
      · have hIcc_m : Finset.Icc n₀ m = insert m (Finset.Icc n₀ (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Icc n₀ (m - 1) := by simp; omega
        rw [hsplit, sum_Ico_weight_diff_sub_eq hn₀m, hIcc_m, Finset.sum_insert hnot, smul_sub]
        abel
    rw [hrem_eq, hsplit_clean]
  have ha_le1 : ∀ k ∈ Finset.Ico n₀ (m + 1), sys.a k ≤ 1 := fun k hk ↦
    sys.step_le_one_of_threshold_le (hn₀N.trans (Finset.mem_Ico.mp hk).1)
  have ha_anti : ∀ {k₁ k₂}, n₀ ≤ k₁ → k₁ ≤ k₂ → sys.a k₂ ≤ sys.a k₁ := fun hk₁ hk₁₂ ↦
    sys.step_antitone_of_threshold_le (hn₀N.trans hk₁) hk₁₂
  have hdamp_nn : ∀ k ∈ Finset.Ico n₀ (m + 2), 0 ≤ saDamping sys.a m k := fun k hk ↦
    saDamping_nonneg fun j hj ↦ by
      refine sys.step_le_one_of_threshold_le ?_
      have := (Finset.mem_Ico.mp hk).1
      have := (Finset.mem_Ico.mp hj).1
      omega
  have hdamp_le1 : ∀ k ∈ Finset.Ico n₀ (m + 2), saDamping sys.a m k ≤ 1 := fun k hk ↦
    saDamping_le_one (fun j _ ↦ sys.ha_nn j) fun j hj ↦ by
      refine sys.step_le_one_of_threshold_le ?_
      have := (Finset.mem_Ico.mp hk).1
      have := (Finset.mem_Ico.mp hj).1
      omega
  have hw_nn : ∀ k ∈ Finset.Icc n₀ m, 0 ≤ w k := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    exact mul_nonneg (hdamp_nn (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) (sys.ha_nn k)
  have hw_le_a : ∀ k ∈ Finset.Icc n₀ m, w k ≤ sys.a n₀ := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hd1 : saDamping sys.a m (k + 1) ≤ 1 :=
      hdamp_le1 (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have ha_k : sys.a k ≤ sys.a n₀ := ha_anti le_rfl hk_mem.1
    calc w k = saDamping sys.a m (k + 1) * sys.a k := rfl
      _ ≤ 1 * sys.a n₀ := mul_le_mul hd1 ha_k (sys.ha_nn k) zero_le_one
      _ = sys.a n₀ := one_mul _
  have hV_norm : ∀ k ∈ Finset.Icc n₀ m, ‖V k‖ ≤ M_V := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := hn₀1.trans hk_mem.1
    exact hV_bd (sys.fastIter k ω)
      (hx_ball k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (Nat.le_succ m)⟩))
      (sys.fastIter k ω)
      (hx_ball k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (Nat.le_succ m)⟩))
      (sys.slowIter k ω) (sys.slowIter_mem_Icc hk1 ω) (sys.Y k ω)
  have hVnext_norm : ∀ k ∈ Finset.Icc n₀ m, ‖V_next k‖ ≤ M_V := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := hn₀1.trans hk_mem.1
    exact hV_bd (sys.fastIter k ω)
      (hx_ball k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (Nat.le_succ m)⟩))
      (sys.fastIter k ω)
      (hx_ball k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (Nat.le_succ m)⟩))
      (sys.slowIter k ω) (sys.slowIter_mem_Icc hk1 ω) (sys.Y (k + 1) ω)
  have hbd_boundary : ‖w n₀ • V n₀ - w m • V_next m‖ ≤ 2 * sys.a n₀ * M_V := by
    have h1 : ‖w n₀ • V n₀‖ ≤ sys.a n₀ * M_V := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn₀m⟩))]
      exact mul_le_mul (hw_le_a n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn₀m⟩))
        (hV_norm n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn₀m⟩)) (norm_nonneg _) (sys.ha_nn n₀)
    have h2 : ‖w m • V_next m‖ ≤ sys.a n₀ * M_V := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn m (Finset.mem_Icc.mpr ⟨hn₀m, le_rfl⟩))]
      exact mul_le_mul (hw_le_a m (Finset.mem_Icc.mpr ⟨hn₀m, le_rfl⟩))
        (hVnext_norm m (Finset.mem_Icc.mpr ⟨hn₀m, le_rfl⟩)) (norm_nonneg _) (sys.ha_nn n₀)
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hbd_weight_var :
      ‖∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k‖ ≤ 2 * sys.a n₀ * M_V := by
    have htri : ‖∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k‖ ≤
        ∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)| * M_V := by
      calc ‖∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k‖
          ≤ ∑ k ∈ Finset.Icc (n₀ + 1) m, ‖(w k - w (k - 1)) • V k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)| * ‖V k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)| * M_V := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk
            exact mul_le_mul_of_nonneg_left
              (hV_norm k (Finset.mem_Icc.mpr ⟨by omega, hk_mem.2⟩)) (abs_nonneg _)
    have hsplit_w : ∀ k ∈ Finset.Icc (n₀ + 1) m,
        |w k - w (k - 1)| ≤
          saDamping sys.a m (k + 1) * (sys.a (k - 1) - sys.a k) +
          (saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a (k - 1) := by
      intro k hk
      have hk_mem := Finset.mem_Icc.mp hk
      have hkm1 : k - 1 + 1 = k := by omega
      have hid : w k - w (k - 1) =
          saDamping sys.a m (k + 1) * (sys.a k - sys.a (k - 1)) +
          (saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a (k - 1) := by
        dsimp only [w]
        rw [hkm1]
        ring
      have h1 : |saDamping sys.a m (k + 1) * (sys.a k - sys.a (k - 1))| =
          saDamping sys.a m (k + 1) * (sys.a (k - 1) - sys.a k) := by
        have hd_nn := hdamp_nn (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have ha_dec : sys.a k ≤ sys.a (k - 1) :=
          ha_anti (by omega : n₀ ≤ k - 1) (by omega : k - 1 ≤ k)
        rw [abs_mul, abs_of_nonneg hd_nn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha_dec)]
      have h2 : |(saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a (k - 1)| =
          (saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a (k - 1) := by
        have hdm : saDamping sys.a m k ≤ saDamping sys.a m (k + 1) :=
          saDamping_mono_right (Nat.le_succ k) (by omega : k + 1 ≤ m + 1)
            (fun j _ ↦ sys.ha_nn j)
            (fun j hj ↦ sys.step_le_one_of_threshold_le
              (hn₀N.trans ((Finset.mem_Ico.mp hj).1.trans' (by omega))))
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hdm), abs_of_nonneg (sys.ha_nn (k - 1))]
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add h1.le h2.le)
    have hsum_abs : ∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)| ≤ 2 * sys.a n₀ := by
      rcases le_or_gt (n₀ + 1) m with hlt | hgt
      · have htele1 : ∑ k ∈ Finset.Icc (n₀ + 1) m, (sys.a (k - 1) - sys.a k) ≤ sys.a n₀ := by
          have hid : ∑ k ∈ Finset.Icc (n₀ + 1) m, (sys.a (k - 1) - sys.a k) =
              -(∑ k ∈ Finset.Ico n₀ m, (sys.a (k + 1) - sys.a k)) := by
            rw [← Finset.sum_neg_distrib]
            have hIco1 : Finset.Icc (n₀ + 1) m = Finset.Ico (n₀ + 1) (m + 1) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [hIco1, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
              show m + 1 - (n₀ + 1) = m - n₀ by omega]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk1 : n₀ + 1 + k - 1 = n₀ + k := by omega
            have hk2 : n₀ + 1 + k = n₀ + k + 1 := by omega
            rw [hk1, hk2]
            ring
          rw [hid]
          have hrange : ∑ k ∈ Finset.Ico n₀ m, (sys.a (k + 1) - sys.a k) = sys.a m - sys.a n₀ := by
            rw [Finset.sum_Ico_eq_sum_range]
            have hsub := Finset.sum_range_sub (fun k ↦ sys.a (n₀ + k)) (m - n₀)
            have hcongr : ∑ k ∈ Finset.range (m - n₀),
                (sys.a (n₀ + k + 1) - sys.a (n₀ + k)) =
                ∑ k ∈ Finset.range (m - n₀),
                  (sys.a (n₀ + (k + 1)) - sys.a (n₀ + k)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc]
            rw [hcongr, hsub, Nat.add_sub_cancel' (by omega : n₀ ≤ m), add_zero]
          rw [hrange]
          linarith [sys.ha_nn m]
        have htele2 : ∑ k ∈ Finset.Icc (n₀ + 1) m,
            (saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a n₀ ≤ sys.a n₀ := by
          rw [← Finset.sum_mul]
          have hIco1 : Finset.Icc (n₀ + 1) m = Finset.Ico (n₀ + 1) (m + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIco1, Finset.sum_Ico_eq_sum_range, show m + 1 - (n₀ + 1) = m - n₀ by omega]
          have hs := Finset.sum_range_sub (fun k ↦ saDamping sys.a m (n₀ + 1 + k)) (m - n₀)
          have hcongr : ∑ k ∈ Finset.range (m - n₀),
              (saDamping sys.a m (n₀ + 1 + k + 1) - saDamping sys.a m (n₀ + 1 + k)) =
              saDamping sys.a m (m + 1) - saDamping sys.a m (n₀ + 1) := by
            have heq : ∑ k ∈ Finset.range (m - n₀),
                (saDamping sys.a m (n₀ + 1 + k + 1) - saDamping sys.a m (n₀ + 1 + k)) =
                ∑ k ∈ Finset.range (m - n₀),
                  (saDamping sys.a m (n₀ + 1 + (k + 1)) - saDamping sys.a m (n₀ + 1 + k)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc]
            rw [heq, hs, show n₀ + 1 + (m - n₀) = m + 1 by omega, add_zero]
          have hd_eq : saDamping sys.a m (m + 1) = 1 := saDamping_self_succ sys.a m
          have hd_nn : 0 ≤ saDamping sys.a m (n₀ + 1) :=
            hdamp_nn (n₀ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have hsum_le1 : ∑ k ∈ Finset.range (m - n₀),
              (saDamping sys.a m (n₀ + 1 + k + 1) - saDamping sys.a m (n₀ + 1 + k)) ≤ 1 := by
            rw [hcongr, hd_eq]; linarith
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hsum_le1 (sys.ha_nn n₀)
        calc ∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)|
            ≤ ∑ k ∈ Finset.Icc (n₀ + 1) m,
                (1 * (sys.a (k - 1) - sys.a k) +
                  (saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a n₀) := by
              refine Finset.sum_le_sum fun k hk ↦ (hsplit_w k hk).trans ?_
              have hk_mem := Finset.mem_Icc.mp hk
              have ha_dec : 0 ≤ sys.a (k - 1) - sys.a k :=
                sub_nonneg.mpr (ha_anti (by omega : n₀ ≤ k - 1) (by omega : k - 1 ≤ k))
              have hdm : 0 ≤ saDamping sys.a m (k + 1) - saDamping sys.a m k := sub_nonneg.mpr
                (saDamping_mono_right (Nat.le_succ k) (by omega : k + 1 ≤ m + 1)
                  (fun j _ ↦ sys.ha_nn j)
                  (fun j hj ↦ sys.step_le_one_of_threshold_le
                    (hn₀N.trans ((Finset.mem_Ico.mp hj).1.trans' (by omega)))))
              gcongr
              · exact hdamp_le1 (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              · exact ha_anti le_rfl (by omega : n₀ ≤ k - 1)
          _ = ∑ k ∈ Finset.Icc (n₀ + 1) m, (sys.a (k - 1) - sys.a k) +
                ∑ k ∈ Finset.Icc (n₀ + 1) m,
                  (saDamping sys.a m (k + 1) - saDamping sys.a m k) * sys.a n₀ := by
              simp only [one_mul, Finset.sum_add_distrib]
          _ ≤ sys.a n₀ + sys.a n₀ := add_le_add htele1 htele2
          _ = 2 * sys.a n₀ := by ring
      · rw [Finset.Icc_eq_empty_of_lt hgt, Finset.sum_empty]
        linarith [sys.ha_nn n₀]
    calc ‖∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k‖
        ≤ ∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)| * M_V := htri
      _ = (∑ k ∈ Finset.Icc (n₀ + 1) m, |w k - w (k - 1)|) * M_V :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * sys.a n₀) * M_V := mul_le_mul_of_nonneg_right hsum_abs hMV
      _ = 2 * sys.a n₀ * M_V := by ring
  have hbd_drift :
      ‖∑ k ∈ Finset.Icc n₀ (m - 1), w k • (V (k + 1) - V_next k)‖ ≤
        sys.a n₀ * ((L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
          sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)) := by
    have hterm_bd : ∀ k ∈ Finset.Icc n₀ (m - 1),
        ‖V (k + 1) - V_next k‖ ≤
          sys.a n₀ * ((L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
            sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)) := by
      intro k hk
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_le_m : k ≤ m := hk_mem.2.trans (Nat.sub_le m 1)
      have hk1 : 1 ≤ k := hn₀1.trans hk_mem.1
      have hlamk_mem : sys.slowIter k ω ∈ Set.Icc (-sys.g) sys.g := sys.slowIter_mem_Icc hk1 ω
      have hx_k_mem := hx_ball k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_le_m.trans (Nat.le_succ m)⟩)
      have hx_k1_mem := hx_ball (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hy_step : ‖sys.fastIter (k + 1) ω - sys.fastIter k ω‖ ≤
          sys.a n₀ * (sys.K + (1 + sys.α) * R) := by
        have h1 := hstep_bd k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_le_m⟩)
        have hK_nn : 0 ≤ sys.K + (1 + sys.α) * R := by
          have := sys.hK; have := sys.hα_nn; positivity
        exact h1.trans (mul_le_mul_of_nonneg_right (ha_anti le_rfl hk_mem.1) hK_nn)
      have hlam_step : |sys.slowIter (k + 1) ω - sys.slowIter k ω| ≤
          (sys.supStepRatio sys.threshold * sys.a n₀) * (|sys.f 0| + sys.L₄ * R) := by
        have h1 := hlam_bd k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_le_m⟩)
        have hf_nn : 0 ≤ |sys.f 0| + sys.L₄ * R := by
          have := sys.hL₄; positivity
        have ha'_le : sys.a' k ≤ sys.supStepRatio sys.threshold * sys.a n₀ := by
          have hkN : sys.threshold ≤ k := hn₀N.trans hk_mem.1
          exact (sys.slow_step_le_supStepRatio_mul hkN hkN).trans
            (mul_le_mul_of_nonneg_left (ha_anti le_rfl hk_mem.1)
              (sys.supStepRatio_nonneg sys.threshold))
        exact h1.trans (mul_le_mul_of_nonneg_right ha'_le hf_nn)
      set xk := sys.fastIter k ω
      set xk1 := sys.fastIter (k + 1) ω
      set lamk := sys.slowIter k ω
      set lamk1 := sys.slowIter (k + 1) ω
      set yk1 := sys.Y (k + 1) ω
      have htri : ‖V (k + 1) - V_next k‖ ≤
          ‖sys.poissonPotential xk1 xk1 yk1 lamk1 - sys.poissonPotential xk1 xk1 yk1 lamk‖ +
          ‖sys.poissonPotential xk1 xk1 yk1 lamk - sys.poissonPotential xk1 xk yk1 lamk‖ +
          ‖sys.poissonPotential xk1 xk yk1 lamk - sys.poissonPotential xk xk yk1 lamk‖ := by
        have heq : V (k + 1) - V_next k =
            (sys.poissonPotential xk1 xk1 yk1 lamk1 - sys.poissonPotential xk1 xk1 yk1 lamk) +
            (sys.poissonPotential xk1 xk1 yk1 lamk - sys.poissonPotential xk1 xk yk1 lamk) +
            (sys.poissonPotential xk1 xk yk1 lamk - sys.poissonPotential xk xk yk1 lamk) := by
          dsimp only [V, V_next, xk, xk1, lamk, lamk1, yk1]
          abel
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h1 := hV_lip_lam xk1 hx_k1_mem xk1 lamk1 lamk yk1
      have h2 := hV_lip_x xk1 hx_k1_mem xk1 hx_k1_mem xk hx_k_mem lamk yk1
      have h3 := hV_lip_w xk1 hx_k1_mem xk hx_k_mem xk hx_k_mem lamk hlamk_mem yk1
      calc ‖V (k + 1) - V_next k‖
          ≤ L_Vlam * |lamk1 - lamk| + L_Vx * ‖xk1 - xk‖ + L_Vw * ‖xk1 - xk‖ :=
            htri.trans (add_le_add (add_le_add h1 h2) h3)
        _ = (L_Vw + L_Vx) * ‖xk1 - xk‖ + L_Vlam * |lamk1 - lamk| := by ring
        _ ≤ (L_Vw + L_Vx) * (sys.a n₀ * (sys.K + (1 + sys.α) * R)) +
              L_Vlam * ((sys.supStepRatio sys.threshold * sys.a n₀) *
                (|sys.f 0| + sys.L₄ * R)) := by
            gcongr
        _ = sys.a n₀ * ((L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
              sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)) := by ring
    have hsum_w_le : ∑ k ∈ Finset.Icc n₀ (m - 1), w k ≤ 1 := by
      have hsub : Finset.Icc n₀ (m - 1) ⊆ Finset.Icc n₀ m :=
        Finset.Icc_subset_Icc_right (Nat.sub_le m 1)
      calc ∑ k ∈ Finset.Icc n₀ (m - 1), w k
          ≤ ∑ k ∈ Finset.Icc n₀ m, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hw_nn k hk
        _ ≤ 1 := sum_saDamping_mul_le_one ha_le1
    set D_const : ℝ := sys.a n₀ * ((L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
      sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R))
    have hD_nn : 0 ≤ D_const := by
      dsimp only [D_const]
      have := sys.hK; have := sys.hα_nn; have := sys.hL₄
      have := sys.ha_nn n₀; have := sys.supStepRatio_nonneg sys.threshold
      positivity
    calc ‖∑ k ∈ Finset.Icc n₀ (m - 1), w k • (V (k + 1) - V_next k)‖
        ≤ ∑ k ∈ Finset.Icc n₀ (m - 1), ‖w k • (V (k + 1) - V_next k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc n₀ (m - 1), w k * ‖V (k + 1) - V_next k‖ := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_mem := Finset.mem_Icc.mp hk
          have hk_m : k ∈ Finset.Icc n₀ m :=
            Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (Nat.sub_le m 1)⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn k hk_m)]
      _ ≤ ∑ k ∈ Finset.Icc n₀ (m - 1), w k * D_const := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_mem := Finset.mem_Icc.mp hk
          exact mul_le_mul_of_nonneg_left (hterm_bd k hk)
            (hw_nn k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (Nat.sub_le m 1)⟩))
      _ = (∑ k ∈ Finset.Icc n₀ (m - 1), w k) * D_const := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * D_const := mul_le_mul_of_nonneg_right hsum_w_le hD_nn
      _ = D_const := one_mul _
  rw [htele]
  calc ‖(w n₀ • V n₀ - w m • V_next m +
          ∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k) +
          ∑ k ∈ Finset.Icc n₀ (m - 1), w k • (V (k + 1) - V_next k)‖
      ≤ ‖w n₀ • V n₀ - w m • V_next m‖ +
          ‖∑ k ∈ Finset.Icc (n₀ + 1) m, (w k - w (k - 1)) • V k‖ +
          ‖∑ k ∈ Finset.Icc n₀ (m - 1), w k • (V (k + 1) - V_next k)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * sys.a n₀ * M_V + 2 * sys.a n₀ * M_V +
          sys.a n₀ * ((L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
            sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)) :=
        add_le_add (add_le_add hbd_boundary hbd_weight_var) hbd_drift
    _ = sys.a n₀ * (4 * M_V + (L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
          sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)) := by ring

/-- Almost-sure uniform `O(a(n₀))` bound on `poissonRem n₀ m` under any deterministic threshold
bound `R_N` on `‖x_N‖`, holding simultaneously for all `m ≥ n₀ ≥ N`. -/
theorem ae_norm_poissonRem_le {R_N : ℝ}
    (hRN_nn : 0 ≤ R_N)
    (hRN : ∀ᵐ ω ∂sys.μ, ‖sys.fastIter sys.threshold ω‖ ≤ R_N) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧
      ∀ᵐ ω ∂sys.μ, ∀ {n₀ m : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ m →
        ‖sys.poissonRem n₀ m ω‖ ≤ C_rem * sys.a n₀ := by
  set R : ℝ := R_N + sys.K / (1 - sys.α)
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  have hR_nn : 0 ≤ R := add_nonneg hRN_nn (div_nonneg sys.hK h1α.le)
  obtain ⟨M_V, L_Vw, L_Vx, L_Vlam, hMV, hLVw, hLVx, hLVlam,
    hV_bd, hV_lip_w, hV_lip_x, hV_lip_lam⟩ := sys.exists_poissonPotential_bounds hR_nn
  set C_rem : ℝ := 4 * M_V + (L_Vw + L_Vx) * (sys.K + (1 + sys.α) * R) +
    sys.supStepRatio sys.threshold * L_Vlam * (|sys.f 0| + sys.L₄ * R)
  have hC_nn : 0 ≤ C_rem := by
    have := sys.hK; have := sys.hα_nn; have := sys.hL₄
    have := sys.supStepRatio_nonneg sys.threshold
    positivity
  refine ⟨C_rem, hC_nn, ?_⟩
  have hF_all : ∀ᵐ ω ∂sys.μ, ∀ k ≥ sys.threshold,
      ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
        sys.M (k + 1) ω (sys.fastIter k ω)‖ ≤ sys.K + sys.α * ‖sys.fastIter k ω‖ := by
    rw [ae_all_iff]
    intro k
    by_cases hk : sys.threshold ≤ k
    · exact (sys.ae_norm_F_add_M_le (sys.one_le_threshold.trans hk)).mono fun ω hω _ ↦ hω
    · exact ae_of_all sys.μ fun _ hk' ↦ absurd hk' hk
  filter_upwards [sys.ae_norm_fastIter_le_of_threshold_bound hRN, hF_all] with
      ω hx_bd hF_bd n₀ m hn₀N hn₀m
  have hx_ball : ∀ k ∈ Finset.Icc n₀ (m + 1),
      sys.fastIter k ω ∈ Metric.closedBall (0 : WeightedSupFun ι v) R := fun k hk ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx_bd k (hn₀N.trans (Finset.mem_Icc.mp hk).1)
  have hstep_bd : ∀ k ∈ Finset.Icc n₀ m,
      ‖sys.fastIter (k + 1) ω - sys.fastIter k ω‖ ≤
        sys.a k * (sys.K + (1 + sys.α) * R) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hkN : sys.threshold ≤ k := hn₀N.trans hk_mem.1
    have hxk_norm : ‖sys.fastIter k ω‖ ≤ R := hx_bd k hkN
    have heq : sys.fastIter (k + 1) ω - sys.fastIter k ω =
        sys.a k • ((sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
          sys.M (k + 1) ω (sys.fastIter k ω)) - sys.fastIter k ω) := by
      rw [sys.fastIter_succ]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sys.ha_nn k)]
    refine mul_le_mul_of_nonneg_left ?_ (sys.ha_nn k)
    calc ‖(sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
            sys.M (k + 1) ω (sys.fastIter k ω)) - sys.fastIter k ω‖
        ≤ ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
            sys.M (k + 1) ω (sys.fastIter k ω)‖ + ‖sys.fastIter k ω‖ := norm_sub_le _ _
      _ ≤ (sys.K + sys.α * ‖sys.fastIter k ω‖) + ‖sys.fastIter k ω‖ :=
          add_le_add (hF_bd k hkN) le_rfl
      _ = sys.K + (1 + sys.α) * ‖sys.fastIter k ω‖ := by ring
      _ ≤ sys.K + (1 + sys.α) * R := by
          have := sys.hα_nn
          gcongr
  have hlam_bd : ∀ k ∈ Finset.Icc n₀ m,
      |sys.slowIter (k + 1) ω - sys.slowIter k ω| ≤
        sys.a' k * (|sys.f 0| + sys.L₄ * R) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hkN : sys.threshold ≤ k := hn₀N.trans hk_mem.1
    have hk1 : 1 ≤ k := sys.one_le_threshold.trans hkN
    have hlam_mem : sys.slowIter k ω ∈ Set.Icc (-sys.g) sys.g := sys.slowIter_mem_Icc hk1 ω
    have hxk_norm : ‖sys.fastIter k ω‖ ≤ R := hx_bd k hkN
    have hf_bd : |sys.f (sys.fastIter k ω)| ≤ |sys.f 0| + sys.L₄ * R := by
      calc |sys.f (sys.fastIter k ω)|
          ≤ |sys.f (sys.fastIter k ω) - sys.f 0| + |sys.f 0| := by
            simpa [sub_add_cancel] using abs_add_le (sys.f (sys.fastIter k ω) - sys.f 0) (sys.f 0)
        _ ≤ sys.L₄ * ‖sys.fastIter k ω - 0‖ + |sys.f 0| :=
            add_le_add (sys.hf_lip _ _) le_rfl
        _ ≤ sys.L₄ * R + |sys.f 0| := by
            rw [sub_zero]
            have := sys.hL₄
            gcongr
        _ = |sys.f 0| + sys.L₄ * R := add_comm _ _
    calc |sys.slowIter (k + 1) ω - sys.slowIter k ω|
        = |sys.Γ (sys.slowIter k ω + sys.a' k * sys.f (sys.fastIter k ω)) -
            sys.Γ (sys.slowIter k ω)| := by
          rw [sys.slowIter_succ, sys.hΓ_fix (sys.slowIter k ω) hlam_mem]
      _ ≤ |(sys.slowIter k ω + sys.a' k * sys.f (sys.fastIter k ω)) - sys.slowIter k ω| :=
          sys.hΓ_lip _ _
      _ = |sys.a' k * sys.f (sys.fastIter k ω)| := by ring_nf
      _ = sys.a' k * |sys.f (sys.fastIter k ω)| := by
          rw [abs_mul, abs_of_nonneg (sys.ha'_nn k)]
      _ ≤ sys.a' k * (|sys.f 0| + sys.L₄ * R) :=
          mul_le_mul_of_nonneg_left hf_bd (sys.ha'_nn k)
  have hmain := sys.norm_poissonRem_le hMV hLVw hLVx hLVlam
    hV_bd hV_lip_w hV_lip_x hV_lip_lam hn₀N hn₀m ω hx_ball hstep_bd hlam_bd
  simpa only [C_rem, mul_comm (sys.a n₀)] using hmain

/-- Coordinatewise integrability and conditional-mean vanishing
`μ[fun ω ↦ markovMDS (r + 1) ω ℓ | ℱ_r] =ᵐ 0` whenever `fastIter r` is a.s. bounded (`r ≥ 1`). -/
theorem integrable_and_condExp_markovMDS_succ_apply {R M_V : ℝ} (hMV : 0 ≤ M_V)
    (hV_bd : ∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
        ‖sys.poissonPotential w x i lam‖ ≤ M_V)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hxr_bd : ∀ᵐ ω ∂sys.μ, ‖sys.fastIter r ω‖ ≤ R) (ℓ : ι) :
    Integrable (fun ω ↦ sys.markovMDS (r + 1) ω ℓ) sys.μ ∧
      sys.μ[fun ω ↦ sys.markovMDS (r + 1) ω ℓ | sys.ℱ r] =ᵐ[sys.μ] 0 := by
  have hm_all : Measurable (fun ω ↦ sys.markovMDS (r + 1) ω ℓ) :=
    (WeightedSupFun.continuous_apply ℓ).measurable.comp
      ((sys.measurable_markovMDS (r + 1)).mono (sys.ℱ.le' (r + 1)) le_rfl)
  have hae_bd : ∀ᵐ ω ∂sys.μ, |sys.markovMDS (r + 1) ω ℓ| ≤ 2 * maxWeight v * M_V := by
    filter_upwards [hxr_bd] with ω hω
    have hmem : sys.fastIter r ω ∈ Metric.closedBall (0 : WeightedSupFun ι v) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hω
    exact sys.abs_markovMDS_succ_apply_le hMV hV_bd hr1 ω hmem ℓ
  have hint_mds : Integrable (fun ω ↦ sys.markovMDS (r + 1) ω ℓ) sys.μ :=
    Integrable.of_bound hm_all.aestronglyMeasurable (2 * maxWeight v * M_V)
      (hae_bd.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  refine ⟨hint_mds, ?_⟩
  let g : Ω → S → ℝ := fun ω j ↦
    sys.poissonPotential (sys.fastIter r ω) (sys.fastIter r ω) j (sys.slowIter r ω) ℓ
  obtain ⟨hg_meas_r, hg_sm, hPj_meas_r, hsum_meas⟩ :=
    stronglyMeasurable_poisson_apply_aux (sys.ℱ r) sys.P sys.poissonPotential
      (sys.fastIter r) (sys.slowIter r) (sys.Y r) ℓ
      sys.continuous_P_entry sys.continuous_poissonPotential
      (sys.measurable_fastIter r) (sys.measurable_slowIter r) (sys.hY_meas r)
  have hg_int : ∀ j : S, Integrable (fun ω ↦ g ω j) sys.μ := fun j ↦ by
    have hm_j : Measurable (fun ω ↦ g ω j) := (hg_meas_r j).mono (sys.ℱ.le' r) le_rfl
    refine Integrable.of_bound hm_j.aestronglyMeasurable (maxWeight v * M_V) ?_
    filter_upwards [hxr_bd] with ω hω
    have hmem : sys.fastIter r ω ∈ Metric.closedBall (0 : WeightedSupFun ι v) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hω
    have hlam_mem : sys.slowIter r ω ∈ Set.Icc (-sys.g) sys.g := sys.slowIter_mem_Icc hr1 ω
    rw [Real.norm_eq_abs]
    calc |g ω j|
        ≤ ‖sys.poissonPotential (sys.fastIter r ω) (sys.fastIter r ω) j
            (sys.slowIter r ω)‖ * v ℓ :=
          WeightedSupFun.abs_apply_le_norm_mul _ ℓ
      _ ≤ M_V * maxWeight v :=
          mul_le_mul (hV_bd _ hmem _ hmem _ hlam_mem j) (weight_le_maxWeight v ℓ)
            (MeasureTheory.isPosWeight_pos v ℓ).le hMV
      _ = maxWeight v * M_V := mul_comm _ _
  have hsum_int : Integrable
      (fun ω ↦ ∑ j : S, sys.P (sys.fastIter r ω) (sys.Y r ω) j * g ω j) sys.μ := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hP_bdd : ∀ ω, ‖sys.P (sys.fastIter r ω) (sys.Y r ω) j‖ ≤ 1 := fun ω ↦ by
      have hs := (sys.hP_uni (sys.fastIter r ω)).isStochasticMatrix
      rw [Real.norm_eq_abs, abs_of_nonneg (hs.nonneg _ _)]
      exact (Finset.single_le_sum (fun b _ ↦ hs.nonneg _ b) (Finset.mem_univ j)).trans_eq
        (hs.row_sum _)
    have hPj_meas : Measurable (fun ω ↦ sys.P (sys.fastIter r ω) (sys.Y r ω) j) :=
      (hPj_meas_r j).mono (sys.ℱ.le' r) le_rfl
    exact (hg_int j).bdd_mul hPj_meas.aestronglyMeasurable (ae_of_all sys.μ hP_bdd)
  have hY1_int : Integrable (fun ω ↦ g ω (sys.Y (r + 1) ω)) sys.μ := by
    have heq_mds : (fun ω ↦ g ω (sys.Y (r + 1) ω)) =
        fun ω ↦ sys.markovMDS (r + 1) ω ℓ +
          ∑ j : S, sys.P (sys.fastIter r ω) (sys.Y r ω) j * g ω j := by
      ext ω
      dsimp only [markovMDS, g]
      rw [WeightedSupFun.coe_sub, sum_apply_eq]
      have h_eq : ∑ j : S, (sys.P (sys.fastIter r ω) (sys.Y r ω) j •
          sys.poissonPotential (sys.fastIter r ω) (sys.fastIter r ω) j (sys.slowIter r ω)) ℓ =
          ∑ j : S, sys.P (sys.fastIter r ω) (sys.Y r ω) j * g ω j :=
        Finset.sum_congr rfl fun j _ ↦ WeightedSupFun.coe_smul _ _ _
      rw [h_eq]
      ring
    rw [heq_mds]
    exact hint_mds.add hsum_int
  have hce_Y1 := sys.condExp_sum_indicator_eq g hg_sm hg_int
  have hce_sum :
      sys.μ[fun ω ↦ ∑ j : S, sys.P (sys.fastIter r ω) (sys.Y r ω) j * g ω j | sys.ℱ r] =
        fun ω ↦ ∑ j : S, sys.P (sys.fastIter r ω) (sys.Y r ω) j * g ω j :=
    condExp_of_stronglyMeasurable (sys.ℱ.le' r) hsum_meas hsum_int
  have hsub_eq : (fun ω ↦ sys.markovMDS (r + 1) ω ℓ) =
      (fun ω ↦ g ω (sys.Y (r + 1) ω)) -
        fun ω ↦ ∑ j : S, sys.P (sys.fastIter r ω) (sys.Y r ω) j * g ω j := by
    ext ω
    dsimp only [markovMDS, g, Pi.sub_apply]
    rw [WeightedSupFun.coe_sub, sum_apply_eq]
    rfl
  rw [hsub_eq]
  filter_upwards [condExp_sub hY1_int hsum_int (sys.ℱ r), hce_Y1] with ω hsub h1
  simp [hsub, h1, hce_sum]

end PoissonRemainder

end CoupledMarkovSA

end Papers.arxiv_2206_03328
