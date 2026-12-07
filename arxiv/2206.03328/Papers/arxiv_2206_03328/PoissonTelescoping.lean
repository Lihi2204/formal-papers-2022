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

public import «Papers».arxiv_2206_03328.PoissonDecomposition

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Poisson Remainder Bounds and Martingale-Difference Properties

Proves continuity of `P` and `poissonPotential`, `ℱ_k`-measurability of `markovMDS k`, the
exact indicator-sum conditional expectation lemma for a finite-state controlled Markov transition
`Y_{m+1}` given `ℱ_m`, and the single-step Poisson telescoping identity
`noise_sub_markovMDS_succ_eq`.

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.continuous_P_entry`: continuity of `w ↦ P w i j`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.continuous_poissonPotential`: continuity of
  `(w, x, λ) ↦ poissonPotential w x s λ` on `(WeightedSupFun ι v × WeightedSupFun ι v) × ℝ`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.measurable_markovMDS`: `ℱ_k`-measurability of
  `markovMDS k`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.condExp_sum_indicator_eq`: conditional expectation
  formula `μ[g(·, Y_{m+1}) | ℱ_m] =ᵐ ∑_j P_{x_m}(Y_m, j) g(·, j)`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.noise_sub_markovMDS_succ_eq`: single-step Poisson
  telescoping identity `F(x_m, Y_m, λ_m) - ∑_j π_{x_m}(j) F(x_m, j, λ_m) - markovMDS (m + 1) =
  V(x_m, x_m, Y_m, λ_m) - V(x_m, x_m, Y_{m+1}, λ_m)`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 4.1 (`\label{chandak_th}`, lines 281–300): continuity, adaptedness, and Markov
    transition conditional expectation identities for the Poisson telescoping step.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators MeasureTheory Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section PoissonTelescoping

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Continuity of `w ↦ P w i j` for fixed `i, j : S`. -/
lemma continuous_P_entry (i j : S) : Continuous (fun w ↦ sys.P w i j) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  rcases eq_or_lt_of_le sys.hL₁ with hL0 | hLpos
  · refine ⟨1, zero_lt_one, fun w' _ ↦ ?_⟩
    have hsum := sys.hP_lip w' w i
    rw [← hL0, zero_mul] at hsum
    have hij : |sys.P w' i j - sys.P w i j| ≤ 0 :=
      (Finset.single_le_sum (f := fun b : S ↦ |sys.P w' i b - sys.P w i b|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hsum
    simpa [Real.dist_eq, abs_eq_zero.mp (le_antisymm hij (abs_nonneg _))] using hε
  · refine ⟨ε / sys.L₁, div_pos hε hLpos, fun w' hw' ↦ ?_⟩
    rw [dist_eq_norm] at hw'
    rw [Real.dist_eq]
    have hij : |sys.P w' i j - sys.P w i j| ≤ sys.L₁ * ‖w' - w‖ :=
      (Finset.single_le_sum (f := fun b : S ↦ |sys.P w' i b - sys.P w i b|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (sys.hP_lip w' w i)
    calc |sys.P w' i j - sys.P w i j| ≤ sys.L₁ * ‖w' - w‖ := hij
      _ < sys.L₁ * (ε / sys.L₁) := mul_lt_mul_of_pos_left hw' hLpos
      _ = ε := mul_div_cancel₀ ε hLpos.ne'

/-- Continuity of `(w, x, λ) ↦ poissonPotential w x s λ` for each fixed `s : S`. -/
lemma continuous_poissonPotential (s : S) :
    Continuous (fun p : (WeightedSupFun ι v × WeightedSupFun ι v) × ℝ ↦
      sys.poissonPotential p.1.1 p.1.2 s p.2) := by
  simp only [poissonPotential_def]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hP_cont : Continuous sys.P :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ sys.continuous_P_entry a b
  have hsf_cont : Continuous (fun p : (WeightedSupFun ι v × WeightedSupFun ι v) × ℝ ↦
      shiftedFundMatrix (sys.P p.1.1) s j) := by
    have hsf_w : Continuous (fun w : WeightedSupFun ι v ↦ shiftedFundMatrix (sys.P w) s j) := by
      rw [continuous_iff_continuousAt]
      intro w
      have hsf : ContinuousAt (shiftedFundMatrix (S := S)) (sys.P w) :=
        continuousAt_shiftedFundMatrix (sys.hP_uni w)
      have h1 : ContinuousAt (fun Q : Matrix S S ℝ ↦ shiftedFundMatrix Q s j) (sys.P w) :=
        (continuous_apply j).continuousAt.comp ((continuous_apply s).continuousAt.comp hsf)
      exact h1.comp (hP_cont.continuousAt (x := w))
    exact hsf_w.comp (continuous_fst.comp continuous_fst)
  have hF_cont : Continuous (fun p : (WeightedSupFun ι v × WeightedSupFun ι v) × ℝ ↦
      sys.F p.1.2 j p.2) :=
    (sys.continuous_F_uncurry j).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact hsf_cont.smul hF_cont

end PoissonTelescoping

section MeasurableMarkovHelpers

private lemma measurable_markovMDS_aux {Ω ι S : Type*}
    [Finite ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : WeightedSupFun ι v → Matrix S S ℝ)
    (V : WeightedSupFun ι v → WeightedSupFun ι v → S → ℝ → WeightedSupFun ι v)
    (mFk mFk1 : MeasurableSpace Ω) (hle : mFk ≤ mFk1)
    (hP_cont : ∀ i j, Continuous (fun w ↦ P w i j))
    (hV_cont : ∀ s, Continuous (fun p : (WeightedSupFun ι v × WeightedSupFun ι v) × ℝ ↦
      V p.1.1 p.1.2 s p.2))
    (xk : Ω → WeightedSupFun ι v) (lamk : Ω → ℝ) (Yk Yk1 : Ω → S)
    (hx : @Measurable Ω (WeightedSupFun ι v) mFk _ xk)
    (hlam : @Measurable Ω ℝ mFk _ lamk)
    (hYk : @Measurable Ω S mFk _ Yk)
    (hYk1 : @Measurable Ω S mFk1 _ Yk1) :
    @Measurable Ω (WeightedSupFun ι v) mFk1 _ (fun ω ↦
      V (xk ω) (xk ω) (Yk1 ω) (lamk ω) -
        ∑ j : S, P (xk ω) (Yk ω) j • V (xk ω) (xk ω) j (lamk ω)) := by
  classical
  let _instι : Fintype ι := Fintype.ofFinite ι
  let _instSC : SecondCountableTopology (WeightedSupFun ι v) :=
    UniformSpace.secondCountable_of_separable (WeightedSupFun ι v)
  let _instProdOM : OpensMeasurableSpace (WeightedSupFun ι v × WeightedSupFun ι v) :=
    inferInstance
  let _instProdOM3 :
      OpensMeasurableSpace ((WeightedSupFun ι v × WeightedSupFun ι v) × ℝ) :=
    inferInstance
  let _mΩ' : MeasurableSpace Ω := mFk1
  have hxk1 : Measurable xk := hx.mono hle le_rfl
  have hlamk1 : Measurable lamk := hlam.mono hle le_rfl
  have hYkm : Measurable Yk := hYk.mono hle le_rfl
  have hV_s : ∀ s : S, Measurable (fun ω ↦ V (xk ω) (xk ω) s (lamk ω)) := fun s ↦
    (hV_cont s).measurable.comp ((hxk1.prodMk hxk1).prodMk hlamk1)
  have hV_Y : Measurable (fun ω ↦ V (xk ω) (xk ω) (Yk1 ω) (lamk ω)) := by
    have heq : (fun ω ↦ V (xk ω) (xk ω) (Yk1 ω) (lamk ω)) =
        fun ω ↦ ∑ s : S, if Yk1 ω = s then V (xk ω) (xk ω) s (lamk ω) else 0 := by
      ext ω
      rw [Finset.sum_eq_single (Yk1 ω)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [heq]
    refine (Finset.univ : Finset S).induction_on measurable_const fun a t hat ih ↦ ?_
    simp_rw [Finset.sum_insert hat]
    have hset : MeasurableSet {ω | Yk1 ω = a} := hYk1 (measurableSet_singleton a)
    exact continuous_add.measurable.comp ((Measurable.ite hset (hV_s a) measurable_const).prodMk ih)
  have hP_sum : Measurable (fun ω ↦
      ∑ j : S, P (xk ω) (Yk ω) j • V (xk ω) (xk ω) j (lamk ω)) := by
    refine (Finset.univ : Finset S).induction_on measurable_const fun j t hjt ih ↦ ?_
    simp_rw [Finset.sum_insert hjt]
    have hP_j : Measurable (fun ω ↦ P (xk ω) (Yk ω) j) := by
      have heqP : (fun ω ↦ P (xk ω) (Yk ω) j) =
          fun ω ↦ ∑ s : S, if Yk ω = s then P (xk ω) s j else 0 := by
        ext ω
        rw [Finset.sum_eq_single (Yk ω)]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [heqP]
      refine (Finset.univ : Finset S).induction_on measurable_const fun a s has ihP ↦ ?_
      simp_rw [Finset.sum_insert has]
      have hset : MeasurableSet {ω | Yk ω = a} := hYkm (measurableSet_singleton a)
      exact continuous_add.measurable.comp
        ((Measurable.ite hset ((hP_cont a j).measurable.comp hxk1) measurable_const).prodMk ihP)
    exact continuous_add.measurable.comp ((hP_j.smul (hV_s j)).prodMk ih)
  exact continuous_sub.measurable.comp (hV_Y.prodMk hP_sum)

end MeasurableMarkovHelpers

section PoissonTelescopingCondExp

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

omit [Fintype ι] [Nonempty ι] [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma condExp_finset_sum_aux (μ : Measure Ω) (mF : MeasurableSpace Ω)
    {t : Finset S} (f : S → Ω → ℝ) (hf : ∀ j ∈ t, Integrable (f j) μ) :
    μ[fun ω ↦ ∑ j ∈ t, f j ω | mF] =ᵐ[μ] fun ω ↦ ∑ j ∈ t, μ[f j | mF] ω := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun ω ↦ ∑ j ∈ t, f j ω) μ :=
      integrable_finsetSum t fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : μ[fun ω ↦ f a ω + ∑ j ∈ t, f j ω | mF] =ᵐ[μ]
        fun ω ↦ μ[f a | mF] ω + μ[fun ω' ↦ ∑ j ∈ t, f j ω' | mF] ω :=
      condExp_add ha_int ht_int mF
    filter_upwards [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] with ω hω1 hω2
    rw [hω1, hω2]

/-- `ℱ_k`-measurability of `markovMDS k`. -/
lemma measurable_markovMDS (k : ℕ) :
    Measurable[sys.ℱ k] (sys.markovMDS k) := by
  cases k with
  | zero =>
    change Measurable[sys.ℱ 0] (fun _ ↦ (0 : WeightedSupFun ι v))
    exact measurable_const
  | succ m =>
    exact measurable_markovMDS_aux sys.P sys.poissonPotential
      (sys.ℱ m) (sys.ℱ (m + 1)) (sys.ℱ.mono (Nat.le_succ m))
      sys.continuous_P_entry sys.continuous_poissonPotential
      (sys.fastIter m) (sys.slowIter m) (sys.Y m) (sys.Y (m + 1))
      (sys.measurable_fastIter m) (sys.measurable_slowIter m) (sys.hY_meas m) (sys.hY_meas (m + 1))

/-- Exact indicator-sum conditional expectation helper for a finite-state controlled Markov
transition `Y_{m+1}` given `ℱ_m`. -/
lemma condExp_sum_indicator_eq {m : ℕ} (g : Ω → S → ℝ)
    (hg_meas : ∀ j : S, StronglyMeasurable[sys.ℱ m] (fun ω ↦ g ω j))
    (hg_int : ∀ j : S, Integrable (fun ω ↦ g ω j) sys.μ) :
    sys.μ[fun ω ↦ g ω (sys.Y (m + 1) ω) | sys.ℱ m] =ᵐ[sys.μ]
      fun ω ↦ ∑ j : S, sys.P (sys.fastIter m ω) (sys.Y m ω) j * g ω j := by
  have heq : (fun ω ↦ g ω (sys.Y (m + 1) ω)) =
      fun ω ↦ ∑ j : S, ({ω' | sys.Y (m + 1) ω' = j}.indicator (1 : Ω → ℝ) ω) * g ω j := by
    ext ω
    rw [Finset.sum_eq_single (sys.Y (m + 1) ω)]
    · simp
    · intro j _ hj
      simp [Set.indicator_of_notMem, hj.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hint_term : ∀ j : S, Integrable
      (fun ω ↦ {ω' | sys.Y (m + 1) ω' = j}.indicator (1 : Ω → ℝ) ω * g ω j) sys.μ := fun j ↦ by
    have hm : MeasurableSet {ω' | sys.Y (m + 1) ω' = j} :=
      sys.ℱ.le' (m + 1) _ (sys.hY_meas (m + 1) (measurableSet_singleton j))
    refine (hg_int j).bdd_mul (c := (1 : ℝ))
      (stronglyMeasurable_const.indicator hm).aestronglyMeasurable
      (ae_of_all sys.μ fun ω ↦ ?_)
    by_cases hω : sys.Y (m + 1) ω = j <;> simp [hω]
  have hsum_ce := condExp_finset_sum_aux sys.μ (sys.ℱ m)
    (t := Finset.univ)
    (f := fun j ω ↦ {ω' | sys.Y (m + 1) ω' = j}.indicator (1 : Ω → ℝ) ω * g ω j)
    fun j _ ↦ hint_term j
  have h_each : ∀ j : S,
      sys.μ[fun ω ↦ {ω' | sys.Y (m + 1) ω' = j}.indicator (1 : Ω → ℝ) ω * g ω j | sys.ℱ m]
        =ᵐ[sys.μ] fun ω ↦ sys.P (sys.fastIter m ω) (sys.Y m ω) j * g ω j := fun j ↦ by
    have hm_ind : Integrable ({ω' | sys.Y (m + 1) ω' = j}.indicator (1 : Ω → ℝ)) sys.μ :=
      (integrable_const (1 : ℝ)).indicator
        (sys.ℱ.le' (m + 1) _ (sys.hY_meas (m + 1) (measurableSet_singleton j)))
    have hpull := condExp_mul_of_aestronglyMeasurable_right (hg_meas j).aestronglyMeasurable
      (hint_term j) hm_ind
    filter_upwards [hpull, sys.hY_markov m j] with ω hp hm_eq
    change sys.μ[{ω' | sys.Y (m + 1) ω' = j}.indicator (1 : Ω → ℝ) * (fun ω' ↦ g ω' j) | sys.ℱ m]
      ω = sys.P (sys.fastIter m ω) (sys.Y m ω) j * g ω j
    rw [hp, Pi.mul_apply, hm_eq]
    rfl
  have h_all : ∀ᵐ ω ∂sys.μ, ∀ j : S,
      sys.μ[fun ω' ↦ {ω'' | sys.Y (m + 1) ω'' = j}.indicator (1 : Ω → ℝ) ω' * g ω' j |
        sys.ℱ m] ω =
        sys.P (sys.fastIter m ω) (sys.Y m ω) j * g ω j :=
    ae_all_iff.mpr h_each
  rw [heq]
  filter_upwards [hsum_ce, h_all] with ω hce hall
  rw [hce]
  exact Finset.sum_congr rfl fun j _ ↦ hall j

/-- Exact Poisson telescoping step for `a_m = ∑_{m=n₀}^n`: expresses
`F(x_m, Y_m, λ_m) - ∑_j π_{x_m}(j) • F(x_m, j, λ_m) - markovMDS (m + 1)`
as `V(x_m, x_m, Y_m, λ_m) - V(x_m, x_m, Y_{m+1}, λ_m)`!
Therefore `∑_{m=n₀}^n χ(n, m + 1) a(m) [F - F̄] = ∑_{m=n₀}^n χ(n, m + 1) a(m) markovMDS (m + 1)`
plus boundary and increment-difference telescoping terms of size `O(a(n₀)) + O(ε̄(n₀))`! -/
lemma noise_sub_markovMDS_succ_eq (m : ℕ) (ω : Ω) :
    (sys.F (sys.fastIter m ω) (sys.Y m ω) (sys.slowIter m ω) -
        ∑ j : S, sys.stationary (sys.fastIter m ω) j •
          sys.F (sys.fastIter m ω) j (sys.slowIter m ω)) -
      sys.markovMDS (m + 1) ω =
      sys.poissonPotential (sys.fastIter m ω) (sys.fastIter m ω) (sys.Y m ω)
          (sys.slowIter m ω) -
        sys.poissonPotential (sys.fastIter m ω) (sys.fastIter m ω) (sys.Y (m + 1) ω)
          (sys.slowIter m ω) := by
  have hp := sys.poissonPotential_sub_sum_smul (sys.fastIter m ω) (sys.fastIter m ω)
    (sys.Y m ω) (sys.slowIter m ω)
  dsimp only [markovMDS]
  rw [← hp]
  abel

end PoissonTelescopingCondExp

end CoupledMarkovSA

end Papers.arxiv_2206_03328
