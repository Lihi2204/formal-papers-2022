module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12695.PoissonThinning
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum

/-!
# Single-Sub-Aisle Compound-Maximum Laplace-Stieltjes Transforms and Expectations

This module derives closed-form Laplace-Stieltjes transforms and first-moment formulas for
single-sub-aisle order picking observables under a Poisson order arrival process.

## Main declarations

* `Papers.arxiv_2207_12695.subAisleLSTFormula`: closed-form single-sub-aisle
  Laplace-Stieltjes transform expression.
* `Papers.arxiv_2207_12695.hasLaw_subAislePickTimeSum_compoundPoisson`,
  `Papers.arxiv_2207_12695.rvLST_subAislePickTimeSum`: compound Poisson law and LST of
  sub-aisle pick-time sums.
* `Papers.arxiv_2207_12695.integral_indicator_subAisleCount_pos_exp`,
  `Papers.arxiv_2207_12695.rvLST_indicator_subAisleCount`,
  `Papers.arxiv_2207_12695.rvLST_mul_furthestPickLoc_add_subAislePickTimeSum`,
  `Papers.arxiv_2207_12695.rvLST_two_mul_furthestPickLoc_add_subAislePickTimeSum`,
  `Papers.arxiv_2207_12695.rvLST_furthestPickLoc`: event-split and unconditional
  single-sub-aisle Laplace-Stieltjes transforms.
* `Papers.arxiv_2207_12695.integral_subAisleCount`,
  `Papers.arxiv_2207_12695.integral_furthestPickLoc`,
  `Papers.arxiv_2207_12695.integral_subAislePickTimeSum`,
  `Papers.arxiv_2207_12695.integral_indicator_subAisleCount`: single-sub-aisle expectations.

## Source correspondence

* Single-sub-aisle event-split and compound-maximum LST derivation: ,
  .

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Measure Set Filter Convexity ProbabilityTheory
open scoped ENNReal NNReal Topology Nat ProbabilityTheory

namespace Papers.arxiv_2207_12695

private lemma measurable_subAisleTripleMap :
    Measurable fun z : ℕ × (ℕ → ℝ × ℝ) ↦
      (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1), ∑ m ∈ Finset.range z.1, (z.2 m).2) :=
  measurable_from_prod_countable_right fun n ↦ measurable_const.prodMk (Measurable.prodMk
    (by induction n with
      | zero => simp [measurable_const]
      | succ n ih =>
        exact (show (fun x : ℕ → ℝ × ℝ ↦ (Finset.range (n + 1)).fold max 0 (fun m ↦ (x m).1)) =
            fun x ↦ max (x n).1 ((Finset.range n).fold max 0 (fun m ↦ (x m).1)) by
            ext x; rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]) ▸
          (measurable_fst.comp (measurable_pi_apply n)).max ih)
    (Finset.measurable_sum (Finset.range n) fun m _ ↦ measurable_snd.comp (measurable_pi_apply m)))


/-! ### Master single-sub-aisle LST and expectation formulas -/

/-- Closed-form LST expression for a single sub-aisle linear combination. -/
noncomputable def subAisleLSTFormula (r α β : ℝ) (F : ℝ → ℝ) (μP : Measure ℝ) (s : ℝ) : ℝ :=
  Real.exp (-r - β * s) * (Real.exp (r * laplaceStieltjes μP s - α * s) +
    (α * s) * ∫ x in (0 : ℝ)..1, Real.exp (-(α * s) * x + r * laplaceStieltjes μP s * F x))

theorem subAisleLSTFormula_def (r α β : ℝ) (F : ℝ → ℝ) (μP : Measure ℝ) (s : ℝ) :
    subAisleLSTFormula r α β F μP s = Real.exp (-r - β * s) *
      (Real.exp (r * laplaceStieltjes μP s - α * s) + (α * s) *
        ∫ x in (0 : ℝ)..1, Real.exp (-(α * s) * x + r * laplaceStieltjes μP s * F x)) := by rfl

@[simp, grind =]
theorem subAisleLSTFormula_zero (r α β : ℝ) (F : ℝ → ℝ) (μP : Measure ℝ)
    [IsProbabilityMeasure μP] : subAisleLSTFormula r α β F μP 0 = 1 := by
  simp [subAisleLSTFormula_def, ← Real.exp_add]

section SubAisleLSTAndMoments

private def foldFin : ∀ k : ℕ, (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, f => max (f (Fin.last k)) (foldFin k (Fin.init f))

private lemma measurable_foldFin : ∀ k : ℕ, Measurable (foldFin k)
  | 0 => measurable_const
  | k + 1 => (measurable_pi_apply (Fin.last k)).max
      ((measurable_foldFin k).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc))

private lemma fold_range_eq_foldFin (k : ℕ) (x : ℕ → ℝ) :
    (Finset.range k).fold max 0 x = foldFin k (fun j : Fin k ↦ x j) := by
  induction k with
  | zero => simp [foldFin]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, ih]
    simp [foldFin, show (Fin.init fun j : Fin (k + 1) ↦ x j) = fun j : Fin k ↦ x j by
      ext; simp [Fin.init]]

private lemma infinitePi_map_fin {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun z (j : Fin n) ↦ z j) =
      Measure.pi fun _ : Fin n ↦ μ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1) (.univ_pi hs),
    show (fun (z : ℕ → α) (j : Fin n) ↦ z j) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range n) (fun m ↦ if hm : m < n then s ⟨m, hm⟩ else Set.univ) by
      ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        Finset.mem_range]
      exact ⟨fun h m hm ↦ by rw [dite_eq_left hm]; exact h ⟨m, hm⟩,
        fun h ⟨m, hm⟩ ↦ by simpa only [dite_eq_left hm] using h m hm⟩,
    Measure.infinitePi_pi _ fun m hm ↦ by simp [Finset.mem_range.mp hm, hs],
    Finset.prod_fin_eq_prod_range]
  exact Finset.prod_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]

private lemma map_fold_sum_infinitePi {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ.prod ν).map
        (fun z : ℕ → ℝ × ℝ ↦
          ((Finset.range n).fold max 0 (fun m ↦ (z m).1), ∑ m ∈ Finset.range n, (z m).2)) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map
          (fun x : ℕ → ℝ ↦ (Finset.range n).fold max 0 x)).prod (ν.convolutionPower n) := by
  have hsum_eq (x : ℕ → ℝ) : ∑ m ∈ Finset.range n, x m = ∑ j : Fin n, x j := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [dite_eq_left (Finset.mem_range.mp hm)]
  let pairFin (w : Fin n → ℝ × ℝ) : ℝ × ℝ := (foldFin n (fun j ↦ (w j).1), ∑ j : Fin n, (w j).2)
  have hpairFin_meas : Measurable pairFin :=
    ((measurable_foldFin n).comp (measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp (measurable_pi_apply j))).prodMk
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_snd.comp (measurable_pi_apply j))
  have hlhs : (Measure.infinitePi fun _ : ℕ ↦ μ.prod ν).map
      (fun z : ℕ → ℝ × ℝ ↦
        ((Finset.range n).fold max 0 (fun m ↦ (z m).1), ∑ m ∈ Finset.range n, (z m).2)) =
      (Measure.pi fun _ : Fin n ↦ μ.prod ν).map pairFin := by
    rw [show (fun z : ℕ → ℝ × ℝ ↦
        ((Finset.range n).fold max 0 (fun m ↦ (z m).1), ∑ m ∈ Finset.range n, (z m).2)) =
        pairFin ∘ (fun z (j : Fin n) ↦ z j) from funext fun z ↦
        Prod.ext (fold_range_eq_foldFin n (fun m ↦ (z m).1)) (hsum_eq (fun m ↦ (z m).2)),
      ← Measure.map_map hpairFin_meas (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1),
      infinitePi_map_fin (μ.prod ν) n]
  have hrhs1 : (Measure.infinitePi fun _ : ℕ ↦ μ).map
      (fun x : ℕ → ℝ ↦ (Finset.range n).fold max 0 x) =
      (Measure.pi fun _ : Fin n ↦ μ).map (foldFin n) := by
    rw [show (fun x : ℕ → ℝ ↦ (Finset.range n).fold max 0 x) =
        foldFin n ∘ (fun x (j : Fin n) ↦ x j) from funext (fold_range_eq_foldFin n),
      ← Measure.map_map (measurable_foldFin n)
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1), infinitePi_map_fin μ n]
  have hsumFin_meas : Measurable fun y : Fin n → ℝ ↦ ∑ j : Fin n, y j :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  rw [hlhs, hrhs1, show ν.convolutionPower n =
      (Measure.pi fun _ : Fin n ↦ ν).map (fun y : Fin n → ℝ ↦ ∑ j : Fin n, y j) by
      simpa only [Fintype.card_fin] using
        (Measure.map_sum_pi_eq_convolutionPower (ι := Fin n) ν).symm,
    Measure.map_prod_map _ _ (measurable_foldFin n) hsumFin_meas,
    ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ ↦ μ) (fun _ ↦ ν)).map_eq,
    Measure.map_map ((measurable_foldFin n).prodMap hsumFin_meas)
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable]; rfl

private lemma laplaceStieltjes_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (n : ℕ) (s : ℝ) : laplaceStieltjes (ν.convolutionPower n) s = (laplaceStieltjes ν s) ^ n := by
  induction n with
  | zero => rw [Measure.convolutionPower_zero, pow_zero, laplaceStieltjes_def]; simp
  | succ n ih =>
    have hexp_meas : Measurable fun x : ℝ ↦ Real.exp (-s * x) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    rw [Measure.convolutionPower_succ, Measure.conv, laplaceStieltjes_def,
      integral_map measurable_add.aemeasurable hexp_meas.aestronglyMeasurable,
      show (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 + p.2))) =
        fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * Real.exp (-s * p.2) by
        ext p; rw [← Real.exp_add]; ring_nf,
      integral_prod_mul (f := fun a : ℝ ↦ Real.exp (-s * a)) (g := fun b : ℝ ↦ Real.exp (-s * b)),
      ← laplaceStieltjes_def, ← laplaceStieltjes_def, ih, pow_succ]

private lemma integral_exp_fold_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (t : ℝ) :
    ∫ w, Real.exp (-t * w)
        ∂((Measure.infinitePi fun _ : ℕ ↦ μ).map
          (fun x : ℕ → ℝ ↦ (Finset.range n).fold max 0 x)) =
      Real.exp (-t) + t * ∫ x in (0 : ℝ)..1, (μ.real (Set.Iic x)) ^ n * Real.exp (-t * x) := by
  let ρ₁ := Measure.infinitePi fun _ : ℕ ↦ μ
  let Y (x : ℕ → ℝ) : ℝ := (Finset.range n).fold max 0 x
  have hY_meas : Measurable Y := by
    rw [show Y = foldFin n ∘ (fun x (j : Fin n) ↦ x j) from funext (fold_range_eq_foldFin n)]
    exact (measurable_foldFin n).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have h0 : 0 ≤ᵐ[ρ₁] Y := Filter.Eventually.of_forall fun x ↦ by
    change 0 ≤ (Finset.range n).fold max 0 x; clear hY_meas Y
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
      exact le_max_of_le_right ihk
  have h1 : Y ≤ᵐ[ρ₁] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_all_iff.mpr fun m ↦
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) m).hasLaw.ae_iff
        isClosed_Icc.measurableSet.mem).mpr hμ] with x hx
    dsimp [Y]; rw [Finset.fold_max_le]; exact ⟨zero_le_one, fun m _ ↦ (hx m).2⟩
  rw [← laplaceStieltjes_def, ← rvLST_eq_of_hasLaw (hasLaw_map hY_meas.aemeasurable),
    rvLST_eq_exp_neg_add_integral_cdf hY_meas.aemeasurable h0 h1 t]
  congr 2; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with x hx
  have hx0 : 0 ≤ x := (by rwa [Set.uIoc_of_le zero_le_one] at hx : x ∈ Set.Ioc 0 1).1.le
  have hset : {z : ℕ → ℝ | Y z ≤ x} = Set.pi (Finset.range n) (fun _ ↦ Set.Iic x) := by
    ext z; simp [Y, Finset.fold_max_le, hx0, Set.mem_pi]
  rw [measureReal_def, hset, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic]
  simp [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, measureReal_def]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι}
  {μP : Measure ℝ} {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ}
  {P : Measure Ω}

/-- Under `IsOrderArrivalProcess`, the total pick time in sub-aisle `i` follows the compound
Poisson distribution `compoundPoissonMeasure (lam * S.prob i).toNNReal μP`. -/
theorem hasLaw_subAislePickTimeSum_compoundPoisson
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    HasLaw (subAislePickTimeSum M subAisle pickTime i)
      (TauCeti.Probability.compoundPoissonMeasure (lam * S.prob i).toNNReal μP) P := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  let r := (lam * S.prob i).toNNReal
  let proj3 : ℕ × ℝ × ℝ → ℝ := Prod.snd ∘ Prod.snd
  have hcomp := (hasLaw_map (X := proj3) (measurable_snd.comp measurable_snd).aemeasurable).fun_comp
    (hasLaw_subAisleTriple h i)
  have htarget : (((poissonMeasure r).prod
      (Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP)).map
      (fun z : ℕ × (ℕ → ℝ × ℝ) ↦
        (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1),
          ∑ m ∈ Finset.range z.1, (z.2 m).2))).map proj3 =
      TauCeti.Probability.compoundPoissonMeasure r μP := by
    rw [Measure.map_map (measurable_snd.comp measurable_snd) measurable_subAisleTripleMap]
    let sndPi (z : ℕ → ℝ × ℝ) (m : ℕ) : ℝ := (z m).2
    have hsndPi_meas : Measurable sndPi :=
      measurable_pi_iff.mpr fun m ↦ measurable_snd.comp (measurable_pi_apply m)
    have hsnd_pi : (Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP).map sndPi =
        Measure.infinitePi fun _ : ℕ ↦ μP := by
      simpa only [(measurePreserving_snd (μ := S.locLaw i) (ν := μP)).map_eq] using
        Measure.infinitePi_map_pi (fun _ : ℕ ↦ (S.locLaw i).prod μP) (fun _ ↦ measurable_snd)
    have hprod_snd : ((poissonMeasure r).prod
        (Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP)).map (Prod.map id sndPi) =
        (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μP) := by
      rw [← Measure.map_prod_map _ _ measurable_id hsndPi_meas, Measure.map_id, hsnd_pi]
    rw [← TauCeti.Probability.map_sum_range_prod_poissonMeasure r μP, ← hprod_snd,
      Measure.map_map (measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun m _ ↦ measurable_pi_apply m)
        (measurable_id.prodMap hsndPi_meas)]; rfl
  rwa [htarget] at hcomp

/-- Laplace-Stieltjes transform of `subAislePickTimeSum`:
$\mathbb{E}[\exp(-s P_i)] = \exp(-\lambda p_i (1 - \widetilde{P}(s)))$ for `0 ≤ s`. -/
theorem rvLST_subAislePickTimeSum
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    rvLST (subAislePickTimeSum M subAisle pickTime i) P s =
      Real.exp (-(lam * S.prob i) * (1 - laplaceStieltjes μP s)) := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  let r := (lam * S.prob i).toNNReal
  have hlaw := hasLaw_subAislePickTimeSum_compoundPoisson h i
  have hf_int : Integrable (fun x : ℝ ↦ Real.exp (-s * x))
      ((poissonMeasure r).bind μP.convolutionPower) := by
    rw [← TauCeti.Probability.compoundPoissonMeasure_def]
    refine Integrable.mono' (integrable_const 1)
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [(hlaw.ae_iff isClosed_Ici.measurableSet.mem).mp
      (ae_subAislePickTimeSum_nonneg h i)] with x hx
    have hx' : 0 ≤ x := hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith
  rw [rvLST_eq_of_hasLaw hlaw, laplaceStieltjes_def, TauCeti.Probability.compoundPoissonMeasure_def,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hf_int,
    show (fun n : ℕ ↦ ∫ x, Real.exp (-s * x) ∂μP.convolutionPower n) =
      fun n : ℕ ↦ (laplaceStieltjes μP s) ^ n by
      ext n; rw [← laplaceStieltjes_def, laplaceStieltjes_convolutionPower n s],
    integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r (laplaceStieltjes μP s)).tsum_eq,
    Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (S.prob_nonneg i))]
  congr 1; ring

/-- Master single-sub-aisle joint Laplace-Stieltjes transform: for `0 ≤ s` and `0 ≤ α`,
$$\mathbb{E}\bigl[\mathbf{1}_{\{N_i \ge 1\}} \exp\bigl(-s(\alpha A_i + \beta + P_i)\bigr)\bigr]
  = \text{subAisleLSTFormula}(\lambda p_i, \alpha, \beta, F_i, \mu_P, s)
    - \exp(-\lambda p_i - \beta s).$$ -/
theorem integral_indicator_subAisleCount_pos_exp
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) {α β s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    ∫ ω, ({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator
        (fun ω ↦ Real.exp (-s * (α * furthestPickLoc M subAisle depth i ω + β +
          subAislePickTimeSum M subAisle pickTime i ω))) ω ∂P =
      subAisleLSTFormula (lam * S.prob i) α β (S.locCDF i) μP s -
        Real.exp (-(lam * S.prob i) - β * s) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  let r := (lam * S.prob i).toNNReal
  have hr : (r : ℝ) = lam * S.prob i :=
    Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (S.prob_nonneg i))
  let g : ℕ × ℝ × ℝ → ℝ := fun t ↦ if 1 ≤ t.1 then Real.exp (-s * (α * t.2.1 + β + t.2.2)) else 0
  have hg_meas : Measurable g := (Real.continuous_exp.measurable.comp (measurable_const.mul
    (((measurable_const.mul (measurable_fst.comp measurable_snd)).add measurable_const).add
      (measurable_snd.comp measurable_snd)))).ite
      ((measurableSet_Ici (a := 1)).preimage measurable_fst) measurable_const
  have hgTrip := (hasLaw_map hg_meas.aemeasurable).fun_comp (hasLaw_subAisleTriple h i)
  rw [show (fun ω ↦ ({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator
      (fun ω ↦ Real.exp (-s * (α * furthestPickLoc M subAisle depth i ω + β +
        subAislePickTimeSum M subAisle pickTime i ω))) ω) =
      fun ω ↦ g (subAisleCount M subAisle i ω, furthestPickLoc M subAisle depth i ω,
        subAislePickTimeSum M subAisle pickTime i ω) by
      ext ω; dsimp [g]; split_ifs with h1 <;> simp [h1],
    hgTrip.integral_eq,
    integral_map hg_meas.aemeasurable (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable,
    integral_map measurable_subAisleTripleMap.aemeasurable hg_meas.aestronglyMeasurable]
  let νseq := Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP
  let pairMap (n : ℕ) (z : ℕ → ℝ × ℝ) : ℝ × ℝ :=
    ((Finset.range n).fold max 0 (fun m ↦ (z m).1), ∑ m ∈ Finset.range n, (z m).2)
  have hpairMap_meas (n : ℕ) : Measurable (pairMap n) :=
    measurable_snd.comp (measurable_subAisleTripleMap.comp (measurable_const.prodMk measurable_id))
  have hprod_int : Integrable (fun z : ℕ × (ℕ → ℝ × ℝ) ↦
      g (z.1, (pairMap z.1 z.2).1, (pairMap z.1 z.2).2)) ((poissonMeasure r).prod νseq) := by
    refine Integrable.mono' (integrable_const (Real.exp (-s * β)))
      (hg_meas.comp measurable_subAisleTripleMap).aestronglyMeasurable ?_
    have hd_one (m : ℕ) : ∀ᵐ z ∂νseq, (z m).1 ∈ Set.Icc (0 : ℝ) 1 :=
      (((measurePreserving_fst (μ := S.locLaw i) (ν := μP)).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (S.locLaw i).prod μP) m)).hasLaw.ae_iff
        isClosed_Icc.measurableSet.mem).mpr (S.ae_mem_Icc_locLaw i)
    have hp_one (m : ℕ) : ∀ᵐ z ∂νseq, 0 ≤ (z m).2 :=
      (((measurePreserving_snd (μ := S.locLaw i) (ν := μP)).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (S.locLaw i).prod μP) m)).hasLaw.ae_iff
        isClosed_Ici.measurableSet.mem).mpr
        ((mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mpr h.pick_Ici)
    filter_upwards [((measurePreserving_snd (μ := poissonMeasure r) (ν := νseq)).hasLaw.ae_iff
      ((Measurable.forall fun m ↦ isClosed_Icc.measurableSet.mem.comp
        (measurable_fst.comp (measurable_pi_apply m))).and
        (Measurable.forall fun m ↦ isClosed_Ici.measurableSet.mem.comp
          (measurable_snd.comp (measurable_pi_apply m))))).mpr
      ((ae_all_iff.mpr hd_one).and (ae_all_iff.mpr hp_one))] with ⟨n, z⟩ ⟨_, hp⟩
    dsimp [g, pairMap]; split_ifs
    · rw [abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      have hfold0 : 0 ≤ (Finset.range n).fold max 0 (fun m ↦ (z m).1) := by
        clear * -; induction n with
        | zero => simp
        | succ k ihk =>
          rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
          exact le_max_of_le_right ihk
      have hsum0 : 0 ≤ ∑ m ∈ Finset.range n, (z m).2 := Finset.sum_nonneg fun m _ ↦ hp m
      have hnonneg_tot := add_nonneg (mul_nonneg hα hfold0) hsum0
      nlinarith
    · rw [abs_zero]; exact Real.exp_nonneg _
  rw [show (fun z : ℕ × (ℕ → ℝ × ℝ) ↦
      g (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1),
        ∑ m ∈ Finset.range z.1, (z.2 m).2)) =
      fun z : ℕ × (ℕ → ℝ × ℝ) ↦ g (z.1, (pairMap z.1 z.2).1, (pairMap z.1 z.2).2) from rfl,
    integral_prod _ hprod_int]
  have hinner_n (n : ℕ) : ∫ z, g (n, (pairMap n z).1, (pairMap n z).2) ∂νseq =
      if 1 ≤ n then Real.exp (-β * s) * (laplaceStieltjes μP s) ^ n * (Real.exp (-(α * s)) +
        (α * s) * ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x)) else 0 := by
    split_ifs with hn
    · let factorPair (q : ℝ × ℝ) : ℝ :=
        (Real.exp (-β * s) * Real.exp (-(α * s) * q.1)) * Real.exp (-s * q.2)
      have hfactor_meas : Measurable factorPair :=
        (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
      simp_rw [show ∀ z : ℕ → ℝ × ℝ, g (n, (pairMap n z).1, (pairMap n z).2) =
        factorPair (pairMap n z) from fun z ↦ by
          simp only [factorPair, g, hn, ↓reduceIte, ← Real.exp_add]; congr 1; ring]
      rw [← integral_map (hpairMap_meas n).aemeasurable hfactor_meas.aestronglyMeasurable,
        map_fold_sum_infinitePi n,
        integral_prod_mul (f := fun a : ℝ ↦ Real.exp (-β * s) * Real.exp (-(α * s) * a))
          (g := fun b : ℝ ↦ Real.exp (-s * b)),
        integral_const_mul, integral_exp_fold_infinitePi (S.ae_mem_Icc_locLaw i) n (α * s),
        ← laplaceStieltjes_def, laplaceStieltjes_convolutionPower n s,
        show ∫ x in (0 : ℝ)..1, ((S.locLaw i).real (Set.Iic x)) ^ n * Real.exp (-(α * s) * x) =
          ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x) from
          intervalIntegral.integral_congr fun x _ ↦ by rw [S.locCDF_eq_real]]; ring
    · simp [g, hn]
  simp_rw [hinner_n]; rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  let q := laplaceStieltjes μP s
  have hq0 : 0 ≤ q := laplaceStieltjes_nonneg μP s
  have hq1 : q ≤ 1 := laplaceStieltjes_le_one h.pick_Ici hs
  have hs_one : Summable (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !) := by
    simpa only [one_pow, mul_one] using (TauCeti.Probability.hasSum_pow_poissonMeasure r 1).summable
  let fullTerm (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
    (Real.exp (-β * s) * q ^ n * (Real.exp (-(α * s)) +
      (α * s) * ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x)))
  have hint_nonneg (n : ℕ) : 0 ≤ ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      mul_nonneg (pow_nonneg (S.locCDF_nonneg i x) n) (Real.exp_nonneg _)
  have hterm_nonneg (n : ℕ) : 0 ≤ fullTerm n :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hq0 n))
      (add_nonneg (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hα hs) (hint_nonneg n))))
  have hfull_summable : Summable fullTerm := by
    refine Summable.of_nonneg_of_le hterm_nonneg (fun n ↦ ?_)
      (hs_one.mul_right (Real.exp (-β * s) * (Real.exp (-(α * s)) + α * s)))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hqn : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1
    have hpt (x : ℝ) (hx0 : 0 ≤ x) : (S.locCDF i x) ^ n * Real.exp (-(α * s) * x) ≤ 1 := by
      have hp1 : (S.locCDF i x) ^ n ≤ 1 := pow_le_one₀ (S.locCDF_nonneg i x) (S.locCDF_le_one i x)
      have he1 : Real.exp (-(α * s) * x) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hα hs)) hx0)
      nlinarith [Real.exp_nonneg (-(α * s) * x)]
    have hint_le : ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x) ≤ 1 := by
      refine (intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
        fun x hx ↦ hpt x hx.1).trans_eq (by simp)
      refine IntegrableOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      exact Integrable.mono' (integrable_const 1)
        (((S.monotone_locCDF i).measurable.pow_const n).mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x ⟨hx0, _⟩
            rw [Real.norm_of_nonneg
              (mul_nonneg (pow_nonneg (S.locCDF_nonneg i x) n) (Real.exp_nonneg _))]
            exact hpt x hx0)
    calc Real.exp (-β * s) * q ^ n * (Real.exp (-(α * s)) +
          α * s * ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x))
        ≤ Real.exp (-β * s) * 1 * (Real.exp (-(α * s)) + α * s * 1) := by
          gcongr
          exact add_nonneg (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hα hs) (hint_nonneg n))
      _ = Real.exp (-β * s) * (Real.exp (-(α * s)) + α * s) := by ring
  have htsum_split : (∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
      (if 1 ≤ n then Real.exp (-β * s) * q ^ n * (Real.exp (-(α * s)) +
        (α * s) * ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x)) else 0)) =
      (∑' n : ℕ, fullTerm n) - fullTerm 0 := by
    let f0 (n : ℕ) := if 1 ≤ n then fullTerm n else 0
    rw [show (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
      (if 1 ≤ n then Real.exp (-β * s) * q ^ n * (Real.exp (-(α * s)) +
        (α * s) * ∫ x in (0 : ℝ)..1, (S.locCDF i x) ^ n * Real.exp (-(α * s) * x)) else 0)) =
      f0 by ext n; dsimp [f0, fullTerm]; split_ifs <;> ring]
    have hf0_sum : Summable f0 := hfull_summable.of_nonneg_of_le
      (fun n ↦ by dsimp [f0]; split_ifs; exacts [hterm_nonneg n, le_rfl])
      (fun n ↦ by dsimp [f0]; split_ifs; exacts [le_rfl, hterm_nonneg n])
    have htail : ∑' n : ℕ, f0 n = ∑' k : ℕ, fullTerm (k + 1) := by
      rw [hf0_sum.tsum_eq_zero_add, show f0 0 = 0 by simp [f0], zero_add]
      exact tsum_congr fun k ↦ by simp [f0]
    linarith [hfull_summable.tsum_eq_zero_add, htail]
  rw [htsum_split]
  have hfull0 : fullTerm 0 = Real.exp (-(lam * S.prob i) - β * s) := by
    dsimp [fullTerm]
    have hint0 : ∫ x in (0 : ℝ)..1, Real.exp (-(α * s) * x) =
        if α * s = 0 then 1 else (1 - Real.exp (-(α * s))) / (α * s) := by
      by_cases has0 : α * s = 0
      · simp [has0]
      · rw [ite_eq_right has0]
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t ↦ -Real.exp (-(α * s) * t) / (α * s))
              (Real.exp (-(α * s) * x)) x := fun x _ ↦ by
          have hd1 : HasDerivAt (fun t ↦ -(α * s) * t) (-(α * s)) x := by
            simpa using (hasDerivAt_id x).const_mul (-(α * s))
          have hd2 := (hd1.exp.neg).div_const (α * s)
          rwa [show -(Real.exp (-(α * s) * x) * -(α * s)) / (α * s) = Real.exp (-(α * s) * x) by
            rw [show -(Real.exp (-(α * s) * x) * -(α * s)) =
              Real.exp (-(α * s) * x) * (α * s) by ring, mul_div_cancel_right₀ _ has0]] at hd2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
        simp only [mul_one, mul_zero, Real.exp_zero]; ring
    simp only [pow_zero, Nat.cast_one, div_one, mul_one, one_mul, hint0]
    by_cases has0 : α * s = 0
    · simp [has0, hr, ← Real.exp_add]; ring_nf
    · rw [ite_eq_right has0, mul_div_cancel₀ _ has0,
        show Real.exp (-↑r) * (Real.exp (-β * s) * (Real.exp (-(α * s)) +
          (1 - Real.exp (-(α * s))))) = Real.exp (-↑r) * Real.exp (-β * s) by ring,
        hr, ← Real.exp_add]; ring_nf
  have hfull_sum : ∑' n : ℕ, fullTerm n =
      subAisleLSTFormula (lam * S.prob i) α β (S.locCDF i) μP s := by
    let term1 (n : ℕ) : ℝ :=
      Real.exp (-β * s - α * s) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * q ^ n)
    let term2 (n : ℕ) (x : ℝ) : ℝ := Real.exp (-β * s) * (α * s) * Real.exp (-(α * s) * x) *
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * (q * S.locCDF i x) ^ n)
    have hsplit_n (n : ℕ) : fullTerm n = term1 n + ∫ x in (0 : ℝ)..1, term2 n x := by
      dsimp [fullTerm, term1, term2]
      simp_rw [show (fun x : ℝ ↦ Real.exp (-β * s) * (α * s) * Real.exp (-(α * s) * x) *
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * (q * S.locCDF i x) ^ n)) =
          fun x : ℝ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
            (Real.exp (-β * s) * q ^ n * (α * s))) *
            ((S.locCDF i x) ^ n * Real.exp (-(α * s) * x)) by ext x; rw [mul_pow]; ring]
      rw [intervalIntegral.integral_const_mul,
        show Real.exp (-β * s - α * s) = Real.exp (-β * s) * Real.exp (-(α * s)) by
          rw [← Real.exp_add]; ring_nf]; ring
    have hs1 : HasSum term1 (Real.exp (-β * s - α * s) * Real.exp ((q - 1) * (r : ℝ))) :=
      (TauCeti.Probability.hasSum_pow_poissonMeasure r q).mul_left _
    have hbound_term2 (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ term2 n x ∧
        term2 n x ≤ Real.exp (-β * s) * (α * s) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !) := by
      dsimp [term2]
      have hpr : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! := by positivity
      have hpow0 : 0 ≤ (q * S.locCDF i x) ^ n := pow_nonneg (mul_nonneg hq0 (S.locCDF_nonneg i x)) n
      have hpow1 : (q * S.locCDF i x) ^ n ≤ 1 := pow_le_one₀ (mul_nonneg hq0 (S.locCDF_nonneg i x))
        (by nlinarith [S.locCDF_le_one i x, S.locCDF_nonneg i x])
      have hexp1 : Real.exp (-(α * s) * x) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hα hs)) hx0)
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hα hs))
        (Real.exp_nonneg _)) (mul_nonneg hpr hpow0), ?_⟩
      calc Real.exp (-β * s) * (α * s) * Real.exp (-(α * s) * x) *
            (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * (q * S.locCDF i x) ^ n)
          ≤ Real.exp (-β * s) * (α * s) * 1 *
            (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * 1) := by gcongr
        _ = _ := by ring
    have hint_term2 (n : ℕ) : IntervalIntegrable (term2 n) volume 0 1 := by
      refine IntegrableOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      refine Integrable.mono' (integrable_const
        (Real.exp (-β * s) * (α * s) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !)))
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).measurable.mul
          (measurable_const.mul ((measurable_const.mul (S.monotone_locCDF i).measurable).pow_const
            n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x ⟨hx0, _⟩
      exact (Real.norm_of_nonneg (hbound_term2 n hx0).1).trans_le (hbound_term2 n hx0).2
    have hsum_term2 : Summable fun n ↦ ∫ x in (0 : ℝ)..1, term2 n x := by
      convert hfull_summable.sub hs1.summable with n; linarith [hsplit_n n]
    simp_rw [hsplit_n]; rw [hs1.summable.tsum_add hsum_term2, hs1.tsum_eq]
    have hswap : (∑' n : ℕ, ∫ x in (0 : ℝ)..1, term2 n x) =
        ∫ x in (0 : ℝ)..1, ∑' n : ℕ, term2 n x := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      rw [← integral_tsum (fun n ↦ (hint_term2 n).1.aestronglyMeasurable)]
      have hsum_top : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-β * s) * (α * s)) *
          ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !)) ≠ ∞ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_one]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top hsum_top (tsum_le_tsum fun n ↦ ?_)
      calc ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖term2 n x‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-β * s) * (α * s)) *
              ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !) := by
            refine setLIntegral_mono_ae aemeasurable_const ?_; filter_upwards with x ⟨hx0, _⟩
            rw [Real.eNorm_eq_ofReal (hbound_term2 n hx0.le).1,
              ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hα hs))]
            exact ENNReal.ofReal_le_ofReal (hbound_term2 n hx0.le).2
        _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]; norm_num
    rw [hswap]
    simp_rw [show ∀ x : ℝ, (∑' n : ℕ, term2 n x) = Real.exp (-(r : ℝ) - β * s) * (α * s) *
        Real.exp (-(α * s) * x + (r : ℝ) * q * S.locCDF i x) from fun x ↦ by
      dsimp [term2]; rw [tsum_mul_left,
        (TauCeti.Probability.hasSum_pow_poissonMeasure r (q * S.locCDF i x)).tsum_eq]
      calc Real.exp (-β * s) * (α * s) * Real.exp (-(α * s) * x) *
            Real.exp ((q * S.locCDF i x - 1) * (r : ℝ))
          = (α * s) * (Real.exp (-β * s) * (Real.exp (-(α * s) * x) *
              Real.exp ((q * S.locCDF i x - 1) * (r : ℝ)))) := by ring
        _ = (α * s) * Real.exp ((-(r : ℝ) - β * s) +
              (-(α * s) * x + (r : ℝ) * q * S.locCDF i x)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by rw [Real.exp_add]; ring]
    rw [intervalIntegral.integral_const_mul, subAisleLSTFormula_def]
    simp only [q, hr, ← Real.exp_add]
    rw [show -β * s - α * s + (laplaceStieltjes μP s - 1) * (lam * S.prob i) =
      -(lam * S.prob i) - β * s + (lam * S.prob i * laplaceStieltjes μP s - α * s) by ring,
      Real.exp_add]; ring
  rw [hfull0, hfull_sum]

/-- Single-sub-aisle unconditional LST: for `0 ≤ s` and `0 ≤ α`,
$$\mathbb{E}\bigl[\exp\bigl(-s(\mathbf{1}_{\{N_i \ge 1\}}(\alpha A_i + \beta + P_i) +
  \gamma \mathbf{1}_{\{N_i = 0\}})\bigr)\bigr]
  = \text{subAisleLSTFormula}(\lambda p_i, \alpha, \beta, F_i, \mu_P, s)
    - \exp(-\lambda p_i - \beta s) + \exp(-\lambda p_i - \gamma s).$$ -/
theorem rvLST_indicator_subAisleCount
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) {α β γ s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    rvLST (fun ω ↦ if 1 ≤ subAisleCount M subAisle i ω then
      α * furthestPickLoc M subAisle depth i ω + β + subAislePickTimeSum M subAisle pickTime i ω
    else γ) P s = subAisleLSTFormula (lam * S.prob i) α β (S.locCDF i) μP s -
      Real.exp (-(lam * S.prob i) - β * s) + Real.exp (-(lam * S.prob i) - γ * s) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  rw [rvLST_def]
  simp_rw [show ∀ ω : Ω, Real.exp (-s * (if 1 ≤ subAisleCount M subAisle i ω then
      α * furthestPickLoc M subAisle depth i ω + β + subAislePickTimeSum M subAisle pickTime i ω
    else γ)) = ({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator
        (fun ω ↦ Real.exp (-s * (α * furthestPickLoc M subAisle depth i ω + β +
          subAislePickTimeSum M subAisle pickTime i ω))) ω +
      ({ω | subAisleCount M subAisle i ω = 0} : Set Ω).indicator (fun _ ↦ Real.exp (-γ * s)) ω
    from fun ω ↦ by
      by_cases hpos : 1 ≤ subAisleCount M subAisle i ω
      · simp [hpos, show subAisleCount M subAisle i ω ≠ 0 by omega]
      · simp [show subAisleCount M subAisle i ω = 0 by omega, mul_comm]]
  have hN := aemeasurable_subAisleCount h i
  have hnull_zero : NullMeasurableSet {ω | subAisleCount M subAisle i ω = 0} P :=
    hN.nullMeasurable (measurableSet_singleton 0)
  have hint1 : Integrable (fun ω ↦ ({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator
      (fun ω ↦ Real.exp (-s * (α * furthestPickLoc M subAisle depth i ω + β +
        subAislePickTimeSum M subAisle pickTime i ω))) ω) P := by
    refine Integrable.mono' (integrable_const (Real.exp (-s * β)))
      ((Real.continuous_exp.measurable.comp_aemeasurable
        (((((aemeasurable_furthestPickLoc h i).const_mul α).add_const β).add
          (aemeasurable_subAislePickTimeSum h i)).const_mul (-s))).aestronglyMeasurable.indicator₀
        (hN.nullMeasurable measurableSet_Ici)) ?_
    filter_upwards [ae_subAislePickTimeSum_nonneg h i] with ω hp0
    rw [Set.indicator_apply]; split_ifs
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      have hnonneg_sum := add_nonneg (mul_nonneg hα (furthestPickLoc_nonneg M subAisle depth i ω))
        (hp0 : 0 ≤ subAislePickTimeSum M subAisle pickTime i ω)
      nlinarith
    · rw [norm_zero]; exact Real.exp_nonneg _
  rw [integral_add hint1 ((integrable_const _).indicator₀ hnull_zero),
    integral_indicator_subAisleCount_pos_exp h i hα hs,
    integral_indicator₀ hnull_zero, setIntegral_const, smul_eq_mul,
    prob_subAisleCount_eq_zero h i, ← Real.exp_add]
  congr 1; congr 1; ring

/-- Unconditional Laplace-Stieltjes transform of `α * furthestPickLoc + subAislePickTimeSum`
( when `α = 2`): for `0 ≤ s` and `0 ≤ α`,
$$\mathbb{E}[\exp(-s(\alpha A_i + P_i))]
  = \text{subAisleLSTFormula}(\lambda p_i, \alpha, 0, F_i, \mu_P, s).$$ -/
theorem rvLST_mul_furthestPickLoc_add_subAislePickTimeSum
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    rvLST (fun ω ↦
      α * furthestPickLoc M subAisle depth i ω + subAislePickTimeSum M subAisle pickTime i ω) P s =
      subAisleLSTFormula (lam * S.prob i) α 0 (S.locCDF i) μP s := by
  rw [show (fun ω ↦
      α * furthestPickLoc M subAisle depth i ω + subAislePickTimeSum M subAisle pickTime i ω) =
      fun ω ↦ if 1 ≤ subAisleCount M subAisle i ω then
        α * furthestPickLoc M subAisle depth i ω + 0 + subAislePickTimeSum M subAisle pickTime i ω
      else 0 by
    ext ω; by_cases hpos : 1 ≤ subAisleCount M subAisle i ω
    · simp [hpos]
    · have h0 : subAisleCount M subAisle i ω = 0 := by omega
      simp [h0, furthestPickLoc_def, subAislePickTimeSum_def,
        Finset.card_eq_zero.mp (subAisleCount_def M subAisle i ω ▸ h0)],
    rvLST_indicator_subAisleCount h i hα hs]
  ring

/-- Return-routing sub-aisle contribution Laplace-Stieltjes transform (,
Lemma 3.1 of Engels et al.):
$$\mathbb{E}[\exp(-s(2 A_i + P_i))]
  = \exp(-\lambda p_i)\Bigl(\exp(\lambda p_i \widetilde{P}(s) - 2 s)
    + 2 s \int_0^1 \exp\bigl(-2 s x + \lambda p_i \widetilde{P}(s) F_i(x)\bigr)\, dx\Bigr).$$ -/
theorem rvLST_two_mul_furthestPickLoc_add_subAislePickTimeSum
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    rvLST (fun ω ↦
      2 * furthestPickLoc M subAisle depth i ω + subAislePickTimeSum M subAisle pickTime i ω) P s =
      Real.exp (-(lam * S.prob i)) *
        (Real.exp (lam * S.prob i * laplaceStieltjes μP s - 2 * s) + (2 * s) * ∫ x in (0 : ℝ)..1,
          Real.exp (-(2 * s) * x + lam * S.prob i * laplaceStieltjes μP s * S.locCDF i x)) := by
  rw [rvLST_mul_furthestPickLoc_add_subAislePickTimeSum h i (by norm_num : (0 : ℝ) ≤ 2) hs,
    subAisleLSTFormula_def]; simp

/-- Laplace-Stieltjes transform of `furthestPickLoc`:
$$\mathbb{E}[\exp(-s A_i)]
  = \exp(-s) + s \int_0^1 \exp\bigl(-s x - \lambda p_i (1 - F_i(x))\bigr)\, dx.$$ -/
theorem rvLST_furthestPickLoc
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) (s : ℝ) :
    rvLST (furthestPickLoc M subAisle depth i) P s = Real.exp (-s) + s * ∫ x in (0 : ℝ)..1,
      Real.exp (-s * x - lam * S.prob i * (1 - S.locCDF i x)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have h1 : furthestPickLoc M subAisle depth i ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_forall_depth_mem_Icc h] with ω hd
    exact furthestPickLoc_le_one fun m _ ↦ (hd m).2
  rw [rvLST_eq_exp_neg_add_integral_cdf (aemeasurable_furthestPickLoc h i)
    (Filter.Eventually.of_forall (furthestPickLoc_nonneg M subAisle depth i)) h1 s]
  congr 2; refine intervalIntegral.integral_congr_ae ?_; filter_upwards with x hx
  rw [prob_furthestPickLoc_le h i x
    (by rwa [Set.uIoc_of_le zero_le_one] at hx : x ∈ Set.Ioc 0 1).1.le, ← Real.exp_add]
  congr 1; ring

/-- Expected value of `subAisleCount M subAisle i`: $\mathbb{E}[N_i] = \lambda p_i$. -/
theorem integral_subAisleCount
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    ∫ ω, (subAisleCount M subAisle i ω : ℝ) ∂P = lam * S.prob i := by
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure
    ((hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
      (hasLaw_subAisleCount h i)),
    Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (S.prob_nonneg i))]

/-- Expected value of `furthestPickLoc`:
$\mathbb{E}[A_i] = \int_0^1 \bigl(1 - \exp(-\lambda p_i (1 - F_i(x)))\bigr)\, dx$. -/
theorem integral_furthestPickLoc
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    ∫ ω, furthestPickLoc M subAisle depth i ω ∂P =
      ∫ x in (0 : ℝ)..1, (1 - Real.exp (-(lam * S.prob i) * (1 - S.locCDF i x))) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have h1 : furthestPickLoc M subAisle depth i ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_forall_depth_mem_Icc h] with ω hd
    exact furthestPickLoc_le_one fun m _ ↦ (hd m).2
  rw [integral_eq_integral_one_sub_cdf (aemeasurable_furthestPickLoc h i)
    (Filter.Eventually.of_forall (furthestPickLoc_nonneg M subAisle depth i)) h1]
  refine intervalIntegral.integral_congr_ae ?_; filter_upwards with x hx
  rw [prob_furthestPickLoc_le h i x
    (by rwa [Set.uIoc_of_le zero_le_one] at hx : x ∈ Set.Ioc 0 1).1.le]

/-- Expected value of `subAislePickTimeSum`:
$\mathbb{E}[P_i] = \lambda p_i \int x\, d\mu_P(x)$ whenever `Integrable id μP`. -/
theorem integral_subAislePickTimeSum
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) (hμP : Integrable id μP) :
    ∫ ω, subAislePickTimeSum M subAisle pickTime i ω ∂P = lam * S.prob i * ∫ x, x ∂μP := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  rw [TauCeti.Probability.integral_of_hasLaw_compoundPoissonMeasure hμP
    (hasLaw_subAislePickTimeSum_compoundPoisson h i),
    smul_eq_mul, Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (S.prob_nonneg i))]

/-- `subAislePickTimeSum` is `P`-integrable whenever `Integrable id μP`. -/
theorem integrable_subAislePickTimeSum
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) (hμP : Integrable id μP) :
    Integrable (subAislePickTimeSum M subAisle pickTime i) P := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  exact (hasLaw_subAislePickTimeSum_compoundPoisson h i).integrable
    (TauCeti.Probability.integrable_id_compoundPoissonMeasure hμP _)

/-- `furthestPickLoc` is `P`-integrable. -/
theorem integrable_furthestPickLoc
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    Integrable (furthestPickLoc M subAisle depth i) P := by
  have _ : IsProbabilityMeasure P := h.isProb
  refine Integrable.mono' (integrable_const 1)
    (aemeasurable_furthestPickLoc h i).aestronglyMeasurable ?_
  filter_upwards [ae_forall_depth_mem_Icc h] with ω hd
  rw [Real.norm_of_nonneg (furthestPickLoc_nonneg M subAisle depth i ω)]
  exact furthestPickLoc_le_one fun m _ ↦ (hd m).2

/-- Expectation of a single-sub-aisle event-split observable:
$$\mathbb{E}\bigl[\mathbf{1}_{\{N_i \ge 1\}}(\alpha A_i + \beta + P_i) +
  \gamma \mathbf{1}_{\{N_i = 0\}}\bigr]
  = \alpha \int_0^1 \bigl(1 - \exp(-\lambda p_i (1 - F_i(x)))\bigr)\, dx
    + \beta (1 - \exp(-\lambda p_i)) + \lambda p_i \int x\, d\mu_P(x)
    + \gamma \exp(-\lambda p_i).$$ -/
theorem integral_indicator_subAisleCount
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) (α β γ : ℝ) (hμP : Integrable id μP) :
    ∫ ω, (if 1 ≤ subAisleCount M subAisle i ω then
      α * furthestPickLoc M subAisle depth i ω + β + subAislePickTimeSum M subAisle pickTime i ω
    else γ) ∂P =
      α * (∫ x in (0 : ℝ)..1, (1 - Real.exp (-(lam * S.prob i) * (1 - S.locCDF i x)))) +
        β * (1 - Real.exp (-(lam * S.prob i))) + lam * S.prob i * (∫ x, x ∂μP) +
        γ * Real.exp (-(lam * S.prob i)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  simp_rw [show ∀ ω : Ω, (if 1 ≤ subAisleCount M subAisle i ω then
      α * furthestPickLoc M subAisle depth i ω + β + subAislePickTimeSum M subAisle pickTime i ω
    else γ) =
      (α * furthestPickLoc M subAisle depth i ω + subAislePickTimeSum M subAisle pickTime i ω) +
      (({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator (fun _ ↦ β) ω +
        ({ω | subAisleCount M subAisle i ω = 0} : Set Ω).indicator (fun _ ↦ γ) ω) from fun ω ↦ by
    by_cases hpos : 1 ≤ subAisleCount M subAisle i ω
    · simp [hpos, show subAisleCount M subAisle i ω ≠ 0 by omega]; ring
    · have h0 : subAisleCount M subAisle i ω = 0 := by omega
      simp [h0, furthestPickLoc_def, subAislePickTimeSum_def,
        Finset.card_eq_zero.mp (subAisleCount_def M subAisle i ω ▸ h0)]]
  have hnull_zero : NullMeasurableSet {ω | subAisleCount M subAisle i ω = 0} P :=
    (aemeasurable_subAisleCount h i).nullMeasurable (measurableSet_singleton 0)
  have hcompl_eq : {ω | 1 ≤ subAisleCount M subAisle i ω} =
      {ω | subAisleCount M subAisle i ω = 0}ᶜ := by ext ω; simp; omega
  have hnull_pos : NullMeasurableSet {ω | 1 ≤ subAisleCount M subAisle i ω} P :=
    hcompl_eq ▸ hnull_zero.compl
  have hintA : Integrable (fun ω ↦ α * furthestPickLoc M subAisle depth i ω) P :=
    (integrable_furthestPickLoc h i).const_mul α
  have hintP : Integrable (fun ω ↦ subAislePickTimeSum M subAisle pickTime i ω) P :=
    integrable_subAislePickTimeSum h i hμP
  have hintβ : Integrable (fun ω ↦ ({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator
      (fun _ ↦ β) ω) P := (integrable_const β).indicator₀ hnull_pos
  have hintγ : Integrable (fun ω ↦ ({ω | subAisleCount M subAisle i ω = 0} : Set Ω).indicator
      (fun _ ↦ γ) ω) P := (integrable_const γ).indicator₀ hnull_zero
  rw [integral_add (f := fun ω ↦ α * furthestPickLoc M subAisle depth i ω +
        subAislePickTimeSum M subAisle pickTime i ω)
      (g := fun ω ↦ ({ω | 1 ≤ subAisleCount M subAisle i ω} : Set Ω).indicator (fun _ ↦ β) ω +
        ({ω | subAisleCount M subAisle i ω = 0} : Set Ω).indicator (fun _ ↦ γ) ω)
      (hintA.add hintP) (hintβ.add hintγ), integral_add hintA hintP, integral_add hintβ hintγ,
    integral_const_mul, integral_furthestPickLoc h i, integral_subAislePickTimeSum h i hμP,
    integral_indicator₀ hnull_pos, integral_indicator₀ hnull_zero, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, hcompl_eq, probReal_compl_eq_one_sub₀ hnull_zero,
    prob_subAisleCount_eq_zero h i]
  ring

end SubAisleLSTAndMoments
end Papers.arxiv_2207_12695
