module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.ChaosMalliavin

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Stochastic Exponentials and Completeness of Truncated Tensor Chaos

Formalizes the stochastic exponential expansion and the totality criterion on $L^2(\Omega)$ from
Sections 2.2.2 and 3 of Hillairet and Réveillac, *On the chaotic expansion for counting processes*
(`arXiv:2209.01972`), under standard Lean axioms:

- Pointwise and $L^2(\mathbb{P})$ chaotic expansion of `stochasticExpTM`.
- Orthogonal sum $L^2$ identity `orthogonal_finset_sum_sq`.
- Totality of truncated tensor-power multiple integrals
  `ae_eq_zero_of_integral_wienerItoIntTM_tensorPow_eq_zero`.

## Main declarations

- `Papers.«arxiv-2209.01972».stochasticExpTM`,
  `Papers.«arxiv-2209.01972».tendsto_stochasticExpTM_pointwise`,
  `Papers.«arxiv-2209.01972».measurable_stochasticExpTM`,
  `Papers.«arxiv-2209.01972».eLpNorm_stochasticExpTM_sub_le`,
  `Papers.«arxiv-2209.01972».memLp_stochasticExpTM_two`,
  `Papers.«arxiv-2209.01972».tendsto_eLpNorm_stochasticExpTM`.
- `Papers.«arxiv-2209.01972».orthogonal_finset_sum_sq`,
  `Papers.«arxiv-2209.01972».ae_eq_zero_of_integral_wienerItoIntTM_tensorPow_eq_zero`.

## Source correspondence

- `main.tex` (`\label{th:chaoticgeneral}`): `stochasticExpTM`,
  `tendsto_stochasticExpTM_pointwise`, `tendsto_eLpNorm_stochasticExpTM`,
  `ae_eq_zero_of_integral_wienerItoIntTM_tensorPow_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal Polynomial ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Stochastic Exponentials and Completeness -/

private lemma factorialIntTM_tensorPow_eq_sum_powersetCard (T M : ℝ≥0) (m : ℕ) (h : SpaceX → ℝ)
    (ω : ConfigX) :
    factorialIntTM T M m (tensorPow h m) ω =
      (m.factorial : ℝ) *
        ∑ K ∈ (ω.finite_inter (isBounded_rectTM T M)).toFinset.powersetCard m, ∏ z ∈ K, h z := by
  classical
  have hfin : ∀ (S : Finset SpaceX), (S : Set SpaceX) ⊆ rectTM T M → ∀ m : ℕ,
      factorialIntTM T M m (tensorPow h m)
          ⟨(S : Set SpaceX), IsLocallyFiniteSet.of_finite S.finite_toSet⟩ =
        (m.factorial : ℝ) * ∑ K ∈ S.powersetCard m, ∏ z ∈ K, h z := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _ m; rcases m with _ | k
      · simp
      · rw [factorialIntTM_eq_zero_of_disjoint (Nat.succ_pos k) _ (by simp)]
        simp [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset SpaceX).card < k + 1)]
    | insert z s hzs ih =>
      intro hsub m
      have hzR : z ∈ rectTM T M := hsub (by simp)
      have hsR : (s : Set SpaceX) ⊆ rectTM T M := fun w hw ↦ hsub (by simp [hw])
      let η : ConfigX := ⟨(s : Set SpaceX), IsLocallyFiniteSet.of_finite s.finite_toSet⟩
      have hcfg : (⟨((insert z s : Finset SpaceX) : Set SpaceX),
          IsLocallyFiniteSet.of_finite (insert z s).finite_toSet⟩ : ConfigX) =
          addOnePoint z η := by ext w; simp [addOnePoint_def, η]
      rcases m with _ | k
      · simp
      · have hzη : z ∉ η.pts := by simpa [η] using hzs
        have hdiff := diffOne_factorialIntTM_tensorPow hzR hzη h (k + 1)
        dsimp only at hdiff; rw [diffOne_def] at hdiff
        have hstep : factorialIntTM T M (k + 1) (tensorPow h (k + 1)) (addOnePoint z η) =
            factorialIntTM T M (k + 1) (tensorPow h (k + 1)) η +
              ((k + 1 : ℕ) : ℝ) * h z * factorialIntTM T M k (tensorPow h k) η := by linarith
        rw [hcfg, hstep, ih hsR (k + 1), ih hsR k, Finset.powersetCard_succ_insert hzs,
          Finset.sum_union (Finset.disjoint_left.mpr fun K hK1 hK2 ↦ by
            rcases Finset.mem_image.mp hK2 with ⟨L, _, rfl⟩
            exact hzs ((Finset.mem_powersetCard.mp hK1).1 (Finset.mem_insert_self z L))),
          Finset.sum_image (fun L₁ hL₁ L₂ hL₂ heq ↦ by
            simpa [Finset.erase_insert (fun hzL ↦ hzs ((Finset.mem_powersetCard.mp hL₁).1 hzL)),
              Finset.erase_insert (fun hzL ↦ hzs ((Finset.mem_powersetCard.mp hL₂).1 hzL))]
              using congrArg (fun S ↦ S.erase z) heq),
          show (∑ L ∈ s.powersetCard k, ∏ w ∈ insert z L, h w) =
              h z * ∑ L ∈ s.powersetCard k, ∏ w ∈ L, h w from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L hL ↦
              Finset.prod_insert (fun hzL ↦ hzs ((Finset.mem_powersetCard.mp hL).1 hzL)),
          Nat.factorial_succ, Nat.cast_mul]; ring
  let S := (ω.finite_inter (isBounded_rectTM T M)).toFinset
  have hS_sub : (S : Set SpaceX) ⊆ rectTM T M := fun z hz ↦
    ((ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mp (Finset.mem_coe.mp hz)).2
  rw [show factorialIntTM T M m (tensorPow h m) ω =
      factorialIntTM T M m (tensorPow h m)
        ⟨(S : Set SpaceX), IsLocallyFiniteSet.of_finite S.finite_toSet⟩ from by
      rw [factorialIntTM_def, factorialIntTM_def,
        show ω.pts ∩ rectTM T M = (S : Set SpaceX) ∩ rectTM T M from by ext z; simp [S]],
    hfin S hS_sub m]

private lemma sum_triangular_range (α e : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (j + 1), α (j - m) * e m) =
      ∑ m ∈ Finset.range (N + 1), e m * ∑ r ∈ Finset.range (N - m + 1), α r := by
  induction N with
  | zero => simp [mul_comm]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1), Nat.sub_self]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one]
    have hadd : (∑ m ∈ Finset.range (N + 1), e m * ∑ r ∈ Finset.range (N - m + 1), α r) +
        ∑ m ∈ Finset.range (N + 1), α (N + 1 - m) * e m =
        ∑ m ∈ Finset.range (N + 1), e m * ∑ r ∈ Finset.range (N + 1 - m + 1), α r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hr : N + 1 - m + 1 = (N - m + 1) + 1 := by omega
      have hs : N + 1 - m = N - m + 1 := by omega
      conv_rhs => rw [hr, Finset.sum_range_succ]
      rw [hs]; ring
    linarith [mul_comm (α 0) (e (N + 1))]

/-- Truncated stochastic exponential
$\exp(-\int_{[0,T]\times[0,M]} h(z)\,dz) \prod_{z \in \omega \cap ([0,T]\times[0,M])} (1 + h(z))$.
-/
def stochasticExpTM (T M : ℝ≥0) (h : SpaceX → ℝ) (ω : ConfigX) : ℝ :=
  Real.exp (- ∫ z in rectTM T M, h z ∂lebesgueX) *
    ∏ z ∈ (ω.finite_inter (isBounded_rectTM T M)).toFinset, (1 + h z)

/-- Definitional unfolding of `stochasticExpTM`. -/
lemma stochasticExpTM_def (T M : ℝ≥0) (h : SpaceX → ℝ) :
    stochasticExpTM T M h = fun ω ↦
      Real.exp (- ∫ z in rectTM T M, h z ∂lebesgueX) *
        ∏ z ∈ (ω.finite_inter (isBounded_rectTM T M)).toFinset, (1 + h z) := (rfl)

@[simp, grind =] theorem stochasticExpTM_apply (T M : ℝ≥0) (h : SpaceX → ℝ) (ω : ConfigX) :
    stochasticExpTM T M h ω =
      Real.exp (- ∫ z in rectTM T M, h z ∂lebesgueX) *
        ∏ z ∈ (ω.finite_inter (isBounded_rectTM T M)).toFinset, (1 + h z) := (rfl)

/-- **Pointwise chaotic expansion of `stochasticExpTM`** for every configuration `ω : ConfigX`. -/
theorem tendsto_stochasticExpTM_pointwise (T M : ℝ≥0) (h : SpaceX → ℝ) (ω : ConfigX) :
    Tendsto (fun N : ℕ ↦ 1 + ∑ j ∈ Finset.Icc 1 N,
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω)
      atTop (𝓝 (stochasticExpTM T M h ω)) := by
  classical
  let A : ℝ := ∫ z in rectTM T M, h z ∂lebesgueX
  let S : Finset SpaceX := (ω.finite_inter (isBounded_rectTM T M)).toFinset
  let e : ℕ → ℝ := fun m ↦ ∑ K ∈ S.powersetCard m, ∏ z ∈ K, h z
  let α : ℕ → ℝ := fun r ↦ (-A) ^ r / (r.factorial : ℝ)
  have hterm : ∀ j : ℕ, (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω =
      ∑ m ∈ Finset.range (j + 1), α (j - m) * e m := fun j ↦ by
    rw [wienerItoIntTM_tensorPow, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [factorialIntTM_tensorPow_eq_sum_powersetCard]
    have hfac : ((j.choose m : ℝ) * (m.factorial : ℝ)) / (j.factorial : ℝ) =
        1 / ((j - m).factorial : ℝ) := by
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - m))), one_mul]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
    dsimp only [A, S, e, α]
    calc (1 / (j.factorial : ℝ)) * ((-1 : ℝ) ^ (j - m) * (j.choose m : ℝ) * A ^ (j - m) *
          ((m.factorial : ℝ) * ∑ K ∈ S.powersetCard m, ∏ z ∈ K, h z))
        = (((j.choose m : ℝ) * (m.factorial : ℝ)) / (j.factorial : ℝ)) *
            ((-1 : ℝ) ^ (j - m) * A ^ (j - m)) * (∑ K ∈ S.powersetCard m, ∏ z ∈ K, h z) := by ring
      _ = (-A) ^ (j - m) / ((j - m).factorial : ℝ) * ∑ K ∈ S.powersetCard m, ∏ z ∈ K, h z := by
          rw [hfac, ← mul_pow, neg_one_mul]; ring
  have hsum_range : ∀ N : ℕ, 1 + (∑ j ∈ Finset.Icc 1 N,
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω) =
      ∑ j ∈ Finset.range (N + 1),
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω := fun N ↦ by
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]; simp
  have hexp_sum : HasSum α (Real.exp (-A)) := by
    dsimp only [α]; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (-A)).hasSum
  have hev : (fun N : ℕ ↦ ∑ m ∈ Finset.range (S.card + 1),
        e m * ∑ r ∈ Finset.range (N - m + 1), α r) =ᶠ[atTop]
      fun N : ℕ ↦ 1 + ∑ j ∈ Finset.Icc 1 N,
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω := by
    refine eventually_atTop.mpr ⟨S.card, fun N hN ↦ ?_⟩
    dsimp only; rw [hsum_range N]; simp_rw [hterm]; rw [sum_triangular_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun m _ hm2 ↦ ?_
    have hgt : S.card < m := by simp only [Finset.mem_range, not_lt] at hm2; omega
    simp [e, Finset.powersetCard_eq_empty.mpr hgt]
  have ht_lim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (S.card + 1),
        e m * ∑ r ∈ Finset.range (N - m + 1), α r)
      atTop (𝓝 (∑ m ∈ Finset.range (S.card + 1), e m * Real.exp (-A))) := by
    have hsum_tend : ∀ s : Finset ℕ,
        Tendsto (fun N : ℕ ↦ ∑ m ∈ s, e m * ∑ r ∈ Finset.range (N - m + 1), α r)
          atTop (𝓝 (∑ m ∈ s, e m * Real.exp (-A))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsub : Tendsto (fun N : ℕ ↦ N - a + 1) atTop atTop :=
          tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + a, fun N hN ↦ by omega⟩
        exact ((hexp_sum.tendsto_sum_nat.comp hsub).const_mul (e a)).add ih
    exact hsum_tend _
  have hprod_eq : (∑ m ∈ Finset.range (S.card + 1), e m * Real.exp (-A)) =
      stochasticExpTM T M h ω := by
    rw [← Finset.sum_mul, mul_comm, stochasticExpTM_apply, Finset.prod_one_add,
      S.powerset_card_biUnion, Finset.sum_biUnion (S.pairwise_disjoint_powersetCard.set_pairwise _)]
  exact hprod_eq ▸ (ht_lim.congr' hev)

/-- Measurability of `stochasticExpTM T M h` when `h` is measurable. -/
@[fun_prop] theorem measurable_stochasticExpTM (T M : ℝ≥0) {h : SpaceX → ℝ} (hh : Measurable h) :
    Measurable (stochasticExpTM T M h) := by
  have heq : stochasticExpTM T M h = fun ω ↦ limUnder atTop fun N : ℕ ↦
      1 + ∑ j ∈ Finset.Icc 1 N,
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω :=
    funext fun ω ↦ (tendsto_stochasticExpTM_pointwise T M h ω).limUnder_eq.symm
  rw [heq]; refine (StronglyMeasurable.limUnder fun N : ℕ ↦ ?_).measurable
  exact (measurable_const.add (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_wienerItoIntTM T M j
      (measurable_tensorPow hh j)))).stronglyMeasurable

/-- Pythagorean identity for finite sums of pairwise $L^2(\mathbb{P})$-orthogonal random
variables. -/
theorem orthogonal_finset_sum_sq {s : Finset ℕ} {X : ℕ → ConfigX → ℝ}
    (hX2 : ∀ j ∈ s, MemLp (X j) 2 poissonP)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → (∫ ω, X j ω * X k ω ∂poissonP) = 0) :
    (∫ ω, (∑ j ∈ s, X j ω) ^ 2 ∂poissonP) = ∑ j ∈ s, ∫ ω, (X j ω) ^ 2 ∂poissonP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha_2 := hX2 a (Finset.mem_insert_self a t)
    have ht_2 : MemLp (fun ω ↦ ∑ j ∈ t, X j ω) 2 poissonP :=
      memLp_finsetSum t fun j hj ↦ hX2 j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hat]
    have hexpand : (fun ω ↦ (X a ω + ∑ j ∈ t, X j ω) ^ 2) =
        fun ω ↦ ((X a ω) ^ 2 + (∑ j ∈ t, X j ω) ^ 2) + 2 * (X a ω * ∑ j ∈ t, X j ω) :=
      funext fun ω ↦ by ring
    have hcross_zero : (∫ ω, X a ω * (∑ j ∈ t, X j ω) ∂poissonP) = 0 := by
      rw [show (fun ω ↦ X a ω * ∑ j ∈ t, X j ω) = fun ω ↦ ∑ j ∈ t, X a ω * X j ω from
          funext fun ω ↦ Finset.mul_sum _ _ _,
        integral_finsetSum (f := fun j ω ↦ X a ω * X j ω) t fun j hj ↦
          ha_2.integrable_mul (hX2 j (Finset.mem_insert_of_mem hj))]
      exact Finset.sum_eq_zero fun j hj ↦ horth a (Finset.mem_insert_self a t)
        j (Finset.mem_insert_of_mem hj) (fun heq ↦ hat (heq ▸ hj))
    have hsum_eq : (∫ ω, ((X a ω) ^ 2 + (∑ j ∈ t, X j ω) ^ 2) +
          2 * (X a ω * ∑ j ∈ t, X j ω) ∂poissonP) =
        (∫ ω, (X a ω) ^ 2 + (∑ j ∈ t, X j ω) ^ 2 ∂poissonP) +
          ∫ ω, 2 * (X a ω * ∑ j ∈ t, X j ω) ∂poissonP :=
      integral_add (ha_2.integrable_sq.add ht_2.integrable_sq)
        ((ha_2.integrable_mul ht_2).const_mul 2)
    rw [hexpand, hsum_eq, integral_add ha_2.integrable_sq ht_2.integrable_sq, integral_const_mul,
      hcross_zero, mul_zero, add_zero,
      ih (fun j hj ↦ hX2 j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hjk ↦ horth j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk) hjk)]

private lemma memLp_tensorPow_rectMeasureTM_of_bdd (T M : ℝ≥0) {h : SpaceX → ℝ}
    (hh : Measurable h) (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (j : ℕ) :
    MemLp (tensorPow h j) 2 (rectMeasureTM T M j) := by
  obtain ⟨C, hC⟩ := hbdd
  exact MemLp.of_bound (measurable_tensorPow hh j).aestronglyMeasurable ((max |C| 1) ^ j)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, tensorPow_apply, Finset.abs_prod]
      calc ∏ i : Fin j, |h (x i)| ≤ ∏ _i : Fin j, max |C| 1 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
              (hC (x i)).trans ((le_abs_self C).trans (le_max_left _ _))
        _ = (max |C| 1) ^ j := by simp)

/-- Tail $L^2(\mathbb{P})$ error bound for the partial chaotic sums of `stochasticExpTM`. -/
theorem eLpNorm_stochasticExpTM_sub_le (T M : ℝ≥0) {h : SpaceX → ℝ} (hh : Measurable h)
    (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (K : ℕ) :
    eLpNorm (fun ω ↦ (1 + ∑ j ∈ Finset.Icc 1 K,
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω) -
        stochasticExpTM T M h ω) 2 poissonP ≤
      ENNReal.ofReal (Real.exp (∫ z in rectTM T M, (h z) ^ 2 ∂lebesgueX) -
        ∑ j ∈ Finset.range (K + 1),
          (∫ z in rectTM T M, (h z) ^ 2 ∂lebesgueX) ^ j / (j.factorial : ℝ)) ^ (1 / 2 : ℝ) := by
  let B : ℝ := ∫ z in rectTM T M, (h z) ^ 2 ∂lebesgueX
  have hB_nn : 0 ≤ B := integral_nonneg fun z ↦ sq_nonneg (h z)
  have hh_rect : ∀ j : ℕ, MemLp (tensorPow h j) 2 (rectMeasureTM T M j) :=
    memLp_tensorPow_rectMeasureTM_of_bdd T M hh hbdd
  let U (N : ℕ) (ω : ConfigX) : ℝ :=
    1 + ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω
  have hUm : ∀ N, Measurable (U N) := fun N ↦ measurable_const.add
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_wienerItoIntTM T M j (measurable_tensorPow hh j)))
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun (N : ℕ) ω ↦ U K ω - U N ω) ?_
    (fun N ↦ ((hUm K).sub (hUm N)).aestronglyMeasurable)
    ((hUm K).sub (measurable_stochasticExpTM T M hh)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦
      tendsto_const_nhds.sub (tendsto_stochasticExpTM_pointwise T M h ω))
  refine eventually_atTop.mpr ⟨K, fun N hKN ↦ ?_⟩
  let term (j : ℕ) (ω : ConfigX) : ℝ :=
    (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω
  have hUdiff : ∀ ω, U K ω - U N ω = - ∑ j ∈ Finset.Icc (K + 1) N, term j ω := fun ω ↦ by
    dsimp only [U, term]
    have hunion : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hdiff_lp : MemLp (fun ω ↦ U K ω - U N ω) 2 poissonP :=
    ((memLp_const 1).add (memLp_finsetSum _ fun j _ ↦
      (memLp_wienerItoIntTM_two T M j (measurable_tensorPow hh j) (hh_rect j)).const_mul _)).sub
    ((memLp_const 1).add (memLp_finsetSum _ fun j _ ↦
      (memLp_wienerItoIntTM_two T M j (measurable_tensorPow hh j) (hh_rect j)).const_mul _))
  rw [eLpNorm_two_sq_eq_integral_sq hdiff_lp.aestronglyMeasurable hdiff_lp]
  have hsq_eq : (∫ ω, (U K ω - U N ω) ^ 2 ∂poissonP) =
      ∑ j ∈ Finset.Icc (K + 1) N, B ^ j / (j.factorial : ℝ) := by
    have hc : (fun ω ↦ (U K ω - U N ω) ^ 2) =
        fun ω ↦ (∑ j ∈ Finset.Icc (K + 1) N, term j ω) ^ 2 :=
      funext fun ω ↦ by rw [hUdiff ω]; ring
    have hmul : ∀ j k ω, term j ω * term k ω =
        ((1 / (j.factorial : ℝ)) * (1 / (k.factorial : ℝ))) *
          (wienerItoIntTM T M j (tensorPow h j) ω * wienerItoIntTM T M k (tensorPow h k) ω) :=
      fun j k ω ↦ by dsimp only [term]; ring
    have hsqX : ∀ j ω, (term j ω) ^ 2 =
        (1 / (j.factorial : ℝ)) ^ 2 * (wienerItoIntTM T M j (tensorPow h j) ω) ^ 2 :=
      fun j ω ↦ by dsimp only [term]; ring
    rw [hc, orthogonal_finset_sum_sq (X := term)
      (fun j _ ↦ (memLp_wienerItoIntTM_two T M j (measurable_tensorPow hh j)
        (hh_rect j)).const_mul _)
      (fun j _ k _ hjk ↦ by
        simp_rw [hmul j k, integral_const_mul,
          integral_wienerItoIntTM_mul_ne T M hjk (isSymmetricFun_tensorPow h j)
            (isSymmetricFun_tensorPow h k) (measurable_tensorPow hh j) (hh_rect j)
            (measurable_tensorPow hh k) (hh_rect k), mul_zero])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hsqX j, integral_const_mul, integral_sq_wienerItoIntTM T M j
      (isSymmetricFun_tensorPow h j) (measurable_tensorPow hh j) (hh_rect j)]
    have hprod_sq : (∫ x, (tensorPow h j x) ^ 2 ∂rectMeasureTM T M j) = B ^ j := by
      simp_rw [tensorPow_apply, ← Finset.prod_pow]
      exact integral_rectMeasureTM_prod T M j (fun z ↦ (h z) ^ 2)
    rw [hprod_sq]
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  have hexpB : HasSum (fun j : ℕ ↦ B ^ j / (j.factorial : ℝ)) (Real.exp B) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable B).hasSum
  have hle_exp : (∑ j ∈ Finset.Icc (K + 1) N, B ^ j / (j.factorial : ℝ)) ≤
      Real.exp B - ∑ j ∈ Finset.range (K + 1), B ^ j / (j.factorial : ℝ) := by
    have hunion : Finset.range (N + 1) = Finset.range (K + 1) ∪ Finset.Icc (K + 1) N := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Icc (K + 1) N) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    have hle_sum : (∑ j ∈ Finset.range (N + 1), B ^ j / (j.factorial : ℝ)) ≤ Real.exp B :=
      (hexpB.summable.sum_le_tsum (Finset.range (N + 1))
        (fun j _ ↦ div_nonneg (pow_nonneg hB_nn j) (Nat.cast_nonneg _))).trans_eq hexpB.tsum_eq
    rw [hunion, Finset.sum_union hdisj] at hle_sum; linarith
  rw [hsq_eq]; gcongr

/-- **$L^2(\mathbb{P})$-integrability of `stochasticExpTM`** for bounded measurable `h`. -/
theorem memLp_stochasticExpTM_two (T M : ℝ≥0) {h : SpaceX → ℝ} (hh : Measurable h)
    (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) :
    MemLp (stochasticExpTM T M h) 2 poissonP := by
  have hdiff : MemLp (fun ω ↦ (1 + ∑ j ∈ Finset.Icc 1 0,
      (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω) -
      stochasticExpTM T M h ω) 2 poissonP :=
    memLp_iff.mpr ((eLpNorm_stochasticExpTM_sub_le T M hh hbdd 0).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ENNReal.ofReal_ne_top))
  exact ((memLp_const (1 : ℝ)).sub hdiff).ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp)

/-- **$L^2(\mathbb{P})$ convergence of the chaotic series of `stochasticExpTM`** for bounded
measurable `h`. -/
theorem tendsto_eLpNorm_stochasticExpTM (T M : ℝ≥0) {h : SpaceX → ℝ} (hh : Measurable h)
    (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ (1 + ∑ j ∈ Finset.Icc 1 N,
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω) -
        stochasticExpTM T M h ω) 2 poissonP) atTop (𝓝 0) := by
  let B : ℝ := ∫ z in rectTM T M, (h z) ^ 2 ∂lebesgueX
  have hexpB : HasSum (fun j : ℕ ↦ B ^ j / (j.factorial : ℝ)) (Real.exp B) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable B).hasSum
  have h0 := (tendsto_const_nhds (x := Real.exp B)).sub
    (hexpB.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at h0
  have ht2 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
  rw [ENNReal.ofReal_zero] at ht2
  have ht3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp ht2
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at ht3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht3
    (fun _ ↦ bot_le) (eLpNorm_stochasticExpTM_sub_le T M hh hbdd)

private lemma integral_eq_zero_of_forall_pow_ncard {Y : ConfigX → ℝ} (hY : Integrable Y poissonP)
    {B : Set SpaceX} (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (hpow : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∫ ω, Y ω * u ^ (ω.pts ∩ B).ncard ∂poissonP) = 0)
    (k₀ : ℕ) :
    (∫ ω, Y ω * (if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0) ∂poissonP) = 0 := by
  let δ : ℝ := (1 / 2 : ℝ) ^ (k₀ + 1)
  have hδ : 0 < δ := by positivity
  let x₀ : ℝ := (1 / 2 : ℝ) ^ k₀
  let φ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - x₀| / δ)
  have hφ_cont : Continuous φ := continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
  have hφ_eval : ∀ k : ℕ, φ ((1 / 2 : ℝ) ^ k) = if k = k₀ then 1 else 0 := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [φ, x₀]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]; dsimp only [φ]
      have hge : δ ≤ |(1 / 2 : ℝ) ^ k - x₀| := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hle : (1 / 2 : ℝ) ^ (k₀ - 1) ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have h2 : (1 / 2 : ℝ) ^ (k₀ - 1) = 2 * x₀ := by
            dsimp only [x₀]; conv_rhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]; ring
          have hδ2 : δ = x₀ / 2 := by dsimp [δ, x₀]; rw [pow_succ]; ring
          have hx₀ : 0 ≤ x₀ := by positivity
          exact (by linarith : δ ≤ (1 / 2 : ℝ) ^ k - x₀).trans (le_abs_self _)
        · have hle : (1 / 2 : ℝ) ^ k ≤ δ :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have hδ2 : x₀ = 2 * δ := by dsimp [δ, x₀]; rw [pow_succ]; ring
          have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          exact (by linarith : δ ≤ x₀ - (1 / 2 : ℝ) ^ k).trans
            (abs_sub_comm x₀ _ ▸ le_abs_self _)
      have hdiv : 1 ≤ |(1 / 2 : ℝ) ^ k - x₀| / δ := (le_div_iff₀ hδ).mpr (by linarith)
      exact max_eq_left (by linarith)
  have hpoly_zero : ∀ p : ℝ[X],
      (∫ ω, Y ω * p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) ∂poissonP) = 0 := fun p ↦ by
    have heval : ∀ ω : ConfigX, Y ω * p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) =
        ∑ d ∈ Finset.range (p.natDegree + 1),
          p.coeff d * (Y ω * ((1 / 2 : ℝ) ^ d) ^ (ω.pts ∩ B).ncard) := fun ω ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm d ((ω.pts ∩ B).ncard)]; ring
    simp_rw [heval]
    rw [integral_finsetSum (Finset.range (p.natDegree + 1)) fun d _ ↦
      ((hY.bdd_mul
        ((measurable_const.pow (measurable_ncard_inter_of_isBounded hBb hBm)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))).congr
        (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)).const_mul _]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [integral_const_mul, hpow ((1 / 2 : ℝ) ^ d)
      ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩, mul_zero]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  let M_int : ℝ := ∫ ω, |Y ω| ∂poissonP
  have hM_pos : 0 < M_int + 1 :=
    by linarith [integral_nonneg (μ := poissonP) fun ω ↦ abs_nonneg (Y ω)]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ_cont.continuousOn
    (ε / (M_int + 1)) (div_pos hε hM_pos)
  have hm_ind : Measurable (fun ω : ConfigX ↦
      if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0) := by
    classical
    rw [show (fun ω : ConfigX ↦ if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0) =
        ((fun ω : ConfigX ↦ (ω.pts ∩ B).ncard) ⁻¹' {k₀}).indicator (fun _ ↦ (1 : ℝ)) from by
      ext ω; simp [Set.indicator_apply]]
    exact measurable_const.indicator
      ((measurableSet_singleton k₀).preimage (measurable_ncard_inter_of_isBounded hBb hBm))
  have hint_ind : Integrable (fun ω ↦ Y ω * (if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0))
      poissonP :=
    (hY.bdd_mul (c := 1) hm_ind.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).congr
      (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hhalf_icc : ∀ ω : ConfigX, (1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard ∈ Set.Icc (0 : ℝ) 1 :=
    fun ω ↦ ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hint_poly : Integrable (fun ω ↦ Y ω * p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard))
      poissonP :=
    (hY.bdd_mul (c := ε / (M_int + 1) + 1)
      (show Measurable (fun ω : ConfigX ↦ p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard)) from
        p.continuous.measurable.comp (measurable_const.pow
          (measurable_ncard_inter_of_isBounded hBb hBm))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        have hφ_le : |φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard)| ≤ 1 := by
          rw [hφ_eval]; split_ifs <;> norm_num
        rw [Real.norm_eq_abs]
        have htri := abs_sub_le (p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard))
          (φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard)) 0
        simp only [sub_zero] at htri
        exact htri.trans (add_le_add (hp _ (hhalf_icc ω)).le hφ_le))).congr
      (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [show (∫ ω, Y ω * (if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0) ∂poissonP) =
      ∫ ω, Y ω * (φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) -
        p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard)) ∂poissonP from by
    rw [show (fun ω : ConfigX ↦ Y ω * (φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) -
          p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard))) = fun ω ↦
          Y ω * (if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0) -
            Y ω * p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) from
        funext fun ω ↦ by rw [hφ_eval]; ring,
      integral_sub hint_ind hint_poly, hpoly_zero p, sub_zero]]
  calc |∫ ω, Y ω * (φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) -
          p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard)) ∂poissonP|
      ≤ ∫ ω, |Y ω * (φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) -
          p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard))| ∂poissonP := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε / (M_int + 1)) * |Y ω| ∂poissonP := integral_mono (by
          have heq : (fun ω ↦ |Y ω * (φ ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard) -
                p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard))|) = fun ω ↦
                |Y ω * (if (ω.pts ∩ B).ncard = k₀ then (1 : ℝ) else 0) -
                  Y ω * p.eval ((1 / 2 : ℝ) ^ (ω.pts ∩ B).ncard)| :=
            funext fun ω ↦ by rw [hφ_eval]; ring_nf
          exact heq ▸ (hint_ind.sub hint_poly).abs) (hY.abs.const_mul _) fun ω ↦ by
        rw [abs_mul, abs_sub_comm, mul_comm]
        exact mul_le_mul_of_nonneg_right (hp _ (hhalf_icc ω)).le (abs_nonneg _)
    _ = (ε / (M_int + 1)) * M_int := by rw [integral_const_mul]
    _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; nlinarith

private lemma exists_rectTM_of_isBounded {s : Set SpaceX} (hs : Bornology.IsBounded s) :
    ∃ T M : ℝ≥0, s ⊆ rectTM T M := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall (0 : SpaceX)
  let R : ℝ≥0 := ⟨max r 0, le_max_right _ _⟩
  refine ⟨R, R, fun z hz ↦ ?_⟩
  have hdist : max (dist z.1 (0 : SpaceX).1) (dist z.2 (0 : SpaceX).2) ≤ r := by
    simpa [Metric.mem_closedBall, Prod.dist_eq] using hr hz
  have h1 : (z.1 : ℝ) ≤ (R : ℝ) := by
    have h := (le_max_left _ _).trans hdist
    rw [NNReal.dist_eq, show ((0 : SpaceX).1 : ℝ) = 0 from rfl, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg z.1)] at h
    exact h.trans (le_max_left _ _)
  have h2 : (z.2 : ℝ) ≤ (R : ℝ) := by
    have h := (le_max_right _ _).trans hdist
    rw [NNReal.dist_eq, show ((0 : SpaceX).2 : ℝ) = 0 from rfl, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg z.2)] at h
    exact h.trans (le_max_left _ _)
  exact mem_rectTM_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma prod_one_add_exp_neg_sum (T M : ℝ≥0) {r : ℕ} (A : Fin r → Set SpaceX)
    (hA : ∀ i, A i ⊆ rectTM T M) (u : Fin r → ℝ) (hu : ∀ i, 0 < u i) (ω : ConfigX) :
    (∏ z ∈ (ω.finite_inter (isBounded_rectTM T M)).toFinset,
        (1 + (Real.exp (∑ i : Fin r, Real.log (u i) * (A i).indicator 1 z) - 1))) =
      ∏ i : Fin r, u i ^ (ω.pts ∩ A i).ncard := by
  classical
  let S : Finset SpaceX := (ω.finite_inter (isBounded_rectTM T M)).toFinset
  have hswap : (∏ z ∈ S, (1 + (Real.exp (∑ i : Fin r, Real.log (u i) * (A i).indicator 1 z) - 1))) =
      ∏ i : Fin r, ∏ z ∈ S, Real.exp (Real.log (u i) * (A i).indicator 1 z) := by
    simp_rw [add_sub_cancel, Real.exp_sum]
    exact Finset.prod_comm
  rw [hswap]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let Si : Finset SpaceX := S.filter (fun z ↦ z ∈ A i)
  have hprod_out : (∏ z ∈ S.filter (fun z ↦ z ∉ A i),
      Real.exp (Real.log (u i) * (A i).indicator 1 z)) = 1 :=
    Finset.prod_eq_one fun z hz ↦ by
      simp only [Finset.mem_filter] at hz; simp [Set.indicator_of_notMem hz.2]
  have hprod_in : (∏ z ∈ Si, Real.exp (Real.log (u i) * (A i).indicator 1 z)) = u i ^ Si.card := by
    have heach : ∀ z ∈ Si, Real.exp (Real.log (u i) * (A i).indicator 1 z) = u i := fun z hz ↦ by
      simp only [Si, Finset.mem_filter] at hz
      rw [Set.indicator_of_mem hz.2, Pi.one_apply, mul_one, Real.exp_log (hu i)]
    rw [Finset.prod_congr rfl heach, Finset.prod_const]
  have hcard_eq : Si.card = (ω.pts ∩ A i).ncard := by
    have hset : (Si : Set SpaceX) = ω.pts ∩ A i := by
      ext z; simp only [Si, Finset.coe_filter, Set.mem_ofPred_eq, S,
        Set.Finite.mem_toFinset, Set.mem_inter_iff]
      exact ⟨fun ⟨⟨hω, _⟩, hAi⟩ ↦ ⟨hω, hAi⟩, fun ⟨hω, hAi⟩ ↦ ⟨⟨hω, hA i hAi⟩, hAi⟩⟩
    rw [← hset, Set.ncard_coe_finset]
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun z ↦ z ∈ A i), hprod_out, mul_one,
    hprod_in, hcard_eq]

private lemma integral_eq_zero_of_forall_multi_pow_ncard {R : ConfigX → ℝ}
    (hR : Integrable R poissonP)
    (horth_exp : ∀ (T M : ℝ≥0) {h : SpaceX → ℝ}, Measurable h → (∃ C : ℝ, ∀ z, |h z| ≤ C) →
      (∫ ω, R ω * stochasticExpTM T M h ω ∂poissonP) = 0) :
    ∀ (r : ℕ) (A : Fin r → Set SpaceX), (∀ i, Bornology.IsBounded (A i) ∧ MeasurableSet (A i)) →
      ∀ (u : Fin r → ℝ), (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
        (∫ ω, R ω * ∏ i : Fin r, u i ^ (ω.pts ∩ A i).ncard ∂poissonP) = 0 := by
  have hpos : ∀ (r : ℕ) (A : Fin r → Set SpaceX),
      (∀ i, Bornology.IsBounded (A i) ∧ MeasurableSet (A i)) →
      ∀ (u : Fin r → ℝ), (∀ i, 0 < u i ∧ u i ≤ 1) →
        (∫ ω, R ω * ∏ i : Fin r, u i ^ (ω.pts ∩ A i).ncard ∂poissonP) = 0 := by
    intro r A hA u hu
    obtain ⟨T, M, hTM_u⟩ := exists_rectTM_of_isBounded
      (Bornology.isBounded_iUnion.mpr fun i ↦ (hA i).1)
    have hTM : ∀ i : Fin r, A i ⊆ rectTM T M := fun i ↦ (Set.subset_iUnion A i).trans hTM_u
    let h : SpaceX → ℝ := fun z ↦ Real.exp (∑ i : Fin r, Real.log (u i) * (A i).indicator 1 z) - 1
    have hh_meas : Measurable h :=
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_const.indicator (hA i).2)).exp).sub measurable_const
    have hh_bdd : ∃ C : ℝ, ∀ z, |h z| ≤ C := by
      refine ⟨1, fun z ↦ ?_⟩
      have hle0 : (∑ i : Fin r, Real.log (u i) * (A i).indicator 1 z) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (hu i).1.le (hu i).2) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      have hexp_le := Real.exp_le_one_iff.mpr hle0
      have hexp_pos := Real.exp_pos (∑ i : Fin r, Real.log (u i) * (A i).indicator 1 z)
      dsimp only [h]; rw [abs_le]; constructor <;> linarith
    have hexp_zero := horth_exp T M hh_meas hh_bdd
    have hfactor : ∀ ω : ConfigX, stochasticExpTM T M h ω =
        Real.exp (- ∫ z in rectTM T M, h z ∂lebesgueX) *
          ∏ i : Fin r, u i ^ (ω.pts ∩ A i).ncard := fun ω ↦ by
      rw [stochasticExpTM_apply, prod_one_add_exp_neg_sum T M A hTM u (fun i ↦ (hu i).1) ω]
    simp_rw [hfactor, ← mul_assoc, mul_comm (R _) (Real.exp _), mul_assoc, integral_const_mul]
      at hexp_zero
    exact (mul_eq_zero.mp hexp_zero).resolve_left (Real.exp_ne_zero _)
  intro r A hA u hu
  let g (v : Fin r → ℝ) (ω : ConfigX) : ℝ :=
    R ω * ∏ i : Fin r, (max 0 (min 1 (v i))) ^ (ω.pts ∩ A i).ncard
  let f_cont (v : Fin r → ℝ) : ℝ := ∫ ω, g v ω ∂poissonP
  have hprod_le : ∀ (v : Fin r → ℝ) (ω : ConfigX), ‖g v ω‖ ≤ |R ω| := fun v ω ↦ by
    dsimp only [g]
    have hnn : 0 ≤ ∏ i : Fin r, (max 0 (min 1 (v i))) ^ (ω.pts ∩ A i).ncard :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (le_max_left _ _) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
      (fun i _ ↦ pow_nonneg (le_max_left _ _) _) fun i _ ↦
      pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)))
  have hcont : Continuous f_cont :=
    continuous_of_dominated (F := g) (μ := poissonP)
      (fun v ↦ (hR.aestronglyMeasurable).mul
        ((Finset.measurable_prod Finset.univ fun i _ ↦ measurable_const.pow
          (measurable_ncard_inter_of_isBounded (hA i).1 (hA i).2)).aestronglyMeasurable))
      (fun v ↦ Filter.Eventually.of_forall (hprod_le v)) hR.abs
      (Filter.Eventually.of_forall fun ω ↦ by fun_prop)
  let uₙ : ℕ → Fin r → ℝ := fun n i ↦ max (1 / ((n : ℝ) + 1)) (u i)
  have huₙ_pos : ∀ n i, 0 < uₙ n i ∧ uₙ n i ≤ 1 := fun n i ↦ by
    refine ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), max_le ?_ (hu i).2⟩
    rw [div_le_one (by positivity)]; linarith
  have huₙ_tend : Tendsto uₙ atTop (𝓝 u) := tendsto_pi_nhds.mpr fun i ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [uₙ, max_eq_right (hu i).1] using hinv.max (tendsto_const_nhds (x := u i))
  have hzero_n : ∀ n : ℕ, f_cont (uₙ n) = 0 := fun n ↦ by
    dsimp only [f_cont, g]
    have hcl : ∀ i, max 0 (min 1 (uₙ n i)) = uₙ n i := fun i ↦ by
      rw [min_eq_right (huₙ_pos n i).2, max_eq_right (huₙ_pos n i).1.le]
    simp_rw [hcl]; exact hpos r A hA (uₙ n) (huₙ_pos n)
  have hf_eq : f_cont u = ∫ ω, R ω * ∏ i : Fin r, u i ^ (ω.pts ∩ A i).ncard ∂poissonP := by
    dsimp only [f_cont, g]
    have hcl : ∀ i, max 0 (min 1 (u i)) = u i := fun i ↦ by
      rw [min_eq_right (hu i).2, max_eq_right (hu i).1]
    simp_rw [hcl]
  rw [← hf_eq]
  exact tendsto_nhds_unique ((hcont.tendsto u).comp huₙ_tend)
    (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)

private lemma integral_eq_zero_of_forall_multi_ncard :
    ∀ (r : ℕ) {R : ConfigX → ℝ}, Integrable R poissonP →
      (∀ (r' : ℕ) (A : Fin r' → Set SpaceX),
        (∀ i, Bornology.IsBounded (A i) ∧ MeasurableSet (A i)) →
        ∀ (u : Fin r' → ℝ), (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
          (∫ ω, R ω * ∏ i : Fin r', u i ^ (ω.pts ∩ A i).ncard ∂poissonP) = 0) →
      ∀ (A : Fin r → Set SpaceX) (k : Fin r → ℕ),
        (∀ i, Bornology.IsBounded (A i) ∧ MeasurableSet (A i)) →
        (∫ ω in ⋂ i : Fin r, {ω : ConfigX | (ω.pts ∩ A i).ncard = k i}, R ω ∂poissonP) = 0 := by
  intro r; induction r with
  | zero =>
    intro R _ hpow A k _
    have hinter : (⋂ i : Fin 0, {ω : ConfigX | (ω.pts ∩ A i).ncard = k i}) = Set.univ := by
      ext ω; simp
    rw [hinter, setIntegral_univ]
    simpa using hpow 0 A (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  | succ m ih =>
    intro R hR hpow A k hA
    let A' : Fin m → Set SpaceX := fun i ↦ A i.castSucc
    let k' : Fin m → ℕ := fun i ↦ k i.castSucc
    let W : Set ConfigX := ⋂ i : Fin m, {ω : ConfigX | (ω.pts ∩ A' i).ncard = k' i}
    have hW_meas : MeasurableSet W := MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage
        (measurable_ncard_inter_of_isBounded (hA i.castSucc).1 (hA i.castSucc).2)
    let Y : ConfigX → ℝ := W.indicator R
    have hY_pow : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∫ ω, Y ω * u ^ (ω.pts ∩ A (Fin.last m)).ncard ∂poissonP) = 0 := fun u hu ↦ by
      have hpow_single : ∀ (r' : ℕ) (B : Fin r' → Set SpaceX),
          (∀ i, Bornology.IsBounded (B i) ∧ MeasurableSet (B i)) →
          ∀ (v : Fin r' → ℝ), (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) →
          (∫ ω, (R ω * u ^ (ω.pts ∩ A (Fin.last m)).ncard) *
            ∏ i : Fin r', v i ^ (ω.pts ∩ B i).ncard ∂poissonP) = 0 := by
        intro r' B hB v hv
        let Aext : Fin (r' + 1) → Set SpaceX := Fin.snoc B (A (Fin.last m))
        let w : Fin (r' + 1) → ℝ := Fin.snoc v u
        have hAext : ∀ j, Bornology.IsBounded (Aext j) ∧ MeasurableSet (Aext j) :=
          Fin.lastCases (by simpa [Aext] using hA (Fin.last m))
            (fun i ↦ by simpa [Aext] using hB i)
        have hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1 :=
          Fin.lastCases (by simpa [w] using hu) (fun i ↦ by simpa [w] using hv i)
        have hprod_eq : ∀ ω : ConfigX,
            (R ω * u ^ (ω.pts ∩ A (Fin.last m)).ncard) * ∏ i : Fin r', v i ^ (ω.pts ∩ B i).ncard =
              R ω * ∏ j : Fin (r' + 1), w j ^ (ω.pts ∩ Aext j).ncard := fun ω ↦ by
          rw [Fin.prod_univ_castSucc]; simp only [w, Aext, Fin.snoc_castSucc, Fin.snoc_last]; ring
        simp_rw [hprod_eq]; exact hpow (r' + 1) Aext hAext w hw
      have hint_u : Integrable (fun ω : ConfigX ↦ R ω * u ^ (ω.pts ∩ A (Fin.last m)).ncard)
          poissonP :=
        (hR.bdd_mul ((measurable_const.pow (measurable_ncard_inter_of_isBounded
          (hA (Fin.last m)).1 (hA (Fin.last m)).2)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg hu.1 _)]
            exact pow_le_one₀ hu.1 hu.2)).congr (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
      have hset := ih hint_u hpow_single A' k' (fun i ↦ hA i.castSucc)
      rw [← integral_indicator hW_meas] at hset
      refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hset
      by_cases hω : ω ∈ W <;> simp [Y, hω]
    have hind0 := integral_eq_zero_of_forall_pow_ncard (hR.indicator hW_meas)
      (hA (Fin.last m)).1 (hA (Fin.last m)).2 hY_pow (k (Fin.last m))
    have hS_split : (⋂ j : Fin (m + 1), {ω : ConfigX | (ω.pts ∩ A j).ncard = k j}) =
        W ∩ {ω : ConfigX | (ω.pts ∩ A (Fin.last m)).ncard = k (Fin.last m)} := by
      ext ω; simp only [W, A', k', Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩, fun ⟨h1, h2⟩ j ↦ Fin.lastCases h2 h1 j⟩
    have hLast_meas :
        MeasurableSet {ω : ConfigX | (ω.pts ∩ A (Fin.last m)).ncard = k (Fin.last m)} :=
      (measurableSet_singleton _).preimage
        (measurable_ncard_inter_of_isBounded (hA (Fin.last m)).1 (hA (Fin.last m)).2)
    rw [hS_split, ← integral_indicator (hW_meas.inter hLast_meas)]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hind0
    by_cases hωW : ω ∈ W <;> by_cases hωL : (ω.pts ∩ A (Fin.last m)).ncard = k (Fin.last m) <;>
      simp [hωW, hωL]

private lemma ae_eq_zero_of_integral_stochasticExpTM_eq_zero {R : ConfigX → ℝ}
    (hR_int : Integrable R poissonP) (hR0 : (∫ ω, R ω ∂poissonP) = 0)
    (horth_exp : ∀ (T M : ℝ≥0) {h : SpaceX → ℝ}, Measurable h → (∃ C : ℝ, ∀ z, |h z| ≤ C) →
      (∫ ω, R ω * stochasticExpTM T M h ω ∂poissonP) = 0) :
    R =ᵐ[poissonP] 0 := by
  let C : Set (Set ConfigX) :=
    {S : Set ConfigX | ∃ (r : ℕ) (A : Fin r → Set SpaceX) (k : Fin r → ℕ),
      (∀ i, Bornology.IsBounded (A i) ∧ MeasurableSet (A i)) ∧
      S = ⋂ i : Fin r, {ω : ConfigX | (ω.pts ∩ A i).ncard = k i}}
  have hpi : IsPiSystem C := by
    rintro s ⟨r₁, A₁, k₁, hA₁, rfl⟩ t ⟨r₂, A₂, k₂, hA₂, rfl⟩ _
    refine ⟨r₁ + r₂, Fin.append A₁ A₂, Fin.append k₁ k₂,
      Fin.addCases (fun i₁ ↦ by simpa using hA₁ i₁) (fun i₂ ↦ by simpa using hA₂ i₂), ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ Fin.addCases (fun i₁ ↦ by simpa using h1 i₁)
        (fun i₂ ↦ by simpa using h2 i₂),
      fun hw ↦ ⟨fun i₁ ↦ by simpa using hw (Fin.castAdd r₂ i₁),
        fun i₂ ↦ by simpa using hw (Fin.natAdd r₁ i₂)⟩⟩
  have hgen : (inferInstance : MeasurableSpace ConfigX) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change instMeasurableSpacePointConfig SpaceX ≤ _
      refine iSup_le fun Λ ↦ iSup_le fun hΛb ↦ iSup_le fun hΛm ↦ ?_
      rintro s ⟨U, _, rfl⟩
      rw [show (fun ω : ConfigX ↦ (ω.pts ∩ Λ).ncard) ⁻¹' U =
          ⋃ k ∈ U, {ω : ConfigX | (ω.pts ∩ Λ).ncard = k} from by ext ω; simp]
      refine MeasurableSet.biUnion (Set.to_countable U) fun k _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ Λ, fun _ ↦ k,
          fun _ ↦ ⟨hΛb, hΛm⟩, by ext ω; simp⟩
    · rintro S ⟨r, A, k, hA, rfl⟩
      exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton _).preimage
        (measurable_ncard_inter_of_isBounded (hA i).1 (hA i).2)
  have hzero_all : ∀ s : Set ConfigX, MeasurableSet s → (∫ ω in s, R ω ∂poissonP) = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hgen hpi (by simp) (fun t ht ↦ ?_)
      (fun t htm htz ↦ ?_) (fun f hdisj hfm hfz ↦ ?_) s hs
    · rcases ht with ⟨r, A, k, hA, htr⟩; rw [htr]
      exact integral_eq_zero_of_forall_multi_ncard r hR_int
        (integral_eq_zero_of_forall_multi_pow_ncard hR_int horth_exp) A k hA
    · rw [setIntegral_compl htm hR_int, hR0, htz, sub_zero]
    · rw [integral_iUnion hfm hdisj hR_int.integrableOn]; simp_rw [hfz, tsum_zero]
  exact hR_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hzero_all s hs

/-- Totality in $L^2(\mathbb{P})$: if $R \in L^2(\mathbb{P})$ has mean zero and is orthogonal to
all truncated tensor-power multiple integrals `wienerItoIntTM T M j (tensorPow h j)` ($j \ge 1$,
bounded measurable `h`), then $R = 0$ $\mathbb{P}$-a.s. -/
theorem ae_eq_zero_of_integral_wienerItoIntTM_tensorPow_eq_zero {R : ConfigX → ℝ}
    (hR2 : MemLp R 2 poissonP) (hR0 : (∫ ω, R ω ∂poissonP) = 0)
    (horth : ∀ (T M : ℝ≥0) (j : ℕ), 1 ≤ j → ∀ h : SpaceX → ℝ, Measurable h →
      (∃ C : ℝ, ∀ z, |h z| ≤ C) →
      (∫ ω, R ω * wienerItoIntTM T M j (tensorPow h j) ω ∂poissonP) = 0) :
    R =ᵐ[poissonP] 0 := by
  refine ae_eq_zero_of_integral_stochasticExpTM_eq_zero (hR2.integrable one_le_two) hR0
    fun T M h hh hbdd ↦ ?_
  have ht := tendsto_integral_mul_of_eLpNorm_two (fun _ ↦ hR2) hR2 (by simp)
    (fun N ↦ (memLp_const 1).add (memLp_finsetSum (Finset.Icc 1 N) fun j _ ↦
      (memLp_wienerItoIntTM_two T M j (measurable_tensorPow hh j)
        (memLp_tensorPow_rectMeasureTM_of_bdd T M hh hbdd j)).const_mul _))
    (memLp_stochasticExpTM_two T M hh hbdd) (tendsto_eLpNorm_stochasticExpTM T M hh hbdd)
  have hz : ∀ N : ℕ, (∫ ω, R ω * (1 + ∑ j ∈ Finset.Icc 1 N,
      (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω) ∂poissonP) = 0 := by
    intro N
    have hint_j : ∀ j ∈ Finset.Icc 1 N,
        Integrable (fun ω ↦ (1 / (j.factorial : ℝ)) *
          (R ω * wienerItoIntTM T M j (tensorPow h j) ω)) poissonP := fun j _ ↦
      (integrable_mul_wienerItoIntTM T M j (measurable_tensorPow hh j)
        (memLp_tensorPow_rectMeasureTM_of_bdd T M hh hbdd j) hR2).const_mul _
    rw [show (fun ω ↦ R ω * (1 + ∑ j ∈ Finset.Icc 1 N,
          (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow h j) ω)) = fun ω ↦
          R ω + ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
            (R ω * wienerItoIntTM T M j (tensorPow h j) ω) from funext fun ω ↦ by
        rw [mul_add, mul_one, Finset.mul_sum]
        exact congrArg (R ω + ·) (Finset.sum_congr rfl fun j _ ↦ by ring),
      integral_add (hR2.integrable one_le_two) (integrable_finsetSum _ hint_j), hR0,
      zero_add, integral_finsetSum _ hint_j]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [integral_const_mul, horth T M j (Finset.mem_Icc.mp hj).1 h hh hbdd, mul_zero]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun N ↦ (hz N).symm)

end Papers.arxiv_2209_01972
