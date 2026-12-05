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

public import Papers.arxiv_2209_01972.PseudoChaoticAppend

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 3.12: Series Identity for Pseudo-Chaotic Coefficients

Formalizes Lemma 3.12 (`\label{lemma:technicalsumderivatives}`, `main.tex:583-615`) of
Hillairet and Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`),
under standard Lean axioms:

- $L^2(([0, T] \times [0, M])^k)$ convergence and `HasSum` identity for $F \in L^{2,T,M}(\Omega)$
  and $k \ge 1$ (`hasSum_chaosKernel_pseudoChaosCoeffTM_L2`,
  `hasSum_chaosKernel_pseudoChaosCoeffTM`, `hasSum_chaosKernel_pseudoChaosCoeffTM_succ`).

## Main declarations

- `Papers.«arxiv-2209.01972».hasSum_chaosKernel_pseudoChaosCoeffTM_L2`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_pseudoChaosCoeffTM`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_pseudoChaosCoeffTM_succ`.

## Source correspondence

- `main.tex` (`\label{lemma:technicalsumderivatives}`,
  `main.tex:583-615`): `hasSum_chaosKernel_pseudoChaosCoeffTM`,
  `hasSum_chaosKernel_pseudoChaosCoeffTM_succ`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Lemma 3.12 in $L^2(([0, T] \times [0, M])^k)$ and Almost Everywhere -/

private lemma memLp_approx_chaosKernel_pc (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) (N : ℕ) :
    let S_N : ConfigX → ℝ := fun ω ↦ (∫ η, F η ∂poissonP) +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        wienerItoIntTM T M j (chaosKernel j F) ω
    Measurable S_N ∧ MemLp S_N 2 poissonP := by
  refine ⟨?_, ?_⟩
  · refine measurable_const.add (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_)
    exact measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF)
  · refine (memLp_const _).add (memLp_finsetSum _ fun j _ ↦ ?_)
    exact (memLp_wienerItoIntTM_two T M j (measurable_chaosKernel j hF)
      (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2))).const_mul _

private lemma chaosKernel_append_int_approx_pc (T M : ℝ≥0) (k N m : ℕ) (hk : 1 ≤ k)
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    let S_N : ConfigX → ℝ := fun ω ↦ (∫ η, F η ∂poissonP) +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        wienerItoIntTM T M j (chaosKernel j F) ω
    (fun x : Fin k → SpaceX ↦ ∫ y : Fin m → SpaceX,
        chaosKernel (k + m) S_N (Fin.append x y) ∂rectMeasureTM T M m)
      =ᵐ[rectMeasureTM T M k]
    fun x ↦ ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
      ∫ y : Fin m → SpaceX,
        chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
          ∂rectMeasureTM T M m := by
  intro S_N
  let c₀ : ℝ := ∫ η, F η ∂poissonP
  let W (j : ℕ) (ω : ConfigX) : ℝ :=
    (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (chaosKernel j F) ω
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦
    measurable_const.mul (measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF))
  have hW_lp : ∀ j, MemLp (W j) 2 poissonP := fun j ↦
    (memLp_wienerItoIntTM_two T M j (measurable_chaosKernel j hF)
      (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2))).const_mul _
  have hint_iter : ∀ H : ConfigX → ℝ, Measurable H → MemLp H 2 poissonP →
      ∀ᵐ z ∂rectMeasureTM T M (k + m), Integrable (fun ω ↦ iterDiff z H ω) poissonP :=
    fun H hHm hH2 ↦
      (integrable_mul_iterDiff T M (k + m) (g := fun _ ↦ (1 : ℝ)) measurable_const
        (memLp_const 1) hHm hH2).prod_right_ae.mono fun z hz ↦ hz.congr
        (Filter.Eventually.of_forall fun ω ↦ one_mul _)
  have h_ae_all : ∀ᵐ z ∂rectMeasureTM T M (k + m),
      ∀ j ∈ Finset.Icc 1 N, Integrable (fun ω ↦ iterDiff z (W j) ω) poissonP := by
    filter_upwards [ae_ball_iff (Finset.Icc 1 N).countable_toSet |>.mpr fun j _ ↦
      hint_iter (W j) (hW_meas j) (hW_lp j)] with z hz
    exact hz
  have hae_ck_S : chaosKernel (k + m) S_N =ᵐ[rectMeasureTM T M (k + m)]
      fun z ↦ ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) z := by
    filter_upwards [h_ae_all] with z hz
    have hc₀_id : iterDiff z (fun _ ↦ c₀) = fun _ ↦ (0 : ℝ) := funext fun ω ↦
      iterDiff_const (by omega : 1 ≤ k + m) z c₀ ω
    have hS_iter : ∀ ω : ConfigX, iterDiff z S_N ω =
        ∑ j ∈ Finset.Icc 1 N, iterDiff z (W j) ω := fun ω ↦ by
      rw [iterDiff_eq_sum_powerset]
      have h1 : ∀ J : Finset (Fin (k + m)),
          (-1 : ℝ) ^ (k + m - J.card) * S_N (addFinset z J ω) =
            (-1 : ℝ) ^ (k + m - J.card) * c₀ +
              ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k + m - J.card) * W j (addFinset z J ω) :=
        fun J ↦ by dsimp only [S_N, c₀, W]; rw [mul_add, Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 N)]
      have hc₀_0 : (∑ J : Finset (Fin (k + m)), (-1 : ℝ) ^ (k + m - J.card) * c₀) = 0 := by
        have h' := congrFun hc₀_id ω
        rw [iterDiff_eq_sum_powerset] at h'
        exact h'
      rw [hc₀_0, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ (iterDiff_eq_sum_powerset z (W j) ω).symm
    have hck_W : ∀ j : ℕ, (∫ ω, iterDiff z (W j) ω ∂poissonP) =
        (1 / (j.factorial : ℝ)) *
          chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) z := fun j ↦ by
      rw [chaosKernel_apply, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [W]; rw [iterDiff_const_mul]
    rw [chaosKernel_apply]
    simp_rw [hS_iter]
    rw [integral_finsetSum _ hz]
    exact Finset.sum_congr rfl fun j _ ↦ hck_W j
  have hae_app_S : ∀ᵐ x ∂rectMeasureTM T M k, ∀ᵐ y ∂rectMeasureTM T M m,
      chaosKernel (k + m) S_N (Fin.append x y) =
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
          chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y) := by
    have hmp := Measure.ae_ae_of_ae_prod
      ((measurePreserving_append_rectMeasureTM T M k m).quasiMeasurePreserving.ae_eq_comp
        hae_ck_S)
    exact hmp.mono fun x hx ↦ hx.mono fun y hy ↦ hy
  have h_app_int_all : ∀ᵐ x ∂rectMeasureTM T M k, ∀ j ∈ Finset.Icc 1 N,
      Integrable (fun y : Fin m → SpaceX ↦
        chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y))
        (rectMeasureTM T M m) :=
    (ae_ball_iff (Finset.Icc 1 N).countable_toSet).mpr fun j _ ↦ integrable_chaosKernel_append
      T M k m (measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF))
      (memLp_wienerItoIntTM_two T M j (measurable_chaosKernel j hF)
        (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)))
  filter_upwards [hae_app_S, h_app_int_all] with x hx_eq hx_int
  rw [integral_congr_ae hx_eq]
  have h_int_j : ∀ j ∈ Finset.Icc 1 N, Integrable (fun y : Fin m → SpaceX ↦
      (1 / (j.factorial : ℝ)) *
        chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y))
      (rectMeasureTM T M m) := fun j hj ↦ (hx_int j hj).const_mul _
  rw [integral_finsetSum _ h_int_j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma finiteChaos_sum_S_N_pc (T M : ℝ≥0) (k N : ℕ) (hk : 1 ≤ k)
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    {g : (Fin k → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M k)) :
    let S_N : ConfigX → ℝ := fun ω ↦ (∫ η, F η ∂poissonP) +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        wienerItoIntTM T M j (chaosKernel j F) ω
    (∑ m ∈ Finset.range (N + 1),
        ∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) S_N (Fin.append x y)
            ∂rectMeasureTM T M m) ∂rectMeasureTM T M k) =
      ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k S_N x ∂rectMeasureTM T M k := by
  intro S_N
  let c₀ : ℝ := ∫ η, F η ∂poissonP
  let W (j : ℕ) (ω : ConfigX) : ℝ :=
    (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (chaosKernel j F) ω
  have hS_meas : Measurable S_N := (memLp_approx_chaosKernel_pc T M hF hF2 N).1
  have hS_lp : MemLp S_N 2 poissonP := (memLp_approx_chaosKernel_pc T M hF hF2 N).2
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦
    measurable_const.mul (measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF))
  have hW_lp : ∀ j, MemLp (W j) 2 poissonP := fun j ↦
    (memLp_wienerItoIntTM_two T M j (measurable_chaosKernel j hF)
      (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2))).const_mul _
  have hterm_eq : ∀ m ∈ Finset.range (N + 1),
      (∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) S_N (Fin.append x y)
            ∂rectMeasureTM T M m) ∂rectMeasureTM T M k) =
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
          ∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
            ∫ y : Fin m → SpaceX,
              chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
              ∂rectMeasureTM T M m) ∂rectMeasureTM T M k := by
    intro m _
    have hae_m := chaosKernel_append_int_approx_pc T M k N m hk hF hF2
    have hmul_ae : (fun x : Fin k → SpaceX ↦ g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) S_N (Fin.append x y) ∂rectMeasureTM T M m))
        =ᵐ[rectMeasureTM T M k]
        fun x ↦ ∑ j ∈ Finset.Icc 1 N, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ((1 / (j.factorial : ℝ)) *
            ∫ y : Fin m → SpaceX,
              chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
              ∂rectMeasureTM T M m)) := by
      filter_upwards [hae_m] with x hx
      have hx' : ∫ y : Fin m → SpaceX, chaosKernel (k + m) S_N (Fin.append x y)
            ∂rectMeasureTM T M m =
          ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * ∫ y : Fin m → SpaceX,
            chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
              ∂rectMeasureTM T M m := hx
      rw [hx', Finset.mul_sum, Finset.mul_sum]
    rw [integral_congr_ae hmul_ae]
    have hint_j : ∀ j ∈ Finset.Icc 1 N, Integrable (fun x : Fin k → SpaceX ↦
        g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((1 / (j.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX,
            chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
            ∂rectMeasureTM T M m))) (rectMeasureTM T M k) := by
      intro j _
      have hmem := (memLp_integral_chaosKernel_append T M k m
        (measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF))
        (memLp_wienerItoIntTM_two T M j (measurable_chaosKernel j hF)
          (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)))).1
      exact (hg2.integrable_mul ((hmem.const_mul _).const_mul _)).congr
        (Filter.Eventually.of_forall fun x ↦ by
          change g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((1 / (j.factorial : ℝ)) * _)) =
            g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((1 / (j.factorial : ℝ)) * _))
          rfl)
    rw [integral_finsetSum (f := fun j x ↦ g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ((1 / (j.factorial : ℝ)) * ∫ y : Fin m → SpaceX,
          chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
          ∂rectMeasureTM T M m))) _ hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  have hsum_range : ∀ j ∈ Finset.Icc 1 N,
      (∑ m ∈ Finset.range (N + 1),
          ∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
            ∫ y : Fin m → SpaceX,
              chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
              ∂rectMeasureTM T M m) ∂rectMeasureTM T M k) =
        ∑ m ∈ Finset.range (j + 1),
          ∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
            ∫ y : Fin m → SpaceX,
              chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
              ∂rectMeasureTM T M m) ∂rectMeasureTM T M k := by
    intro j hj
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hzero : ∀ m : ℕ, j + 1 ≤ m →
        (∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX,
            chaosKernel (k + m) (wienerItoIntTM T M j (chaosKernel j F)) (Fin.append x y)
            ∂rectMeasureTM T M m) ∂rectMeasureTM T M k) = 0 := by
      intro m hm
      let Wj := wienerItoIntTM T M j (chaosKernel j F)
      have hae0 : chaosKernel (k + m) Wj =ᵐ[rectMeasureTM T M (k + m)] 0 := by
        filter_upwards [ae_rectMeasureTM_injective_and_mem T M (k + m)] with z ⟨hz_inj, hzR⟩
        rw [chaosKernel_apply]
        have hae_ω : ∀ᵐ ω ∂poissonP, iterDiff z Wj ω = 0 := by
          filter_upwards [ae_poissonP_disjoint_tuple z] with ω hzω
          exact iterDiff_wienerItoIntTM_gt (by omega : j < k + m)
            (isSymmetricFun_chaosKernel j F) z hz_inj hzR hzω
        rw [integral_congr_ae hae_ω, integral_zero]; rfl
      have h_app0 := Measure.ae_ae_of_ae_prod
        ((measurePreserving_append_rectMeasureTM T M k m).quasiMeasurePreserving.ae_eq_comp hae0)
      refine integral_eq_zero_of_ae (h_app0.mono fun x hx ↦ ?_)
      have hx' : (fun y : Fin m → SpaceX ↦ chaosKernel (k + m) Wj (Fin.append x y)) =ᵐ[
          rectMeasureTM T M m] 0 := hx
      change g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ y : Fin m → SpaceX, chaosKernel (k + m) Wj (Fin.append x y) ∂rectMeasureTM T M m) = 0
      rw [integral_congr_ae hx', Pi.zero_def, integral_zero, mul_zero, mul_zero]
    rw [Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ N + 1)) fun m _ hm ↦
      hzero m (by rw [Finset.mem_range] at hm; omega)]
  have hrhs_eval : (∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k S_N x
        ∂rectMeasureTM T M k) =
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k
          (wienerItoIntTM T M j (chaosKernel j F)) x ∂rectMeasureTM T M k := by
    rw [← integral_mul_iterDiff_eq_pseudoChaosCoeffTM k hg hg2 hS_meas hS_lp]
    have hsplit_p : (fun p : (Fin k → SpaceX) × ConfigX ↦
          g p.1 * (vanishingDensity T M p.2 * iterDiff p.1 S_N p.2)) =
        fun p ↦ ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
          (g p.1 * (vanishingDensity T M p.2 *
            iterDiff p.1 (wienerItoIntTM T M j (chaosKernel j F)) p.2)) := by
      funext ⟨x, ω⟩
      have hc₀_id : iterDiff x (fun _ ↦ c₀) ω = 0 := iterDiff_const hk x c₀ ω
      have h_iter : iterDiff x S_N ω =
          ∑ j ∈ Finset.Icc 1 N, iterDiff x (W j) ω := by
        rw [iterDiff_eq_sum_powerset]
        have h1 : ∀ J : Finset (Fin k),
            (-1 : ℝ) ^ (k - J.card) * S_N (addFinset x J ω) =
              (-1 : ℝ) ^ (k - J.card) * c₀ +
                ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - J.card) * W j (addFinset x J ω) :=
          fun J ↦ by dsimp only [S_N, c₀, W]; rw [mul_add, Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 N)]
        have hc₀_0 : (∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) * c₀) = 0 := by
          have h' := hc₀_id
          rw [iterDiff_eq_sum_powerset] at h'
          exact h'
        rw [hc₀_0, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ (iterDiff_eq_sum_powerset x (W j) ω).symm
      rw [h_iter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [W]; rw [iterDiff_const_mul]; ring
    have hint_prod : ∀ (H : ConfigX → ℝ), Measurable H → MemLp H 2 poissonP →
        Integrable (fun p : (Fin k → SpaceX) × ConfigX ↦
          g p.1 * (vanishingDensity T M p.2 * iterDiff p.1 H p.2))
          ((rectMeasureTM T M k).prod poissonP) := fun H hHm hH2 ↦
      ((integrable_mul_iterDiff T M k hg hg2 hHm hH2).bdd_mul
        (c := Real.exp ((T : ℝ) * (M : ℝ)))
        ((measurable_vanishingDensity T M).comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          change ‖vanishingDensity T M p.2‖ ≤ Real.exp ((T : ℝ) * (M : ℝ))
          rw [Real.norm_of_nonneg (vanishingDensity_nonneg T M p.2)]
          exact vanishingDensity_le T M p.2)).congr
        (Filter.Eventually.of_forall fun p ↦ by dsimp only [Function.comp_apply]; ring)
    have h_sw_S : (∫ ω, (∫ x : Fin k → SpaceX, g x * iterDiff x S_N ω
          ∂rectMeasureTM T M k) * vanishingDensity T M ω ∂poissonP) =
        ∫ p : (Fin k → SpaceX) × ConfigX,
          g p.1 * (vanishingDensity T M p.2 * iterDiff p.1 S_N p.2)
          ∂((rectMeasureTM T M k).prod poissonP) := by
      have h_in : (fun ω : ConfigX ↦ (∫ x : Fin k → SpaceX, g x * iterDiff x S_N ω
            ∂rectMeasureTM T M k) * vanishingDensity T M ω) =ᵐ[poissonP]
          fun ω ↦ ∫ x : Fin k → SpaceX, g x * (vanishingDensity T M ω * iterDiff x S_N ω)
            ∂rectMeasureTM T M k := by
        filter_upwards [(integrable_mul_iterDiff T M k hg hg2 hS_meas hS_lp).prod_left_ae]
          with ω _
        rw [← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      rw [integral_congr_ae h_in, ← integral_prod_symm _ (hint_prod S_N hS_meas hS_lp)]
    rw [h_sw_S, integral_congr_ae (Filter.Eventually.of_forall (congrFun hsplit_p))]
    have hint_j : ∀ j ∈ Finset.Icc 1 N, Integrable (fun p : (Fin k → SpaceX) × ConfigX ↦
        (1 / (j.factorial : ℝ)) * (g p.1 * (vanishingDensity T M p.2 *
          iterDiff p.1 (wienerItoIntTM T M j (chaosKernel j F)) p.2)))
        ((rectMeasureTM T M k).prod poissonP) := fun j _ ↦
      (hint_prod _ (measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF))
        (memLp_wienerItoIntTM_two T M j (measurable_chaosKernel j hF)
          (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)))).const_mul
        _
    rw [integral_finsetSum _ hint_j]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    let Wj := wienerItoIntTM T M j (chaosKernel j F)
    have hWj_m : Measurable Wj := measurable_wienerItoIntTM T M j (measurable_chaosKernel j hF)
    have hWj_lp : MemLp Wj 2 poissonP := memLp_wienerItoIntTM_two T M j
      (measurable_chaosKernel j hF) (memLp_rectMeasureTM_of_spaceMeasure T M j
        (memLp_chaosKernel_two j hF hF2))
    rw [integral_const_mul, integral_prod_symm _ (hint_prod Wj hWj_m hWj_lp)]
    have h_in_j : (fun ω : ConfigX ↦ ∫ x : Fin k → SpaceX,
          g x * (vanishingDensity T M ω * iterDiff x Wj ω) ∂rectMeasureTM T M k) =ᵐ[poissonP]
        fun ω ↦ (∫ x : Fin k → SpaceX, g x * iterDiff x Wj ω ∂rectMeasureTM T M k) *
          vanishingDensity T M ω := by
      filter_upwards [(integrable_mul_iterDiff T M k hg hg2 hWj_m hWj_lp).prod_left_ae]
        with ω _
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [integral_congr_ae h_in_j,
      integral_mul_iterDiff_eq_pseudoChaosCoeffTM k hg hg2 hWj_m hWj_lp]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm, hrhs_eval]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum, hsum_range j hj,
    finiteChaos_sum_chaosKernel_append T M k j (isSymmetricFun_chaosKernel j F)
      (measurable_chaosKernel j hF)
      (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)) hg hg2]

/-- **$L^2(([0, T] \times [0, M])^k)$-valued Lemma 3.12**: for any $F \in L^{2,T,M}(\Omega)$ and
$k \ge 1$, the series
$\sum_{m=0}^\infty \frac{(-1)^m}{m!} \int_{([0,T]\times[0,M])^m} f_{k+m}^F(x, y)\,dy$
is unconditionally norm-summable in $L^2(([0,T]\times[0,M])^k)$ and converges in
$L^2(([0,T]\times[0,M])^k)$ to $c_k(x) = \mathbb{E}[L^{T,M} D^k_x F]$. -/
theorem hasSum_chaosKernel_pseudoChaosCoeffTM_L2 (T M : ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    {F : ConfigX → ℝ} (hF_mem : MemL2TM T M F) :
    let hF := (MemL2TM_def T M F ▸ hF_mem).1
    let hF2 := (MemL2TM_def T M F ▸ hF_mem).2.1
    let term : ℕ → (Fin k → SpaceX) → ℝ := fun m x ↦
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m
    let uTerm : ℕ → Lp ℝ 2 (rectMeasureTM T M k) := fun m ↦
      (((memLp_integral_chaosKernel_append T M k m hF hF2).1).const_mul _).toLp (term m)
    HasSum uTerm ((memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp
      (pseudoChaosCoeffTM T M k F)) := by
  intro hF hF2 term uTerm
  have hu_norm : Summable fun m : ℕ ↦ ‖uTerm m‖ := by
    have hnorm_eq : (fun m : ℕ ↦ ‖uTerm m‖) = fun m ↦
        Real.sqrt (∫ x : Fin k → SpaceX, (term m x) ^ 2 ∂rectMeasureTM T M k) := by
      funext m
      have hmem_m := ((memLp_integral_chaosKernel_append T M k m hF hF2).1).const_mul
        ((-1 : ℝ) ^ m / (m.factorial : ℝ))
      rw [← Real.sqrt_sq (norm_nonneg (uTerm m)), norm_sq_toLp_pc hmem_m]
    rw [hnorm_eq]
    exact summable_norm_pseudoChaosCoeffTM_terms T M k hF hF2
  have hhas : HasSum uTerm (∑' m : ℕ, uTerm m) := hu_norm.of_norm.hasSum
  suffices hsum_eq : (∑' m : ℕ, uTerm m) =
      (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp (pseudoChaosCoeffTM T M k F) by
    rwa [hsum_eq] at hhas
  have heq_sub : (∑' m : ℕ, uTerm m) -
      (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp (pseudoChaosCoeffTM T M k F) = 0 := by
    rw [← norm_eq_zero]
    have hsq : ‖(∑' m : ℕ, uTerm m) -
        (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp (pseudoChaosCoeffTM T M k F)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right]
      suffices hinner_eq : ∀ v : Lp ℝ 2 (rectMeasureTM T M k),
          ⟪v, ∑' m : ℕ, uTerm m⟫_ℝ =
            ⟪v, (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp (pseudoChaosCoeffTM T M k F)⟫_ℝ by
        rw [hinner_eq _, sub_self]
      intro v
      let g₀ : (Fin k → SpaceX) → ℝ := v
      have hg0_lp : MemLp g₀ 2 (rectMeasureTM T M k) := Lp.memLp v
      let g := hg0_lp.aestronglyMeasurable.mk g₀
      have hg : Measurable g := hg0_lp.aestronglyMeasurable.measurable_mk
      have hg_ae : g₀ =ᵐ[rectMeasureTM T M k] g := hg0_lp.aestronglyMeasurable.ae_eq_mk
      have hg2 : MemLp g 2 (rectMeasureTM T M k) := hg0_lp.ae_eq hg_ae
      have hv_eq : v = hg2.toLp g := by
        apply Lp.ext
        filter_upwards [hg2.coeFn_toLp, hg_ae] with x hx1 hx2
        rw [hx1, ← hx2]
      rw [hv_eq]
      let S_N : ℕ → ConfigX → ℝ := fun N ω ↦ (∫ η, F η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N,
          (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (chaosKernel j F) ω
      have hSN_meas : ∀ N, Measurable (S_N N) := fun N ↦
        (memLp_approx_chaosKernel_pc T M hF hF2 N).1
      have hSN_lp : ∀ N, MemLp (S_N N) 2 poissonP := fun N ↦
        (memLp_approx_chaosKernel_pc T M hF hF2 N).2
      have hconv_S : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP)
          atTop (𝓝 0) := by
        refine (tendsto_eLpNorm_chaosKernel_of_memL2TM T M hF_mem).congr fun N ↦ ?_
        rw [← eLpNorm_neg]
        exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Pi.neg_apply, S_N, neg_sub])
      have hinner_F : ⟪hg2.toLp g,
          (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp (pseudoChaosCoeffTM T M k F)⟫_ℝ =
          ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k F x ∂rectMeasureTM T M k := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp, (memLp_pseudoChaosCoeffTM_two T M k hF hF2).coeFn_toLp]
          with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_comm]
      let term_S (N m : ℕ) (x : Fin k → SpaceX) : ℝ :=
        ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) (S_N N) (Fin.append x y) ∂rectMeasureTM T M m
      let uTerm_S (N m : ℕ) : Lp ℝ 2 (rectMeasureTM T M k) :=
        (((memLp_integral_chaosKernel_append T M k m (hSN_meas N) (hSN_lp N)).1).const_mul _).toLp
          (term_S N m)
      have hinner_sum_S : ∀ N : ℕ,
          (∑ m ∈ Finset.range (N + 1), ⟪hg2.toLp g, uTerm_S N m⟫_ℝ) =
          ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k (S_N N) x ∂rectMeasureTM T M k := by
        intro N
        have heq : ∀ m : ℕ, ⟪hg2.toLp g, uTerm_S N m⟫_ℝ =
            ∫ x : Fin k → SpaceX, g x * term_S N m x ∂rectMeasureTM T M k := fun m ↦ by
          have hmem := ((memLp_integral_chaosKernel_append T M k m (hSN_meas N)
            (hSN_lp N)).1).const_mul ((-1 : ℝ) ^ m / (m.factorial : ℝ))
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hg2.coeFn_toLp, hmem.coeFn_toLp] with x h1 h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_comm]
        simp_rw [heq]
        exact finiteChaos_sum_S_N_pc T M k N hk hF hF2 hg hg2
      have hlim_rhs : Tendsto (fun N : ℕ ↦
          ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k (S_N N) x ∂rectMeasureTM T M k)
          atTop (𝓝 (∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k F x
            ∂rectMeasureTM T M k)) := by
        have hpc_tend := tendsto_eLpNorm_pseudoChaosCoeffTM T M k hSN_meas hSN_lp hF hF2 hconv_S
        have hmul_lim : Tendsto (fun N : ℕ ↦
            Real.sqrt (∫ x : Fin k → SpaceX, (g x) ^ 2 ∂rectMeasureTM T M k) *
              ENNReal.toReal (eLpNorm (fun x ↦ pseudoChaosCoeffTM T M k (S_N N) x -
                pseudoChaosCoeffTM T M k F x) 2 (rectMeasureTM T M k))) atTop (𝓝 0) := by
          have ht := (ENNReal.tendsto_toReal (by simp)).comp hpc_tend
          simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
            (tendsto_const_nhds (x :=
              Real.sqrt (∫ x : Fin k → SpaceX, (g x) ^ 2 ∂rectMeasureTM T M k))).mul ht
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm (fun N ↦ ?_) hmul_lim)
        let cN := fun x : Fin k → SpaceX ↦
          pseudoChaosCoeffTM T M k (S_N N) x - pseudoChaosCoeffTM T M k F x
        have hcN_lp : MemLp cN 2 (rectMeasureTM T M k) :=
          (memLp_pseudoChaosCoeffTM_two T M k (hSN_meas N) (hSN_lp N)).sub
            (memLp_pseudoChaosCoeffTM_two T M k hF hF2)
        have hsub_int :
            (∫ x, g x * pseudoChaosCoeffTM T M k (S_N N) x ∂rectMeasureTM T M k) -
              (∫ x, g x * pseudoChaosCoeffTM T M k F x ∂rectMeasureTM T M k) =
            ⟪hg2.toLp g, hcN_lp.toLp cN⟫_ℝ := by
          have hgS : Integrable (fun x ↦ g x * pseudoChaosCoeffTM T M k (S_N N) x)
              (rectMeasureTM T M k) :=
            hg2.integrable_mul (memLp_pseudoChaosCoeffTM_two T M k (hSN_meas N) (hSN_lp N))
          have hgF : Integrable (fun x ↦ g x * pseudoChaosCoeffTM T M k F x)
              (rectMeasureTM T M k) :=
            hg2.integrable_mul (memLp_pseudoChaosCoeffTM_two T M k hF hF2)
          rw [← integral_sub hgS hgF, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hg2.coeFn_toLp, hcN_lp.coeFn_toLp] with x h1 h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]; dsimp only [cN]; ring
        rw [hsub_int, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        refine (abs_real_inner_le_norm (hg2.toLp g) (hcN_lp.toLp cN)).trans_eq ?_
        rw [← Real.sqrt_sq (norm_nonneg (hg2.toLp g)), norm_sq_toLp_pc hg2]
        congr 1
        rw [← Real.sqrt_sq (norm_nonneg (hcN_lp.toLp cN)), norm_sq_toLp_pc hcN_lp]
        have hce : eLpNorm cN 2 (rectMeasureTM T M k) =
            ENNReal.ofReal (∫ x, (cN x) ^ 2 ∂rectMeasureTM T M k) ^ (1 / 2 : ℝ) :=
          eLpNorm_two_sq_eq_integral_sq
            ((measurable_pseudoChaosCoeffTM T M k (hSN_meas N)).sub
              (measurable_pseudoChaosCoeffTM T M k hF)).aestronglyMeasurable hcN_lp
        rw [hce, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
          ← Real.sqrt_eq_rpow]
      have hlim_lhs_series : Tendsto (fun N : ℕ ↦
          ∑ m ∈ Finset.range (N + 1), ⟪hg2.toLp g, uTerm m⟫_ℝ)
          atTop (𝓝 ⟪hg2.toLp g, ∑' m : ℕ, uTerm m⟫_ℝ) := by
        have hhas_in : HasSum (fun m : ℕ ↦ ⟪hg2.toLp g, uTerm m⟫_ℝ)
            ⟪hg2.toLp g, ∑' m : ℕ, uTerm m⟫_ℝ :=
          (ContinuousLinearMap.hasSum (innerSL ℝ (hg2.toLp g)) hhas)
        exact (hhas_in.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hbound_diff : ∀ N m : ℕ, ‖uTerm_S N m - uTerm m‖ ≤
          Real.sqrt (((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)) *
            ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP) := by
        intro N m
        let diff_fn : (Fin k → SpaceX) → ℝ := fun x ↦ term_S N m x - term m x
        have hmem_SN := ((memLp_integral_chaosKernel_append T M k m (hSN_meas N)
          (hSN_lp N)).1).const_mul ((-1 : ℝ) ^ m / (m.factorial : ℝ))
        have hmem_F := ((memLp_integral_chaosKernel_append T M k m hF hF2).1).const_mul
          ((-1 : ℝ) ^ m / (m.factorial : ℝ))
        have hmem_sub : MemLp diff_fn 2 (rectMeasureTM T M k) := hmem_SN.sub hmem_F
        have hsub_lp : uTerm_S N m - uTerm m = hmem_sub.toLp diff_fn := by
          apply Lp.ext
          filter_upwards [hmem_SN.coeFn_toLp, hmem_F.coeFn_toLp, hmem_sub.coeFn_toLp,
            Lp.coeFn_sub (uTerm_S N m) (uTerm m)] with x h1 h2 h3 hsub
          rw [hsub, Pi.sub_apply, h1, h2, h3]
        have h_ae_diff : diff_fn =ᵐ[rectMeasureTM T M k] fun x ↦
            ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
              ∫ y : Fin m → SpaceX, chaosKernel (k + m) (fun ω ↦ S_N N ω - F ω) (Fin.append x y)
                ∂rectMeasureTM T M m := by
          filter_upwards [chaosKernel_sub_append_eq k m (hSN_meas N) (hSN_lp N) hF hF2] with x hx
          dsimp only [diff_fn, term_S, term]; rw [hx, mul_sub]
        have hbd_sub := (memLp_integral_chaosKernel_append T M k m ((hSN_meas N).sub hF)
          ((hSN_lp N).sub hF2)).2
        have hsq_le : ‖uTerm_S N m - uTerm m‖ ^ 2 ≤
            (((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)) *
              ∫ ω, (S_N N ω - F ω) ^ 2 ∂poissonP := by
          rw [hsub_lp, norm_sq_toLp_pc hmem_sub,
            integral_congr_ae (h_ae_diff.mono fun x hx ↦ congrArg (· ^ 2) hx)]
          have hfactor : (fun x : Fin k → SpaceX ↦ (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
                ∫ y : Fin m → SpaceX,
                  chaosKernel (k + m) (fun ω ↦ S_N N ω - F ω) (Fin.append x y)
                  ∂rectMeasureTM T M m) ^ 2) =
              fun x ↦ (1 / (m.factorial : ℝ) ^ 2) *
                (∫ y : Fin m → SpaceX,
                  chaosKernel (k + m) (fun ω ↦ S_N N ω - F ω) (Fin.append x y)
                  ∂rectMeasureTM T M m) ^ 2 := funext fun x ↦ by
            rw [mul_pow, div_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
          change ∫ x : Fin k → SpaceX, (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
              ∫ y : Fin m → SpaceX,
                chaosKernel (k + m) (fun ω ↦ S_N N ω - F ω) (Fin.append x y)
                ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k ≤ _
          rw [hfactor, integral_const_mul]
          calc (1 / (m.factorial : ℝ) ^ 2) * ∫ x, (∫ y,
                  chaosKernel (k + m) (fun ω ↦ S_N N ω - F ω) (Fin.append x y)
                  ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k
              ≤ (1 / (m.factorial : ℝ) ^ 2) * (((T : ℝ) * (M : ℝ)) ^ m *
                  (((k + m).factorial : ℝ) * ∫ ω, (S_N N ω - F ω) ^ 2 ∂poissonP)) := by
                gcongr; exact hbd_sub
            _ = (((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)) *
                  ∫ ω, (S_N N ω - F ω) ^ 2 ∂poissonP := by ring
        have hel_eq : ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP) ^ 2 =
            ∫ ω, (S_N N ω - F ω) ^ 2 ∂poissonP := by
          have hce : eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP =
              ENNReal.ofReal (∫ ω, (S_N N ω - F ω) ^ 2 ∂poissonP) ^ (1 / 2 : ℝ) :=
            eLpNorm_two_sq_eq_integral_sq
              ((hSN_meas N).sub hF).aestronglyMeasurable ((hSN_lp N).sub hF2)
          rw [hce, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
            ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        rw [← hel_eq] at hsq_le
        calc ‖uTerm_S N m - uTerm m‖
            = Real.sqrt (‖uTerm_S N m - uTerm m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) /
                  ((m.factorial : ℝ) ^ 2)) *
                ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP) ^ 2) :=
              Real.sqrt_le_sqrt hsq_le
          _ = Real.sqrt (((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) /
                  ((m.factorial : ℝ) ^ 2)) *
                ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ENNReal.toReal_nonneg]
      let a : ℕ → ℝ := fun m ↦
        Real.sqrt (((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2))
      have hcoeff_sum : Summable a := by
        let R : ℝ := max (2 * ((T : ℝ) * (M : ℝ))) 1
        let C : ℝ := Real.sqrt ((2 : ℝ) ^ k * (k.factorial : ℝ) * R)
        let b : ℕ → ℝ := fun n ↦ R ^ n / (n.factorial : ℝ)
        refine ((summable_of_comp_div_two_pc (fun _ ↦ by positivity)
          (Real.summable_pow_div_factorial R)).mul_left C).of_nonneg_of_le
          (fun _ ↦ Real.sqrt_nonneg _) fun m ↦ ?_
        have hfac_n2 : ((m / 2).factorial : ℝ) ^ 2 ≤ (m.factorial : ℝ) := by
          exact_mod_cast factorial_half_sq_le m
        have hsq_term :
            ((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) ≤
            ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (R ^ m / (m.factorial : ℝ)) := by
          calc ((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)
              ≤ ((T : ℝ) * (M : ℝ)) ^ m *
                  ((2 : ℝ) ^ (k + m) * (k.factorial : ℝ) * (m.factorial : ℝ)) /
                  ((m.factorial : ℝ) ^ 2) := by
                gcongr; exact_mod_cast choose_add_factorial_le k m
            _ = ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
                  ((2 * ((T : ℝ) * (M : ℝ))) ^ m / (m.factorial : ℝ)) := by
                have hm0 : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
                rw [pow_add, mul_pow]; field_simp; ring
            _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (R ^ m / (m.factorial : ℝ)) := by
                gcongr; exact le_max_left _ _
        have hR_b : R ^ m / (m.factorial : ℝ) ≤ R * (b (m / 2)) ^ 2 := by
          have hpow' : R ^ m ≤ R * (R ^ (m / 2)) ^ 2 :=
            (pow_le_pow_right₀ (le_max_right _ _) (by omega : m ≤ 2 * (m / 2) + 1)).trans_eq
              (by rw [pow_succ', pow_mul, ← pow_mul, mul_comm 2 (m / 2), pow_mul])
          calc R ^ m / (m.factorial : ℝ) ≤ (R * (R ^ (m / 2)) ^ 2) / ((m / 2).factorial : ℝ) ^ 2 :=
                div_le_div₀ (by positivity) hpow'
                  (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m / 2))) 2) hfac_n2
            _ = R * (b (m / 2)) ^ 2 := by simp only [b, div_pow]; ring
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc ((T : ℝ) * (M : ℝ)) ^ m * ((k + m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)
            ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (R * (b (m / 2)) ^ 2) :=
              hsq_term.trans (mul_le_mul_of_nonneg_left hR_b (by positivity))
          _ = (C * b (m / 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hdiff_zero : Tendsto (fun N : ℕ ↦
          (∑ m ∈ Finset.range (N + 1), ⟪hg2.toLp g, uTerm_S N m⟫_ℝ) -
            ∑ m ∈ Finset.range (N + 1), ⟪hg2.toLp g, uTerm m⟫_ℝ) atTop (𝓝 0) := by
        let D : ℝ := ‖hg2.toLp g‖ * ∑' m : ℕ, a m
        have hD_lim : Tendsto (fun N : ℕ ↦
            D * ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP)) atTop (𝓝 0) := by
          have ht := (ENNReal.tendsto_toReal (by simp)).comp hconv_S
          simpa using (tendsto_const_nhds (x := D)).mul ht
        refine squeeze_zero_norm (fun N ↦ ?_) hD_lim
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ m ∈ Finset.range (N + 1), (⟪hg2.toLp g, uTerm_S N m⟫_ℝ - ⟪hg2.toLp g, uTerm m⟫_ℝ)‖
            ≤ ∑ m ∈ Finset.range (N + 1),
                ‖⟪hg2.toLp g, uTerm_S N m⟫_ℝ - ⟪hg2.toLp g, uTerm m⟫_ℝ‖ := norm_sum_le _ _
          _ = ∑ m ∈ Finset.range (N + 1), |⟪hg2.toLp g, uTerm_S N m - uTerm m⟫_ℝ| := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← inner_sub_right, Real.norm_eq_abs]
          _ ≤ ∑ m ∈ Finset.range (N + 1), ‖hg2.toLp g‖ * ‖uTerm_S N m - uTerm m‖ := by
              gcongr with m; exact abs_real_inner_le_norm _ _
          _ ≤ ∑ m ∈ Finset.range (N + 1), ‖hg2.toLp g‖ *
                (a m * ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP)) := by
              gcongr with m; exact hbound_diff N m
          _ = (‖hg2.toLp g‖ * ∑ m ∈ Finset.range (N + 1), a m) *
                ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
          _ ≤ D * ENNReal.toReal (eLpNorm (fun ω ↦ S_N N ω - F ω) 2 poissonP) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (hcoeff_sum.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ Real.sqrt_nonneg _)
                  (norm_nonneg _))
                ENNReal.toReal_nonneg
      have hlim_lhs_eq : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), ⟪hg2.toLp g, uTerm m⟫_ℝ)
          atTop (𝓝 ⟪hg2.toLp g,
            (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp (pseudoChaosCoeffTM T M k F)⟫_ℝ) := by
        have h1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), ⟪hg2.toLp g, uTerm_S N m⟫_ℝ)
            atTop (𝓝 ⟪hg2.toLp g,
              (memLp_pseudoChaosCoeffTM_two T M k hF hF2).toLp
                (pseudoChaosCoeffTM T M k F)⟫_ℝ) := by
          simp_rw [hinner_sum_S]; rwa [hinner_F]
        have h2 := h1.sub hdiff_zero
        rw [sub_zero] at h2
        exact h2.congr fun N ↦ sub_sub_cancel _ _
      exact tendsto_nhds_unique hlim_lhs_series hlim_lhs_eq
    exact sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp heq_sub

private lemma l1_le_sqrt_mul_L2_pc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x : α, |f x| ∂μ) ≤ Real.sqrt (μ Set.univ).toReal * ‖hf.toLp f‖ := by
  let h1 : MemLp (fun _ : α ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have habs : MemLp (fun x ↦ |f x|) 2 μ := hf.abs
  have hinner : (∫ x : α, |f x| ∂μ) = ⟪h1.toLp _, habs.toLp _⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, habs.coeFn_toLp] with x hx1 hxf
    simp only [RCLike.inner_apply, conj_trivial]; rw [hx1, hxf, mul_one]
  have h1_norm : ‖h1.toLp (fun _ ↦ 1)‖ = Real.sqrt (μ Set.univ).toReal := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_pc h1]; simp [measureReal_def]
  have habs_norm : ‖habs.toLp _‖ = ‖hf.toLp f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (hf.toLp f)),
      norm_sq_toLp_pc habs, norm_sq_toLp_pc hf]
    simp_rw [sq_abs]
  rw [hinner, ← h1_norm, ← habs_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm (h1.toLp _) (habs.toLp _))

private lemma l1_tail_tsum_tendsto_zero_pc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (term : ℕ → α → ℝ)
    (hmeas_term : ∀ m, Measurable (term m)) (hmem_term : ∀ m, MemLp (term m) 2 μ)
    (hu_norm : Summable fun m ↦ ‖(hmem_term m).toLp (term m)‖)
    (hae_sum_abs : ∀ᵐ x ∂μ, Summable fun m ↦ |term m x|)
    (hG_int : Integrable (fun x ↦ ∑' m : ℕ, term m x) μ) :
    Tendsto (fun N : ℕ ↦
      ∫ x : α, |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ∂μ) atTop (𝓝 0) := by
  have hmeas_abs : ∀ m : ℕ, Measurable fun x ↦ |term m x| := fun m ↦
    continuous_abs.measurable.comp (hmeas_term m)
  have hint_abs : ∀ m : ℕ, (∫⁻ x : α, ENNReal.ofReal |term m x| ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (μ Set.univ).toReal * ‖(hmem_term m).toLp (term m)‖) := fun m ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |term m x|)
      ((hmem_term m).abs.integrable one_le_two) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (l1_le_sqrt_mul_L2_pc (hmem_term m))
  have htail_bound : ∀ N : ℕ,
      (∫ x : α, |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ∂μ) ≤
        Real.sqrt (μ Set.univ).toReal * ∑' m : ℕ, ‖(hmem_term (m + N)).toLp (term (m + N))‖ := by
    intro N
    have hpt : ∀ᵐ x ∂μ,
        ENNReal.ofReal |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ≤
          ∑' m : ℕ, ENNReal.ofReal |term (m + N) x| :=
      hae_sum_abs.mono fun x hxs ↦ by
        have htail : (∑' m : ℕ, term m x) - ∑ m ∈ Finset.range N, term m x =
            ∑' m : ℕ, term (m + N) x := by
          linarith [hxs.of_abs.sum_add_tsum_nat_add N]
        have hxs_tail : Summable fun m : ℕ ↦ |term (m + N) x| :=
          hxs.comp_injective (add_left_injective N)
        have hle : |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ≤
            ∑' m : ℕ, |term (m + N) x| := by
          rw [abs_sub_comm, htail]
          have hnorm : Summable fun m : ℕ ↦ ‖term (m + N) x‖ := by
            simpa only [Real.norm_eq_abs] using hxs_tail
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        exact (ENNReal.ofReal_le_ofReal hle).trans_eq
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hxs_tail)
    have hPG_int : Integrable (fun x ↦
        |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x|) μ :=
      ((integrable_finsetSum _ fun m _ ↦ (hmem_term m).integrable one_le_two).sub hG_int).abs
    have htsum_tail : Summable fun m : ℕ ↦
        Real.sqrt (μ Set.univ).toReal * ‖(hmem_term (m + N)).toLp (term (m + N))‖ :=
      (hu_norm.comp_injective (add_left_injective N)).mul_left _
    have henn : ENNReal.ofReal (∫ x : α,
          |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ∂μ) ≤
        ENNReal.ofReal (Real.sqrt (μ Set.univ).toReal *
          ∑' m : ℕ, ‖(hmem_term (m + N)).toLp (term (m + N))‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hPG_int
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
      calc (∫⁻ x : α, ENNReal.ofReal
            |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ∂μ)
          ≤ ∫⁻ x : α, ∑' m : ℕ, ENNReal.ofReal |term (m + N) x| ∂μ := lintegral_mono_ae hpt
        _ = ∑' m : ℕ, ∫⁻ x : α, ENNReal.ofReal |term (m + N) x| ∂μ :=
            lintegral_tsum fun m ↦ (ENNReal.measurable_ofReal.comp (hmeas_abs (m + N))).aemeasurable
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.sqrt (μ Set.univ).toReal *
              ‖(hmem_term (m + N)).toLp (term (m + N))‖) := tsum_le_tsum fun m ↦ hint_abs (m + N)
        _ = ENNReal.ofReal (∑' m : ℕ, Real.sqrt (μ Set.univ).toReal *
              ‖(hmem_term (m + N)).toLp (term (m + N))‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
              htsum_tail).symm
        _ = ENNReal.ofReal (Real.sqrt (μ Set.univ).toReal *
              ∑' m : ℕ, ‖(hmem_term (m + N)).toLp (term (m + N))‖) := by rw [tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ ↦
      norm_nonneg _)) |>.mp henn
  have htail_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (μ Set.univ).toReal *
      ∑' m : ℕ, ‖(hmem_term (m + N)).toLp (term (m + N))‖) atTop (𝓝 0) := by
    have ht_tail : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, ‖(hmem_term (m + N)).toLp (term (m + N))‖)
        atTop (𝓝 0) := by
      have hsub := hu_norm.hasSum.tendsto_sum_nat.const_sub
        (∑' m : ℕ, ‖(hmem_term m).toLp (term m)‖)
      rw [hu_norm.hasSum.tsum_eq, sub_self] at hsub
      refine hsub.congr fun N ↦ ?_
      have hs := hu_norm.sum_add_tsum_nat_add N
      linarith
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := Real.sqrt (μ Set.univ).toReal)).mul ht_tail
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) htail_bound htail_lim

private lemma ae_hasSum_of_L2_summable_pc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (term : ℕ → α → ℝ) (c : α → ℝ)
    (hmeas_term : ∀ m, Measurable (term m)) (hmem_term : ∀ m, MemLp (term m) 2 μ)
    (hc : MemLp c 2 μ)
    (hu_hasSum : HasSum (fun m ↦ (hmem_term m).toLp (term m)) (hc.toLp c))
    (hu_norm : Summable fun m ↦ ‖(hmem_term m).toLp (term m)‖) :
    ∀ᵐ x ∂μ, HasSum (fun m ↦ term m x) (c x) := by
  let uTerm (m : ℕ) : Lp ℝ 2 μ := (hmem_term m).toLp (term m)
  let B : ℝ := Real.sqrt (μ Set.univ).toReal
  have hmeas_abs : ∀ m : ℕ, Measurable fun x ↦ |term m x| := fun m ↦
    continuous_abs.measurable.comp (hmeas_term m)
  have hint_abs : ∀ m : ℕ, (∫⁻ x : α, ENNReal.ofReal |term m x| ∂μ) ≤
      ENNReal.ofReal (B * ‖uTerm m‖) := fun m ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |term m x|)
      ((hmem_term m).abs.integrable one_le_two) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (l1_le_sqrt_mul_L2_pc (hmem_term m))
  have hdom_lt : (∫⁻ x : α, ∑' m : ℕ, ENNReal.ofReal |term m x| ∂μ) < ⊤ := by
    rw [lintegral_tsum (f := fun m x ↦ ENNReal.ofReal |term m x|)
      fun m ↦ (ENNReal.measurable_ofReal.comp (hmeas_abs m)).aemeasurable]
    refine (tsum_le_tsum hint_abs).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (hu_norm.mul_left B)]
    exact ENNReal.ofReal_lt_top
  have hae_sum_abs : ∀ᵐ x ∂μ, Summable fun m ↦ |term m x| :=
    (ae_lt_top (Measurable.tsum fun m ↦ ENNReal.measurable_ofReal.comp (hmeas_abs m))
      hdom_lt.ne).mono fun x hx ↦ by
      have hcoe : (∑' m : ℕ, ((Real.toNNReal |term m x| : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
        simpa only [Function.comp_apply, ENNReal.ofReal] using hx.ne
      exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)).congr
        fun m ↦ Real.coe_toNNReal _ (abs_nonneg _)
  have hD_int : Integrable (fun x ↦ ∑' m : ℕ, |term m x|) μ :=
    ⟨(Measurable.tsum hmeas_abs).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono_ae
      (hae_sum_abs.mono fun x hxs ↦ by
        rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _)]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hxs).le)) hdom_lt⟩
  have hG_int : Integrable (fun x ↦ ∑' m : ℕ, term m x) μ :=
    hD_int.mono' (Measurable.tsum hmeas_term).aestronglyMeasurable
      (hae_sum_abs.mono fun x hxs ↦ by
        have hnorm : Summable fun m ↦ ‖term m x‖ := by simpa only [Real.norm_eq_abs] using hxs
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm)
  have hP_int := l1_tail_tsum_tendsto_zero_pc term hmeas_term hmem_term hu_norm hae_sum_abs hG_int
  have hP_coeff : Tendsto (fun N : ℕ ↦
      ∫ x : α, |(∑ m ∈ Finset.range N, term m x) - c x| ∂μ) atTop (𝓝 0) := by
    have ht_sub : Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range N, uTerm m) - hc.toLp c)
        atTop (𝓝 0) := by
      have ht := hu_hasSum.tendsto_sum_nat.sub (tendsto_const_nhds (x := hc.toLp c))
      rwa [sub_self] at ht
    have hnorm_lim : Tendsto (fun N : ℕ ↦ B * ‖(∑ m ∈ Finset.range N, uTerm m) - hc.toLp c‖)
        atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := B)).mul (tendsto_zero_iff_norm_tendsto_zero.mp ht_sub)
      rwa [mul_zero] at ht
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun N ↦ ?_) hnorm_lim
    have hP_lp : MemLp (fun x ↦ (∑ m ∈ Finset.range N, term m x) - c x) 2 μ :=
      (memLp_finsetSum _ fun m _ ↦ hmem_term m).sub hc
    have hsum_ae : (⇑(∑ m ∈ Finset.range N, uTerm m) : α → ℝ) =ᵐ[μ]
        fun x ↦ ∑ m ∈ Finset.range N, term m x := by
      have hcoe : (⇑(∑ m ∈ Finset.range N, uTerm m) : α → ℝ) =ᵐ[μ]
          ∑ m ∈ Finset.range N, (⇑(uTerm m) : α → ℝ) := by
        clear hP_int hP_lp
        induction N with
        | zero => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
        | succ N ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          filter_upwards [ih, Lp.coeFn_add (∑ m ∈ Finset.range N, uTerm m) (uTerm N)]
            with x hx hadd
          rw [hadd, Pi.add_apply, Pi.add_apply, hx]
      filter_upwards [hcoe, (ae_all_iff.mpr fun m ↦ (hmem_term m).coeFn_toLp)] with x hx htm
      rw [hx, Finset.sum_apply]; exact Finset.sum_congr rfl fun m _ ↦ htm m
    have hlp_eq : hP_lp.toLp (fun x ↦ (∑ m ∈ Finset.range N, term m x) - c x) =
        (∑ m ∈ Finset.range N, uTerm m) - hc.toLp c := by
      apply Lp.ext
      filter_upwards [hP_lp.coeFn_toLp, hsum_ae, hc.coeFn_toLp,
        Lp.coeFn_sub (∑ m ∈ Finset.range N, uTerm m) (hc.toLp c)] with x h1 h2 h3 hsub
      rw [h1, hsub, Pi.sub_apply, h2, h3]
    simpa only [hlp_eq] using l1_le_sqrt_mul_L2_pc hP_lp
  have hGc_zero : (∫ x : α, |(∑' m : ℕ, term m x) - c x| ∂μ) = 0 := by
    have hle_sum : ∀ N : ℕ, (∫ x : α, |(∑' m : ℕ, term m x) - c x| ∂μ) ≤
        (∫ x : α, |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x| ∂μ) +
        (∫ x : α, |(∑ m ∈ Finset.range N, term m x) - c x| ∂μ) := fun N ↦ by
      have hi1 : Integrable (fun x ↦ |(∑ m ∈ Finset.range N, term m x) - ∑' m : ℕ, term m x|) μ :=
        ((integrable_finsetSum _ fun m _ ↦ (hmem_term m).integrable one_le_two).sub hG_int).abs
      have hi2 : Integrable (fun x ↦ |(∑ m ∈ Finset.range N, term m x) - c x|) μ :=
        ((integrable_finsetSum _ fun m _ ↦ (hmem_term m).integrable one_le_two).sub
          (hc.integrable one_le_two)).abs
      rw [← integral_add hi1 hi2]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hi1.add hi2) (Filter.Eventually.of_forall fun x ↦ ?_)
      simpa only [abs_sub_comm (∑ m ∈ Finset.range N, term m x) (∑' m : ℕ, term m x)]
        using abs_sub_le (∑' m : ℕ, term m x) (∑ m ∈ Finset.range N, term m x) (c x)
    exact le_antisymm (ge_of_tendsto (by simpa only [add_zero] using hP_int.add hP_coeff)
      (Eventually.of_forall hle_sum)) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hG_ae : (fun x ↦ ∑' m : ℕ, term m x) =ᵐ[μ] c := by
    have h_abs0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (hG_int.sub (hc.integrable one_le_two)).abs).mp hGc_zero
    exact h_abs0.mono fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)
  filter_upwards [hae_sum_abs, hG_ae] with x hxs hxeq
  rw [← hxeq]; exact hxs.of_abs.hasSum

/-- **Pointwise a.e. Lemma 3.12**: for any $F \in L^{2,T,M}(\Omega)$ and $k \ge 1$, for
`rectMeasureTM T M k`-a.e. $x \in ([0,T]\times[0,M])^k$,
$$\sum_{m=0}^{\infty} \frac{(-1)^m}{m!} \int_{([0,T]\times[0,M])^m}
  f_{k+m}^F(x, y)\,dy = c_k(x).$$ -/
theorem hasSum_chaosKernel_pseudoChaosCoeffTM (T M : ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    {F : ConfigX → ℝ} (hF_mem : MemL2TM T M F) :
    ∀ᵐ x ∂rectMeasureTM T M k,
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m)
        (pseudoChaosCoeffTM T M k F x) := by
  have hF := (MemL2TM_def T M F ▸ hF_mem).1
  have hF2 := (MemL2TM_def T M F ▸ hF_mem).2.1
  let term : ℕ → (Fin k → SpaceX) → ℝ := fun m x ↦
    ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
      ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m
  let hmem_term : ∀ m : ℕ, MemLp (term m) 2 (rectMeasureTM T M k) := fun m ↦
    ((memLp_integral_chaosKernel_append T M k m hF hF2).1).const_mul _
  have hmeas_term : ∀ m : ℕ, Measurable (term m) := fun m ↦
    measurable_const.mul ((((measurable_chaosKernel (k + m) hF).comp
      (measurePreserving_append_rectMeasureTM T M k m).measurable).stronglyMeasurable
      |>.integral_prod_right').measurable)
  have hu_norm : Summable fun m : ℕ ↦ ‖(hmem_term m).toLp (term m)‖ := by
    have hnorm_eq : (fun m : ℕ ↦ ‖(hmem_term m).toLp (term m)‖) = fun m ↦
        Real.sqrt (∫ x : Fin k → SpaceX, (term m x) ^ 2 ∂rectMeasureTM T M k) := funext fun m ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_pc (hmem_term m)]
    rw [hnorm_eq]; exact summable_norm_pseudoChaosCoeffTM_terms T M k hF hF2
  exact ae_hasSum_of_L2_summable_pc term (pseudoChaosCoeffTM T M k F) hmeas_term hmem_term
    (memLp_pseudoChaosCoeffTM_two T M k hF hF2)
    (hasSum_chaosKernel_pseudoChaosCoeffTM_L2 T M hk hF_mem) hu_norm

/-- **Lemma 3.12 (`\label{lemma:technicalsumderivatives}`, `main.tex:587`)**: splitting out the
$m = 0$ term and indexing $j = k + m$ for $m \ge 1$ ($j \ge k + 1$). -/
theorem hasSum_chaosKernel_pseudoChaosCoeffTM_succ (T M : ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    {F : ConfigX → ℝ} (hF_mem : MemL2TM T M F) :
    ∀ᵐ x ∂rectMeasureTM T M k,
      HasSum (fun m : ℕ ↦
          ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ∫ y : Fin (m + 1) → SpaceX,
              chaosKernel (k + (m + 1)) F (Fin.append x y) ∂rectMeasureTM T M (m + 1))
        (pseudoChaosCoeffTM T M k F x - chaosKernel k F x) := by
  have hF := (MemL2TM_def T M F ▸ hF_mem).1
  filter_upwards [hasSum_chaosKernel_pseudoChaosCoeffTM T M hk hF_mem] with x hx
  have h0 : ((-1 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      ∫ y : Fin 0 → SpaceX, chaosKernel (k + 0) F (Fin.append x y) ∂rectMeasureTM T M 0 =
      chaosKernel k F x := by
    have hrect0 : rectMeasureTM T M 0 = Measure.dirac Fin.elim0 := by
      simpa [rectMeasureTM_def, MeasurableEquiv.map_map_symm,
        Measure.map_dirac'
          (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm.measurable,
        Subsingleton.elim
          ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm ()) Fin.elim0]
        using congrArg (fun ν ↦ ν.map (MeasurableEquiv.ofUniqueOfUnique
          (Fin 0 → SpaceX) Unit).symm)
          (measurePreserving_pi_empty (fun _ : Fin 0 ↦ lebesgueX.restrict (rectTM T M))).map_eq
    have hfx : Fin.append x (Fin.elim0 : Fin 0 → SpaceX) = x := by
      funext i; exact Fin.append_left x (Fin.elim0 : Fin 0 → SpaceX) i
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, hrect0,
      integral_dirac' (f := fun y : Fin 0 → SpaceX ↦ chaosKernel (k + 0) F (Fin.append x y))
        Fin.elim0 (measurable_chaosKernel (k + 0) hF
          |>.comp ((measurePreserving_append_rectMeasureTM T M k 0).measurable.comp
            (measurable_const.prodMk measurable_id))).stronglyMeasurable]
    simp only [Nat.add_zero]
    change chaosKernel k F (Fin.append x (Fin.elim0 : Fin 0 → SpaceX)) = _
    rw [hfx]
  have hshift := (hasSum_nat_add_iff' 1).mpr hx
  rw [Finset.sum_range_one, h0] at hshift
  simpa only [add_comm 1] using hshift

end Papers.arxiv_2209_01972
