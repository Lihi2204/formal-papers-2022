/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.Algorithms

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Theorem 3 and Corollary 1 Part 2 Large-$\epsilon$ Counterexamples (`Fed-EF-AMS`)

Counterexamples witnessing why the simplified Theorem 3 display (`\label{theo:rate AMS}`,
`arxiv.tex:411-412`) and literal Corollary 1 Part 2 display (`\label{coro:rates}`,
`arxiv.tex:419,425`) fail when $\epsilon \le 1$ is omitted and $\eta_l$ is not scaled by
$\sqrt{\epsilon}$, from Xiaoyun Li and Ping Li (*Analysis of Error Feedback in Federated
Non-Convex Optimization with Biased Compression*, `arXiv:2211.14292v1`).

## Main declarations

- **Counterexamples**: `exists_fedEfAms_large_eps_counterexample`,
  `exists_fedEfAms_coro_large_eps_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{theo:rate AMS}` (`arxiv.tex:409,411-412,1350`):
  `exists_fedEfAms_large_eps_counterexample`.
- `\label{coro:rates}` (`arxiv.tex:419,425`): `exists_fedEfAms_coro_large_eps_counterexample`.

## Formalization Notes

- **Omitted $\epsilon \le 1$ regime**: Both Theorem 3's simplified bound (`arxiv.tex:411-412`) and
  Corollary 1 Part 2's three-term display (`arxiv.tex:419,425`) fail as $\epsilon \to \infty$
  while all standing assumptions and all four Theorem 3 step-size conditions (`arxiv.tex:409`)
  remain satisfied.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

section AmsErrataWitnesses

private noncomputable abbrev ams1dObj : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ θ ↦ ‖θ‖ ^ 2 / 2

private abbrev ams1dGrad : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ θ ↦ θ

private abbrev ams1dOracle :
    ℕ → Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ _ _ θ ↦ θ

private noncomputable abbrev ams1dInit : Unit → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

private abbrev ams1dFiltration : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
  { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }

private lemma fedEfAms_1d_quad_witness {T : ℕ} (hT : 1 ≤ T) (η_l : ℝ)
    (hη_l_pos : 0 < η_l) (hη_l_le1 : η_l ≤ 1) :
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let P : Measure Unit := Measure.dirac ()
    let ε : ℝ := (256 * (T : ℝ)) ^ 2
    0 < ε ∧ Real.sqrt ε = 256 * (T : ℝ) ∧
      IsSmoothClients 1 ams1dObj ams1dGrad ∧
      HasBoundedVariance P ams1dFiltration ams1dGrad ams1dOracle
        (fun t ω ↦ (fedEfAmsSeq ams1dInit id ams1dOracle 1 1 η_l 0 1 ε t ω).theta)
        T 1 η_l 0 0 ∧
      HasBoundedGradients ams1dOracle
        (fun t ω ↦ (fedEfAmsSeq ams1dInit id ams1dOracle 1 1 η_l 0 1 ε t ω).theta)
        T 1 η_l 1 ∧
      HasCompressionDiscrepancy P id
        (fun t i ω ↦ localDelta (fun ω' ↦
          (fedEfAmsSeq ams1dInit id ams1dOracle 1 1 η_l 0 1 ε t ω').theta)
          ams1dOracle t η_l 1 i ω)
        (fun t i ω ↦ (fedEfAmsSeq ams1dInit id ams1dOracle 1 1 η_l 0 1 ε t ω).err i) T 0 ∧
      IsMinOn (clientAvgObj ams1dObj) Set.univ θStar ∧
      ∫ ω, clientAvgObj ams1dObj (ams1dInit ω) ∂P - clientAvgObj ams1dObj θStar = 1 / 2 ∧
      (9 : ℝ) / 16 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad ams1dGrad
          ((fedEfAmsSeq ams1dInit id ams1dOracle 1 1 η_l 0 1 ε t ω).theta)‖ ^ 2 ∂P := by
  intro θStar P ε
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hε_pos : 0 < ε := by positivity
  have hrt_eq : Real.sqrt ε = 256 * (T : ℝ) := Real.sqrt_sq (by positivity)
  have hsmooth : IsSmoothClients 1 ams1dObj ams1dGrad :=
    ⟨zero_le_one, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq⟩
  let st := fedEfAmsSeq ams1dInit id ams1dOracle 1 1 η_l 0 1 ε
  let r : ℝ := η_l / Real.sqrt ε
  have hr_nn : 0 ≤ r := by positivity
  have hr_le_bd : r ≤ 1 / (256 * (T : ℝ)) := by
    dsimp only [r]
    rw [hrt_eq]
    exact div_le_div_of_nonneg_right hη_l_le1 (by positivity)
  have hr_le1 : r ≤ 1 :=
    hr_le_bd.trans ((one_div_le_one_div_of_le one_pos (by linarith)).trans_eq one_div_one)
  have hv_zero : ∀ t : ℕ, (st t ()).sec = 0 ∧ (st t ()).vHat = 0 ∧
      (st t ()).theta = (1 - r) ^ t • ams1dInit () := by
    intro t
    induction t with
    | zero => simp [st]
    | succ t ih =>
      rcases ih with ⟨hsec, hvhat, hth⟩
      have hsec' : (st (t + 1) ()).sec = 0 := by
        ext j; simp [st, fedEfAmsSeq_succ, hsec]
      have hvhat' : (st (t + 1) ()).vHat = 0 := by
        ext j; simp [st, fedEfAmsSeq_succ, hsec, hvhat]
      have hth' : (st (t + 1) ()).theta = (1 - r) ^ (t + 1) • ams1dInit () := by
        ext j
        have hloc : localDelta (fun ω' ↦ (st t ω').theta) ams1dOracle t η_l 1 0 () =
            η_l • (st t ()).theta := by
          simp [localDelta_def, localTheta_zero, ams1dOracle]
        have herr : ∀ s : ℕ, (st s ()).err 0 = 0 := fun s ↦ by
          induction s with
          | zero => simp [st]
          | succ s ihs => simp [st, fedEfAmsSeq_succ, ihs]
        have hmom : (st (t + 1) ()).mom j = η_l * (st t ()).theta j := by
          simp [st, fedEfAmsSeq_succ, herr t, hloc]
        have hvj : (st (t + 1) ()).vHat j = 0 := by simp [hvhat']
        have hstep_j : (st (t + 1) ()).theta j = (1 - r) * (st t ()).theta j := by
          change (st t ()).theta j -
            1 * ((st (t + 1) ()).mom j / Real.sqrt ((st (t + 1) ()).vHat j + ε)) = _
          rw [hmom, hvj, zero_add]
          dsimp only [r]
          ring
        rw [hstep_j, hth, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          pow_succ']
        ring
      exact ⟨hsec', hvhat', hth'⟩
  have hnorm_θ₀ : ‖ams1dInit ()‖ = 1 := by
    have hsq : ‖ams1dInit ()‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [ams1dInit]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (ams1dInit ())])
  have hvar : HasBoundedVariance P ams1dFiltration ams1dGrad ams1dOracle
      (fun t ω ↦ (st t ω).theta) T 1 η_l 0 0 := by
    refine ⟨le_rfl, le_rfl, fun t _ ↦ ⟨StronglyMeasurable.of_discrete, ?_⟩,
      fun t _ i k hk ↦ ⟨StronglyMeasurable.of_discrete, ?_, ?_, ?_⟩,
      fun t _ k _ i j hij ↦ False.elim (hij (Subsingleton.elim i j)), fun t _ ↦ ?_⟩
    · change MemLp (fun _ : Unit ↦ (st t ()).theta) 2 P
      exact memLp_const _
    · have hc : localGrad (fun ω ↦ (st t ω).theta) ams1dOracle t η_l i k =
          fun _ ↦ localGrad (fun ω ↦ (st t ω).theta) ams1dOracle t η_l i k () :=
        funext fun _ ↦ rfl
      rw [hc]; exact memLp_const _
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      have hc : localGrad (fun ω ↦ (st t ω).theta) ams1dOracle t η_l i 0 =
          fun _ ↦ (st t ()).theta := rfl
      rw [hc]; exact Filter.EventuallyEq.of_eq (condExp_const le_rfl _)
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      simp [localTheta_zero, ams1dOracle, ams1dGrad]
    · simp [P, clientAvgGrad_def, ams1dGrad]
  have hgrad : HasBoundedGradients ams1dOracle (fun t ω ↦ (st t ω).theta) T 1 η_l 1 := by
    refine ⟨zero_le_one, fun t _ i k hk ω ↦ ?_⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    cases ω
    simp only [localGrad_def, localTheta_zero, ams1dOracle, (hv_zero t).2.2, norm_smul, hnorm_θ₀,
      mul_one, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hr_le1) t)]
    exact pow_le_one₀ (sub_nonneg.mpr hr_le1) (by linarith)
  have hdisc : HasCompressionDiscrepancy P id
      (fun t i ω ↦ localDelta (fun ω' ↦ (st t ω').theta) ams1dOracle t η_l 1 i ω)
      (fun t i ω ↦ (st t ω).err i) T 0 :=
    ⟨le_rfl, zero_lt_one, fun _ _ ↦ by simp [P]⟩
  have hmin : IsMinOn (clientAvgObj ams1dObj) Set.univ θStar := by
    intro x _
    change clientAvgObj ams1dObj θStar ≤ clientAvgObj ams1dObj x
    rw [clientAvgObj_def, clientAvgObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp only [ams1dObj, θStar]
    norm_num
    positivity
  have hgap :
      ∫ ω, clientAvgObj ams1dObj (ams1dInit ω) ∂P - clientAvgObj ams1dObj θStar = 1 / 2 := by
    simp [P, clientAvgObj_def, ams1dObj, θStar, hnorm_θ₀]
  have hlhs : (9 : ℝ) / 16 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖clientAvgGrad ams1dGrad ((st t ω).theta)‖ ^ 2 ∂P := by
    simp only [P, integral_dirac]
    have hterm : ∀ t < T, (9 : ℝ) / 16 ≤ ‖clientAvgGrad ams1dGrad ((st t ()).theta)‖ ^ 2 := by
      intro t ht
      have hbern : 1 + (t : ℝ) * (-r) ≤ (1 - r) ^ t := by
        simpa only [sub_eq_add_neg] using
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -r) t
      have htr : (t : ℝ) * r ≤ 1 / 4 := by
        have ht_le : (t : ℝ) ≤ T := Nat.cast_le.mpr ht.le
        calc (t : ℝ) * r
            ≤ (T : ℝ) * (1 / (256 * (T : ℝ))) :=
                mul_le_mul ht_le hr_le_bd hr_nn hT_pos.le
          _ = 1 / 256 := by field_simp [hT_pos.ne']
          _ ≤ 1 / 4 := by norm_num
      have hpow : (3 : ℝ) / 4 ≤ (1 - r) ^ t := by nlinarith
      simp only [clientAvgGrad_def, ams1dGrad, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
        (hv_zero t).2.2, norm_smul, hnorm_θ₀, mul_one,
        Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hr_le1) t)]
      calc (9 : ℝ) / 16 = ((3 : ℝ) / 4) ^ 2 := by norm_num
        _ ≤ ((1 - r) ^ t) ^ 2 := pow_le_pow_left₀ (by norm_num) hpow 2
    have hsum : (T : ℝ) * (9 / 16) ≤
        ∑ t ∈ Finset.range T, ‖clientAvgGrad ams1dGrad ((st t ()).theta)‖ ^ 2 := by
      calc (T : ℝ) * (9 / 16) = ∑ _t ∈ Finset.range T, (9 : ℝ) / 16 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
    rw [← div_eq_inv_mul, le_div_iff₀ hT_pos]
    linarith
  exact ⟨hε_pos, hrt_eq, hsmooth, hvar, hgrad, hdisc, hmin, hgap, hlhs⟩

/-- Counterexample witnessing why the simplified Theorem 3 display (`arxiv.tex:411-412`) requires
the $\epsilon \le 1$ condition stated in its proof (`arxiv.tex:1350`): for any candidate universal
constant $M \in \mathbb{R}$, choosing $n = 1, d = 1, K = 1, L = 1, G = 1, q = 0, \beta_1 = 0,
\beta_2 = 1, \sigma = \sigma_g = 0, \eta = 1, \eta_l = 1 / 128$, $T > 130 \max(M, 0)$, and
$\epsilon = (256 T)^2$ satisfies all standing assumptions and all four step-size bounds of
Theorem 3 (`arxiv.tex:409`), while the average expected squared gradient norm is at least $9/16$
whereas $M$ times the un-repaired right-hand side is strictly less than $1/2$. -/
theorem exists_fedEfAms_large_eps_counterexample (M : ℝ) :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2 / 2
    let gradF : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ θ ↦ θ
    let g : ℕ → Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ θ ↦ θ
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    ∃ (T : ℕ) (η η_l ε : ℝ),
      1 ≤ T ∧ 0 < η ∧ 0 < η_l ∧ 0 < ε ∧
      IsSmoothClients 1 f gradF ∧
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).theta) T 1 η_l 0 0 ∧
      HasBoundedGradients g
        (fun t ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).theta) T 1 η_l 1 ∧
      HasCompressionDiscrepancy P id
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω').theta) g t η_l 1 i ω)
        (fun t i ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).err i) T 0 ∧
      8 * (1 : ℝ) * 1 * η_l ≤ 1 ∧
      4 * (1 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * 1 * 1 * η_l ≤ (1 - (0 : ℝ) ^ 2) * Real.sqrt ε ∧
      8 * (1 : ℝ) * 1 * max 16 (32 * (0 : ℝ) ^ 2) * η * η_l ≤ Real.sqrt ε ∧
      8 * (1 : ℝ) * 1 * (3 * η ^ (1 / 3 : ℝ)) * η_l ≤ Real.sqrt ε ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
            (η * η_l * (T : ℝ) * 1) +
          (0 + 1) * (1 : ℝ) ^ 2 * 1 / ((T : ℝ) * Real.sqrt ε)) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).theta)‖ ^ 2 ∂P := by
  intro f gradF g θ₀ θStar P ℱ
  let M' : ℝ := max M 0
  let T : ℕ := Nat.floor (130 * M') + 1
  have hT : 1 ≤ T := Nat.le_add_left 1 _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hT_gt : 130 * M' < (T : ℝ) := by
    simpa [T, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (130 * M')
  let η_l : ℝ := 1 / 128
  obtain ⟨hε_pos, hrt_eq, hsmooth, hvar, hgrad, hdisc, hmin, hnum, hlhs⟩ :=
    fedEfAms_1d_quad_witness hT η_l (by norm_num [η_l]) (by norm_num [η_l])
  refine ⟨T, 1, η_l, (256 * (T : ℝ)) ^ 2, hT, one_pos, by positivity, hε_pos,
    hsmooth, hvar, hgrad, hdisc, by norm_num [η_l], ?_, ?_, ?_, hmin, ?_⟩
  · rw [hrt_eq]; dsimp only [η_l]; norm_num; linarith
  · rw [hrt_eq]; dsimp only [η_l]; norm_num; linarith
  · rw [hrt_eq]; dsimp only [η_l]; norm_num; linarith
  · have hrhs_le : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (1 * η_l * (T : ℝ) * 1) +
        (0 + 1) * (1 : ℝ) ^ 2 * 1 / ((T : ℝ) * Real.sqrt ((256 * (T : ℝ)) ^ 2)) ≤
        65 / (T : ℝ) := by
      rw [hnum, hrt_eq]; dsimp only [η_l]
      have h1 : (1 / 2 : ℝ) / (1 * (1 / 128) * (T : ℝ) * 1) = 64 / (T : ℝ) := by
        field_simp [hT_pos.ne']; ring
      have h2 : (0 + 1) * (1 : ℝ) ^ 2 * 1 / ((T : ℝ) * (256 * (T : ℝ))) ≤ 1 / (T : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hT_pos]; nlinarith
      calc (1 / 2 : ℝ) / (1 * (1 / 128) * (T : ℝ) * 1) +
            (0 + 1) * (1 : ℝ) ^ 2 * 1 / ((T : ℝ) * (256 * (T : ℝ)))
          ≤ 64 / (T : ℝ) + 1 / (T : ℝ) := by rw [h1]; exact add_le_add le_rfl h2
        _ = 65 / (T : ℝ) := by ring
    have hrhs_nn : 0 ≤ (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (1 * η_l * (T : ℝ) * 1) +
        (0 + 1) * (1 : ℝ) ^ 2 * 1 / ((T : ℝ) * Real.sqrt ((256 * (T : ℝ)) ^ 2)) := by
      rw [hnum]; positivity
    have hM_lt : M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (1 * η_l * (T : ℝ) * 1) +
        (0 + 1) * (1 : ℝ) ^ 2 * 1 / ((T : ℝ) * Real.sqrt ((256 * (T : ℝ)) ^ 2))) < 1 / 2 := by
      calc M * _ ≤ M' * _ := mul_le_mul_of_nonneg_right (le_max_left M 0) hrhs_nn
        _ ≤ M' * (65 / (T : ℝ)) := mul_le_mul_of_nonneg_left hrhs_le (le_max_right M 0)
        _ = (65 * M') / (T : ℝ) := by ring
        _ < 1 / 2 := by rw [div_lt_div_iff₀ hT_pos (by norm_num)]; linarith
    exact hM_lt.trans_le (by linarith)

/-- Counterexample witnessing why literal Corollary 1 Part 2 (`arxiv.tex:419,425`) fails when
$\epsilon \le 1$ is omitted and $\eta_l = \Theta(\frac{1}{K\sqrt{T}})$ lacks a $\sqrt{\epsilon}$
factor: for any candidate constant $M \in \mathbb{R}$, choosing $n = 1, d = 1, K = 1, L = 1,
G = 1, q = 0, \beta_1 = 0, \beta_2 = 1, \sigma = \sigma_g = 0$, $T = N^2$ with
$N > \max(M, 0)$, $\eta = \sqrt{K n} = 1$, $\eta_l = \frac{1}{8 K L \sqrt{T} M_{\mathrm{ams}}}
= \frac{1}{128\sqrt{T}}$, and $\epsilon = (256 T)^2$ satisfies $K n \le T$, all assumptions, and
all four Theorem 3 step-size conditions (`arxiv.tex:409`), while the average expected squared
gradient norm is at least $9/16$ whereas $M$ times the three-term display of `arxiv.tex:425` is
strictly less than $1/2$. -/
theorem exists_fedEfAms_coro_large_eps_counterexample (M : ℝ) :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2 / 2
    let gradF : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ θ ↦ θ
    let g : ℕ → Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ θ ↦ θ
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    ∃ (T : ℕ) (ε : ℝ),
      1 ≤ T ∧ 1 * 1 ≤ T ∧ 0 < ε ∧
      let C₁ : ℝ := (0 : ℝ) / (1 - 0) + 2 * 0 / (1 - 0 ^ 2)
      let M_ams : ℝ := max 16 (32 * C₁ ^ 2)
      let η : ℝ := Real.sqrt ((1 : ℝ) * (1 : ℝ))
      let η_l : ℝ := 1 / (8 * (1 : ℝ) * 1 * Real.sqrt T * M_ams)
      IsSmoothClients 1 f gradF ∧
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).theta) T 1 η_l 0 0 ∧
      HasBoundedGradients g
        (fun t ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).theta) T 1 η_l 1 ∧
      HasCompressionDiscrepancy P id
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω').theta) g t η_l 1 i ω)
        (fun t i ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).err i) T 0 ∧
      8 * (1 : ℝ) * 1 * η_l ≤ 1 ∧
      4 * (1 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * 1 * 1 * η_l ≤ (1 - (0 : ℝ) ^ 2) * Real.sqrt ε ∧
      8 * (1 : ℝ) * 1 * M_ams * η * η_l ≤ Real.sqrt ε ∧
      8 * (1 : ℝ) * 1 * (3 * η ^ (1 / 3 : ℝ)) * η_l ≤ Real.sqrt ε ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
            Real.sqrt ((T : ℝ) * (1 : ℝ) * (1 : ℝ)) +
          (1 / Real.sqrt ((T : ℝ) * (1 : ℝ) * (1 : ℝ))) * (0 : ℝ) ^ 2 +
          (1 / ((T : ℝ) * (1 : ℝ)) + Real.sqrt 1 / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 1)) *
            ((0 : ℝ) ^ 2 + 6 * (1 : ℝ) * (0 : ℝ) ^ 2)) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ε t ω).theta)‖ ^ 2 ∂P := by
  intro f gradF g θ₀ θStar P ℱ
  let M' : ℝ := max M 0
  let N : ℕ := Nat.floor M' + 1
  let T : ℕ := N * N
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hT : 1 ≤ T := Nat.mul_pos hN hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN_gt : M' < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one M'
  have hrtT : Real.sqrt T = N := by
    change Real.sqrt ((N * N : ℕ) : ℝ) = N
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg N)
  let C₁ : ℝ := (0 : ℝ) / (1 - 0) + 2 * 0 / (1 - 0 ^ 2)
  let M_ams : ℝ := max 16 (32 * C₁ ^ 2)
  let η : ℝ := Real.sqrt ((1 : ℝ) * (1 : ℝ))
  let η_l : ℝ := 1 / (8 * (1 : ℝ) * 1 * Real.sqrt T * M_ams)
  have hC1_eq : C₁ = 0 := by norm_num [C₁]
  have hM_eq : M_ams = 16 := by simp [M_ams, hC1_eq]
  have hη_eq : η = 1 := by norm_num [η]
  have hη_l_eq : η_l = 1 / (128 * (N : ℝ)) := by
    dsimp only [η_l]; rw [hM_eq, hrtT]; ring
  have hη_l_pos : 0 < η_l := by rw [hη_l_eq]; positivity
  have hη_l_le1 : η_l ≤ 1 := by
    rw [hη_l_eq]
    exact (one_div_le_one_div_of_le one_pos (by linarith)).trans_eq one_div_one
  obtain ⟨hε_pos, hrt_eq, hsmooth, hvar, hgrad, hdisc, hmin, hnum, hlhs⟩ :=
    fedEfAms_1d_quad_witness hT η_l hη_l_pos hη_l_le1
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  refine ⟨T, (256 * (T : ℝ)) ^ 2, hT, hT, hε_pos, ?_⟩
  dsimp only
  change IsSmoothClients 1 f gradF ∧
    HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ((256 * (T : ℝ)) ^ 2) t ω).theta) T 1 η_l 0 0 ∧
    HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ((256 * (T : ℝ)) ^ 2) t ω).theta) T 1 η_l 1 ∧
    HasCompressionDiscrepancy P id
      (fun t i ω ↦ localDelta (fun ω' ↦
        (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ((256 * (T : ℝ)) ^ 2) t ω').theta) g t η_l 1 i ω)
      (fun t i ω ↦
        (fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ((256 * (T : ℝ)) ^ 2) t ω).err i) T 0 ∧
    8 * (1 : ℝ) * 1 * η_l ≤ 1 ∧
    4 * (1 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * 1 * 1 * η_l ≤
      (1 - (0 : ℝ) ^ 2) * Real.sqrt ((256 * (T : ℝ)) ^ 2) ∧
    8 * (1 : ℝ) * 1 * M_ams * η * η_l ≤ Real.sqrt ((256 * (T : ℝ)) ^ 2) ∧
    8 * (1 : ℝ) * 1 * (3 * η ^ (1 / 3 : ℝ)) * η_l ≤ Real.sqrt ((256 * (T : ℝ)) ^ 2) ∧
    IsMinOn (clientAvgObj f) Set.univ θStar ∧
    M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          Real.sqrt ((T : ℝ) * (1 : ℝ) * (1 : ℝ)) +
        (1 / Real.sqrt ((T : ℝ) * (1 : ℝ) * (1 : ℝ))) * (0 : ℝ) ^ 2 +
        (1 / ((T : ℝ) * (1 : ℝ)) + Real.sqrt 1 / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 1)) *
          ((0 : ℝ) ^ 2 + 6 * (1 : ℝ) * (0 : ℝ) ^ 2)) <
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF
        ((fedEfAmsSeq θ₀ id g 1 η η_l 0 1 ((256 * (T : ℝ)) ^ 2) t ω).theta)‖ ^ 2 ∂P
  rw [hη_eq]
  refine ⟨hsmooth, hvar, hgrad, hdisc, ?_, ?_, ?_, ?_, hmin, ?_⟩
  · rw [hη_l_eq]
    have hdiv : 8 * (1 : ℝ) * 1 * (1 / (128 * (N : ℝ))) = 1 / (16 * (N : ℝ)) := by ring
    rw [hdiv, div_le_one (by positivity)]
    linarith
  · rw [hrt_eq]
    have : 4 * (1 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * 1 * 1 * η_l ≤ 4 := by
      have : (1 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = 1 := by norm_num
      rw [this]; linarith
    linarith
  · rw [hrt_eq, hM_eq]
    linarith
  · rw [hrt_eq]
    have : (1 : ℝ) ^ (1 / 3 : ℝ) = 1 := by norm_num
    rw [this]; linarith
  · have hrhs_eval : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          Real.sqrt ((T : ℝ) * (1 : ℝ) * (1 : ℝ)) +
        (1 / Real.sqrt ((T : ℝ) * (1 : ℝ) * (1 : ℝ))) * (0 : ℝ) ^ 2 +
        (1 / ((T : ℝ) * (1 : ℝ)) + Real.sqrt 1 / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 1)) *
          ((0 : ℝ) ^ 2 + 6 * (1 : ℝ) * (0 : ℝ) ^ 2) = 1 / (2 * (N : ℝ)) := by
      rw [hnum, mul_one, mul_one, hrtT]; ring
    have hrhs_nn : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
    have hM_lt : M * (1 / (2 * (N : ℝ))) < 1 / 2 := by
      calc M * (1 / (2 * (N : ℝ)))
          ≤ M' * (1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right (le_max_left M 0) hrhs_nn
        _ < (N : ℝ) * (1 / (2 * (N : ℝ))) := mul_lt_mul_of_pos_right hN_gt (by positivity)
        _ = 1 / 2 := by field_simp [hN_pos.ne']
    rw [hrhs_eval]
    exact hM_lt.trans_le (by linarith)

end AmsErrataWitnesses

end Papers.arxiv_2211_14292
