module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.EmpiricalLpCovering
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2210_01443.Defs
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Empirical Lp Covering Numbers and Pointwise Separability for Parallel DNNs

Uniform derivative estimates along coordinate words for bounded-weight deep neural networks,
piecewise polynomial multivariate Taylor approximation on box partitions, Pollard–Haussler
empirical `L_p` covering number bounds, and countable pointwise-dense subclasses
under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `exists_const_abs_coordinateDeriv_parallelDNN_le`: uniform bound `c_15 * C * B^((L-1)*k) * A^k`
  on all `k`-th order coordinate derivatives of `parallelDNN σ w` with no bias bounds required.
* `exists_subspace_taylor_approx_of_coordinateDeriv_le`,
  `exists_subspace_parallelDNN_uniform_approx`: finite-dimensional piecewise Taylor polynomial
  subspaces on `[-α, α]^d` uniformly approximating bounded-weight parallel DNNs.
* `parallelDNNClass`, `parallelDNNClass_def`, `mem_parallelDNNClass_iff`: bounded-weight parallel
  DNN function class without bias constraints.
* `empLpCoveringNumber_truncBetaFun_parallelDNN_le`: Lemma 4 for `1 ≤ p < ∞`.
* `empLpCoveringNumber_truncBetaFun_parallelDNN_one_le`,
  `empLpCoveringNumber_div_beta_parallelDNN_one_le`: `p = 1` empirical covering number bounds with
  all constants independent of `(α, β, A, B, C, K, ε, n, x)`.
* `hasCountablePointwiseDense_truncBetaFun_parallelDNN`,
  `hasCountablePointwiseDense_div_beta_truncBetaFun_parallelDNN`: countable pointwise-dense
  subclasses for bounded-weight truncated parallel DNN classes.

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{le4}`, `\label{le4eq1}`–`\label{le4eq3}` (lines 1118–1218):
    `exists_const_abs_coordinateDeriv_parallelDNN_le`,
    `exists_subspace_parallelDNN_uniform_approx`,
    `empLpCoveringNumber_truncBetaFun_parallelDNN_le`,
    `empLpCoveringNumber_truncBetaFun_parallelDNN_one_le`.
  - Section 4.2 Step 4 (lines 1604–1642):
    `empLpCoveringNumber_div_beta_parallelDNN_one_le`,
    `hasCountablePointwiseDense_div_beta_truncBetaFun_parallelDNN`.

## Formalization Notes

None (in Lemma 4, Pollard–Haussler covering at radius `ε / 2` yields a `p`-dependent factor
`6 * 4^p` inside `c_12`, while `c_13` and `c_14` are independent of `p` and at `p = 1` all three
constants are independent of all problem parameters).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ContDiff ENNReal Nat Topology

/-! ### 1. Higher-Order Coordinate Derivative Estimates Without Bias Bounds -/

section HigherDerivBounds

private lemma abs_list_sum_le_length_mul (L : List ℝ) {B : ℝ}
    (hL : ∀ x ∈ L, |x| ≤ B) : |L.sum| ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha : |a| ≤ B := hL a (by simp)
    have has : |as.sum| ≤ (as.length : ℝ) * B := ih fun x hx ↦ hL x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    calc |a + as.sum| ≤ |a| + |as.sum| := abs_add_le _ _
      _ ≤ B + (as.length : ℝ) * B := add_le_add ha has
      _ = ((as.length : ℝ) + 1) * B := by ring

private lemma length_revzip_sublists' {α : Type*} (l : List α) :
    l.sublists'.revzip.length = 2 ^ l.length := by
  simp [List.revzip, List.length_sublists']

private lemma contDiff_iteratedDeriv_of_add_le {k q m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hqm : q + m ≤ k) :
    ContDiff ℝ m (iteratedDeriv q σ) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  have hσ_nat := contDiff_nat_iff_iteratedDeriv.mp (hσ.of_le (by exact_mod_cast hqm))
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have heq : iteratedDeriv i (iteratedDeriv q σ) = iteratedDeriv (i + q) σ := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply]
    rw [heq]; exact hσ_nat.1 (i + q) (by omega)
  · have heq : iteratedDeriv i (iteratedDeriv q σ) = iteratedDeriv (i + q) σ := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply]
    rw [heq]; exact hσ_nat.2 (i + q) (by omega)

private lemma coordinateDeriv_singleton_iteratedDeriv_comp {d k q : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hq : q + 1 ≤ k) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (j : Fin d) :
    TauCeti.coordinateDeriv [j] (fun x ↦ iteratedDeriv q σ (g x)) =
      fun x ↦ iteratedDeriv (q + 1) σ (g x) * TauCeti.coordinateDeriv [j] g x := by
  funext x
  have hdiff_σ : DifferentiableAt ℝ (iteratedDeriv q σ) (g x) :=
    (contDiff_iteratedDeriv_of_add_le hσ hq).differentiable one_ne_zero (g x)
  have hdiff_g : DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x
  have hcomp : HasFDerivAt (fun y ↦ iteratedDeriv q σ (g y))
      ((deriv (iteratedDeriv q σ) (g x)) • fderiv ℝ g x) x :=
    hdiff_σ.hasDerivAt.comp_hasFDerivAt x hdiff_g.hasFDerivAt
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hcomp.fderiv,
    smul_apply, smul_eq_mul, iteratedDeriv_succ]

private lemma exists_chain_coordinateDeriv_bound (d k : ℕ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) {M : ℕ → ℝ} (hM_nn : ∀ q ≤ k, 0 ≤ M q)
    (hM : ∀ q ≤ k, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M q) {Cg : ℝ} (hCg : 0 ≤ Cg) :
    ∀ m : ℕ, ∃ Dm ≥ 0, ∀ (q : ℕ) (α : List (Fin d)), α.length = m → q + m ≤ k →
      ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ), ContDiff ℝ k g → 0 ≤ R →
      (∀ β : List (Fin d), 1 ≤ β.length → β.length ≤ k → ∀ x,
        |TauCeti.coordinateDeriv β g x| ≤ Cg * R ^ β.length) →
      ∀ x, |TauCeti.coordinateDeriv α (fun y ↦ iteratedDeriv q σ (g y)) x| ≤ Dm * R ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m'
    · refine ⟨∑ q ∈ Finset.range (k + 1), M q, Finset.sum_nonneg fun q hq ↦
        hM_nn q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), ?_⟩
      intro q α hlen hqm g R _ _ _ x
      obtain rfl : α = [] := List.eq_nil_of_length_eq_zero hlen
      rw [TauCeti.coordinateDeriv_nil, pow_zero, mul_one]
      have hq_le : q ≤ k := by omega
      exact (hM q hq_le (g x)).trans (Finset.single_le_sum (fun i hi ↦
        hM_nn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le)))
    · have ih_all : ∀ j ≤ m', ∃ Dj ≥ 0, ∀ (q : ℕ) (α : List (Fin d)), α.length = j → q + j ≤ k →
          ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ), ContDiff ℝ k g → 0 ≤ R →
          (∀ β : List (Fin d), 1 ≤ β.length → β.length ≤ k → ∀ x,
            |TauCeti.coordinateDeriv β g x| ≤ Cg * R ^ β.length) →
          ∀ x, |TauCeti.coordinateDeriv α (fun y ↦ iteratedDeriv q σ (g y)) x| ≤ Dj * R ^ j :=
        fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
      choose D hD_nn hD_bd using ih_all
      let Dprev : ℝ := ∑ j : Fin (m' + 1), D j.1 (Nat.lt_succ_iff.mp j.2)
      have hDprev_nn : 0 ≤ Dprev := Finset.sum_nonneg fun j _ ↦ hD_nn j.1 (Nat.lt_succ_iff.mp j.2)
      refine ⟨(2 ^ m' : ℝ) * Dprev * Cg, by positivity, ?_⟩
      intro q α hlen hqm g R hg hR hgb x
      have hne : α ≠ [] := by intro h0; subst h0; simp at hlen
      let u := α.dropLast
      let j := α.getLast hne
      have hα_eq : u ++ [j] = α := List.dropLast_append_getLast hne
      have hu_len : u.length = m' := by rw [List.length_dropLast, hlen]; omega
      have hq1_le : q + 1 ≤ k := by omega
      rw [← hα_eq, TauCeti.coordinateDeriv_append,
        coordinateDeriv_singleton_iteratedDeriv_comp hσ hq1_le
          (hg.of_le (by exact_mod_cast (by omega : 1 ≤ k))) j]
      have hF_cd : ContDiff ℝ u.length (fun y ↦ iteratedDeriv (q + 1) σ (g y)) :=
        (contDiff_iteratedDeriv_of_add_le hσ (by omega : (q + 1) + u.length ≤ k)).comp
          (hg.of_le (by exact_mod_cast (by omega : u.length ≤ k)))
      have hG_cd : ContDiff ℝ u.length (TauCeti.coordinateDeriv [j] g) :=
        hg.coordinateDeriv_of_le [j] (by simp only [List.length_singleton]; exact_mod_cast
          (by omega : u.length + 1 ≤ k))
      have hmul_fn : (fun y ↦ iteratedDeriv (q + 1) σ (g y) * TauCeti.coordinateDeriv [j] g y) =
          fun y ↦ (ContinuousLinearMap.mul ℝ ℝ) (iteratedDeriv (q + 1) σ (g y))
            (TauCeti.coordinateDeriv [j] g y) :=
        funext fun y ↦ by simp [ContinuousLinearMap.mul_apply']
      rw [hmul_fn, (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear hF_cd hG_cd x]
      have hterm : ∀ z ∈ u.sublists'.revzip.map (fun p ↦
          (ContinuousLinearMap.mul ℝ ℝ) (TauCeti.coordinateDeriv p.1
              (fun y ↦ iteratedDeriv (q + 1) σ (g y)) x)
            (TauCeti.coordinateDeriv p.2 (TauCeti.coordinateDeriv [j] g) x)),
          |z| ≤ (Dprev * Cg) * R ^ (m' + 1) := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        have hperm := List.revzip_sublists' u p.1 p.2 hp
        have hp_sum : p.1.length + p.2.length = m' := by
          rw [← List.length_append, hperm.length_eq, hu_len]
        have hp1_le : p.1.length ≤ m' := by omega
        have hF_bd : |TauCeti.coordinateDeriv p.1 (fun y ↦ iteratedDeriv (q + 1) σ (g y)) x| ≤
            D p.1.length hp1_le * R ^ p.1.length :=
          hD_bd p.1.length hp1_le (q + 1) p.1 rfl (by omega) g R hg hR hgb x
        have hD_le : D p.1.length hp1_le ≤ Dprev :=
          Finset.single_le_sum (fun (r : Fin (m' + 1)) _ ↦ hD_nn r.1 (Nat.lt_succ_iff.mp r.2))
            (Finset.mem_univ (⟨p.1.length, Nat.lt_succ_of_le hp1_le⟩ : Fin (m' + 1)))
        have hF_bd' : |TauCeti.coordinateDeriv p.1 (fun y ↦ iteratedDeriv (q + 1) σ (g y)) x| ≤
            Dprev * R ^ p.1.length :=
          hF_bd.trans (mul_le_mul_of_nonneg_right hD_le (pow_nonneg hR _))
        have hp2_eq : TauCeti.coordinateDeriv p.2 (TauCeti.coordinateDeriv [j] g) x =
            TauCeti.coordinateDeriv (p.2 ++ [j]) g x :=
          (congrFun (TauCeti.coordinateDeriv_append p.2 [j] g) x).symm
        have hG_bd : |TauCeti.coordinateDeriv p.2 (TauCeti.coordinateDeriv [j] g) x| ≤
            Cg * R ^ (p.2.length + 1) := by
          rw [hp2_eq]
          simpa using hgb (p.2 ++ [j]) (by simp) (by simp; omega) x
        calc |(ContinuousLinearMap.mul ℝ ℝ)
                (TauCeti.coordinateDeriv p.1 (fun y ↦ iteratedDeriv (q + 1) σ (g y)) x)
                (TauCeti.coordinateDeriv p.2 (TauCeti.coordinateDeriv [j] g) x)|
            = |TauCeti.coordinateDeriv p.1 (fun y ↦ iteratedDeriv (q + 1) σ (g y)) x| *
                |TauCeti.coordinateDeriv p.2 (TauCeti.coordinateDeriv [j] g) x| := by
              simp [ContinuousLinearMap.mul_apply', abs_mul]
          _ ≤ (Dprev * R ^ p.1.length) * (Cg * R ^ (p.2.length + 1)) :=
              mul_le_mul hF_bd' hG_bd (abs_nonneg _) (by positivity)
          _ = (Dprev * Cg) * R ^ (p.1.length + (p.2.length + 1)) := by rw [pow_add]; ring
          _ = (Dprev * Cg) * R ^ (m' + 1) := by rw [← Nat.add_assoc, hp_sum]
      refine (abs_list_sum_le_length_mul _ hterm).trans_eq ?_
      rw [List.length_map, length_revzip_sublists', hu_len]; push_cast; ring

private lemma exists_const_abs_coordinateDeriv_parallelLayerAct_le (d r k : ℕ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) {M : ℕ → ℝ} (hM_nn : ∀ q ≤ k, 0 ≤ M q)
    (hM : ∀ q ≤ k, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M q) :
    ∀ l : ℕ, ∃ Cl ≥ (1 : ℝ), ∀ {K L : ℕ} {A B : ℝ}, 1 ≤ A → 1 ≤ B →
      ∀ {w : ParallelDNNWeights K d r L} {k' : Fin K} {i : Fin r},
      (∀ (l' : Fin (L - 1)) (i' j' : Fin r), |w (.hidden l' k' i' j'.succ)| ≤ B) →
      (∀ (i' : Fin r) (j' : Fin d), |w (.input k' i' j'.succ)| ≤ A) →
      ∀ (β : List (Fin d)), 1 ≤ β.length → β.length ≤ k → ∀ x,
        |TauCeti.coordinateDeriv β (parallelLayerAct σ w k' l i) x| ≤
          Cl * (B ^ l * A) ^ β.length := by
  intro l
  induction l with
  | zero =>
    have hD₀_ex : ∀ m : Fin (k + 1), ∃ Dm ≥ 0, ∀ (q : ℕ) (α : List (Fin d)), α.length = m.1 →
        q + m.1 ≤ k → ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ), ContDiff ℝ k g → 0 ≤ R →
        (∀ β : List (Fin d), 1 ≤ β.length → β.length ≤ k → ∀ x,
          |TauCeti.coordinateDeriv β g x| ≤ 1 * R ^ β.length) →
        ∀ x, |TauCeti.coordinateDeriv α (fun y ↦ iteratedDeriv q σ (g y)) x| ≤ Dm * R ^ m.1 :=
      fun m ↦ exists_chain_coordinateDeriv_bound d k hσ hM_nn hM zero_le_one m.1
    choose D0 hD0_nn hD0_bd using hD₀_ex
    let C₀ : ℝ := 1 + ∑ m : Fin (k + 1), D0 m
    have hC₀_ge : 1 ≤ C₀ := by
      have : 0 ≤ ∑ m : Fin (k + 1), D0 m := Finset.sum_nonneg fun m _ ↦ hD0_nn m
      linarith
    refine ⟨C₀, hC₀_ge, fun {K L} {A B} hA hB {w k' i} _ hw_in β hβ1 hβk x ↦ ?_⟩
    let g0 : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (∑ j : Fin d, w (.input k' i j.succ) * y j) + w (.input k' i 0)
    have hg0_cd : ContDiff ℝ k g0 := ContDiff.add (ContDiff.sum fun j _ ↦
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff) contDiff_const
    have hg0_bd : ∀ γ : List (Fin d), 1 ≤ γ.length → γ.length ≤ k → ∀ y,
        |TauCeti.coordinateDeriv γ g0 y| ≤ 1 * A ^ γ.length := by
      intro γ hγ1 hγk y
      rcases eq_or_lt_of_le hγ1 with h1 | hgt1
      · obtain ⟨s, rfl⟩ : ∃ s : Fin d, γ = [s] := by
          rcases γ with _ | ⟨s, _ | _⟩
          · simp at h1
          · exact ⟨s, rfl⟩
          · simp at h1
        have hderiv : HasFDerivAt g0
            (∑ j : Fin d, w (.input k' i j.succ) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
          have hlin : HasFDerivAt (fun z ↦ ∑ j : Fin d, w (.input k' i j.succ) * z j)
              (∑ j : Fin d, w (.input k' i j.succ) • EuclideanSpace.proj (𝕜 := ℝ) j) y :=
            HasFDerivAt.fun_sum fun j _ ↦ by
              simpa [smul_eq_mul] using ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_mul
                (w (.input k' i j.succ))
          simpa [g0] using hlin.add_const (w (.input k' i 0))
        rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hderiv.fderiv]
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, PiLp.proj_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.length_singleton,
          pow_one, one_mul]
        exact hw_in i s
      · have hne : γ ≠ [] := by intro h0; subst h0; simp at hγ1
        let u := γ.dropLast
        let s := γ.getLast hne
        have hu_ne : u ≠ [] := by
          intro hu0
          have hlen_u := List.length_dropLast (xs := γ)
          change u.length = γ.length - 1 at hlen_u
          rw [hu0] at hlen_u; simp at hlen_u; omega
        have hγ_eq : u ++ [s] = γ := List.dropLast_append_getLast hne
        have hsingle_const : TauCeti.coordinateDeriv [s] g0 = fun _ ↦ w (.input k' i s.succ) := by
          funext z
          have hderiv : HasFDerivAt g0
              (∑ j : Fin d, w (.input k' i j.succ) • EuclideanSpace.proj (𝕜 := ℝ) j) z := by
            have hlin : HasFDerivAt (fun z' ↦ ∑ j : Fin d, w (.input k' i j.succ) * z' j)
                (∑ j : Fin d, w (.input k' i j.succ) • EuclideanSpace.proj (𝕜 := ℝ) j) z :=
              HasFDerivAt.fun_sum fun j _ ↦ by
                simpa [smul_eq_mul] using ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_mul
                  (w (.input k' i j.succ))
            simpa [g0] using hlin.add_const (w (.input k' i 0))
          rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hderiv.fderiv]
          simp
        rw [← hγ_eq, TauCeti.coordinateDeriv_append, hsingle_const,
          TauCeti.coordinateDeriv_const _ hu_ne, Pi.zero_apply, abs_zero]
        exact mul_nonneg zero_le_one (pow_nonneg (zero_le_one.trans hA) _)
    have hact_eq : parallelLayerAct σ w k' 0 i = fun y ↦ iteratedDeriv 0 σ (g0 y) := by
      funext y; simp [parallelLayerAct_zero, g0]
    rw [hact_eq, pow_zero, one_mul]
    have hbd := hD0_bd ⟨β.length, Nat.lt_succ_of_le hβk⟩ 0 β rfl (by simpa using hβk) g0 A hg0_cd
      (zero_le_one.trans hA) hg0_bd x
    have hD_le : D0 ⟨β.length, Nat.lt_succ_of_le hβk⟩ ≤ C₀ :=
      (Finset.single_le_sum (fun m _ ↦ hD0_nn m) (Finset.mem_univ _)).trans (by linarith)
    exact hbd.trans (mul_le_mul_of_nonneg_right hD_le (pow_nonneg (zero_le_one.trans hA) _))
  | succ l ih =>
    obtain ⟨Cl, hCl1, hCl⟩ := ih
    let Cg : ℝ := (r : ℝ) * Cl
    have hCg_nn : 0 ≤ Cg := by positivity
    have hD_ex : ∀ m : Fin (k + 1), ∃ Dm ≥ 0, ∀ (q : ℕ) (α : List (Fin d)), α.length = m.1 →
        q + m.1 ≤ k → ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ), ContDiff ℝ k g → 0 ≤ R →
        (∀ β : List (Fin d), 1 ≤ β.length → β.length ≤ k → ∀ x,
          |TauCeti.coordinateDeriv β g x| ≤ Cg * R ^ β.length) →
        ∀ x, |TauCeti.coordinateDeriv α (fun y ↦ iteratedDeriv q σ (g y)) x| ≤ Dm * R ^ m.1 :=
      fun m ↦ exists_chain_coordinateDeriv_bound d k hσ hM_nn hM hCg_nn m.1
    choose D1 hD1_nn hD1_bd using hD_ex
    let Csucc : ℝ := max Cl (1 + ∑ m : Fin (k + 1), D1 m)
    have hCsucc_ge1 : 1 ≤ Csucc := le_trans hCl1 (le_max_left _ _)
    refine ⟨Csucc, hCsucc_ge1, fun {K L} {A B} hA hB {w k' i} hw_hid hw_in β hβ1 hβk x ↦ ?_⟩
    by_cases hl : l < L - 1
    · have hact_eq : parallelLayerAct σ w k' (l + 1) i = fun y ↦ iteratedDeriv 0 σ
          ((∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) * parallelLayerAct σ w k' l j y) +
            w (.hidden ⟨l, hl⟩ k' i 0)) := by
        funext y; simp [parallelLayerAct_succ_of_lt _ _ _ hl]
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
        (∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) * parallelLayerAct σ w k' l j y) +
          w (.hidden ⟨l, hl⟩ k' i 0)
      have hlayer_cd : ∀ (m : ℕ) (j : Fin r),
          ContDiff ℝ k (parallelLayerAct σ w k' m j) := by
        intro m
        induction m with
        | zero =>
          intro j
          exact hσ.comp (ContDiff.add (ContDiff.sum fun s _ ↦
            contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) s).contDiff) contDiff_const)
        | succ m ihm =>
          intro j
          by_cases hm : m < L - 1
          · rw [show parallelLayerAct σ w k' (m + 1) j = fun y ↦
                σ ((∑ s : Fin r, w (.hidden ⟨m, hm⟩ k' j s.succ) *
                  parallelLayerAct σ w k' m s y) + w (.hidden ⟨m, hm⟩ k' j 0)) from
                funext fun y ↦ parallelLayerAct_succ_of_lt σ w k' hm j y]
            exact hσ.comp (ContDiff.add (ContDiff.sum fun s _ ↦
              contDiff_const.mul (ihm s)) contDiff_const)
          · rw [show parallelLayerAct σ w k' (m + 1) j = parallelLayerAct σ w k' m j from
              funext fun y ↦ parallelLayerAct_succ_of_ge σ w k' (not_lt.mp hm) j y]
            exact ihm j
      have hg_cd : ContDiff ℝ k g := ContDiff.add (ContDiff.sum fun j _ ↦
        contDiff_const.mul (hlayer_cd l j)) contDiff_const
      have hg_bd : ∀ γ : List (Fin d), 1 ≤ γ.length → γ.length ≤ k → ∀ y,
          |TauCeti.coordinateDeriv γ g y| ≤ Cg * (B ^ (l + 1) * A) ^ γ.length := by
        intro γ hγ1 hγk y
        have hne : γ ≠ [] := by intro h0; subst h0; simp at hγ1
        have hsum_cd : ContDiff ℝ γ.length
            (fun y ↦ ∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) *
              parallelLayerAct σ w k' l j y) :=
          ContDiff.sum fun j _ ↦
            contDiff_const.mul ((hlayer_cd l j).of_le (by exact_mod_cast hγk))
        have hadd := TauCeti.coordinateDeriv_add γ hsum_cd
          (contDiff_const (c := w (.hidden ⟨l, hl⟩ k' i 0)))
        have hsum_eq : TauCeti.coordinateDeriv γ
            (fun y ↦ ∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) *
              parallelLayerAct σ w k' l j y) =
            ∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) •
              TauCeti.coordinateDeriv γ (parallelLayerAct σ w k' l j) := by
          have h1 : (fun y ↦ ∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) *
              parallelLayerAct σ w k' l j y) =
              ∑ j : Fin r, fun y ↦ w (.hidden ⟨l, hl⟩ k' i j.succ) *
                parallelLayerAct σ w k' l j y := by funext z; simp
          rw [h1, TauCeti.coordinateDeriv_sum γ fun j _ ↦
            contDiff_const.mul ((hlayer_cd l j).of_le (by exact_mod_cast hγk))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (fun y ↦ w (.hidden ⟨l, hl⟩ k' i j.succ) * parallelLayerAct σ w k' l j y) =
              w (.hidden ⟨l, hl⟩ k' i j.succ) • parallelLayerAct σ w k' l j from rfl,
            TauCeti.coordinateDeriv_const_smul]
        have hconst0 : TauCeti.coordinateDeriv γ
            (fun _ : EuclideanSpace ℝ (Fin d) ↦ w (.hidden ⟨l, hl⟩ k' i 0)) = 0 :=
          TauCeti.coordinateDeriv_const _ hne
        have hg_eq : g = (fun y ↦ ∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) *
            parallelLayerAct σ w k' l j y) +
            fun _ : EuclideanSpace ℝ (Fin d) ↦ w (.hidden ⟨l, hl⟩ k' i 0) := rfl
        have hg_deriv : TauCeti.coordinateDeriv γ g y =
            ∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) *
              TauCeti.coordinateDeriv γ (parallelLayerAct σ w k' l j) y := by
          have := congrFun hadd y
          rw [hg_eq, this, Pi.add_apply, hsum_eq, hconst0]
          simp [Finset.sum_apply, smul_eq_mul]
        rw [hg_deriv]
        calc |∑ j : Fin r, w (.hidden ⟨l, hl⟩ k' i j.succ) *
                TauCeti.coordinateDeriv γ (parallelLayerAct σ w k' l j) y|
            ≤ ∑ j : Fin r, |w (.hidden ⟨l, hl⟩ k' i j.succ) *
                TauCeti.coordinateDeriv γ (parallelLayerAct σ w k' l j) y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin r, B * (Cl * (B ^ l * A) ^ γ.length) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hw_hid ⟨l, hl⟩ i j) (hCl hA hB hw_hid hw_in γ hγ1 hγk y)
                (abs_nonneg _) (by positivity)
          _ = Cg * (B * (B ^ l * A) ^ γ.length) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [Cg]; ring
          _ ≤ Cg * (B ^ (l + 1) * A) ^ γ.length := by
              refine mul_le_mul_of_nonneg_left ?_ hCg_nn
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hA) _)
              exact pow_le_pow_right₀ hB (by nlinarith)
      rw [hact_eq]
      have hbd := hD1_bd ⟨β.length, Nat.lt_succ_of_le hβk⟩ 0 β rfl (by simpa using hβk)
        g (B ^ (l + 1) * A) hg_cd (by positivity) hg_bd x
      have hD_le : D1 ⟨β.length, Nat.lt_succ_of_le hβk⟩ ≤ Csucc :=
        le_trans ((Finset.single_le_sum (fun m _ ↦ hD1_nn m) (Finset.mem_univ _)).trans
          (by linarith)) (le_max_right _ _)
      exact hbd.trans (mul_le_mul_of_nonneg_right hD_le (pow_nonneg (by positivity) _))
    · have heq : parallelLayerAct σ w k' (l + 1) i = parallelLayerAct σ w k' l i :=
        funext fun y ↦ parallelLayerAct_succ_of_ge σ w k' (not_lt.mp hl) i y
      rw [heq]
      have hbd := hCl (i := i) hA hB hw_hid hw_in β hβ1 hβk x
      have hpow : (B ^ l * A) ^ β.length ≤ (B ^ (l + 1) * A) ^ β.length :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hB (Nat.le_succ l)) (zero_le_one.trans hA)) _
      exact hbd.trans (mul_le_mul (le_max_left _ _) hpow (pow_nonneg (by positivity) _)
        (zero_le_one.trans hCsucc_ge1))

/-- Uniform bound on `k`-th order coordinate derivatives of `parallelDNN σ w` (`1 ≤ k`), requiring
no bounds on bias weights (`\label{le4eq1}`–`\label{le4eq3}`). -/
theorem exists_const_abs_coordinateDeriv_parallelDNN_le (d r L k : ℕ) (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c15 ≥ (1 : ℝ), ∀ {K : ℕ} {A B C : ℝ}, 1 ≤ A → 1 ≤ B → 1 ≤ C →
      ∀ {w : ParallelDNNWeights K d r L},
      (∑ j : Fin K, |w (.outer j)| ≤ C) →
      (∀ (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
        |w (.hidden l k' i j.succ)| ≤ B) →
      (∀ (k' : Fin K) (i : Fin r) (j : Fin d), |w (.input k' i j.succ)| ≤ A) →
      ∀ (α : List (Fin d)), α.length = k → ∀ x : EuclideanSpace ℝ (Fin d),
        |TauCeti.coordinateDeriv α (parallelDNN σ w) x| ≤
          c15 * C * B ^ ((L - 1) * k) * A ^ k := by
  have hM_ex : ∀ q : Fin (k + 1), ∃ M ≥ (0 : ℝ), ∀ t : ℝ, |iteratedDeriv q.1 σ t| ≤ M := by
    intro q
    obtain ⟨M₀, hM₀⟩ := hσ_bdd q.1 (Nat.lt_succ_iff.mp q.2)
    exact ⟨max M₀ 0, le_max_right _ _, fun t ↦ (hM₀ t).trans (le_max_left _ _)⟩
  choose M_fin hM_fin_nn hM_fin using hM_ex
  let M : ℕ → ℝ := fun q ↦ if hq : q ≤ k then M_fin ⟨q, Nat.lt_succ_of_le hq⟩ else 0
  have hM_nn : ∀ q ≤ k, 0 ≤ M q := fun q hq ↦ by simp [M, hq, hM_fin_nn]
  have hM : ∀ q ≤ k, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M q := fun q hq t ↦ by
    simp only [M, hq, ↓reduceDIte]; exact hM_fin ⟨q, Nat.lt_succ_of_le hq⟩ t
  obtain ⟨c15, hc15_ge1, hact⟩ :=
    exists_const_abs_coordinateDeriv_parallelLayerAct_le d r k hσ hM_nn hM (L - 1)
  refine ⟨c15, hc15_ge1, fun {K} {A B C} hA hB hC {w} hw_out hw_hid hw_in α hlen x ↦ ?_⟩
  have hsub_cd : ∀ k' : Fin K, ContDiff ℝ k (parallelSubNet σ w k') := fun k' ↦
    contDiff_parallelSubNet_x hσ w k'
  have hsum_fn : parallelDNN σ w =
      ∑ k' : Fin K, fun y ↦ w (.outer k') * parallelSubNet σ w k' y := by
    funext y; simp [parallelDNN_def]
  have hderiv_eq : TauCeti.coordinateDeriv α (parallelDNN σ w) x =
      ∑ k' : Fin K, w (.outer k') * TauCeti.coordinateDeriv α (parallelSubNet σ w k') x := by
    rw [hsum_fn, TauCeti.coordinateDeriv_sum α fun k' _ ↦
      contDiff_const.mul ((hsub_cd k').of_le (by exact_mod_cast hlen.le))]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have hsmul : (fun y ↦ w (.outer k') * parallelSubNet σ w k' y) =
        w (.outer k') • parallelSubNet σ w k' := by funext y; rfl
    rw [hsmul, TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
  have hsub_bd : ∀ k' : Fin K,
      |TauCeti.coordinateDeriv α (parallelSubNet σ w k') x| ≤
        c15 * B ^ ((L - 1) * k) * A ^ k := fun k' ↦ by
    by_cases hr : 0 < r
    · have hsub_eq : parallelSubNet σ w k' = parallelLayerAct σ w k' (L - 1) ⟨0, hr⟩ :=
        funext fun y ↦ parallelSubNet_of_pos σ w k' hr y
      rw [hsub_eq]
      have h0 := hact (i := ⟨0, hr⟩) hA hB (fun l' i' j' ↦ hw_hid l' k' i' j')
        (fun i' j' ↦ hw_in k' i' j') α (by omega) (by omega) x
      refine h0.trans_eq ?_
      rw [hlen, mul_pow, ← pow_mul]; ring
    · have h0r : r = 0 := by omega
      subst h0r
      have hsub0 : parallelSubNet σ w k' = 0 := funext fun y ↦ parallelSubNet_zero_width σ w k' y
      rw [hsub0, TauCeti.coordinateDeriv_zero, Pi.zero_apply, abs_zero]
      positivity
  rw [hderiv_eq]
  calc |∑ k' : Fin K, w (.outer k') * TauCeti.coordinateDeriv α (parallelSubNet σ w k') x|
      ≤ ∑ k' : Fin K, |w (.outer k') * TauCeti.coordinateDeriv α (parallelSubNet σ w k') x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k' : Fin K, |w (.outer k')| * (c15 * B ^ ((L - 1) * k) * A ^ k) := by
        refine Finset.sum_le_sum fun k' _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hsub_bd k') (abs_nonneg _)
    _ = (∑ k' : Fin K, |w (.outer k')|) * (c15 * B ^ ((L - 1) * k) * A ^ k) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * (c15 * B ^ ((L - 1) * k) * A ^ k) :=
        mul_le_mul_of_nonneg_right hw_out (by positivity)
    _ = c15 * C * B ^ ((L - 1) * k) * A ^ k := by ring

end HigherDerivBounds

/-! ### 2. Piecewise Taylor Polynomial Subspace Approximation -/

section TaylorSubspace

private def boxGridIdx {d : ℕ} (α h : ℝ) {M : ℕ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin M :=
  fun j ↦ ⟨min (M - 1) ⌊(x j + α) / h⌋₊, by omega⟩

private def boxGridCenter {d : ℕ} (α h : ℝ) {M : ℕ}
    (ν : Fin d → Fin M) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j ↦ -α + (((ν j).1 : ℝ) + 1 / 2) * h

private lemma abs_boxGridCenter_le {d : ℕ} {α h : ℝ} (hh : 0 < h)
    {M : ℕ} (hMh : (M : ℝ) * h = 2 * α)
    (ν : Fin d → Fin M) (j : Fin d) : |boxGridCenter α h ν j| ≤ α := by
  simp only [boxGridCenter, PiLp.toLp_apply]
  have h1 : (0 : ℝ) ≤ ((ν j).1 : ℝ) + 1 / 2 := by positivity
  have h2 : ((ν j).1 : ℝ) + 1 / 2 ≤ M := by
    have hlt : (ν j).1 + 1 ≤ M := Nat.succ_le_of_lt (ν j).2
    have hltR : ((ν j).1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt
    linarith
  have hmul1 : 0 ≤ (((ν j).1 : ℝ) + 1 / 2) * h := mul_nonneg h1 hh.le
  have hmul2 : (((ν j).1 : ℝ) + 1 / 2) * h ≤ 2 * α := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hh.le]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_boxGridCenter_le {d : ℕ} {α h : ℝ} (hh : 0 < h)
    {M : ℕ} (hM : 0 < M) (hMh : (M : ℝ) * h = 2 * α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, |x j| ≤ α) (j : Fin d) :
    |x j - boxGridCenter α h (boxGridIdx α h hM x) j| ≤ h / 2 := by
  simp only [boxGridCenter, PiLp.toLp_apply, boxGridIdx]
  let u : ℝ := (x j + α) / h
  have hxa := abs_le.mp (hx j)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hh.le
  have huM : u ≤ M := (div_le_iff₀ hh).mpr (by linarith [hMh])
  have h_eq : x j - (-α + ((min (M - 1) ⌊u⌋₊ : ℕ) + 1 / 2 : ℝ) * h) =
      h * (u - ((min (M - 1) ⌊u⌋₊ : ℕ) + 1 / 2 : ℝ)) := by
    dsimp [u]; field_simp [hh.ne']; ring
  rw [h_eq, abs_mul, abs_of_pos hh]
  have habs_u : |u - ((min (M - 1) ⌊u⌋₊ : ℕ) + 1 / 2 : ℝ)| ≤ 1 / 2 := by
    by_cases hfl : ⌊u⌋₊ < M
    · have hmin : min (M - 1) ⌊u⌋₊ = ⌊u⌋₊ := Nat.min_eq_right (by omega)
      rw [hmin]
      have hlo : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
      have hhi : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hM_le : M ≤ ⌊u⌋₊ := not_lt.mp hfl
      have hmin : min (M - 1) ⌊u⌋₊ = M - 1 := Nat.min_eq_left (by omega)
      have hu_ge_M : (M : ℝ) ≤ u := by
        exact_mod_cast (show (M : ℝ) ≤ (⌊u⌋₊ : ℝ) from by exact_mod_cast hM_le).trans
          (Nat.floor_le hu0)
      have hu_eq : u = M := le_antisymm huM hu_ge_M
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM, Nat.cast_one]
      rw [hmin, hcast, hu_eq]
      ring_nf; norm_num
  nlinarith

private def taylorCellBasis {d k M : ℕ} (α h : ℝ) (hM : 0 < M)
    (p : Σ (_ : Fin d → Fin M) (m : Fin k), (Fin m.1 → Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if (∀ j : Fin d, |x j| ≤ α) ∧ boxGridIdx α h hM x = p.1 then
    ∏ s : Fin p.2.1.1, (x (p.2.2 s) - boxGridCenter α h p.1 (p.2.2 s))
  else 0

private lemma lineMap_mem_box {d : ℕ} {α : ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ j : Fin d, |x₀ j| ≤ α) (hx : ∀ j : Fin d, |x j| ≤ α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin d) :
    |(x₀ + t • (x - x₀)) j| ≤ α := by
  have h1 : (x₀ + t • (x - x₀)) j = (1 - t) * x₀ j + t * x j := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [h1]
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc |(1 - t) * x₀ j + t * x j| ≤ |(1 - t) * x₀ j| + |t * x j| := abs_add_le _ _
    _ = (1 - t) * |x₀ j| + t * |x j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht.1]
    _ ≤ (1 - t) * α + t * α := add_le_add (mul_le_mul_of_nonneg_left (hx₀ j) ht1)
        (mul_le_mul_of_nonneg_left (hx j) ht.1)
    _ = α := by ring

private lemma iteratedDeriv_comp_lineMap {d : ℕ} (m : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ m f) (x₀ v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ f (x₀ + s • v)) t =
      iteratedFDeriv ℝ m f (x₀ + t • v) (fun _ : Fin m ↦ v) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : ∀ s : ℝ, HasFDerivAt (fun s' : ℝ ↦ x₀ + s' • v) L s := fun s ↦ by
    have hsmul : HasFDerivAt (fun s' : ℝ ↦ s' • v) L s := by
      simpa [L, ContinuousLinearMap.smulRight_apply] using
        ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := s)).smul_const v
    simpa [add_comm] using hsmul.add_const x₀
  have hcomp_cd : ContDiff ℝ m (fun s : ℝ ↦ f (x₀ + s • v)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h1 : iteratedDeriv m (fun s : ℝ ↦ f (x₀ + s • v)) t =
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun _ : Fin m ↦ (1 : ℝ))
        (fun s : ℝ ↦ f (x₀ + s • v)) t := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcomp_cd]
  rw [h1, TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hL hf _ (by simp) t]
  have hmap : (List.ofFn fun _ : Fin m ↦ (1 : ℝ)).map L = List.ofFn fun _ : Fin m ↦ v := by
    simp [L]
  rw [hmap, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf]

/-- Finite-dimensional piecewise Taylor polynomial subspace on `[-α, α]^d` approximating any
`C^k` function whose `k`-th order coordinate derivatives on `[-α, α]^d` are bounded by `M_deriv`.
-/
theorem exists_subspace_taylor_approx_of_coordinateDeriv_le {d k : ℕ} (hk : 1 ≤ k)
    {α sLen M_deriv : ℝ} (hα : 1 ≤ α) (hsLen : 0 < sLen) (hM_deriv : 0 ≤ M_deriv) :
    ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)),
      Module.Finite ℝ W ∧
      (Module.finrank ℝ W : ℝ) ≤
        ((max 1 ⌈2 * α / sLen⌉₊ : ℕ) : ℝ) ^ d * ∑ m : Fin k, (d : ℝ) ^ m.1 ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ k f →
        (∀ (r : Fin k → Fin d) (x : EuclideanSpace ℝ (Fin d)),
          (∀ j : Fin d, |x j| ≤ α) →
          |TauCeti.coordinateDeriv (List.ofFn r) f x| ≤ M_deriv) →
        ∃ g ∈ W, ∀ x : EuclideanSpace ℝ (Fin d), (∀ j : Fin d, |x j| ≤ α) →
          |f x - g x| ≤ (d : ℝ) ^ k * M_deriv * (Real.sqrt d * (sLen / 2)) ^ k / (k ! : ℝ) := by
  classical
  let M_grid : ℕ := max 1 ⌈2 * α / sLen⌉₊
  have hM_grid_pos : 0 < M_grid := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let h : ℝ := 2 * α / (M_grid : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hM_grid_pos)
  have hh_le : h ≤ sLen := by
    have hceil : 2 * α / sLen ≤ (M_grid : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * α / sLen⌉₊)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hM_grid_pos)).mpr
      ((div_le_iff₀ hsLen).mp hceil |>.trans_eq (mul_comm _ _))
  have hMh : (M_grid : ℝ) * h = 2 * α := by
    dsimp [h]; field_simp [(Nat.cast_pos.mpr hM_grid_pos).ne']
  let B := Set.range (taylorCellBasis (d := d) (k := k) (M := M_grid) α h hM_grid_pos)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) := Submodule.span ℝ B
  have hW_fin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hW_dim : Module.finrank ℝ W ≤ M_grid ^ d * ∑ m : Fin k, d ^ m.1 := by
    have h1 := finrank_span_le_card (R := ℝ) B
    have h2 : B.toFinset.card ≤
        Fintype.card (Σ (_ : Fin d → Fin M_grid) (m : Fin k), (Fin m.1 → Fin d)) := by
      dsimp [B]; rw [Set.toFinset_range]
      exact Finset.card_image_le
    refine h1.trans (h2.trans_eq ?_)
    simp [Fintype.card_sigma, Fintype.card_fin]
  refine ⟨W, hW_fin, ?_, ?_⟩
  · exact_mod_cast hW_dim
  · intro f hf hf_deriv
    let coeff : (Σ (ν : Fin d → Fin M_grid) (m : Fin k), (Fin m.1 → Fin d)) → ℝ :=
      fun p ↦ (p.2.1.1 ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ p.2.1.1 f (boxGridCenter α h p.1)
          (fun s ↦ EuclideanSpace.single (p.2.2 s) 1)
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      ∑ p : Σ (_ : Fin d → Fin M_grid) (m : Fin k), (Fin m.1 → Fin d),
        coeff p • taylorCellBasis α h hM_grid_pos p
    have hg_mem : g ∈ W :=
      Submodule.sum_mem W fun p _ ↦
        Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self p))
    refine ⟨g, hg_mem, fun x hx ↦ ?_⟩
    let ν₀ : Fin d → Fin M_grid := boxGridIdx α h hM_grid_pos x
    let x₀ : EuclideanSpace ℝ (Fin d) := boxGridCenter α h ν₀
    have hx₀_box : ∀ j : Fin d, |x₀ j| ≤ α :=
      abs_boxGridCenter_le hh_pos hMh ν₀
    have hgx_eq : g x = ∑ m : Fin k, (m.1 ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ m.1 f x₀ (fun _ : Fin m.1 ↦ x - x₀) := by
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma,
        taylorCellBasis]
      rw [Finset.sum_eq_single ν₀]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hbasis : (fun _ : Fin m.1 ↦ x - x₀) =
            fun _ : Fin m.1 ↦ ∑ j : Fin d, (x j - x₀ j) • EuclideanSpace.single j (1 : ℝ) := by
          funext _s
          simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
            ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (x - x₀)).symm
        have hexp := (iteratedFDeriv ℝ m.1 f x₀).map_sum (g := fun (_ : Fin m.1) (j : Fin d) ↦
          (x j - x₀ j) • EuclideanSpace.single j (1 : ℝ))
        rw [← hbasis] at hexp
        rw [hexp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [(iteratedFDeriv ℝ m.1 f x₀).map_smul_univ (c := fun s ↦ x (r s) - x₀ (r s))
          (m := fun s ↦ EuclideanSpace.single (r s) 1)]
        simp only [smul_eq_mul, x₀, ν₀, coeff]
        split_ifs with hif
        · ring
        · exact absurd ⟨hx, trivial⟩ hif
      · intro ν _ hν
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [ν₀] at hν
        simp [hx, hν.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let gLine : ℝ → ℝ := fun t ↦ f (x₀ + t • (x - x₀))
    have hφ_cd : ContDiff ℝ k gLine :=
      hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have htaylor_eq : taylorWithinEval gLine (k - 1) univ 0 1 = g x := by
      rw [taylor_within_apply, hgx_eq, show k - 1 + 1 = k by omega,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [iteratedDerivWithin_univ, sub_zero, one_pow, mul_one,
        iteratedDeriv_comp_lineMap m.1 (hf.of_le (by exact_mod_cast m.2.le)) x₀ (x - x₀) 0,
        zero_smul, add_zero, smul_eq_mul]
    have hrem_bd : ∀ t ∈ uIoo (0 : ℝ) 1,
        |iteratedDeriv (k - 1 + 1) gLine t| ≤
          (d : ℝ) ^ k * M_deriv * (Real.sqrt d * (sLen / 2)) ^ k := by
      intro t ht
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
        rw [← uIcc_of_le zero_le_one]
        exact uIoo_subset_uIcc_self ht
      have hxt_box : ∀ j : Fin d, |(x₀ + t • (x - x₀)) j| ≤ α :=
        lineMap_mem_box hx₀_box hx ht_Icc
      rw [show k - 1 + 1 = k by omega,
        iteratedDeriv_comp_lineMap k hf x₀ (x - x₀) t]
      have hnorm_diff : ‖x - x₀‖ ≤ Real.sqrt d * (sLen / 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (x - x₀)), EuclideanSpace.real_norm_sq_eq]
        have hsq_le : ∑ j : Fin d, (x j - x₀ j) ^ 2 ≤ (d : ℝ) * (sLen / 2) ^ 2 := by
          calc ∑ j : Fin d, (x j - x₀ j) ^ 2
              ≤ ∑ _j : Fin d, (sLen / 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                have h1 := (abs_sub_boxGridCenter_le hh_pos hM_grid_pos hMh hx j).trans
                  (div_le_div_of_nonneg_right hh_le zero_le_two)
                simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr h1
            _ = (d : ℝ) * (sLen / 2) ^ 2 := by simp
        refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
      have hmult_le :
          |iteratedFDeriv ℝ k f (x₀ + t • (x - x₀)) (fun _ : Fin k ↦ x - x₀)| ≤
            ‖iteratedFDeriv ℝ k f (x₀ + t • (x - x₀))‖ * ‖x - x₀‖ ^ k := by
        simpa [Finset.prod_const, Finset.card_fin] using
          (iteratedFDeriv ℝ k f (x₀ + t • (x - x₀))).le_opNorm (fun _ : Fin k ↦ x - x₀)
      have hop_le : ‖iteratedFDeriv ℝ k f (x₀ + t • (x - x₀))‖ ≤ (d : ℝ) ^ k * M_deriv := by
        refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hf (x₀ + t • (x - x₀))).trans ?_
        calc ∑ r : Fin k → Fin d,
                ‖TauCeti.coordinateDeriv (List.ofFn r) f (x₀ + t • (x - x₀))‖
            ≤ ∑ _r : Fin k → Fin d, M_deriv := Finset.sum_le_sum fun r _ ↦ by
              simpa [Real.norm_eq_abs] using hf_deriv r (x₀ + t • (x - x₀)) hxt_box
          _ = (d : ℝ) ^ k * M_deriv := by simp [Fintype.card_fin]
      exact hmult_le.trans (mul_le_mul hop_le (pow_le_pow_left₀ (norm_nonneg _) hnorm_diff k)
        (pow_nonneg (norm_nonneg _) k) (by positivity))
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := gLine) (n := k - 1)
      (M := (d : ℝ) ^ k * M_deriv * (Real.sqrt d * (sLen / 2)) ^ k)
      (x₀ := 0) (x := 1)
      (fun t _ ↦ (hφ_cd.of_le (by exact_mod_cast (by omega : (k - 1 + 1 : ℕ) ≤ k))).contDiffAt)
      hrem_bd
    have hφ1 : gLine 1 = f x := by simp [gLine]
    rw [hφ1, htaylor_eq] at hrem
    simpa [show k - 1 + 1 = k by omega] using hrem

private lemma add_one_pow_le_two_pow_mul {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (x + 1) ^ d ≤ (2 : ℝ) ^ d * (x ^ d + 1) := by
  have h1 : x + 1 ≤ 2 * max x 1 := by linarith [le_max_left x 1, le_max_right x 1]
  have h2 : (x + 1) ^ d ≤ (2 * max x 1) ^ d := pow_le_pow_left₀ (by linarith) h1 d
  have h3 : (max x 1) ^ d ≤ x ^ d + 1 := by
    rcases le_total x 1 with hx1 | h1x
    · rw [max_eq_right hx1, one_pow]; linarith [pow_nonneg hx d]
    · rw [max_eq_left h1x]; linarith
  calc (x + 1) ^ d ≤ 2 ^ d * (max x 1) ^ d := h2.trans_eq (mul_pow 2 (max x 1) d)
    _ ≤ 2 ^ d * (x ^ d + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Finite-dimensional piecewise polynomial subspace uniformly approximating bounded-weight
parallel DNNs on `[-α, α]^d`. -/
theorem exists_subspace_parallelDNN_uniform_approx (d r L k : ℕ) (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c16 > (0 : ℝ), ∀ {K : ℕ} {α A B C ε : ℝ},
      1 ≤ α → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < ε →
      ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)),
        Module.Finite ℝ W ∧
        (Module.finrank ℝ W : ℝ) ≤
          c16 * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) +
            (2 ^ d * ∑ m : Fin k, (d : ℝ) ^ m.1 : ℝ) ∧
        ∀ {w : ParallelDNNWeights K d r L},
          (∑ j : Fin K, |w (.outer j)| ≤ C) →
          (∀ (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
            |w (.hidden l k' i j.succ)| ≤ B) →
          (∀ (k' : Fin K) (i : Fin r) (j : Fin d), |w (.input k' i j.succ)| ≤ A) →
          ∃ g ∈ W, ∀ x : EuclideanSpace ℝ (Fin d), (∀ j : Fin d, |x j| ≤ α) →
            |parallelDNN σ w x - g x| ≤ ε / 2 := by
  obtain ⟨c15, hc15, hderiv⟩ :=
    exists_const_abs_coordinateDeriv_parallelDNN_le d r L k hk hσ hσ_bdd
  let D1 : ℝ := max (d : ℝ) 1
  have hD1 : 1 ≤ D1 := le_max_right _ _
  let cSide : ℝ := 1 / (2 * D1 ^ (2 * k))
  have hcSide : 0 < cSide := by positivity
  let Pdim : ℝ := ∑ m : Fin k, (d : ℝ) ^ m.1
  have hPdim_nn : 0 ≤ Pdim := Finset.sum_nonneg fun _ _ ↦ by positivity
  let c16 : ℝ := 1 + 4 ^ d * (c15 / cSide) ^ ((d : ℝ) / k) * Pdim
  have hc16 : 0 < c16 := by positivity
  refine ⟨c16, hc16, fun {K} {α A B C ε} hα hA hB hC hε ↦ ?_⟩
  let M_deriv : ℝ := c15 * C * B ^ ((L - 1) * k) * A ^ k
  have hM_deriv_ge1 : 1 ≤ M_deriv := by
    have h1 : 1 ≤ B ^ ((L - 1) * k) := one_le_pow₀ hB
    have h2 : 1 ≤ A ^ k := one_le_pow₀ hA
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ c15 * C * B ^ ((L - 1) * k) * A ^ k :=
        mul_le_mul (mul_le_mul (mul_le_mul hc15 hC zero_le_one (by positivity))
          h1 zero_le_one (by positivity)) h2 zero_le_one (by positivity)
  let sLen : ℝ := (cSide * ε / M_deriv) ^ ((1 : ℝ) / k)
  have hsLen : 0 < sLen := Real.rpow_pos_of_pos (div_pos (mul_pos hcSide hε)
    (zero_lt_one.trans_le hM_deriv_ge1)) _
  obtain ⟨W, hW_fin, hW_dim, hW_app⟩ :=
    exists_subspace_taylor_approx_of_coordinateDeriv_le hk hα hsLen
      (zero_le_one.trans hM_deriv_ge1)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsLen_pow : sLen ^ k = cSide * ε / M_deriv := by
    dsimp [sLen]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos (mul_pos hcSide hε)
      (zero_lt_one.trans_le hM_deriv_ge1)).le]
    simp [hk_ne]
  have hinv_sLen_pow : (2 * α / sLen) ^ d =
      2 ^ d * α ^ d * (c15 / cSide) ^ ((d : ℝ) / k) * A ^ d * B ^ ((L - 1) * d) *
        (C / ε) ^ ((d : ℝ) / k) := by
    have h_inv_s : (1 / sLen) ^ d = (M_deriv / (cSide * ε)) ^ ((d : ℝ) / k) := by
      have h1 : 1 / sLen = (M_deriv / (cSide * ε)) ^ ((1 : ℝ) / k) := by
        dsimp [sLen]
        rw [one_div, ← Real.inv_rpow (by positivity), inv_div]
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h_split : M_deriv / (cSide * ε) =
        (c15 / cSide) * (A ^ k) * (B ^ ((L - 1) * k)) * (C / ε) := by
      dsimp [M_deriv]; ring
    have h_rpow_A : (A ^ k : ℝ) ^ ((d : ℝ) / k) = A ^ d := by
      rw [← Real.rpow_natCast A k, ← Real.rpow_mul (zero_le_one.trans hA),
        ← Real.rpow_natCast A d]
      congr 1; field_simp [hk_ne]
    have h_rpow_B : (B ^ ((L - 1) * k) : ℝ) ^ ((d : ℝ) / k) = B ^ ((L - 1) * d) := by
      rw [← Real.rpow_natCast B ((L - 1) * k), ← Real.rpow_mul (zero_le_one.trans hB),
        ← Real.rpow_natCast B ((L - 1) * d)]
      congr 1; push_cast; field_simp [hk_ne]
    rw [show 2 * α / sLen = (2 * α) * (1 / sLen) by ring, mul_pow, h_inv_s, h_split,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), h_rpow_A, h_rpow_B, mul_pow]
    ring
  have hMgrid_le : ((max 1 ⌈2 * α / sLen⌉₊ : ℕ) : ℝ) ≤ 2 * α / sLen + 1 := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (le_add_of_nonneg_left (div_nonneg (by positivity) hsLen.le))
      ((Nat.ceil_lt_add_one (div_nonneg (by positivity) hsLen.le)).le)
  have hdim_bd : (Module.finrank ℝ W : ℝ) ≤
      c16 * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) +
        (2 ^ d * Pdim : ℝ) := by
    have hgrid_pow : ((max 1 ⌈2 * α / sLen⌉₊ : ℕ) : ℝ) ^ d ≤
        2 ^ d * ((2 * α / sLen) ^ d + 1) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hMgrid_le d).trans
        (add_one_pow_le_two_pow_mul (div_nonneg (by positivity) hsLen.le) d)
    have h2 : ((max 1 ⌈2 * α / sLen⌉₊ : ℕ) : ℝ) ^ d * Pdim ≤
        c16 * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + 2 ^ d * Pdim := by
      calc ((max 1 ⌈2 * α / sLen⌉₊ : ℕ) : ℝ) ^ d * Pdim
          ≤ (2 ^ d * ((2 * α / sLen) ^ d + 1)) * Pdim :=
            mul_le_mul_of_nonneg_right hgrid_pow hPdim_nn
        _ = (4 ^ d * (c15 / cSide) ^ ((d : ℝ) / k) * Pdim) *
              α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + 2 ^ d * Pdim := by
            rw [hinv_sLen_pow]
            have h24 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
              rw [← mul_pow]; norm_num
            rw [mul_add, add_mul]; congr 1
            · calc 2 ^ d * (2 ^ d * α ^ d * (c15 / cSide) ^ ((d : ℝ) / k) * A ^ d *
                      B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k)) * Pdim
                  = (2 ^ d * 2 ^ d) * (c15 / cSide) ^ ((d : ℝ) / k) * Pdim * α ^ d * A ^ d *
                      B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) := by ring
                _ = _ := by rw [h24]
            · ring
        _ ≤ c16 * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + 2 ^ d * Pdim := by
            gcongr
            dsimp [c16]; exact le_add_of_nonneg_left zero_le_one
    exact hW_dim.trans h2
  refine ⟨W, hW_fin, hdim_bd, fun {w} hw_out hw_hid hw_in ↦ ?_⟩
  obtain ⟨g, hgW, hg_app⟩ := hW_app (contDiff_parallelDNN_x hσ w) fun r x _ ↦
    hderiv hA hB hC hw_out hw_hid hw_in (List.ofFn r) (by simp) x
  refine ⟨g, hgW, fun x hx ↦ (hg_app x hx).trans ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    simp only [CharP.cast_eq_zero, zero_pow (by omega : k ≠ 0), zero_mul, zero_div]
    exact (half_pos hε).le
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
    have hsqrt_le : Real.sqrt d ≤ d := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
    have hfact1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hhalf1 : (sLen / 2) ^ k ≤ sLen ^ k :=
      pow_le_pow_left₀ (by positivity) (div_le_self hsLen.le one_le_two) k
    have hD1_eq : D1 = (d : ℝ) := max_eq_left hd1
    calc (d : ℝ) ^ k * M_deriv * (Real.sqrt d * (sLen / 2)) ^ k / (k ! : ℝ)
        ≤ (d : ℝ) ^ k * M_deriv * ((d : ℝ) * sLen) ^ k / 1 := by
          refine div_le_div₀ (by positivity) ?_ zero_lt_one hfact1
          gcongr
          exact div_le_self hsLen.le one_le_two
      _ = ((d : ℝ) ^ (2 * k) * sLen ^ k) * M_deriv := by
          rw [mul_pow, div_one, two_mul, pow_add]; ring
      _ = ((d : ℝ) ^ (2 * k) * (1 / (2 * (d : ℝ) ^ (2 * k)) * ε / M_deriv)) * M_deriv := by
          rw [hsLen_pow]; simp [cSide, hD1_eq]
      _ = ε / 2 := by
          have hd_ne : (d : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by positivity)
          have hM_ne : M_deriv ≠ 0 := (zero_lt_one.trans_le hM_deriv_ge1).ne'
          field_simp [hd_ne, hM_ne]

end TaylorSubspace

/-! ### 3. Empirical Lp Covering Numbers and Pointwise Separability -/

section CoveringAndSeparability

/-- Class of parallel deep neural networks `parallelDNN σ w` with outer `ℓ_1` norm `≤ C`,
hidden-layer non-bias weights bounded by `B`, and input-layer non-bias weights bounded by `A`
(requiring no bounds on bias weights). -/
def parallelDNNClass (σ : ℝ → ℝ) (K d r L : ℕ) (A B C : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ w : ParallelDNNWeights K d r L,
    f = parallelDNN σ w ∧
    (∑ j : Fin K, |w (.outer j)| ≤ C) ∧
    (∀ (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
      |w (.hidden l k' i j.succ)| ≤ B) ∧
    (∀ (k' : Fin K) (i : Fin r) (j : Fin d), |w (.input k' i j.succ)| ≤ A)}

/-- Definitional expansion of `parallelDNNClass`. -/
theorem parallelDNNClass_def (σ : ℝ → ℝ) (K d r L : ℕ) (A B C : ℝ) :
    parallelDNNClass σ K d r L A B C =
      {f | ∃ w : ParallelDNNWeights K d r L,
        f = parallelDNN σ w ∧
        (∑ j : Fin K, |w (.outer j)| ≤ C) ∧
        (∀ (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
          |w (.hidden l k' i j.succ)| ≤ B) ∧
        (∀ (k' : Fin K) (i : Fin r) (j : Fin d), |w (.input k' i j.succ)| ≤ A)} := rfl

/-- Membership characterization of `parallelDNNClass`. -/
@[simp, grind =]
theorem mem_parallelDNNClass_iff {σ : ℝ → ℝ} {K d r L : ℕ} {A B C : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ parallelDNNClass σ K d r L A B C ↔
      ∃ w : ParallelDNNWeights K d r L,
        f = parallelDNN σ w ∧
        (∑ j : Fin K, |w (.outer j)| ≤ C) ∧
        (∀ (l : Fin (L - 1)) (k' : Fin K) (i : Fin r) (j : Fin r),
          |w (.hidden l k' i j.succ)| ≤ B) ∧
        (∀ (k' : Fin K) (i : Fin r) (j : Fin d), |w (.input k' i j.succ)| ≤ A) := Iff.rfl

/-- **Lemma 4**: Empirical `L_p` covering number bound for bounded-weight
`T_β`-truncated parallel deep neural networks (`1 ≤ p < ∞`, `0 < ε < β`, `x_1^n ∈ [-α, α]^d`),
without any bounds on bias weights. Note that `c_13` and `c_14` depend only on `(d, r, L, k, σ)`
while `c_12` depends only on `p` via the Pollard–Haussler factor `6 * 4^p` at radius `ε / 2`. -/
theorem empLpCoveringNumber_truncBetaFun_parallelDNN_le (d r L k : ℕ) (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c13 > (0 : ℝ), ∃ c14 > (0 : ℝ), ∀ {p : ℝ}, 1 ≤ p → ∃ c12 > (0 : ℝ),
      ∀ {K n : ℕ} {α β A B C ε : ℝ},
        1 ≤ α → 0 < β → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < ε → ε < β →
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin n) (j : Fin d), |x i j| ≤ α) →
        empLpCoveringNumber p ε (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x ≠ ⊤ ∧
          ((empLpCoveringNumber p ε
            (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x).toNat : ℝ) ≤
            (c12 * β ^ p / ε ^ p) ^
              (c13 * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + c14) := by
  obtain ⟨c16, hc16, hsub⟩ := exists_subspace_parallelDNN_uniform_approx d r L k hk hσ hσ_bdd
  let Pdim : ℝ := ∑ m : Fin k, (d : ℝ) ^ m.1
  have hPdim_nn : 0 ≤ Pdim := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨2 * c16, by positivity, 2 * (2 ^ d * Pdim) + 3, by positivity,
    fun {p} hp ↦ ⟨6 * 4 ^ p, by positivity, fun {K n} {α β A B C ε}
      hα hβ hA hB hC hε0 hεβ x hx ↦ ?_⟩⟩
  obtain ⟨W, hW_fin, hW_dim, hW_app⟩ := hsub hα hA hB hC hε0
  let 𝒢 : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (W : Set (EuclideanSpace ℝ (Fin d) → ℝ))
  have happrox : ∀ f ∈ parallelDNNClass σ K d r L A B C,
      ∃ g ∈ 𝒢, ∀ i : Fin n, |f (x i) - g (x i)| ≤ ε / 2 := by
    rintro f ⟨w, rfl, hw_out, hw_hid, hw_in⟩
    obtain ⟨g, hgW, hg_bd⟩ := hW_app hw_out hw_hid hw_in
    exact ⟨g, hgW, fun i ↦ hg_bd (x i) (hx i)⟩
  have hcov_mono : empLpCoveringNumber p ε
        (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x ≤
      empLpCoveringNumber p (ε / 2) (truncBetaFun β '' 𝒢) x := by
    simpa [show ε - ε / 2 = ε / 2 by ring] using
      empLpCoveringNumber_truncBetaFun_le_of_uniform_approx hp β ε (half_pos hε0).le happrox
  have hpdim : HasPseudoDimLe (truncBetaFun β '' 𝒢) (Module.finrank ℝ W) :=
    (HasPseudoDimLe.of_subset_submodule_finrank_le W le_rfl Subset.rfl).image_truncBetaFun β
  obtain ⟨hfinG, hbdG⟩ := hpdim.empLpCoveringNumber_le hβ
    (by rintro _ ⟨g, _, rfl⟩ y; exact abs_truncBetaFun_le hβ.le g y)
    hp (half_pos hε0)
    ((half_lt_self hε0).trans (hεβ.trans (lt_mul_of_one_lt_left hβ one_lt_two))).le x
  have hfinF :
      empLpCoveringNumber p ε (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x ≠ ⊤ :=
    ne_of_lt (hcov_mono.trans_lt (lt_top_iff_ne_top.mpr hfinG))
  have htoNat_le : (empLpCoveringNumber p ε
        (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x).toNat ≤
      (empLpCoveringNumber p (ε / 2) (truncBetaFun β '' 𝒢) x).toNat :=
    ENat.toNat_le_of_le_natCast (by rwa [ENat.natCast_toNat hfinG])
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hbase_eq : 6 * (2 * β / (ε / 2)) ^ p = 6 * 4 ^ p * β ^ p / ε ^ p := by
    rw [show 2 * β / (ε / 2) = 4 * (β / ε) by ring, Real.mul_rpow zero_le_four (by positivity),
      Real.div_rpow hβ.le hε0.le]
    ring
  have hbase_ge8 : 8 ≤ 6 * 4 ^ p * β ^ p / ε ^ p := by
    have h4p : (4 : ℝ) ≤ 4 ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp
    have hβϵ : 1 ≤ (β / ε) ^ p :=
      Real.one_le_rpow ((one_le_div hε0).mpr hεβ.le) hp0.le
    rw [show 6 * 4 ^ p * β ^ p / ε ^ p = (6 * 4 ^ p) * (β / ε) ^ p by
      rw [Real.div_rpow hβ.le hε0.le]; ring]
    nlinarith [show (0 : ℝ) ≤ 6 * 4 ^ p by positivity]
  have hbase_ge1 : 1 ≤ 6 * 4 ^ p * β ^ p / ε ^ p := le_trans (by norm_num) hbase_ge8
  have hexp_le : ((2 * max (Module.finrank ℝ W) 1 + 1 : ℕ) : ℝ) ≤
      (2 * c16) * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) +
        (2 * (2 ^ d * Pdim) + 3) := by
    have hmax_le : ((max (Module.finrank ℝ W) 1 : ℕ) : ℝ) ≤ (Module.finrank ℝ W : ℝ) + 1 := by
      exact_mod_cast (by omega : max (Module.finrank ℝ W) 1 ≤ Module.finrank ℝ W + 1)
    push_cast at hmax_le ⊢
    linarith [hW_dim, hmax_le]
  refine ⟨hfinF, (Nat.cast_le.mpr htoNat_le).trans (hbdG.trans ?_)⟩
  rw [hbase_eq]
  calc 8 * (6 * 4 ^ p * β ^ p / ε ^ p) ^ (2 * max (Module.finrank ℝ W) 1)
      ≤ (6 * 4 ^ p * β ^ p / ε ^ p) *
          (6 * 4 ^ p * β ^ p / ε ^ p) ^ (2 * max (Module.finrank ℝ W) 1) :=
        mul_le_mul_of_nonneg_right hbase_ge8 (by positivity)
    _ = (6 * 4 ^ p * β ^ p / ε ^ p) ^ ((2 * max (Module.finrank ℝ W) 1 + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_succ']
    _ ≤ (6 * 4 ^ p * β ^ p / ε ^ p) ^
          ((2 * c16) * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) +
            (2 * (2 ^ d * Pdim) + 3)) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le

/-- Specialization of Lemma 4 to `p = 1`, where all constants `(c12, c13, c14)`
depend only on `(d, r, L, k, σ)`. -/
theorem empLpCoveringNumber_truncBetaFun_parallelDNN_one_le (d r L k : ℕ) (hk : 1 ≤ k)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c12 > (0 : ℝ), ∃ c13 > (0 : ℝ), ∃ c14 > (0 : ℝ),
      ∀ {K n : ℕ} {α β A B C ε : ℝ},
        1 ≤ α → 0 < β → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < ε → ε < β →
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin n) (j : Fin d), |x i j| ≤ α) →
        empLpCoveringNumber 1 ε (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x ≠ ⊤ ∧
          ((empLpCoveringNumber 1 ε
            (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x).toNat : ℝ) ≤
            (c12 * β / ε) ^
              (c13 * α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + c14) := by
  obtain ⟨c13, hc13, c14, hc14, hle4⟩ :=
    empLpCoveringNumber_truncBetaFun_parallelDNN_le d r L k hk hσ hσ_bdd
  obtain ⟨c12, hc12, h⟩ := hle4 (p := 1) le_rfl
  refine ⟨c12, hc12, c13, hc13, c14, hc14, fun hα hβ hA hB hC hε0 hεβ x hx ↦ ?_⟩
  simpa using h hα hβ hA hB hC hε0 hεβ x hx

/-- Normalized `L_1` covering bound for `{(1 / β) * T_β f : f ∈ ℱ}` used in Step 4 of Theorem 1
(`main.tex` lines 1607–1631), valid for arbitrary `δ > 0` by clamping `min δ (1 / 2)`. -/
theorem empLpCoveringNumber_div_beta_parallelDNN_one_le (d r L k : ℕ) (hk : 1 ≤ k)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (hσ_bdd : ∀ q ≤ k, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv q σ t| ≤ M) :
    ∃ c24 > (0 : ℝ), ∃ c25 > (0 : ℝ), ∃ c26 > (0 : ℝ),
      ∀ {K n : ℕ} {α β A B C δ : ℝ},
        1 ≤ α → 0 < β → 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 < δ →
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ (i : Fin n) (j : Fin d), |x i j| ≤ α) →
        let ℱ_div : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
          (fun f y ↦ f y / β) '' (truncBetaFun β '' parallelDNNClass σ K d r L A B C)
        empLpCoveringNumber 1 δ ℱ_div x ≠ ⊤ ∧
          ((empLpCoveringNumber 1 δ ℱ_div x).toNat : ℝ) ≤
            (c24 / min δ (1 / 2)) ^
              (c25 * α ^ d * A ^ d * B ^ ((L - 1) * d) *
                (C / (β * min δ (1 / 2))) ^ ((d : ℝ) / k) + c26) := by
  obtain ⟨c12, hc12, c13, hc13, c14, hc14, hle4⟩ :=
    empLpCoveringNumber_truncBetaFun_parallelDNN_one_le d r L k hk hσ hσ_bdd
  refine ⟨c12, hc12, c13, hc13, c14, hc14, fun {K n} {α β A B C δ}
      hα hβ hA hB hC hδ x hx ↦ ?_⟩
  intro ℱ_div
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hanti : empLpCoveringNumber 1 δ ℱ_div x ≤ empLpCoveringNumber 1 δ' ℱ_div x :=
    empLpCoveringNumber_anti_eps 1 (min_le_left δ (1 / 2)) ℱ_div x
  have hdiv_eq : empLpCoveringNumber 1 δ' ℱ_div x =
      empLpCoveringNumber 1 (δ' * β) (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x :=
    empLpCoveringNumber_div_const_eq zero_lt_one hβ δ'
      (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x
  obtain ⟨hfin, hbd⟩ := hle4 (K := K) hα hβ hA hB hC (ε := δ' * β)
    (mul_pos hδ'0 hβ) (by nlinarith) x hx
  have hfin_div : empLpCoveringNumber 1 δ ℱ_div x ≠ ⊤ :=
    ne_of_lt ((hanti.trans_eq hdiv_eq).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have htoNat : (empLpCoveringNumber 1 δ ℱ_div x).toNat ≤
      (empLpCoveringNumber 1 (δ' * β)
        (truncBetaFun β '' parallelDNNClass σ K d r L A B C) x).toNat :=
    ENat.toNat_le_of_le_natCast (by rw [ENat.natCast_toNat hfin, ← hdiv_eq]; exact hanti)
  refine ⟨hfin_div, (Nat.cast_le.mpr htoNat).trans (hbd.trans_eq ?_)⟩
  rw [show c12 * β / (δ' * β) = c12 / δ' by field_simp [hβ.ne'], mul_comm δ' β]

/-- Countable pointwise-dense subclass for `truncBetaFun β '' (parallelDNN σ '' S)` for any
parameter set `S : Set (ParallelDNNWeights K d r L)` whenever `σ` is continuous. -/
theorem hasCountablePointwiseDense_truncBetaFun_parallelDNN {σ : ℝ → ℝ} (hσ : Continuous σ)
    {K d r L : ℕ} (β : ℝ) (S : Set (ParallelDNNWeights K d r L)) :
    HasCountablePointwiseDense (truncBetaFun β '' (parallelDNN σ '' S)) := by
  rw [← Set.image_comp]
  exact hasCountablePointwiseDense_image_of_continuous S
    (fun w x ↦ truncBeta β (parallelDNN σ w x)) fun x ↦
      (continuous_truncBeta β).comp
        (contDiff_parallelDNN_weights (contDiff_zero.mpr hσ) x).continuous

/-- Countable pointwise-dense subclass for scaled truncated parallel DNNs
`(fun f y ↦ f y / β) '' (truncBetaFun β '' (parallelDNN σ '' S))`. -/
theorem hasCountablePointwiseDense_div_beta_truncBetaFun_parallelDNN {σ : ℝ → ℝ}
    (hσ : Continuous σ) {K d r L : ℕ} (β : ℝ) (S : Set (ParallelDNNWeights K d r L)) :
    HasCountablePointwiseDense
      ((fun f y ↦ f y / β) '' (truncBetaFun β '' (parallelDNN σ '' S))) := by
  rw [← Set.image_comp, ← Set.image_comp]
  exact hasCountablePointwiseDense_image_of_continuous S
    (fun w x ↦ truncBeta β (parallelDNN σ w x) / β) fun x ↦
      ((continuous_truncBeta β).comp
        (contDiff_parallelDNN_weights (contDiff_zero.mpr hσ) x).continuous).div_const β

end CoveringAndSeparability

end Papers.arxiv_2210_01443

end
