module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01022.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite-Alphabet Delta Method and Asymptotic Variance for GSE

This module formalizes the finite-simplex partial derivative identity, the repaired multinomial
Delta-method quadratic form for the asymptotic variance of Generalized Shannon's Entropy (GSE),
its finite-to-infinite truncation limit, and an explicit two-point counterexample refuting the
literal bracketed variance formula in Lemma 3 of Zhang & Shi (`arXiv:2205.01022v1`), all under
standard Lean axioms.
-/

namespace Papers.arxiv_2205_01022

open Filter Topology
open scoped ENNReal NNReal BigOperators Matrix

public section

/-- Completes a `K`-vector `v : Fin K → ℝ` to a `(K + 1)`-vector summing to `1` by setting the
last coordinate to `1 - ∑ j, v j`. -/
def simplexComplete {K : ℕ} (v : Fin K → ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc v (1 - ∑ j : Fin K, v j)

lemma simplexComplete_def {K : ℕ} (v : Fin K → ℝ) :
    simplexComplete v = Fin.snoc v (1 - ∑ j : Fin K, v j) := by rfl

@[simp]
lemma simplexComplete_castSucc {K : ℕ} (v : Fin K → ℝ) (j : Fin K) :
    simplexComplete v j.castSucc = v j := by
  rw [simplexComplete_def, Fin.snoc_castSucc]

@[simp]
lemma simplexComplete_last {K : ℕ} (v : Fin K → ℝ) :
    simplexComplete v (Fin.last K) = 1 - ∑ j : Fin K, v j := by
  rw [simplexComplete_def, Fin.snoc_last]

lemma simplexComplete_prob {K : ℕ} (p : PMF (Fin (K + 1))) :
    simplexComplete (fun j : Fin K ↦ prob p j.castSucc) = prob p := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · rw [simplexComplete_last]
    have hsum : ∑ i : Fin (K + 1), prob p i = 1 := by
      simpa [tsum_fintype] using tsum_prob p
    rw [Fin.sum_univ_castSucc] at hsum
    linarith
  · intro j
    rw [simplexComplete_castSucc]

/-- Generalized Shannon's Entropy of order `m` viewed as a function of the first `K` coordinates
of a `(K + 1)`-point probability simplex. -/
noncomputable def simplexGse {K : ℕ} (m : ℕ) (v : Fin K → ℝ) : ℝ :=
  let p := simplexComplete v
  let S := ∑ k : Fin (K + 1), (p k) ^ m;
  -(∑ k : Fin (K + 1), ((p k) ^ m / S) * Real.log ((p k) ^ m / S))

lemma simplexGse_def {K : ℕ} (m : ℕ) (v : Fin K → ℝ) :
    simplexGse m v =
      let p := simplexComplete v
      let S := ∑ k : Fin (K + 1), (p k) ^ m;
      -(∑ k : Fin (K + 1), ((p k) ^ m / S) * Real.log ((p k) ^ m / S)) := by rfl

lemma simplexGse_eq_sum_negMulLog {K : ℕ} (m : ℕ) (v : Fin K → ℝ) :
    simplexGse m v =
      let p := simplexComplete v
      let S := ∑ k : Fin (K + 1), (p k) ^ m
      ∑ k : Fin (K + 1), Real.negMulLog ((p k) ^ m / S) := by
  rw [simplexGse_def]
  simp [Real.negMulLog, Finset.sum_neg_distrib]

lemma simplexGse_prob {K : ℕ} (p : PMF (Fin (K + 1))) (m : ℕ) :
    simplexGse m (fun j : Fin K ↦ prob p j.castSucc) = gse p m := by
  rw [simplexGse_eq_sum_negMulLog, simplexComplete_prob, gse_def, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cdotcProb_def, collisionSum_def, tsum_fintype]

/-- Exact partial derivative `∂ H_m / ∂ p_i` of the finite-simplex GSE with respect to the `i`-th
free coordinate, keeping the last coordinate determined by `p_K = 1 - ∑_{j < K} p_j`. -/
noncomputable def gsePartialDeriv {K : ℕ} (p : Fin (K + 1) → ℝ) (m : ℕ) (i : Fin K) : ℝ :=
  let S := ∑ k : Fin (K + 1), (p k) ^ m
  let pm := fun k : Fin (K + 1) ↦ (p k) ^ m / S
  let Hm := ∑ k : Fin (K + 1), Real.negMulLog (pm k)
  (Real.log (pm (Fin.last K)) - Real.log (pm i.castSucc)) *
      ((m : ℝ) * pm i.castSucc / p i.castSucc) -
    (m : ℝ) * (pm i.castSucc / p i.castSucc - pm (Fin.last K) / p (Fin.last K)) *
      (Hm + Real.log (pm (Fin.last K)))

lemma gsePartialDeriv_def {K : ℕ} (p : Fin (K + 1) → ℝ) (m : ℕ) (i : Fin K) :
    gsePartialDeriv p m i =
      let S := ∑ k : Fin (K + 1), (p k) ^ m
      let pm := fun k : Fin (K + 1) ↦ (p k) ^ m / S
      let Hm := ∑ k : Fin (K + 1), Real.negMulLog (pm k)
      (Real.log (pm (Fin.last K)) - Real.log (pm i.castSucc)) *
          ((m : ℝ) * pm i.castSucc / p i.castSucc) -
        (m : ℝ) * (pm i.castSucc / p i.castSucc - pm (Fin.last K) / p (Fin.last K)) *
          (Hm + Real.log (pm (Fin.last K))) := by rfl

private lemma hasDerivAt_negMulLog {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.negMulLog (-(Real.log x + 1)) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have hmul : HasDerivAt (fun t ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul hlog
  have hneg := hmul.fun_neg
  have hfun : (fun t ↦ -(t * Real.log t)) = Real.negMulLog := by
    ext t; simp [Real.negMulLog]
  rw [hfun] at hneg
  convert hneg using 1
  field_simp [hx]

private lemma simplexComplete_update_coord {K : ℕ} {p : Fin (K + 1) → ℝ}
    (hsum : ∑ k : Fin (K + 1), p k = 1) (i : Fin K) (t : ℝ) (k : Fin (K + 1)) :
    simplexComplete (Function.update (fun j : Fin K ↦ p j.castSucc) i t) k =
      if k = i.castSucc then t
      else if k = Fin.last K then p (Fin.last K) + p i.castSucc - t
      else p k := by
  refine Fin.lastCases ?_ ?_ k
  · have hne : Fin.last K ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    rw [simplexComplete_last, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hupd : ∑ j : Fin K, Function.update (fun j : Fin K ↦ p j.castSucc) i t j =
        (∑ j : Fin K, p j.castSucc) - p i.castSucc + t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      have herase : ∑ j ∈ Finset.univ.erase i,
          Function.update (fun j : Fin K ↦ p j.castSucc) i t j =
          ∑ j ∈ Finset.univ.erase i, p j.castSucc := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ (fun j : Fin K ↦ p j.castSucc)
        (Finset.mem_univ i)
      linarith
    rw [Fin.sum_univ_castSucc] at hsum
    linarith
  · intro j
    rw [simplexComplete_castSucc]
    have hne : j.castSucc ≠ Fin.last K := (Fin.castSucc_lt_last j).ne
    by_cases hji : j = i
    · subst hji
      simp [Function.update_self]
    · have hne' : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective K h)
      simp [Function.update_of_ne hji, hne, hne']

/-- Exact partial derivative of `simplexGse m` with respect to the `i`-th free coordinate at an
interior simplex point. -/
theorem hasDerivAt_simplexGse_coord {K : ℕ} {p : Fin (K + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hsum : ∑ k : Fin (K + 1), p k = 1)
    {m : ℕ} (hm : 2 ≤ m) (i : Fin K) :
    HasDerivAt
      (fun t ↦ simplexGse m (Function.update (fun j : Fin K ↦ p j.castSucc) i t))
      (gsePartialDeriv p m i) (p i.castSucc) := by
  let t₀ : ℝ := p i.castSucc
  let q : ℝ → Fin (K + 1) → ℝ :=
    fun t ↦ simplexComplete (Function.update (fun j : Fin K ↦ p j.castSucc) i t)
  let dq : Fin (K + 1) → ℝ :=
    fun k ↦ if k = i.castSucc then 1 else if k = Fin.last K then -1 else 0
  have hq0 : ∀ k, q t₀ k = p k := fun k ↦ by
    simp only [q, t₀, simplexComplete_update_coord hsum i t₀ k]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]; ring
    · rfl
  have hq_deriv : ∀ k, HasDerivAt (fun t ↦ q t k) (dq k) t₀ := fun k ↦ by
    have heq : (fun t ↦ q t k) = fun t ↦
        if k = i.castSucc then t
        else if k = Fin.last K then p (Fin.last K) + p i.castSucc - t
        else p k := funext fun t ↦ simplexComplete_update_coord hsum i t k
    rw [heq]
    by_cases h1 : k = i.castSucc
    · simp only [dq, h1, ↓reduceIte]
      exact hasDerivAt_id t₀
    · by_cases h2 : k = Fin.last K
      · have hne : Fin.last K ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
        subst h2
        simp only [dq, hne, ↓reduceIte]
        have hsub := (hasDerivAt_const t₀ (p (Fin.last K) + p i.castSucc)).fun_sub
          (hasDerivAt_id t₀)
        simpa using hsub
      · simp only [dq, h1, h2, ↓reduceIte]
        exact hasDerivAt_const t₀ (p k)
  let S : ℝ := ∑ k : Fin (K + 1), (p k) ^ m
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ pow_pos (hp k) m) Finset.univ_nonempty
  have hpow_deriv : ∀ k, HasDerivAt (fun t ↦ (q t k) ^ m)
      ((m : ℝ) * (p k) ^ (m - 1) * dq k) t₀ := fun k ↦ by
    have h := (hq_deriv k).pow m
    rwa [hq0 k] at h
  let dS : ℝ := ∑ k : Fin (K + 1), (m : ℝ) * (p k) ^ (m - 1) * dq k
  have hS_deriv : HasDerivAt (fun t ↦ ∑ k : Fin (K + 1), (q t k) ^ m) dS t₀ := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun k t ↦ (q t k) ^ m) (A' := fun k ↦ (m : ℝ) * (p k) ^ (m - 1) * dq k)
      (x := t₀) (fun k _ ↦ hpow_deriv k)
    exact h
  have hS0 : ∑ k : Fin (K + 1), (q t₀ k) ^ m = S := by
    simp [hq0, S]
  let pm : Fin (K + 1) → ℝ := fun k ↦ (p k) ^ m / S
  let dpm : Fin (K + 1) → ℝ := fun k ↦
    (((m : ℝ) * (p k) ^ (m - 1) * dq k) * S - (p k) ^ m * dS) / S ^ 2
  have hpm_deriv : ∀ k, HasDerivAt (fun t ↦ (q t k) ^ m / ∑ j : Fin (K + 1), (q t j) ^ m)
      (dpm k) t₀ := fun k ↦ by
    have h := (hpow_deriv k).div hS_deriv (by rw [hS0]; exact hS_pos.ne')
    rwa [hq0 k, hS0] at h
  have hpm_pos : ∀ k, 0 < pm k := fun k ↦ div_pos (pow_pos (hp k) m) hS_pos
  have hterm_deriv : ∀ k, HasDerivAt
      (fun t ↦ Real.negMulLog ((q t k) ^ m / ∑ j : Fin (K + 1), (q t j) ^ m))
      (-(Real.log (pm k) + 1) * dpm k) t₀ := fun k ↦ by
    have hval : (q t₀ k) ^ m / ∑ j : Fin (K + 1), (q t₀ j) ^ m = pm k := by
      rw [hq0 k, hS0]
    have h1 := hasDerivAt_negMulLog (hpm_pos k).ne'
    rw [← hval] at h1
    have h2 := h1.comp t₀ (hpm_deriv k)
    rwa [hval] at h2
  have hsum_deriv : HasDerivAt
      (fun t ↦ ∑ k : Fin (K + 1),
        Real.negMulLog ((q t k) ^ m / ∑ j : Fin (K + 1), (q t j) ^ m))
      (∑ k : Fin (K + 1), -(Real.log (pm k) + 1) * dpm k) t₀ :=
    HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun k t ↦ Real.negMulLog ((q t k) ^ m / ∑ j : Fin (K + 1), (q t j) ^ m))
      (A' := fun k ↦ -(Real.log (pm k) + 1) * dpm k)
      (x := t₀) (fun k _ ↦ hterm_deriv k)
  have hfun_eq : (fun t ↦ simplexGse m (Function.update (fun j : Fin K ↦ p j.castSucc) i t)) =
      fun t ↦ ∑ k : Fin (K + 1),
        Real.negMulLog ((q t k) ^ m / ∑ j : Fin (K + 1), (q t j) ^ m) :=
    funext fun t ↦ simplexGse_eq_sum_negMulLog m _
  rw [hfun_eq]
  convert hsum_deriv using 1
  -- Algebraic simplification of the derivative sum to `gsePartialDeriv p m i`.
  let a : Fin (K + 1) → ℝ := fun k ↦ (m : ℝ) * pm k / p k
  have ha_eq : ∀ k, a k = (m : ℝ) * (p k) ^ (m - 1) / S := fun k ↦ by
    have hpow : (p k) ^ m = p k * (p k) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ n => simp [pow_succ']
    dsimp only [a, pm]
    rw [hpow]
    field_simp [(hp k).ne', hS_pos.ne']
  have hsum_dq : ∀ f : Fin (K + 1) → ℝ,
      ∑ k : Fin (K + 1), f k * dq k = f i.castSucc - f (Fin.last K) := fun f ↦ by
    have hne : i.castSucc ≠ Fin.last K := (Fin.castSucc_lt_last i).ne
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
    have hmem : Fin.last K ∈ Finset.univ.erase i.castSucc :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hzero : ∑ k ∈ (Finset.univ.erase i.castSucc).erase (Fin.last K), f k * dq k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ Fin.last K := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [dq, hk1, hk2]
    rw [hzero, add_zero]
    simp only [dq, ↓reduceIte, hne.symm]
    ring
  have hdS_div : dS / S = a i.castSucc - a (Fin.last K) := by
    dsimp only [dS]
    rw [Finset.sum_div]
    have hterm : ∀ k, (m : ℝ) * (p k) ^ (m - 1) * dq k / S = a k * dq k := fun k ↦ by
      rw [ha_eq k]; ring
    simp_rw [hterm]
    exact hsum_dq a
  have hdpm_eq : ∀ k, dpm k = a k * dq k - pm k * (a i.castSucc - a (Fin.last K)) := fun k ↦ by
    dsimp only [dpm]
    rw [← hdS_div, ha_eq k]
    dsimp only [pm]
    field_simp [hS_pos.ne']
  have hsum_pm : ∑ k : Fin (K + 1), pm k = 1 := by
    simp only [pm, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hsum_dpm : ∑ k : Fin (K + 1), dpm k = 0 := by
    simp_rw [hdpm_eq]
    rw [Finset.sum_sub_distrib, hsum_dq a, ← Finset.sum_mul, hsum_pm, one_mul, sub_self]
  let Hm : ℝ := ∑ k : Fin (K + 1), Real.negMulLog (pm k)
  have hsum_log_dpm : ∑ k : Fin (K + 1), (-Real.log (pm k)) * dpm k =
      -Real.log (pm i.castSucc) * a i.castSucc + Real.log (pm (Fin.last K)) * a (Fin.last K) -
        Hm * (a i.castSucc - a (Fin.last K)) := by
    have hsplit : ∀ k, (-Real.log (pm k)) * dpm k =
        ((-Real.log (pm k)) * a k) * dq k -
          Real.negMulLog (pm k) * (a i.castSucc - a (Fin.last K)) := fun k ↦ by
      rw [hdpm_eq k, Real.negMulLog]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, hsum_dq (fun k ↦ (-Real.log (pm k)) * a k), ← Finset.sum_mul]
    dsimp only [Hm]
    ring
  have htotal : ∑ k : Fin (K + 1), -(Real.log (pm k) + 1) * dpm k =
      (∑ k : Fin (K + 1), (-Real.log (pm k)) * dpm k) - ∑ k : Fin (K + 1), dpm k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htotal, hsum_dpm, sub_zero, hsum_log_dpm, gsePartialDeriv_def]
  dsimp only [a, Hm, pm, S]
  ring

/-- The `(K × K)` multinomial covariance matrix `Σ(p)` of the first `K` sample proportions, with
diagonal entries `p_i (1 - p_i)` and off-diagonal entries `-p_i p_j`. -/
def multinomialCov {K : ℕ} (p : Fin (K + 1) → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if i = j then p i.castSucc * (1 - p i.castSucc) else -(p i.castSucc * p j.castSucc)

lemma multinomialCov_def {K : ℕ} (p : Fin (K + 1) → ℝ) :
    multinomialCov p = Matrix.of fun i j ↦
      if i = j then p i.castSucc * (1 - p i.castSucc) else -(p i.castSucc * p j.castSucc) := by rfl

@[simp]
lemma multinomialCov_apply {K : ℕ} (p : Fin (K + 1) → ℝ) (i j : Fin K) :
    multinomialCov p i j =
      if i = j then p i.castSucc * (1 - p i.castSucc) else -(p i.castSucc * p j.castSucc) := by
  rfl

private lemma multinomialCov_quadForm {K : ℕ} (q : Fin (K + 1) → ℝ) (g : Fin K → ℝ) :
    g ⬝ᵥ (multinomialCov q).mulVec g =
      (∑ i : Fin K, q i.castSucc * (g i) ^ 2) - (∑ i : Fin K, q i.castSucc * g i) ^ 2 := by
  have hmulVec : ∀ i : Fin K, (multinomialCov q).mulVec g i =
      q i.castSucc * g i - q i.castSucc * (∑ j : Fin K, q j.castSucc * g j) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin K, multinomialCov q i j * g j =
        (if i = j then q i.castSucc * g j else 0) - q i.castSucc * (q j.castSucc * g j) := by
      intro j
      rw [multinomialCov_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [dotProduct]
  simp_rw [hmulVec]
  have hterm : ∀ i : Fin K,
      g i * (q i.castSucc * g i - q i.castSucc * ∑ j : Fin K, q j.castSucc * g j) =
        q i.castSucc * (g i) ^ 2 -
          (q i.castSucc * g i) * (∑ j : Fin K, q j.castSucc * g j) := fun i ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma gsePartialDeriv_eq_influence_sub {K : ℕ} (p : PMF (Fin (K + 1)))
    (hp : ∀ k, 0 < prob p k) {m : ℕ} (hm : 2 ≤ m) (i : Fin K) :
    gsePartialDeriv (prob p) m i =
      gseInfluence p m i.castSucc - gseInfluence p m (Fin.last K) := by
  have hS_eq : ∑ k : Fin (K + 1), (prob p k) ^ m = collisionSum p m := by
    rw [collisionSum_def, tsum_fintype]
  have hpm_eq : ∀ k, (prob p k) ^ m / ∑ j : Fin (K + 1), (prob p j) ^ m = cdotcProb p m k :=
    fun k ↦ by rw [cdotcProb_def, hS_eq]
  have hHm_eq : ∑ k : Fin (K + 1), Real.negMulLog (cdotcProb p m k) = gse p m := by
    rw [gse_def, tsum_fintype]
  rw [gsePartialDeriv_def]
  dsimp only
  simp_rw [hpm_eq]
  rw [hHm_eq]
  have hinf : ∀ k, gseInfluence p m k =
      -((m : ℝ) * cdotcProb p m k / prob p k) * (Real.log (cdotcProb p m k) + gse p m) := by
    intro k
    rw [gseInfluence_eq p hm k, cdotcProb_def]
    have hpow : (prob p k) ^ m = prob p k * (prob p k) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ n => simp [pow_succ']
    have hm1 : 1 ≤ m := by omega
    rw [hpow]
    field_simp [(hp k).ne', (collisionSum_pos p hm1).ne']
  rw [hinf i.castSucc, hinf (Fin.last K)]
  ring

/-- Repaired finite-alphabet Delta-method variance identity: for any interior distribution on
`Fin (K + 1)` and `m ≥ 2`, the quadratic form `∇H_mᵀ Σ(p) ∇H_m` equals the repaired GSE
asymptotic variance `gseVar p m`. -/
theorem lemma_sigma_finite_repaired {K : ℕ} (p : PMF (Fin (K + 1)))
    (hp : ∀ k, 0 < prob p k) {m : ℕ} (hm : 2 ≤ m) :
    let g := gsePartialDeriv (prob p) m
    g ⬝ᵥ (multinomialCov (prob p)).mulVec g = gseVar p m := by
  intro g
  rw [multinomialCov_quadForm]
  have hg : ∀ i : Fin K, g i = gseInfluence p m i.castSucc - gseInfluence p m (Fin.last K) :=
    fun i ↦ gsePartialDeriv_eq_influence_sub p hp hm i
  have hsum_q : ∑ k : Fin (K + 1), prob p k = 1 := by
    simpa [tsum_fintype] using tsum_prob p
  have hsum_q_cast : ∑ i : Fin K, prob p i.castSucc = 1 - prob p (Fin.last K) := by
    rw [Fin.sum_univ_castSucc] at hsum_q
    linarith
  have hsum_qh : ∑ k : Fin (K + 1), prob p k * gseInfluence p m k = 0 := by
    simpa [tsum_fintype] using tsum_prob_mul_gseInfluence p hm
  have hsum_qh_cast : ∑ i : Fin K, prob p i.castSucc * gseInfluence p m i.castSucc =
      -(prob p (Fin.last K) * gseInfluence p m (Fin.last K)) := by
    rw [Fin.sum_univ_castSucc] at hsum_qh
    linarith
  let c : ℝ := gseInfluence p m (Fin.last K)
  have hlin : ∑ i : Fin K, prob p i.castSucc * g i = -c := by
    simp_rw [hg, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_qh_cast, hsum_q_cast]
    dsimp only [c]
    ring
  have hquad : ∑ i : Fin K, prob p i.castSucc * (g i) ^ 2 =
      (∑ k : Fin (K + 1), prob p k * (gseInfluence p m k) ^ 2) + c ^ 2 := by
    have hsplit : ∀ i : Fin K, prob p i.castSucc * (g i) ^ 2 =
        prob p i.castSucc * (gseInfluence p m i.castSucc) ^ 2 -
          2 * c * (prob p i.castSucc * gseInfluence p m i.castSucc) +
          c ^ 2 * prob p i.castSucc := fun i ↦ by
      rw [hg i]; dsimp only [c]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_qh_cast, hsum_q_cast, Fin.sum_univ_castSucc]
    dsimp only [c]
    ring
  rw [hquad, hlin, gseVar_eq_tsum_influence_sq, tsum_fintype]
  ring

/-- Finite-to-infinite truncation limit for the repaired GSE asymptotic variance on `ℕ`. -/
theorem lemma_sigma_infinite_limit (p : PMF ℕ) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        ((m : ℝ) ^ 2 / prob p k) *
          (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2)
      atTop (𝓝 (gseVar p m)) := by
  rw [gseVar_def]
  exact (summable_gseVar_term p hm).hasSum.tendsto_sum_nat

/-! ### Explicit Two-Point Counterexample to the Literal Variance Formula -/

/-- Explicit two-point probability distribution on `Fin 2` with masses `2/3` and `1/3`. -/
noncomputable def twoPointPMF : PMF (Fin 2) :=
  ⟨fun k ↦ if k = 0 then (2 / 3 : ℝ≥0∞) else (1 / 3 : ℝ≥0∞), by
    convert hasSum_fintype _ using 1
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩

@[simp]
lemma prob_twoPointPMF_zero : prob twoPointPMF 0 = 2 / 3 := by
  rw [prob_def, twoPointPMF]
  change ((2 / 3 : ℝ≥0∞)).toReal = 2 / 3
  rw [ENNReal.toReal_div]
  norm_num

@[simp]
lemma prob_twoPointPMF_one : prob twoPointPMF 1 = 1 / 3 := by
  rw [prob_def, twoPointPMF]
  change (if (1 : Fin 2) = 0 then (2 / 3 : ℝ≥0∞) else (1 / 3 : ℝ≥0∞)).toReal = 1 / 3
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10, ENNReal.toReal_div]
  norm_num

private lemma collisionSum_twoPointPMF : collisionSum twoPointPMF 2 = 5 / 9 := by
  rw [collisionSum_def, tsum_fintype, Fin.sum_univ_two,
    prob_twoPointPMF_zero, prob_twoPointPMF_one]
  norm_num

private lemma cdotcProb_twoPointPMF_zero : cdotcProb twoPointPMF 2 0 = 4 / 5 := by
  rw [cdotcProb_def, prob_twoPointPMF_zero, collisionSum_twoPointPMF]
  norm_num

private lemma cdotcProb_twoPointPMF_one : cdotcProb twoPointPMF 2 1 = 1 / 5 := by
  rw [cdotcProb_def, prob_twoPointPMF_one, collisionSum_twoPointPMF]
  norm_num

private lemma log_add_gse_twoPointPMF_zero :
    Real.log (cdotcProb twoPointPMF 2 0) + gse twoPointPMF 2 = (1 / 5 : ℝ) * Real.log 4 := by
  rw [gse_def, tsum_fintype, Fin.sum_univ_two, cdotcProb_twoPointPMF_zero,
    cdotcProb_twoPointPMF_one, Real.negMulLog, Real.negMulLog]
  have hlog : Real.log (4 / 5 : ℝ) - Real.log (1 / 5 : ℝ) = Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma log_add_gse_twoPointPMF_one :
    Real.log (cdotcProb twoPointPMF 2 1) + gse twoPointPMF 2 = -(4 / 5 : ℝ) * Real.log 4 := by
  rw [gse_def, tsum_fintype, Fin.sum_univ_two, cdotcProb_twoPointPMF_zero,
    cdotcProb_twoPointPMF_one, Real.negMulLog, Real.negMulLog]
  have hlog : Real.log (4 / 5 : ℝ) - Real.log (1 / 5 : ℝ) = Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- Closed-form value of the repaired asymptotic variance `gseVar` for `twoPointPMF` at `m = 2`. -/
theorem gseVar_twoPointPMF :
    gseVar twoPointPMF 2 = 288 / 625 * (Real.log 4) ^ 2 := by
  rw [gseVar_def, tsum_fintype, Fin.sum_univ_two]
  have h0 : cdotcProb twoPointPMF 2 0 * Real.log (cdotcProb twoPointPMF 2 0) +
      cdotcProb twoPointPMF 2 0 * gse twoPointPMF 2 = (4 / 25 : ℝ) * Real.log 4 := by
    calc cdotcProb twoPointPMF 2 0 * Real.log (cdotcProb twoPointPMF 2 0) +
          cdotcProb twoPointPMF 2 0 * gse twoPointPMF 2
        = cdotcProb twoPointPMF 2 0 *
            (Real.log (cdotcProb twoPointPMF 2 0) + gse twoPointPMF 2) := by ring
      _ = (4 / 5 : ℝ) * ((1 / 5 : ℝ) * Real.log 4) := by
            rw [log_add_gse_twoPointPMF_zero, cdotcProb_twoPointPMF_zero]
      _ = (4 / 25 : ℝ) * Real.log 4 := by ring
  have h1 : cdotcProb twoPointPMF 2 1 * Real.log (cdotcProb twoPointPMF 2 1) +
      cdotcProb twoPointPMF 2 1 * gse twoPointPMF 2 = -(4 / 25 : ℝ) * Real.log 4 := by
    calc cdotcProb twoPointPMF 2 1 * Real.log (cdotcProb twoPointPMF 2 1) +
          cdotcProb twoPointPMF 2 1 * gse twoPointPMF 2
        = cdotcProb twoPointPMF 2 1 *
            (Real.log (cdotcProb twoPointPMF 2 1) + gse twoPointPMF 2) := by ring
      _ = (1 / 5 : ℝ) * (-(4 / 5 : ℝ) * Real.log 4) := by
            rw [log_add_gse_twoPointPMF_one, cdotcProb_twoPointPMF_one]
      _ = -(4 / 25 : ℝ) * Real.log 4 := by ring
  rw [h0, h1, prob_twoPointPMF_zero, prob_twoPointPMF_one]
  ring

/-- Closed-form value of the literal bracketed variance formula `paperGseVar` for `twoPointPMF`
at `m = 2`. -/
theorem paperGseVar_twoPointPMF :
    paperGseVar twoPointPMF 2 = 2880 / 625 * (Real.log 4) ^ 2 := by
  rw [paperGseVar_def, tsum_fintype, Fin.sum_univ_two]
  have h0 : cdotcProb twoPointPMF 2 0 * Real.log (cdotcProb twoPointPMF 2 0) +
      cdotcProb twoPointPMF 2 0 * gse twoPointPMF 2 = (4 / 25 : ℝ) * Real.log 4 := by
    calc cdotcProb twoPointPMF 2 0 * Real.log (cdotcProb twoPointPMF 2 0) +
          cdotcProb twoPointPMF 2 0 * gse twoPointPMF 2
        = cdotcProb twoPointPMF 2 0 *
            (Real.log (cdotcProb twoPointPMF 2 0) + gse twoPointPMF 2) := by ring
      _ = (4 / 5 : ℝ) * ((1 / 5 : ℝ) * Real.log 4) := by
            rw [log_add_gse_twoPointPMF_zero, cdotcProb_twoPointPMF_zero]
      _ = (4 / 25 : ℝ) * Real.log 4 := by ring
  have h1 : cdotcProb twoPointPMF 2 1 * Real.log (cdotcProb twoPointPMF 2 1) +
      cdotcProb twoPointPMF 2 1 * gse twoPointPMF 2 = -(4 / 25 : ℝ) * Real.log 4 := by
    calc cdotcProb twoPointPMF 2 1 * Real.log (cdotcProb twoPointPMF 2 1) +
          cdotcProb twoPointPMF 2 1 * gse twoPointPMF 2
        = cdotcProb twoPointPMF 2 1 *
            (Real.log (cdotcProb twoPointPMF 2 1) + gse twoPointPMF 2) := by ring
      _ = (1 / 5 : ℝ) * (-(4 / 5 : ℝ) * Real.log 4) := by
            rw [log_add_gse_twoPointPMF_one, cdotcProb_twoPointPMF_one]
      _ = -(4 / 25 : ℝ) * Real.log 4 := by ring
  rw [h0, h1, prob_twoPointPMF_zero, prob_twoPointPMF_one]
  ring

/-- On `twoPointPMF` at `m = 2`, the literal bracketed formula `paperGseVar` is exactly ten times
the true Delta-method variance `∇H_2ᵀ Σ(p) ∇H_2`, and both are strictly positive. -/
theorem paperGseVar_twoPointPMF_eq_ten_mul :
    let g := gsePartialDeriv (prob twoPointPMF) 2
    paperGseVar twoPointPMF 2 = 10 * (g ⬝ᵥ (multinomialCov (prob twoPointPMF)).mulVec g) ∧
      0 < g ⬝ᵥ (multinomialCov (prob twoPointPMF)).mulVec g := by
  have hp : ∀ k : Fin 2, 0 < prob twoPointPMF k := fun k ↦ by
    fin_cases k
    · change 0 < prob twoPointPMF 0; rw [prob_twoPointPMF_zero]; norm_num
    · change 0 < prob twoPointPMF 1; rw [prob_twoPointPMF_one]; norm_num
  have hquad := lemma_sigma_finite_repaired twoPointPMF hp (le_refl 2)
  dsimp only at hquad ⊢
  rw [hquad, gseVar_twoPointPMF, paperGseVar_twoPointPMF]
  refine ⟨by ring, ?_⟩
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  positivity

/-- Formal counterexample refuting the literal bracketed variance formula: on `twoPointPMF` at
`m = 2`, the true Delta-method quadratic form `∇H_2ᵀ Σ(p) ∇H_2` does not equal
`paperGseVar twoPointPMF 2`. -/
theorem lemma_sigma_paper_formula_counterexample :
    let g := gsePartialDeriv (prob twoPointPMF) 2
    g ⬝ᵥ (multinomialCov (prob twoPointPMF)).mulVec g ≠ paperGseVar twoPointPMF 2 := by
  obtain ⟨heq, hpos⟩ := paperGseVar_twoPointPMF_eq_ten_mul
  dsimp only at heq hpos ⊢
  linarith

end

end Papers.arxiv_2205_01022
