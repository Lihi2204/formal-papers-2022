module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Projection-Series Well-Bounded Operators

This module formalizes the projection-series well-bounded operator construction under standard
Lean axioms, together with the finite-chain and partial-sum infrastructure shared with the strong
operator topology characterization.

## Main declarations

- `projSeriesOp`, `projSeriesOp_def`, `projSeriesOp_apply`: the operator
  `1 - ∑' k, (lam (k + 1) - lam k) • P k` associated with a real sequence `lam` and an operator
  sequence `P`.
- `summable_projSeriesTerm`: norm summability of `(lam (k + 1) - lam k) • P k` for a monotone
  convergent sequence `lam` and uniformly norm-bounded sequence `P`.
- `isWellBounded_projSeriesOp`: well-boundedness of `projSeriesOp lam P` when `P` is a
  uniformly bounded increasing sequence of projections.
- `projPartialSum`, `tendsto_projPartialSum`, `finiteChainProj`, `finiteChainNodes`,
  `aeval_projPartialSum`: partial-sum and finite-chain functional calculus lemmas.

## Source correspondence

- `main.tex` (`arXiv:2208.08633v1`), Section 2.1, Theorem 2.3
  Part 1.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2208_08633

section ProjSeries

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The projection-series operator `1 - ∑' k, (lam (k + 1) - lam k) • P k` associated with a
real sequence `lam : ℕ → ℝ` and a sequence of bounded linear operators `P : ℕ → X →L[𝕜] X`. -/
noncomputable def projSeriesOp (lam : ℕ → ℝ) (P : ℕ → X →L[𝕜] X) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X - ∑' k : ℕ, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k

theorem projSeriesOp_def (lam : ℕ → ℝ) (P : ℕ → X →L[𝕜] X) :
    projSeriesOp lam P =
      ContinuousLinearMap.id 𝕜 X - ∑' k : ℕ, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k := by
  rfl

@[simp, grind =]
theorem projSeriesOp_apply (lam : ℕ → ℝ) (P : ℕ → X →L[𝕜] X) (x : X) :
    projSeriesOp lam P x =
      x - (∑' k : ℕ, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k) x := by
  rw [projSeriesOp_def, sub_apply, ContinuousLinearMap.id_apply]

theorem monotone_le_lim {lam : ℕ → ℝ} {L : ℝ} (hmono : Monotone lam)
    (hlim : Tendsto lam atTop (𝓝 L)) (n : ℕ) :
    lam n ≤ L :=
  ge_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun _ hk ↦ hmono hk⟩)

theorem strictMono_lt_lim {lam : ℕ → ℝ} {L : ℝ} (hstrict : StrictMono lam)
    (hlim : Tendsto lam atTop (𝓝 L)) (n : ℕ) :
    lam n < L :=
  lt_of_lt_of_le (hstrict (Nat.lt_succ_self n)) (monotone_le_lim hstrict.monotone hlim (n + 1))

private lemma summable_diff_of_monotone_tendsto {lam : ℕ → ℝ} {L : ℝ} (hmono : Monotone lam)
    (hlim : Tendsto lam atTop (𝓝 L)) :
    Summable fun k : ℕ ↦ lam (k + 1) - lam k := by
  refine summable_of_sum_range_le
    (fun k ↦ sub_nonneg.mpr (hmono (Nat.le_succ k)))
    (c := L - lam 0) fun n ↦ ?_
  rw [Finset.sum_range_sub lam n]
  exact sub_le_sub_right (monotone_le_lim hmono hlim n) (lam 0)

/-- If `lam : ℕ → ℝ` is monotone and convergent and `P : ℕ → X →L[𝕜] X` is uniformly
norm-bounded, then the projection series `∑' k, (lam (k + 1) - lam k) • P k` is summable in
operator norm. -/
theorem summable_projSeriesTerm [CompleteSpace X] {lam : ℕ → ℝ} {L : ℝ} (hmono : Monotone lam)
    (hlim : Tendsto lam atTop (𝓝 L)) {P : ℕ → X →L[𝕜] X}
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖)) :
    Summable fun k : ℕ ↦ algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ n : ℕ, ‖P n‖ ≤ M := fun n ↦ (hM₀ (Set.mem_range_self n)).trans (le_max_left _ _)
  have hs : Summable fun k : ℕ ↦ (lam (k + 1) - lam k) * M :=
    (summable_diff_of_monotone_tendsto hmono hlim).mul_right M
  refine hs.of_norm_bounded fun k ↦ ?_
  have hk0 : 0 ≤ lam (k + 1) - lam k := sub_nonneg.mpr (hmono (Nat.le_succ k))
  have hnorm : ‖algebraMap ℝ 𝕜 (lam (k + 1) - lam k)‖ = lam (k + 1) - lam k := by
    rw [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg hk0]
  rw [norm_smul, hnorm]
  exact mul_le_mul_of_nonneg_left (hM k) hk0

/-- The `N`-th partial sum `1 - ∑ k ∈ Finset.range N, (lam (k + 1) - lam k) • P k`
approximating `projSeriesOp lam P`. -/
noncomputable def projPartialSum (lam : ℕ → ℝ) (P : ℕ → X →L[𝕜] X) (N : ℕ) :
    X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X -
    ∑ k ∈ Finset.range N, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k

theorem projPartialSum_def (lam : ℕ → ℝ) (P : ℕ → X →L[𝕜] X) (N : ℕ) :
    projPartialSum lam P N =
      ContinuousLinearMap.id 𝕜 X -
        ∑ k ∈ Finset.range N, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k := by
  rfl

@[simp]
theorem projPartialSum_apply (lam : ℕ → ℝ) (P : ℕ → X →L[𝕜] X) (N : ℕ) (x : X) :
    projPartialSum lam P N x =
      x - ∑ k ∈ Finset.range N, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k x := by
  simp only [projPartialSum_def, sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply]

/-- Norm convergence of the partial sums `projPartialSum lam P N` to `projSeriesOp lam P`. -/
theorem tendsto_projPartialSum [CompleteSpace X] {lam : ℕ → ℝ} {L : ℝ}
    (hmono : Monotone lam) (hlim : Tendsto lam atTop (𝓝 L)) {P : ℕ → X →L[𝕜] X}
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖)) :
    Tendsto (projPartialSum lam P) atTop (𝓝 (projSeriesOp lam P)) := by
  have hs := summable_projSeriesTerm (𝕜 := 𝕜) (X := X) hmono hlim hbdd
  rw [projSeriesOp_def]
  exact (tendsto_const_nhds (x := ContinuousLinearMap.id 𝕜 X)).sub hs.hasSum.tendsto_sum_nat

private lemma tendsto_aeval_of_tendsto {T : ℕ → X →L[𝕜] X} {T₀ : X →L[𝕜] X}
    (hT : Tendsto T atTop (𝓝 T₀)) (p : Polynomial 𝕜) :
    Tendsto (fun N ↦ Polynomial.aeval (T N) p) atTop (𝓝 (Polynomial.aeval T₀ p)) := by
  refine Polynomial.induction_on' p
    (fun q₁ q₂ h₁ h₂ ↦ by
      simp_rw [map_add]
      exact h₁.add h₂)
    (fun m c ↦ ?_)
  simp only [Polynomial.aeval_monomial]
  exact tendsto_const_nhds.mul (hT.pow m)

private lemma continuous_aeval_algebraMap (p : Polynomial 𝕜) :
    Continuous (fun s : ℝ ↦ Polynomial.aeval (algebraMap ℝ 𝕜 s) p) := by
  refine Polynomial.induction_on' p
    (fun q₁ q₂ h₁ h₂ ↦ by
      simp_rw [map_add]
      exact h₁.add h₂)
    (fun n c ↦ ?_)
  simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  exact continuous_const.mul (RCLike.continuous_ofReal.pow n)

private lemma intervalIntegral_aeval_derivative (p : Polynomial 𝕜) (u v : ℝ) :
    ∫ s in u..v, Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p) =
      Polynomial.aeval (algebraMap ℝ 𝕜 v) p - Polynomial.aeval (algebraMap ℝ 𝕜 u) p := by
  refine Polynomial.induction_on' p
    (fun q₁ q₂ h₁ h₂ ↦ by
      simp only [map_add]
      rw [intervalIntegral.integral_add
        ((continuous_aeval_algebraMap (𝕜 := 𝕜) _).intervalIntegrable u v)
        ((continuous_aeval_algebraMap (𝕜 := 𝕜) _).intervalIntegrable u v), h₁, h₂]
      abel)
    (fun n c ↦ ?_)
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    have hint_pow : ∫ s in u..v, ((k : ℝ) + 1) * s ^ k = v ^ (k + 1) - u ^ (k + 1) := by
      have hderiv : ∀ s ∈ Set.uIcc u v,
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k : ℝ) + 1) * s ^ k) s := fun s _ ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) s
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable u v)
    have hfun : (fun s : ℝ ↦
          Polynomial.aeval (algebraMap ℝ 𝕜 s)
            (Polynomial.monomial k (c * ((k + 1 : ℕ) : 𝕜)))) =
        fun s : ℝ ↦ (((k : ℝ) + 1) * s ^ k) • c := by
      ext s
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.smul_def, map_mul, map_add, Nat.cast_add, Nat.cast_one, map_natCast,
        map_one, map_pow]
      ring
    rw [hfun, intervalIntegral.integral_smul_const, hint_pow]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.smul_def, map_sub, map_pow]
    ring

private lemma norm_aeval_sub_le_intervalIntegral (p : Polynomial 𝕜) {u v : ℝ} (huv : u ≤ v) :
    ‖Polynomial.aeval (algebraMap ℝ 𝕜 v) p - Polynomial.aeval (algebraMap ℝ 𝕜 u) p‖ ≤
      ∫ s in u..v, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
  rw [← intervalIntegral_aeval_derivative p u v]
  exact intervalIntegral.norm_integral_le_integral_norm huv

private lemma sum_intervalIntegral_adjacent {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
      ∑ j : Fin m, ∫ s in t j.castSucc..t j.succ, f s = ∫ s in t 0..t (Fin.last m), f s
  | 0, t => by simp
  | m + 1, t => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_intervalIntegral_adjacent hf m (fun k ↦ t k.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at ih ⊢
    rw [ih, Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- Finite chain of projections `0, P 0, ..., P n, id` indexed by `Fin (n + 3)`. -/
def finiteChainProj (P : ℕ → X →L[𝕜] X) (n : ℕ) : Fin (n + 3) → X →L[𝕜] X :=
  fun k ↦
    if k.val = 0 then 0
    else if k.val ≤ n + 1 then P (k.val - 1)
    else ContinuousLinearMap.id 𝕜 X

theorem finiteChainProj_def (P : ℕ → X →L[𝕜] X) (n : ℕ) :
    finiteChainProj P n = fun k ↦
      if k.val = 0 then 0
      else if k.val ≤ n + 1 then P (k.val - 1)
      else ContinuousLinearMap.id 𝕜 X := by
  rfl

theorem finiteChainProj_zero (P : ℕ → X →L[𝕜] X) (n : ℕ) :
    finiteChainProj P n 0 = 0 := by
  simp [finiteChainProj]

theorem finiteChainProj_last (P : ℕ → X →L[𝕜] X) (n : ℕ) :
    finiteChainProj P n (Fin.last (n + 2)) = ContinuousLinearMap.id 𝕜 X := by
  simp [finiteChainProj]

theorem finiteChainProj_mid (P : ℕ → X →L[𝕜] X) (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    finiteChainProj P n ⟨k + 1, by omega⟩ = P k := by
  simp [finiteChainProj, hk]

theorem finiteChainProj_castSucc (P : ℕ → X →L[𝕜] X) (n : ℕ) (j : Fin (n + 2)) :
    finiteChainProj P n j.castSucc = if j.val = 0 then 0 else P (j.val - 1) := by
  have hj : j.val ≤ n + 1 := Nat.le_of_lt_succ j.isLt
  simp only [finiteChainProj, Fin.val_castSucc, hj, ↓reduceIte]

private lemma finiteChainProj_comp_eq_min {P : ℕ → X →L[𝕜] X}
    (hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l)) (n : ℕ) (i j : Fin (n + 3)) :
    (finiteChainProj P n i).comp (finiteChainProj P n j) = finiteChainProj P n (min i j) := by
  have hcomp_one : ∀ A : X →L[𝕜] X, A.comp (ContinuousLinearMap.id 𝕜 X) = A := fun _ ↦ by ext; rfl
  have hone_comp : ∀ A : X →L[𝕜] X, (ContinuousLinearMap.id 𝕜 X).comp A = A := fun _ ↦ by ext; rfl
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij]
    have hij_val : i.val ≤ j.val := hij
    simp only [finiteChainProj]
    split_ifs with hi0 hi1 hj0 hj1 hj0' hj1'
    · simp
    · simp
    · simp
    · omega
    · rw [hcomp]; congr 1; omega
    · exact hcomp_one _
    · omega
    · omega
    · exact hcomp_one _
  · rw [min_eq_right hji]
    have hji_val : j.val ≤ i.val := hji
    simp only [finiteChainProj]
    split_ifs with hi0 hi1 hj0 hj1 hj0' hj1'
    · simp
    · omega
    · omega
    · simp
    · rw [hcomp]; congr 1; omega
    · omega
    · simp
    · exact hone_comp _
    · exact hone_comp _

private lemma comp_sub_finiteChainProj {P : ℕ → X →L[𝕜] X}
    (hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l)) (n : ℕ) (i j : Fin (n + 2)) :
    (finiteChainProj P n i.succ - finiteChainProj P n i.castSucc).comp
        (finiteChainProj P n j.succ - finiteChainProj P n j.castSucc) =
      if i = j then finiteChainProj P n i.succ - finiteChainProj P n i.castSucc else 0 := by
  have expand : (finiteChainProj P n i.succ - finiteChainProj P n i.castSucc).comp
        (finiteChainProj P n j.succ - finiteChainProj P n j.castSucc) =
      finiteChainProj P n (min i.succ j.succ) - finiteChainProj P n (min i.succ j.castSucc) -
        (finiteChainProj P n (min i.castSucc j.succ) -
          finiteChainProj P n (min i.castSucc j.castSucc)) := by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      finiteChainProj_comp_eq_min hcomp]
    abel
  rw [expand]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr (ne_of_lt hij).elim]
    have h1 : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    have h2 : i.castSucc ≤ i.succ := Fin.castSucc_le_succ i
    have h3 : j.castSucc ≤ j.succ := Fin.castSucc_le_succ j
    rw [min_eq_left (h1.trans h3), min_eq_left h1, min_eq_left (h2.trans (h1.trans h3)),
      min_eq_left (h2.trans h1), sub_self, sub_self, sub_zero]
  · simp only [↓reduceIte, min_self]
    have h2 : i.castSucc ≤ i.succ := Fin.castSucc_le_succ i
    rw [min_eq_right h2, min_eq_left h2, sub_self, sub_zero]
  · rw [ite_eq_right_iff.mpr (ne_of_gt hji).elim]
    have h1 : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hji
    have h2 : i.castSucc ≤ i.succ := Fin.castSucc_le_succ i
    have h3 : j.castSucc ≤ j.succ := Fin.castSucc_le_succ j
    rw [min_eq_right (h1.trans h2), min_eq_right (h3.trans (h1.trans h2)),
      min_eq_right h1, min_eq_right (h3.trans h1), sub_sub_sub_cancel_right, sub_self]

/-- Nodes for the finite approximating chain associated with `lam`, `L`, and truncation `n`. -/
def finiteChainNodes (lam : ℕ → ℝ) (L : ℝ) (n : ℕ) : Fin (n + 3) → ℝ :=
  fun k ↦
    if k.val = 0 then 1 - L + lam 0
    else if k.val ≤ n + 1 then 1 - lam (n + 1) + lam (k.val - 1)
    else 1

theorem finiteChainNodes_def (lam : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    finiteChainNodes lam L n = fun k ↦
      if k.val = 0 then 1 - L + lam 0
      else if k.val ≤ n + 1 then 1 - lam (n + 1) + lam (k.val - 1)
      else 1 := by
  rfl

theorem finiteChainNodes_zero (lam : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    finiteChainNodes lam L n 0 = 1 - L + lam 0 := by
  simp [finiteChainNodes]

theorem finiteChainNodes_last (lam : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    finiteChainNodes lam L n (Fin.last (n + 2)) = 1 := by
  simp [finiteChainNodes]

theorem finiteChainNodes_mid (lam : ℕ → ℝ) (L : ℝ) (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    finiteChainNodes lam L n ⟨k + 1, by omega⟩ = 1 - lam (n + 1) + lam k := by
  simp [finiteChainNodes, hk]

theorem finiteChainNodes_monotone {lam : ℕ → ℝ} {L : ℝ} (hmono : Monotone lam)
    (hlim : Tendsto lam atTop (𝓝 L)) (n : ℕ) :
    Monotone (finiteChainNodes lam L n) := by
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  simp only [finiteChainNodes]
  split_ifs with hi0 hi1 hj0 hj1 hj0' hj1'
  · exact le_rfl
  · have h1 := monotone_le_lim hmono hlim (n + 1)
    have h2 : lam 0 ≤ lam (j.val - 1) := hmono (Nat.zero_le _)
    linarith
  · linarith [monotone_le_lim hmono hlim 0]
  · omega
  · have : lam (i.val - 1) ≤ lam (j.val - 1) := hmono (by omega)
    linarith
  · linarith [hmono (show i.val - 1 ≤ n + 1 by omega)]
  · omega
  · omega
  · exact le_rfl

theorem finiteChainNodes_le_one {lam : ℕ → ℝ} {L : ℝ} (hmono : Monotone lam)
    (hlim : Tendsto lam atTop (𝓝 L)) (n : ℕ) (k : Fin (n + 3)) :
    finiteChainNodes lam L n k ≤ 1 := by
  rw [← finiteChainNodes_last lam L n]
  exact finiteChainNodes_monotone hmono hlim n (Fin.le_last k)

/-- Polynomial functional calculus formula for `projPartialSum lam P (n + 1)` in terms of the
finite chain `finiteChainProj` and `finiteChainNodes`. -/
theorem aeval_projPartialSum (lam : ℕ → ℝ) (L : ℝ) {P : ℕ → X →L[𝕜] X}
    (hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l)) (n : ℕ) (p : Polynomial 𝕜) :
    Polynomial.aeval (projPartialSum lam P (n + 1)) p =
      ∑ j : Fin (n + 2),
        Polynomial.aeval (algebraMap ℝ 𝕜 (finiteChainNodes lam L n j.succ)) p •
          (finiteChainProj P n j.succ - finiteChainProj P n j.castSucc) := by
  let Q := finiteChainProj P n
  let d := finiteChainNodes lam L n
  let Δ : Fin (n + 2) → X →L[𝕜] X := fun j ↦ Q j.succ - Q j.castSucc
  have hΔ_sum : ∑ j : Fin (n + 2), Δ j = 1 := by
    have htel : ∑ j : Fin (n + 2), (Q j.succ - Q j.castSucc) = Q (Fin.last (n + 2)) - Q 0 := by
      have := ContinuousLinearMap.sum_smul_sub_eq (fun _ : Fin (n + 3) ↦ (1 : 𝕜)) Q
      simpa using this
    change ∑ j : Fin (n + 2), (Q j.succ - Q j.castSucc) = 1
    rw [htel]
    simp only [Q, finiteChainProj_last, finiteChainProj_zero, sub_zero]
    rfl
  have hΔ_mul : ∀ i j : Fin (n + 2), Δ i * Δ j = if i = j then Δ i else 0 :=
    fun i j ↦ comp_sub_finiteChainProj hcomp n i j
  let ψ : Polynomial 𝕜 →ₐ[𝕜] (X →L[𝕜] X) :=
    { toFun q := ∑ j : Fin (n + 2), Polynomial.aeval (algebraMap ℝ 𝕜 (d j.succ)) q • Δ j
      map_one' := by simp [hΔ_sum]
      map_mul' q₁ q₂ := by
        simp only [map_mul]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, hΔ_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      map_zero' := by simp
      map_add' q₁ q₂ := by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      commutes' c := by
        change ∑ j : Fin (n + 2),
            Polynomial.aeval (algebraMap ℝ 𝕜 (d j.succ)) (Polynomial.C c) • Δ j =
          algebraMap 𝕜 (X →L[𝕜] X) c
        simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum,
          hΔ_sum, smul_assoc, one_smul] }
  have hψ : Polynomial.aeval (projPartialSum lam P (n + 1)) = ψ := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    change projPartialSum lam P (n + 1) =
      ∑ j : Fin (n + 2),
        Polynomial.aeval (algebraMap ℝ 𝕜 (d j.succ)) Polynomial.X • Δ j
    simp only [Polynomial.aeval_X, Δ]
    rw [ContinuousLinearMap.sum_smul_sub_eq (fun k ↦ algebraMap ℝ 𝕜 (d k)) Q]
    have hQ0 : Q 0 = 0 := finiteChainProj_zero P n
    have hQl : Q (Fin.last (n + 2)) = ContinuousLinearMap.id 𝕜 X := finiteChainProj_last P n
    have hd_last : d (Fin.last (n + 2)) = 1 := by simp [d, finiteChainNodes]
    rw [hQ0, smul_zero, sub_zero, hQl, hd_last, map_one, one_smul, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, hQ0, smul_zero, zero_add]
    have hterm : ∀ k : Fin (n + 1),
        (algebraMap ℝ 𝕜 (d k.succ.succ) - algebraMap ℝ 𝕜 (d k.succ.castSucc)) •
          Q k.succ.castSucc =
          algebraMap ℝ 𝕜 (lam (k.val + 1) - lam k.val) • P k.val := fun k ↦ by
      have hQ : Q k.succ.castSucc = P k.val :=
        finiteChainProj_mid P n (Nat.le_of_lt_succ k.isLt)
      rw [hQ, ← map_sub]
      refine congrArg (fun r : ℝ ↦ algebraMap ℝ 𝕜 r • P k.val) ?_
      have h1 : d k.succ.castSucc = 1 - lam (n + 1) + lam k.val := by
        have hk1 : k.val + 1 ≤ n + 1 := k.isLt
        simp [d, finiteChainNodes, hk1]
      have h2 : d k.succ.succ =
          if k.val + 1 ≤ n then 1 - lam (n + 1) + lam (k.val + 1) else 1 := by
        by_cases hk : k.val + 1 ≤ n
        · have hk' : k.val + 2 ≤ n + 1 := by omega
          have hsub : k.val + 2 - 1 = k.val + 1 := by omega
          simp [d, finiteChainNodes, hk, hk', hsub]
        · have hk' : ¬ k.val + 2 ≤ n + 1 := by omega
          simp [d, finiteChainNodes, hk, hk']
      rw [h1, h2]
      split_ifs with hk
      · ring
      · have hkn : k.val = n := by omega
        rw [hkn]
        ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k) (n + 1)]
    rfl
  exact DFunLike.congr_fun hψ p

/-- For any monotone convergent real sequence `lam` and any uniformly bounded increasing sequence
of projections `P`, the projection-series operator `projSeriesOp lam P` is well-bounded. -/
theorem isWellBounded_projSeriesOp [CompleteSpace X] {lam : ℕ → ℝ} {L : ℝ} (hmono : Monotone lam)
    (hlim : Tendsto lam atTop (𝓝 L)) {P : ℕ → X →L[𝕜] X}
    (hP : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖)) :
    (projSeriesOp lam P).IsWellBounded := by
  rw [ContinuousLinearMap.isWellBounded_iff]
  rcases hbdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ k : ℕ, ‖P k‖ ≤ M := fun k ↦ (hM₀ (Set.mem_range_self k)).trans (le_max_left _ _)
  let a : ℝ := 1 - L + lam 0
  let b : ℝ := 1
  have hab : a ≤ b := by linarith [monotone_le_lim hmono hlim 0]
  refine ⟨a, b, 1 + M, hab, by linarith, fun p ↦ ?_⟩
  have hcont : Continuous fun s : ℝ ↦
      ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ :=
    (continuous_aeval_algebraMap (𝕜 := 𝕜) (Polynomial.derivative p)).norm
  have hint_eq : ∫ s in a..b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ =
      ∫ s in Set.Icc a b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  have hpart : ∀ n : ℕ, ‖Polynomial.aeval (projPartialSum lam P (n + 1)) p‖ ≤
      (1 + M) * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
        ∫ s in Set.Icc a b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) := by
    intro n
    rw [aeval_projPartialSum lam L hP.comp_eq_min n p]
    let Q := finiteChainProj P n
    let d := finiteChainNodes lam L n
    let c : Fin (n + 3) → 𝕜 := fun k ↦ Polynomial.aeval (algebraMap ℝ 𝕜 (d k)) p
    change ‖∑ j : Fin (n + 2), c j.succ • (Q j.succ - Q j.castSucc)‖ ≤ _
    rw [ContinuousLinearMap.sum_smul_sub_eq c Q]
    have hQ0 : Q 0 = 0 := finiteChainProj_zero P n
    have hQl : Q (Fin.last (n + 2)) = ContinuousLinearMap.id 𝕜 X := finiteChainProj_last P n
    rw [hQ0, smul_zero, sub_zero, hQl]
    have hd0 : d 0 = a := by simp [d, finiteChainNodes, a]
    have hdlast : d (Fin.last (n + 2)) = b := by simp [d, finiteChainNodes, b]
    have hd_mono : Monotone d := finiteChainNodes_monotone hmono hlim n
    have hbnd_b : ‖c (Fin.last (n + 2)) • ContinuousLinearMap.id 𝕜 X‖ ≤
        ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
          ∫ s in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
      have hc_last : c (Fin.last (n + 2)) = Polynomial.aeval (algebraMap ℝ 𝕜 b) p := by
        simp [c, hdlast]
      calc ‖c (Fin.last (n + 2)) • ContinuousLinearMap.id 𝕜 X‖
          = ‖Polynomial.aeval (algebraMap ℝ 𝕜 b) p‖ * ‖ContinuousLinearMap.id 𝕜 X‖ := by
            rw [hc_last, norm_smul]
        _ ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 b) p‖ * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p +
              (Polynomial.aeval (algebraMap ℝ 𝕜 b) p -
                Polynomial.aeval (algebraMap ℝ 𝕜 a) p)‖ := by ring_nf
        _ ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 b) p -
                Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ := norm_add_le _ _
        _ ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
              ∫ s in Set.Icc a b,
                ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
            gcongr
            rw [← hint_eq]
            exact norm_aeval_sub_le_intervalIntegral p hab
    have hQ_norm : ∀ j : Fin (n + 2), ‖Q j.castSucc‖ ≤ M := fun j ↦ by
      have hj_le : j.castSucc.val ≤ n + 1 := Nat.le_of_lt_succ j.isLt
      simp only [Q, finiteChainProj, hj_le, ↓reduceIte]
      split_ifs
      · simp [hM0]
      · exact hM _
    have hbnd_sum : ‖∑ j : Fin (n + 2), (c j.succ - c j.castSucc) • Q j.castSucc‖ ≤
        M * ∫ s in Set.Icc a b,
          ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
      calc ‖∑ j : Fin (n + 2), (c j.succ - c j.castSucc) • Q j.castSucc‖
          ≤ ∑ j : Fin (n + 2), ‖(c j.succ - c j.castSucc) • Q j.castSucc‖ := norm_sum_le _ _
        _ = ∑ j : Fin (n + 2), ‖c j.succ - c j.castSucc‖ * ‖Q j.castSucc‖ := by
            simp_rw [norm_smul]
        _ ≤ ∑ j : Fin (n + 2),
              (∫ s in d j.castSucc..d j.succ,
                ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) * M := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (hQ_norm j) (norm_nonneg _) ?_
            · exact norm_aeval_sub_le_intervalIntegral p (hd_mono (Fin.castSucc_le_succ j))
            · exact le_trans (norm_nonneg _)
                (norm_aeval_sub_le_intervalIntegral p (hd_mono (Fin.castSucc_le_succ j)))
        _ = M * ∑ j : Fin (n + 2),
              ∫ s in d j.castSucc..d j.succ,
                ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
            rw [← Finset.sum_mul, mul_comm]
        _ = M * ∫ s in Set.Icc a b,
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
            rw [sum_intervalIntegral_adjacent hcont (n + 2) d, hd0, hdlast, hint_eq]
    calc ‖c (Fin.last (n + 2)) • ContinuousLinearMap.id 𝕜 X -
            ∑ j : Fin (n + 2), (c j.succ - c j.castSucc) • Q j.castSucc‖
        ≤ ‖c (Fin.last (n + 2)) • ContinuousLinearMap.id 𝕜 X‖ +
            ‖∑ j : Fin (n + 2), (c j.succ - c j.castSucc) • Q j.castSucc‖ := norm_sub_le _ _
      _ ≤ (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
            ∫ s in Set.Icc a b,
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) +
          M * ∫ s in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ :=
          add_le_add hbnd_b hbnd_sum
      _ ≤ (1 + M) * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
            ∫ s in Set.Icc a b,
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) := by
          nlinarith [norm_nonneg (Polynomial.aeval (algebraMap ℝ 𝕜 a) p)]
  have hbdd' : BddAbove (Set.range fun n ↦ ‖P n‖) := ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ hM k⟩
  have htend : Tendsto (fun n ↦ ‖Polynomial.aeval (projPartialSum lam P (n + 1)) p‖)
      atTop (𝓝 ‖Polynomial.aeval (projSeriesOp lam P) p‖) :=
    ((tendsto_aeval_of_tendsto (tendsto_projPartialSum hmono hlim hbdd') p).comp
      (tendsto_add_atTop_nat 1)).norm
  exact le_of_tendsto htend (Eventually.of_forall hpart)

end ProjSeries

end Papers.arxiv_2208_08633
