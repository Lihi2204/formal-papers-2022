module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Rigter, Danial Dervovic, Parisa
   Hassanzadeh, Jason Long, Parisa Zehtabi, Daniele Magazzeni, "Optimal Admission Control for
   Multiclass Queues with Time-Varying Arrival Rates via State Abstraction", arXiv:2203.08019
   (v1), https://arxiv.org/abs/2203.08019. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08019.ContinuousModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrete-vs-Continuous Approximation Error (Proposition 4) and Proof-Monotonicity Counterexample

This module formalizes Proposition 4 for `arXiv:2203.08019v1` by
comparing the exact Duhamel departure-semigroup identity for `contQRej` against the discrete-time
mean-shortage Bellman recursion `staQRej_eq_meanShortage`, bypassing the flawed global dominance
claims `Q̄ ≥ Q` and `p*_{cr} ≤ p̄*_{cr}` asserted in `tex/proof_prop4.tex:56, 436`. It also
establishes explicit finite-horizon counterexamples refuting both monotonicity claims under all
Problem 1 hypotheses.

## Main declarations

* `Papers.arxiv_2203_08019.exists_contQRej_sub_staQRej_bound`: finite-horizon `O((tH - t_i) Δt)`
  error bound between `contQRej` and `staQRej`.
* `Papers.arxiv_2203_08019.exists_contCritPrice_sub_critPrice_bound`: uniform `O(Δt)` error
  bound between `contCritPrice` and `critPrice` across all epochs `i` and allocations `n`.
* `Papers.arxiv_2203_08019.exists_contOptVal_sub_staOptVal_bound`: uniform `O(Δt)` error bound
  between `contOptVal` and `staOptVal` across all states `(n, kPlus, p)` and epochs `i`.
* `Papers.arxiv_2203_08019.tendsto_abs_contOptVal_sub_staOptVal`,
  `Papers.arxiv_2203_08019.tendsto_abs_contCritPrice_sub_critPrice`,
  `Papers.arxiv_2203_08019.tendsto_staOptVal_of_tendsto_epochTime`,
  `tendsto_critPrice_of_tendsto_epochTime`: Proposition 4 convergence as `H → ∞` (`Δt → 0⁺`).
* `Papers.arxiv_2203_08019.proof_prop4_qRej_le_counterexample`,
  `Papers.arxiv_2203_08019.proof_prop4_pcrit_le_counterexample`: explicit Problem 1 instances
  refuting `tex/proof_prop4.tex:56` (`Q̄ ≥ Q`) and `tex/proof_prop4.tex:436`
  (`p*_{cr} ≤ p̄*_{cr}`).

## Source correspondence

*  (`tex/methods_algorithm.tex:118-132`, `tex/proof_prop4.tex:39-589`):
  convergence of discrete-time STA-HMDP optimal value and critical price functions to their
  continuous-time HJB counterparts as `Δt = tH / H → 0⁺`.

## Formalization Notes

See `README.md#formalization-notes`: `tex/proof_prop4.tex:56, 436` erroneously claim
`\overline{Q}_{\pi^*} \ge Q_{\pi^*}` and `p^*_{cr} \le \overline{p}^*_{cr}` because left-endpoint
rate freezing can overestimate cumulative arrival mass when `\Lambda_k` decreases (`H = 3`,
`i = 1`). The formalized proof establishes Proposition 4 directly via the Duhamel formula and
discrete Grönwall inequality without relying on either false dominance claim.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2203_08019

/-! ### Elementary exponential, departure-kernel, and arrival-probability bounds -/

section ElementaryBounds

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  let f' : ℝ → ℝ := fun t ↦ -1 + t + Real.exp (-t)
  have hf_der : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (f' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_id' t).neg.exp.congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by simp only [f']; ring)
  have hf_mono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hf_der t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_der t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ by dsimp only [f']; linarith [one_sub_le_exp_neg t])
  have h0x := hf_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0x
  linarith

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hdiff : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))
  rw [abs_of_nonneg hdiff, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have hfact : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hfact]
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h2 : 0 ≤ 1 - Real.exp (-(b - a)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hab)))
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (by rw [one_mul]; exact one_sub_exp_neg_le _)

private lemma abs_finProb_sub_le {κ : Type*} {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) (tH : ℝ)
    (k : κ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≤ tH) (ht₂ : t₂ ≤ tH) :
    |finProb mu tH k t₁ - finProb mu tH k t₂| ≤ mu k * |t₁ - t₂| := by
  rw [finProb_def, finProb_def]
  have hre : (1 - Real.exp (-(tH - t₁) * mu k)) - (1 - Real.exp (-(tH - t₂) * mu k)) =
      Real.exp (-((tH - t₂) * mu k)) - Real.exp (-((tH - t₁) * mu k)) := by ring_nf
  rw [hre]
  refine (abs_exp_neg_sub_exp_neg_le (mul_nonneg (sub_nonneg.mpr ht₂) (hmu k))
    (mul_nonneg (sub_nonneg.mpr ht₁) (hmu k))).trans_eq ?_
  rw [show (tH - t₂) * mu k - (tH - t₁) * mu k = mu k * (t₁ - t₂) by ring, abs_mul,
    abs_of_nonneg (hmu k)]

private lemma div_one_sub_exp_neg_le {x M : ℝ} (hx : 0 < x) (hxM : x ≤ M) :
    x / (1 - Real.exp (-x)) ≤ 1 + M := by
  have hden : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp_inv : (1 + x) * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (Real.exp_pos x).le)).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos x).ne')
  have hle : x ≤ (1 + x) * (1 - Real.exp (-x)) := by
    linarith [show (1 + x) * (1 - Real.exp (-x)) = 1 + x - (1 + x) * Real.exp (-x) by ring]
  exact ((div_le_iff₀ hden).mpr hle).trans (by linarith)

private lemma sum_departurePMF_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) {s : ℝ} (hs : 0 ≤ s)
    (n : ServerAllocation κ Nserv) :
    ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hs n n').toReal = 1 := by
  have hsum : ∑ n' : ServerAllocation κ Nserv, departurePMF mu hmu hs n n' = 1 := by
    simpa only [tsum_fintype] using (departurePMF mu hmu hs n).tsum_coe
  have hne : ∀ n' ∈ Finset.univ, departurePMF mu hmu hs n n' ≠ ⊤ := fun n' _ ↦
    PMF.apply_ne_top (departurePMF mu hmu hs n) n'
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

private lemma one_sub_departurePMF_diag_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) {s : ℝ} (hs : 0 ≤ s)
    (n : ServerAllocation κ Nserv) :
    1 - (departurePMF mu hmu hs n n).toReal ≤ ((Nserv : ℝ) * ∑ k : κ, mu k) * s := by
  rw [departurePMF_toReal]
  have hdiag : ∏ k : κ, serverFinProb mu s k (n.counts k) (n.counts k) =
      Real.exp (-((∑ k : κ, (n.counts k : ℝ) * mu k) * s)) := by
    have hprod : ∏ k : κ, serverFinProb mu s k (n.counts k) (n.counts k) =
        ∏ k : κ, Real.exp (-mu k * (n.counts k : ℝ) * s) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [serverFinProb_def]; simp
    rw [hprod, ← Real.exp_sum]
    congr 1; rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiag]
  have hcnt : ∑ k : κ, (n.counts k : ℝ) * mu k ≤ (Nserv : ℝ) * ∑ k : κ, mu k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (hmu k)
    exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)).trans n.sum_le
  exact (one_sub_exp_neg_le _).trans (mul_le_mul_of_nonneg_right hcnt hs)

private lemma abs_sum_departurePMF_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) {s : ℝ} (hs : 0 ≤ s)
    (n : ServerAllocation κ Nserv) (g : ServerAllocation κ Nserv → ℝ) {G : ℝ}
    (hG : ∀ n', |g n'| ≤ G) :
    |∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hs n n').toReal * g n' - g n| ≤
      (2 * G * ((Nserv : ℝ) * ∑ k : κ, mu k)) * s := by
  have hsum1 := sum_departurePMF_eq_one hmu hs n
  have hre : ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hs n n').toReal * g n' - g n =
      ∑ n' ∈ Finset.univ.erase n, (departurePMF mu hmu hs n n').toReal * (g n' - g n) := by
    have hsplit : ∑ n' : ServerAllocation κ Nserv,
        (departurePMF mu hmu hs n n').toReal * (g n' - g n) =
        (∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hs n n').toReal * g n') - g n := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [← hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]; simp
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hG n)
  have her : ∑ n' ∈ Finset.univ.erase n, (departurePMF mu hmu hs n n').toReal =
      1 - (departurePMF mu hmu hs n n).toReal := by
    linarith [Finset.add_sum_erase Finset.univ
      (fun n' ↦ (departurePMF mu hmu hs n n').toReal) (Finset.mem_univ n), hsum1]
  rw [hre]
  calc |∑ n' ∈ Finset.univ.erase n, (departurePMF mu hmu hs n n').toReal * (g n' - g n)|
      ≤ ∑ n' ∈ Finset.univ.erase n, |(departurePMF mu hmu hs n n').toReal * (g n' - g n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n' ∈ Finset.univ.erase n, (departurePMF mu hmu hs n n').toReal * (2 * G) :=
        Finset.sum_le_sum fun n' _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (((abs_sub _ _).trans (add_le_add (hG n') (hG n))).trans_eq (by ring))
            ENNReal.toReal_nonneg
    _ = (1 - (departurePMF mu hmu hs n n).toReal) * (2 * G) := by rw [← Finset.sum_mul, her]
    _ ≤ (((Nserv : ℝ) * ∑ k : κ, mu k) * s) * (2 * G) :=
        mul_le_mul_of_nonneg_right (one_sub_departurePMF_diag_le hmu hs n) (by positivity)
    _ = (2 * G * ((Nserv : ℝ) * ∑ k : κ, mu k)) * s := by ring

private lemma sum_arrivalClassProb_le {κ : Type*} [Fintype κ] {lam : κ → ℝ → ℝ}
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) {M_lam : κ → ℝ} (hM : ∀ k, lam k t ≤ M_lam k) :
    ∑ k' : κ, arrivalClassProb lam Δt t k' ≤ (∑ k : κ, M_lam k) * Δt := by
  have heq : ∑ k' : κ, arrivalClassProb lam Δt t k' = 1 - noArrivalProb lam Δt t := by
    linarith [noArrivalProb_add_sum_arrivalClassProb lam Δt t]
  rw [heq, noArrivalProb_def, neg_mul]
  exact (one_sub_exp_neg_le _).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hM k) hΔt).trans_eq (mul_comm _ _))

private lemma sum_abs_arrivalClassProb_sub_mul_le {κ : Type*} [Fintype κ] {lam : κ → ℝ → ℝ}
    (hlam : ∀ k s, 0 ≤ lam k s) {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) {M_lam : κ → ℝ}
    (hM : ∀ k, lam k t ≤ M_lam k) :
    ∑ k' : κ, |arrivalClassProb lam Δt t k' - Δt * lam k' t| ≤
      ((∑ k : κ, M_lam k) ^ 2 / 2) * Δt ^ 2 := by
  let S : ℝ := ∑ k : κ, lam k t
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hlam k t
  have hSM : S ≤ ∑ k : κ, M_lam k := Finset.sum_le_sum fun k _ ↦ hM k
  have hM_nn : 0 ≤ ∑ k : κ, M_lam k := hS_nn.trans hSM
  by_cases hS0 : S = 0
  · have hlam0 : ∀ k', lam k' t = 0 := fun k' ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hlam k t)).mp hS0 k' (Finset.mem_univ k')
    have h0 : ∑ k' : κ, |arrivalClassProb lam Δt t k' - Δt * lam k' t| = 0 :=
      Finset.sum_eq_zero fun k' _ ↦ by rw [arrivalClassProb_def]; simp [hlam0]
    rw [h0]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hterm : ∀ k', |arrivalClassProb lam Δt t k' - Δt * lam k' t| =
        (lam k' t / S) * (Δt * S - (1 - Real.exp (-(Δt * S)))) := fun k' ↦ by
      rw [arrivalClassProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hS0), noArrivalProb_def]
      have hre : (lam k' t / S) * (1 - Real.exp (-Δt * S)) - Δt * lam k' t =
          (lam k' t / S) * ((1 - Real.exp (-(Δt * S))) - Δt * S) := by field_simp
      rw [hre, abs_mul, abs_of_nonneg (div_nonneg (hlam k' t) hS_nn), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (one_sub_exp_neg_le (Δt * S)))]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    rw [show (∑ k' : κ, lam k' t) / S = 1 from div_self hS0, one_mul]
    have hquad : Δt * S - (1 - Real.exp (-(Δt * S))) ≤ (Δt * S) ^ 2 / 2 := by
      linarith [exp_neg_le_one_sub_add_half_sq (mul_nonneg hΔt hS_nn)]
    exact hquad.trans (by calc (Δt * S) ^ 2 / 2 = (S ^ 2 / 2) * Δt ^ 2 := by ring
      _ ≤ ((∑ k : κ, M_lam k) ^ 2 / 2) * Δt ^ 2 := by gcongr)

private lemma epochTime_succ_sub {tH : ℝ} (H i : ℕ) :
    epochTime tH H (i + 1) - epochTime tH H i = tH / (H : ℝ) := by
  simp only [epochTime_def, Nat.cast_add, Nat.cast_one]; ring

private lemma tH_sub_epochTime_eq {tH : ℝ} {H : ℕ} (hH : 0 < H) {i : ℕ} (hi : i ≤ H) :
    ((H - i : ℕ) : ℝ) * (tH / (H : ℝ)) = tH - epochTime tH H i := by
  rw [Nat.cast_sub hi, epochTime_def, sub_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hH.ne')]

private lemma tH_le_epochTime_of_le {tH : ℝ} (htH : 0 ≤ tH) {H : ℕ} (hH : 0 < H)
    {i : ℕ} (hi : H ≤ i) : tH ≤ epochTime tH H i := by
  rw [epochTime_def]
  calc tH = (H : ℝ) * (tH / (H : ℝ)) := by field_simp [Nat.cast_ne_zero.mpr hH.ne']
    _ ≤ (i : ℝ) * (tH / (H : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (div_nonneg htH (Nat.cast_nonneg H))

private lemma abs_add_sub_add_add_le (a b c d e : ℝ) :
    |a + (b - (c + (d + e)))| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add_le _ _).trans (by
    linarith [abs_sub b (c + (d + e)), abs_add_le c (d + e), abs_add_le d e])

private lemma abs_sub_le_abs_sub_add_abs_sub (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  simpa only [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)

end ElementaryBounds

/-! ### Proposition 4: Finite-horizon `O(Δt)` error bounds and
uniform convergence -/

section Proposition4

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

private lemma staQRej_step_arrivalBonus (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH_pos : 0 < tH) (H : ℕ) {i : ℕ} (hi : i < H)
    (n : ServerAllocation κ Nserv) :
    let hmu := fun k ↦ (hmu_pos k).le
    let htH := htH_pos.le
    let Δt := tH / (H : ℝ)
    let hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
    let t_i := epochTime tH H i
    let t_next := epochTime tH H (i + 1)
    let qNext := staQRej (Nserv := Nserv) lam hlam mu hmu priceLaw htH H (i + 1)
    staQRej lam hlam mu hmu priceLaw htH H i n =
      ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n n').toReal * qNext n' +
      ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n n').toReal *
        (if ServerAllocation.totalBusy n' < Nserv then
          ∑ k' : κ, arrivalClassProb lam Δt t_i k' *
            contArrivalBonus mu priceLaw tH k' t_next
              (qNext (ServerAllocation.acceptAllocation n' k')) (qNext n')
        else 0) := by
  intro hmu htH Δt hΔt t_i t_next qNext
  have hsta := staQRej_eq_meanShortage lam hlam mu hmu priceLaw hint htH htH_pos hmu_pos H hi n
  have hbon_eq : ∀ n' : ServerAllocation κ Nserv, ∀ k' : κ,
      (if ServerAllocation.totalBusy n' < Nserv then
        finProb mu tH k' t_next *
          meanShortage (priceLaw k')
            (critPrice lam hlam mu hmu priceLaw htH H (i + 1) n' (some k'))
      else 0) =
      if ServerAllocation.totalBusy n' < Nserv then
        contArrivalBonus mu priceLaw tH k' t_next
          (qNext (ServerAllocation.acceptAllocation n' k')) (qNext n')
      else 0 := fun n' k' ↦ by
    split_ifs with hn'
    · by_cases hi1 : i + 1 < H
      · rw [critPrice_some_of_lt lam hlam mu hmu priceLaw htH H hi1 n' k',
          contArrivalBonus_eq_finProb_mul_meanShortage hmu_pos priceLaw hint
            (epochTime_lt_horizon htH_pos hi1) k']
      · have heq : i + 1 = H := by omega
        have hH : 0 < H := Nat.zero_lt_of_lt hi
        have ht_next : t_next = tH := by simp [t_next, heq, epochTime_horizon hH]
        have hq0_a : qNext (ServerAllocation.acceptAllocation n' k') = 0 := by
          simp [qNext, heq, staQRej_terminal]
        have hq0_n : qNext n' = 0 := by simp [qNext, heq, staQRej_terminal]
        rw [ht_next, finProb_terminal, zero_mul, hq0_a, hq0_n, contArrivalBonus_terminal_zero]
    · rfl
  rw [hsta]
  have hinner : ∀ n' : ServerAllocation κ Nserv,
      ∑ kPlus' : Option κ, (arrivalOptionPMF lam hlam hΔt t_i kPlus').toReal *
        (match kPlus' with
        | none => qNext n'
        | some k' => qNext n' +
            if ServerAllocation.totalBusy n' < Nserv then
              finProb mu tH k' t_next * meanShortage (priceLaw k')
                (critPrice lam hlam mu hmu priceLaw htH H (i + 1) n' (some k'))
            else 0) =
      qNext n' +
        if ServerAllocation.totalBusy n' < Nserv then
          ∑ k' : κ, arrivalClassProb lam Δt t_i k' *
            contArrivalBonus mu priceLaw tH k' t_next
              (qNext (ServerAllocation.acceptAllocation n' k')) (qNext n')
        else 0 := fun n' ↦ by
    rw [Fintype.sum_option, arrivalOptionPMF_none_toReal]
    simp_rw [arrivalOptionPMF_some_toReal, hbon_eq n']
    have hsum_p := noArrivalProb_add_sum_arrivalClassProb lam Δt t_i
    split_ifs with hn'
    · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [← add_assoc, ← add_mul, hsum_p, one_mul]
    · simp only [add_zero, ← Finset.sum_mul, ← add_mul, hsum_p, one_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [← departurePMF_toReal mu hmu hΔt n n', ← mul_add]
  congr 1
  exact hinner n'

private lemma continuousOn_contArrivalDrift (lam : κ → ℝ → ℝ) (mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) {tH : ℝ} (htH : 0 ≤ tH)
    (hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) :
    ContinuousOn (fun τ ↦ contArrivalDrift (Nserv := Nserv) lam mu priceLaw tH τ
      (contQRej lam mu priceLaw tH τ)) (Set.Icc 0 tH) := by
  have hq_cont := continuous_contQRej (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
  have hcomp : Continuous fun τ ↦ contHJBDrift (Nserv := Nserv) lam mu priceLaw tH
      (min tH (max 0 τ)) (contQRej lam mu priceLaw tH τ) - fun n' ↦
      ∑ k : κ, (n'.counts k : ℝ) * mu k *
        (contQRej lam mu priceLaw tH τ (contRemoveOne n' k) -
          contQRej lam mu priceLaw tH τ n') := by
    refine (continuous_contHJBDrift_comp lam mu priceLaw hint tH
      (continuous_const.min (continuous_const.max continuous_id))
      (fun k ↦ (hlam_cont k).comp_continuous
        (continuous_const.min (continuous_const.max continuous_id)) fun τ ↦
          ⟨le_min htH (le_max_left 0 τ), min_le_left _ _⟩) hq_cont).sub ?_
    exact continuous_pi fun n' ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply _).comp hq_cont).sub
        ((continuous_apply _).comp hq_cont))
  refine (hcomp.continuousOn.mono Set.Subset.rfl).congr fun τ hτ ↦ ?_
  ext n'
  have hcl : min tH (max 0 τ) = τ := by rw [max_eq_right hτ.1, min_eq_right hτ.2]
  simp [hcl, contHJBDrift_apply]

private lemma intervalIntegrable_duhamel_arrival (lam : κ → ℝ → ℝ) (mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) {tH : ℝ} (htH : 0 ≤ tH)
    (hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tH) (n : ServerAllocation κ Nserv) :
    IntervalIntegrable (fun τ ↦ ∑ n' : ServerAllocation κ Nserv,
      (∏ k : κ, serverFinProb mu (τ - a) k (n.counts k) (n'.counts k)) *
        contArrivalDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ) n')
      volume a b := by
  have hP_cont : ∀ n' : ServerAllocation κ Nserv, Continuous fun τ ↦
      ∏ k : κ, serverFinProb mu (τ - a) k (n.counts k) (n'.counts k) := fun n' ↦
    continuous_finsetProd _ fun k _ ↦ by simp_rw [serverFinProb_def]; split_ifs <;> fun_prop
  have hdr := continuousOn_contArrivalDrift (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
  have htot : ContinuousOn (fun τ ↦ ∑ n' : ServerAllocation κ Nserv,
      (∏ k : κ, serverFinProb mu (τ - a) k (n.counts k) (n'.counts k)) *
        contArrivalDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ) n')
      (Set.Icc a b) :=
    continuousOn_finsetSum _ fun n' _ ↦ (hP_cont n').continuousOn.mul
      ((continuous_apply n').comp_continuousOn (hdr.mono (Set.Icc_subset_Icc ha hb)))
  rw [← Set.uIcc_of_le hab] at htot
  exact htot.intervalIntegrable

private lemma contArrivalBonus_qRej_le (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH M_q : ℝ}
    (hq_bd : ∀ t ∈ Set.Icc 0 tH, ‖contQRej (Nserv := Nserv) lam mu priceLaw tH t‖ ≤ M_q)
    (k : κ) {t : ℝ} (ht : t ∈ Set.Icc 0 tH) (n₁ n₂ : ServerAllocation κ Nserv) :
    contArrivalBonus mu priceLaw tH k t
      (contQRej lam mu priceLaw tH t n₁) (contQRej lam mu priceLaw tH t n₂) ≤
      (∫ p : ℝ, |p| ∂(priceLaw k)) + 2 * M_q := by
  have h1 := contArrivalBonus_le_abs_integral mu priceLaw hint tH k t
    (contQRej lam mu priceLaw tH t n₁) (contQRej lam mu priceLaw tH t n₂)
  have hf : |finProb mu tH k t| ≤ 1 := by
    rw [abs_of_nonneg (finProb_nonneg hmu ht.2 k)]; exact finProb_le_one mu tH k t
  have hE : 0 ≤ ∫ p : ℝ, |p| ∂(priceLaw k) := integral_nonneg fun _ ↦ abs_nonneg _
  have hq1 : |contQRej lam mu priceLaw tH t n₁| ≤ M_q := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ n₁).trans (hq_bd t ht)
  have hq2 : |contQRej lam mu priceLaw tH t n₂| ≤ M_q := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ n₂).trans (hq_bd t ht)
  calc contArrivalBonus mu priceLaw tH k t _ _
      ≤ (∫ p : ℝ, |p| ∂(priceLaw k)) * |finProb mu tH k t| +
          |contQRej lam mu priceLaw tH t n₁ - contQRej lam mu priceLaw tH t n₂| := h1
    _ ≤ (∫ p : ℝ, |p| ∂(priceLaw k)) * 1 + (M_q + M_q) :=
        add_le_add (mul_le_mul_of_nonneg_left hf hE) ((abs_sub _ _).trans (add_le_add hq1 hq2))
    _ = (∫ p : ℝ, |p| ∂(priceLaw k)) + 2 * M_q := by ring

private lemma duhamel_arrival_sub_mid_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (Ck : κ → ℝ≥0) (hCk : ∀ k, LipschitzWith (Ck k) (lam k))
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH M_q : ℝ} (htH : 0 ≤ tH) (hM_q_nn : 0 ≤ M_q)
    (hq_bd : ∀ t ∈ Set.Icc 0 tH, ‖contQRej (Nserv := Nserv) lam mu priceLaw tH t‖ ≤ M_q)
    (hq_lip : ∀ t₁ ∈ Set.Icc 0 tH, ∀ t₂ ∈ Set.Icc 0 tH,
      ‖contQRej (Nserv := Nserv) lam mu priceLaw tH t₁ - contQRej lam mu priceLaw tH t₂‖ ≤
        M_q * |t₁ - t₂|)
    {M_lam : κ → ℝ} (hM_lam : ∀ k, ∀ t ∈ Set.Icc 0 tH, |lam k t| ≤ M_lam k)
    (hM_lam_nn : ∀ k, 0 ≤ M_lam k) {t_i t_next : ℝ}
    (hti_Icc : t_i ∈ Set.Icc 0 tH) (htnext_Icc : t_next ∈ Set.Icc 0 tH) (hle : t_i ≤ t_next)
    (n : ServerAllocation κ Nserv) :
    let qBar := contQRej (Nserv := Nserv) lam mu priceLaw tH
    let E_abs : κ → ℝ := fun k ↦ ∫ p : ℝ, |p| ∂(priceLaw k)
    let B_bon : κ → ℝ := fun k ↦ E_abs k + 2 * M_q
    let B_drift : ℝ := ∑ k : κ, M_lam k * B_bon k
    let K_dep_int : ℝ := 2 * B_drift * ((Nserv : ℝ) * ∑ k : κ, mu k)
    let K_drift_lip : ℝ :=
      ∑ k : κ, ((Ck k : ℝ) * B_bon k + M_lam k * (E_abs k * mu k + 2 * M_q))
    let Δt := t_next - t_i
    |((∫ τ in t_i..t_next, ∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu (τ - t_i) k (n.counts k) (n'.counts k)) *
          contArrivalDrift lam mu priceLaw tH τ (qBar τ) n')) -
      Δt * (if ServerAllocation.totalBusy n < Nserv then
        ∑ k' : κ, lam k' t_i * contArrivalBonus mu priceLaw tH k' t_next
          (qBar t_next (ServerAllocation.acceptAllocation n k')) (qBar t_next n)
      else 0)| ≤ (K_dep_int + K_drift_lip) * Δt ^ 2 := by
  intro qBar E_abs B_bon B_drift K_dep_int K_drift_lip Δt
  have hE_nn : ∀ k, 0 ≤ E_abs k := fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hB_bon_nn : ∀ k, 0 ≤ B_bon k := fun k ↦ add_nonneg (hE_nn k) (by positivity)
  have hB_drift_nn : 0 ≤ B_drift :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM_lam_nn k) (hB_bon_nn k)
  have hS_mu_nn : 0 ≤ ∑ k : κ, mu k := Finset.sum_nonneg fun k _ ↦ hmu k
  have hK_lip_nn : 0 ≤ K_drift_lip := Finset.sum_nonneg fun k _ ↦
    add_nonneg (mul_nonneg (Ck k).2 (hB_bon_nn k))
      (mul_nonneg (hM_lam_nn k) (add_nonneg (mul_nonneg (hE_nn k) (hmu k)) (by positivity)))
  have hbon_bd : ∀ k (t : ℝ), t ∈ Set.Icc 0 tH → ∀ n₁ n₂ : ServerAllocation κ Nserv,
      contArrivalBonus mu priceLaw tH k t (qBar t n₁) (qBar t n₂) ≤ B_bon k :=
    fun k t ht n₁ n₂ ↦ contArrivalBonus_qRej_le lam mu hmu priceLaw hint hq_bd k ht n₁ n₂
  have hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH) := fun k ↦
    (hCk k).continuous.continuousOn
  have hI1_int := intervalIntegrable_duhamel_arrival (Nserv := Nserv) lam mu priceLaw hint htH
    hlam_cont hti_Icc.1 hle htnext_Icc.2 n
  let J_inst : ℝ := if ServerAllocation.totalBusy n < Nserv then
    ∑ k' : κ, lam k' t_i * contArrivalBonus mu priceLaw tH k' t_next
      (qBar t_next (ServerAllocation.acceptAllocation n k')) (qBar t_next n) else 0
  have hJ_int : Δt * J_inst = ∫ _τ in t_i..t_next, J_inst := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hJ_int, ← intervalIntegral.integral_sub hI1_int intervalIntegrable_const]
  have hΔt_nn : 0 ≤ Δt := sub_nonneg.mpr hle
  have hpt : ∀ τ ∈ Set.uIoc t_i t_next,
      ‖(∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu (τ - t_i) k (n.counts k) (n'.counts k)) *
          contArrivalDrift lam mu priceLaw tH τ (qBar τ) n') - J_inst‖ ≤
        (K_dep_int + K_drift_lip) * Δt := fun τ hτ ↦ by
    rw [Set.uIoc_of_le hle] at hτ
    have hτ_Icc : τ ∈ Set.Icc 0 tH := ⟨hti_Icc.1.trans hτ.1.le, hτ.2.trans htnext_Icc.2⟩
    have hs_nn : 0 ≤ τ - t_i := sub_nonneg.mpr hτ.1.le
    have hs_le : τ - t_i ≤ Δt := by linarith [hτ.2]
    have hτ_next : |τ - t_next| ≤ Δt := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith [hτ.1]
    have hτ_i : |τ - t_i| ≤ Δt := by rw [abs_of_nonneg hs_nn]; exact hs_le
    have hdrift_bd : ∀ n', |contArrivalDrift (Nserv := Nserv) lam mu priceLaw tH τ
        (qBar τ) n'| ≤ B_drift := fun n' ↦ by
      rw [abs_of_nonneg (contArrivalDrift_nonneg hlam mu priceLaw tH τ (qBar τ) n'),
        contArrivalDrift_apply]
      split_ifs
      · refine Finset.sum_le_sum fun k _ ↦ mul_le_mul ?_ (hbon_bd k τ hτ_Icc _ _)
          (contArrivalBonus_nonneg _ _ _ _ _ _ _) (hM_lam_nn k)
        rw [← abs_of_nonneg (hlam k τ)]; exact hM_lam k τ hτ_Icc
      · exact hB_drift_nn
    have hdep := abs_sum_departurePMF_sub_le hmu hs_nn n
      (fun n' ↦ contArrivalDrift lam mu priceLaw tH τ (qBar τ) n') hdrift_bd
    simp_rw [departurePMF_toReal] at hdep
    have hdep' : |∑ n', (∏ k, serverFinProb mu (τ - t_i) k (n.counts k) (n'.counts k)) *
        contArrivalDrift lam mu priceLaw tH τ (qBar τ) n' -
        contArrivalDrift lam mu priceLaw tH τ (qBar τ) n| ≤ K_dep_int * Δt :=
      hdep.trans (mul_le_mul_of_nonneg_left hs_le (by positivity))
    have hlip_pt : |contArrivalDrift (Nserv := Nserv) lam mu priceLaw tH τ (qBar τ) n -
        J_inst| ≤ K_drift_lip * Δt := by
      dsimp only [J_inst]; rw [contArrivalDrift_apply]; split_ifs
      · rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
        let b1 := contArrivalBonus mu priceLaw tH k τ
          (qBar τ (ServerAllocation.acceptAllocation n k)) (qBar τ n)
        let b2 := contArrivalBonus mu priceLaw tH k t_next
          (qBar t_next (ServerAllocation.acceptAllocation n k)) (qBar t_next n)
        have hb1_bd : |b1| ≤ B_bon k := by
          rw [abs_of_nonneg (contArrivalBonus_nonneg _ _ _ _ _ _ _)]; exact hbon_bd k τ hτ_Icc _ _
        have hlam_diff : |lam k τ - lam k t_i| ≤ (Ck k : ℝ) * Δt := by
          have h := (hCk k).dist_le_mul τ t_i
          rw [Real.dist_eq, Real.dist_eq] at h
          exact h.trans (mul_le_mul_of_nonneg_left hτ_i (Ck k).2)
        have hq_diff : ∀ m, |qBar τ m - qBar t_next m| ≤ M_q * Δt := fun m ↦ by
          have h := (norm_le_pi_norm (qBar τ - qBar t_next) m).trans
            (hq_lip τ hτ_Icc t_next htnext_Icc)
          rw [Pi.sub_apply, Real.norm_eq_abs] at h
          exact h.trans (mul_le_mul_of_nonneg_left hτ_next hM_q_nn)
        have hbon_diff : |b1 - b2| ≤ (E_abs k * mu k + 2 * M_q) * Δt := by
          have hsub := abs_contArrivalBonus_sub_le mu priceLaw hint tH k τ t_next
            (qBar τ (ServerAllocation.acceptAllocation n k))
            (qBar t_next (ServerAllocation.acceptAllocation n k)) (qBar τ n) (qBar t_next n)
          have hfp := (abs_finProb_sub_le hmu tH k hτ_Icc.2 htnext_Icc.2).trans
            (mul_le_mul_of_nonneg_left hτ_next (hmu k))
          have ha := hq_diff (ServerAllocation.acceptAllocation n k)
          have hn := hq_diff n
          calc |b1 - b2|
              ≤ E_abs k * |finProb mu tH k τ - finProb mu tH k t_next| +
                  |qBar τ (ServerAllocation.acceptAllocation n k) -
                    qBar t_next (ServerAllocation.acceptAllocation n k)| +
                  |qBar τ n - qBar t_next n| := hsub
            _ ≤ E_abs k * (mu k * Δt) + M_q * Δt + M_q * Δt := by gcongr
            _ = (E_abs k * mu k + 2 * M_q) * Δt := by ring
        rw [show lam k τ * b1 - lam k t_i * b2 =
          (lam k τ - lam k t_i) * b1 + lam k t_i * (b1 - b2) by ring]
        calc |(lam k τ - lam k t_i) * b1 + lam k t_i * (b1 - b2)|
            ≤ |lam k τ - lam k t_i| * |b1| + |lam k t_i| * |b1 - b2| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ ((Ck k : ℝ) * Δt) * B_bon k + M_lam k * ((E_abs k * mu k + 2 * M_q) * Δt) :=
              add_le_add (mul_le_mul hlam_diff hb1_bd (abs_nonneg _) (by positivity))
                (mul_le_mul (hM_lam k t_i hti_Icc) hbon_diff (abs_nonneg _) (hM_lam_nn k))
          _ = ((Ck k : ℝ) * B_bon k + M_lam k * (E_abs k * mu k + 2 * M_q)) * Δt := by ring
      · rw [sub_self, abs_zero]; exact mul_nonneg hK_lip_nn hΔt_nn
    rw [Real.norm_eq_abs]
    exact (abs_sub_le_abs_sub_add_abs_sub _ (contArrivalDrift lam mu priceLaw tH τ (qBar τ) n)
      _).trans (by linarith [hdep', hlip_pt])
  calc |∫ τ in t_i..t_next, _|
      = ‖∫ τ in t_i..t_next, _‖ := (Real.norm_eq_abs _).symm
    _ ≤ ((K_dep_int + K_drift_lip) * Δt) * |t_next - t_i| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = (K_dep_int + K_drift_lip) * Δt ^ 2 := by rw [abs_of_nonneg hΔt_nn]; ring

/-- Finite-horizon error bound (`O((tH - t_i) * Δt)`) between the continuous-time HJB value
`contQRej` and the discrete-time STA-HMDP value `staQRej`. -/
theorem exists_contQRej_sub_staQRej_bound (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧
      ∀ (H : ℕ), 0 < H → ∀ (i : ℕ), i ≤ H → ∀ (n : ServerAllocation κ Nserv),
        |contQRej lam mu priceLaw tH (epochTime tH H i) n -
          staQRej lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H i n| ≤
          C_Q * ((tH - epochTime tH H i) * (tH / (H : ℝ))) := by
  let hmu : ∀ k, 0 ≤ mu k := fun k ↦ (hmu_pos k).le
  let htH : 0 ≤ tH := htH_pos.le
  let Ck : κ → ℝ≥0 := fun k ↦ (hlam_lip k).choose
  have hCk : ∀ k, LipschitzWith (Ck k) (lam k) := fun k ↦ (hlam_lip k).choose_spec
  have hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH) := fun k ↦
    (hCk k).continuous.continuousOn
  let M_lam : κ → ℝ := fun k ↦ lam k 0 + (Ck k : ℝ) * tH
  have hM_lam : ∀ k, ∀ t ∈ Set.Icc 0 tH, |lam k t| ≤ M_lam k := fun k t ht ↦ by
    have hdist : |lam k t - lam k 0| ≤ (Ck k : ℝ) * |t - 0| := by
      simpa only [Real.dist_eq] using (hCk k).dist_le_mul t 0
    rw [sub_zero, abs_of_nonneg ht.1] at hdist
    rw [abs_of_nonneg (hlam k t)]
    have h1 := (abs_le.mp hdist).2
    have h2 : (Ck k : ℝ) * t ≤ (Ck k : ℝ) * tH := mul_le_mul_of_nonneg_left ht.2 (Ck k).2
    linarith
  have hM_lam_nn : ∀ k, 0 ≤ M_lam k := fun k ↦ (abs_nonneg _).trans (hM_lam k 0 ⟨le_rfl, htH⟩)
  obtain ⟨M_q, hM_q_nn, hq_bd, hq_lip⟩ :=
    contQRej_norm_le_and_lipschitz (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
  let E_abs : κ → ℝ := fun k ↦ ∫ p : ℝ, |p| ∂(priceLaw k)
  have hE_nn : ∀ k, 0 ≤ E_abs k := fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _
  let B_bon : κ → ℝ := fun k ↦ E_abs k + 2 * M_q
  have hB_bon_nn : ∀ k, 0 ≤ B_bon k := fun k ↦ add_nonneg (hE_nn k) (by positivity)
  have hbon_bd : ∀ k (t : ℝ), t ∈ Set.Icc 0 tH → ∀ n₁ n₂ : ServerAllocation κ Nserv,
      contArrivalBonus mu priceLaw tH k t
        (contQRej lam mu priceLaw tH t n₁) (contQRej lam mu priceLaw tH t n₂) ≤ B_bon k :=
    fun k t ht n₁ n₂ ↦ contArrivalBonus_qRej_le lam mu hmu priceLaw hint hq_bd k ht n₁ n₂
  let S_mu : ℝ := ∑ k : κ, mu k
  let S_lam : ℝ := ∑ k : κ, M_lam k
  let S_bon : ℝ := ∑ k : κ, B_bon k
  have hS_mu_nn : 0 ≤ S_mu := Finset.sum_nonneg fun k _ ↦ hmu k
  have hS_lam_nn : 0 ≤ S_lam := Finset.sum_nonneg fun k _ ↦ hM_lam_nn k
  have hS_bon_nn : 0 ≤ S_bon := Finset.sum_nonneg fun k _ ↦ hB_bon_nn k
  let K₁ : ℝ := 2 * S_lam
  let K_dep_int : ℝ := 2 * (∑ k : κ, M_lam k * B_bon k) * ((Nserv : ℝ) * S_mu)
  let K_drift_lip : ℝ :=
    ∑ k : κ, ((Ck k : ℝ) * B_bon k + M_lam k * (E_abs k * mu k + 2 * M_q))
  let K_dep_disc : ℝ := 2 * (S_lam * S_bon) * ((Nserv : ℝ) * S_mu)
  let K_arr : ℝ := (S_lam ^ 2 / 2) * S_bon
  let K₂ : ℝ := K_dep_int + K_drift_lip + K_dep_disc + K_arr
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by
    have hbd : 0 ≤ ∑ k : κ, M_lam k * B_bon k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM_lam_nn k) (hB_bon_nn k)
    have hdl : 0 ≤ K_drift_lip := Finset.sum_nonneg fun k _ ↦
      add_nonneg (mul_nonneg (Ck k).2 (hB_bon_nn k))
        (mul_nonneg (hM_lam_nn k) (add_nonneg (mul_nonneg (hE_nn k) (hmu k)) (by positivity)))
    dsimp only [K₂, K_dep_int, K_dep_disc, K_arr]; positivity
  refine ⟨Real.exp (K₁ * tH) * K₂, mul_nonneg (Real.exp_pos _).le hK₂_nn, ?_⟩
  intro H hH
  let Δt : ℝ := tH / (H : ℝ)
  have hΔt_pos : 0 < Δt := div_pos htH_pos (Nat.cast_pos.mpr hH)
  have hΔt : 0 ≤ Δt := hΔt_pos.le
  let qBar := contQRej (Nserv := Nserv) lam mu priceLaw tH
  let qSta := staQRej (Nserv := Nserv) lam hlam mu hmu priceLaw htH H
  let E : ℕ → ℝ := fun i ↦
    ((H - i : ℕ) : ℝ) * Real.exp (K₁ * ((H - i : ℕ) : ℝ) * Δt) * (K₂ * Δt ^ 2)
  have hmain : ∀ i : ℕ, i ≤ H → ∀ n : ServerAllocation κ Nserv,
      |qBar (epochTime tH H i) n - qSta i n| ≤ E i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | of_succ i hi_lt ih =>
      intro n
      have hi1 : i + 1 ≤ H := hi_lt
      let t_i : ℝ := epochTime tH H i
      let t_next : ℝ := epochTime tH H (i + 1)
      have ht_i_nn : 0 ≤ t_i := epochTime_nonneg htH H i
      have ht_next_le : t_next ≤ tH := epochTime_le_horizon htH hH hi1
      have hti_le_next : t_i ≤ t_next := by
        linarith [epochTime_succ_sub (tH := tH) H i, hΔt]
      have hti_Icc : t_i ∈ Set.Icc 0 tH := ⟨ht_i_nn, hti_le_next.trans ht_next_le⟩
      have htnext_Icc : t_next ∈ Set.Icc 0 tH := ⟨ht_i_nn.trans hti_le_next, ht_next_le⟩
      have hduh := contQRej_duhamel (Nserv := Nserv) lam mu hmu priceLaw hint htH hlam_cont
        ht_i_nn hti_le_next ht_next_le n
      have hsta := staQRej_step_arrivalBonus (Nserv := Nserv) lam hlam mu hmu_pos priceLaw hint
        htH_pos H hi_lt n
      have hΔ_eq : t_next - t_i = Δt := epochTime_succ_sub H i
      let I₁ : ℝ := ∫ τ in t_i..t_next, ∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu (τ - t_i) k (n.counts k) (n'.counts k)) *
          contArrivalDrift lam mu priceLaw tH τ (qBar τ) n'
      let I₂ : ℝ := ∑ n' : ServerAllocation κ Nserv,
        (departurePMF mu hmu hΔt n n').toReal *
          if ServerAllocation.totalBusy n' < Nserv then
            ∑ k' : κ, arrivalClassProb lam Δt t_i k' *
              contArrivalBonus mu priceLaw tH k' t_next
                (qSta (i + 1) (ServerAllocation.acceptAllocation n' k')) (qSta (i + 1) n')
          else 0
      let D_bar : ServerAllocation κ Nserv → ℝ := fun n' ↦
        if ServerAllocation.totalBusy n' < Nserv then
          ∑ k' : κ, arrivalClassProb lam Δt t_i k' *
            contArrivalBonus mu priceLaw tH k' t_next
              (qBar t_next (ServerAllocation.acceptAllocation n' k')) (qBar t_next n')
        else 0
      let J_mid : ℝ := Δt *
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k' : κ, lam k' t_i * contArrivalBonus mu priceLaw tH k' t_next
            (qBar t_next (ServerAllocation.acceptAllocation n k')) (qBar t_next n)
        else 0
      have hqbar_split : qBar t_i n =
          (∑ n' : ServerAllocation κ Nserv,
            (departurePMF mu hmu hΔt n n').toReal * qBar t_next n') + I₁ := by
        refine hduh.trans ?_
        congr 1; refine Finset.sum_congr rfl fun n' _ ↦ ?_
        simp only [departurePMF_toReal, hΔ_eq]; rfl
      have hqsta_split : qSta i n =
          (∑ n' : ServerAllocation κ Nserv,
            (departurePMF mu hmu hΔt n n').toReal * qSta (i + 1) n') + I₂ := hsta
      have hP1 : |∑ n' : ServerAllocation κ Nserv,
            (departurePMF mu hmu hΔt n n').toReal * (qBar t_next n' - qSta (i + 1) n')| ≤
          E (i + 1) := by
        calc |∑ n', (departurePMF mu hmu hΔt n n').toReal * (qBar t_next n' - qSta (i + 1) n')|
            ≤ ∑ n',
                |(departurePMF mu hmu hΔt n n').toReal * (qBar t_next n' - qSta (i + 1) n')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n', (departurePMF mu hmu hΔt n n').toReal * E (i + 1) :=
              Finset.sum_le_sum fun n' _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (ih n') ENNReal.toReal_nonneg
          _ = E (i + 1) := by rw [← Finset.sum_mul, sum_departurePMF_eq_one hmu hΔt n, one_mul]
      have hI1_J : |I₁ - J_mid| ≤ (K_dep_int + K_drift_lip) * Δt ^ 2 := by
        have h := duhamel_arrival_sub_mid_le (Nserv := Nserv) lam hlam Ck hCk mu hmu priceLaw
          hint htH hM_q_nn hq_bd hq_lip hM_lam hM_lam_nn hti_Icc htnext_Icc hti_le_next n
        simpa only [I₁, J_mid, hΔ_eq] using h
      have hsum_arr : ∑ k' : κ, arrivalClassProb lam Δt t_i k' ≤ S_lam * Δt :=
        sum_arrivalClassProb_le hΔt t_i fun k ↦ (abs_le.mp (hM_lam k t_i hti_Icc)).2
      have hI2_bar : |I₂ - ∑ n', (departurePMF mu hmu hΔt n n').toReal * D_bar n'| ≤
          K₁ * Δt * E (i + 1) := by
        have hI2_eq : I₂ - ∑ n', (departurePMF mu hmu hΔt n n').toReal * D_bar n' =
            ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n n').toReal *
              ((if ServerAllocation.totalBusy n' < Nserv then
                ∑ k' : κ, arrivalClassProb lam Δt t_i k' *
                  contArrivalBonus mu priceLaw tH k' t_next
                    (qSta (i + 1) (ServerAllocation.acceptAllocation n' k')) (qSta (i + 1) n')
              else 0) - D_bar n') := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
        rw [hI2_eq]
        calc |∑ n', (departurePMF mu hmu hΔt n n').toReal * (_ - D_bar n')|
            ≤ ∑ n', |(departurePMF mu hmu hΔt n n').toReal * (_ - D_bar n')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n', (departurePMF mu hmu hΔt n n').toReal * (K₁ * Δt * E (i + 1)) := by
              refine Finset.sum_le_sum fun n' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              dsimp only [D_bar]; split_ifs
              · rw [← Finset.sum_sub_distrib]
                calc |∑ k' : κ, (arrivalClassProb lam Δt t_i k' * _ -
                        arrivalClassProb lam Δt t_i k' * _)|
                    ≤ ∑ k' : κ, |arrivalClassProb lam Δt t_i k' *
                        (contArrivalBonus mu priceLaw tH k' t_next
                          (qSta (i + 1) (ServerAllocation.acceptAllocation n' k'))
                          (qSta (i + 1) n') -
                        contArrivalBonus mu priceLaw tH k' t_next
                          (qBar t_next (ServerAllocation.acceptAllocation n' k'))
                          (qBar t_next n'))| :=
                        (Finset.abs_sum_le_sum_abs _ _).trans
                          (Finset.sum_le_sum fun k' _ ↦ by rw [← mul_sub])
                  _ ≤ ∑ k' : κ, arrivalClassProb lam Δt t_i k' * (2 * E (i + 1)) := by
                      refine Finset.sum_le_sum fun k' _ ↦ ?_
                      have hprob := arrivalClassProb_nonneg lam hlam hΔt t_i k'
                      rw [abs_mul, abs_of_nonneg hprob]
                      refine mul_le_mul_of_nonneg_left ?_ hprob
                      have hbon := abs_contArrivalBonus_sub_le mu priceLaw hint tH k'
                        t_next t_next
                        (qSta (i + 1) (ServerAllocation.acceptAllocation n' k'))
                        (qBar t_next (ServerAllocation.acceptAllocation n' k'))
                        (qSta (i + 1) n') (qBar t_next n')
                      simp only [sub_self, abs_zero, mul_zero, zero_add] at hbon
                      have ha := ih (ServerAllocation.acceptAllocation n' k')
                      have hb := ih n'
                      rw [abs_sub_comm] at ha hb
                      exact hbon.trans (by linarith)
                  _ = (∑ k' : κ, arrivalClassProb lam Δt t_i k') * (2 * E (i + 1)) :=
                      (Finset.sum_mul _ _ _).symm
                  _ ≤ (S_lam * Δt) * (2 * E (i + 1)) :=
                      mul_le_mul_of_nonneg_right hsum_arr (by positivity)
                  _ = K₁ * Δt * E (i + 1) := by simp only [K₁]; ring
              · rw [sub_self, abs_zero]; positivity
          _ = K₁ * Δt * E (i + 1) := by
              rw [← Finset.sum_mul, sum_departurePMF_eq_one hmu hΔt n, one_mul]
      have hD_dep : |∑ n', (departurePMF mu hmu hΔt n n').toReal * D_bar n' - D_bar n| ≤
          K_dep_disc * Δt ^ 2 := by
        have hD_bd : ∀ n', |D_bar n'| ≤ S_lam * S_bon * Δt := fun n' ↦ by
          dsimp only [D_bar]; split_ifs
          · rw [abs_of_nonneg (Finset.sum_nonneg fun k' _ ↦ mul_nonneg
              (arrivalClassProb_nonneg lam hlam hΔt t_i k')
              (contArrivalBonus_nonneg _ _ _ _ _ _ _))]
            calc ∑ k' : κ, arrivalClassProb lam Δt t_i k' *
                  contArrivalBonus mu priceLaw tH k' t_next _ _
                ≤ ∑ k' : κ, (S_lam * Δt) * B_bon k' :=
                  Finset.sum_le_sum fun k' _ ↦ mul_le_mul
                    ((Finset.single_le_sum
                      (fun j _ ↦ arrivalClassProb_nonneg lam hlam hΔt t_i j)
                      (Finset.mem_univ k')).trans hsum_arr)
                    (hbon_bd k' t_next htnext_Icc _ _)
                    (contArrivalBonus_nonneg _ _ _ _ _ _ _) (mul_nonneg hS_lam_nn hΔt)
              _ = S_lam * S_bon * Δt := by rw [← Finset.mul_sum]; simp only [S_bon]; ring
          · rw [abs_zero]; positivity
        refine (abs_sum_departurePMF_sub_le hmu hΔt n D_bar hD_bd).trans_eq ?_
        simp only [K_dep_disc, S_mu]; ring
      have hD_J : |D_bar n - J_mid| ≤ K_arr * Δt ^ 2 := by
        dsimp only [D_bar, J_mid]; split_ifs
        · rw [Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib]
          calc |∑ k' : κ, (arrivalClassProb lam Δt t_i k' * _ - Δt * (lam k' t_i * _))|
              ≤ ∑ k' : κ, |(arrivalClassProb lam Δt t_i k' - Δt * lam k' t_i) *
                  contArrivalBonus mu priceLaw tH k' t_next
                    (qBar t_next (ServerAllocation.acceptAllocation n k')) (qBar t_next n)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ ↦ by
                  rw [← mul_assoc, ← sub_mul])
            _ ≤ ∑ k' : κ, |arrivalClassProb lam Δt t_i k' - Δt * lam k' t_i| * S_bon := by
                refine Finset.sum_le_sum fun k' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (contArrivalBonus_nonneg _ _ _ _ _ _ _)]
                exact mul_le_mul_of_nonneg_left
                  ((hbon_bd k' t_next htnext_Icc _ _).trans
                    (Finset.single_le_sum (fun j _ ↦ hB_bon_nn j) (Finset.mem_univ k')))
                  (abs_nonneg _)
            _ = (∑ k' : κ, |arrivalClassProb lam Δt t_i k' - Δt * lam k' t_i|) * S_bon :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((S_lam ^ 2 / 2) * Δt ^ 2) * S_bon :=
                mul_le_mul_of_nonneg_right (sum_abs_arrivalClassProb_sub_mul_le hlam hΔt t_i
                  fun k ↦ (abs_le.mp (hM_lam k t_i hti_Icc)).2) hS_bon_nn
            _ = K_arr * Δt ^ 2 := by simp only [K_arr]; ring
        · rw [mul_zero, sub_self, abs_zero]; positivity
      have hstep_bd : |qBar t_i n - qSta i n| ≤ (1 + K₁ * Δt) * E (i + 1) + K₂ * Δt ^ 2 := by
        have hsplit_q : qBar t_i n - qSta i n =
            (∑ n' : ServerAllocation κ Nserv,
              (departurePMF mu hmu hΔt n n').toReal * (qBar t_next n' - qSta (i + 1) n')) +
            ((I₁ - J_mid) - ((I₂ - ∑ n', (departurePMF mu hmu hΔt n n').toReal * D_bar n') +
              ((∑ n', (departurePMF mu hmu hΔt n n').toReal * D_bar n' - D_bar n) +
                (D_bar n - J_mid)))) := by
          rw [hqbar_split, hqsta_split]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
        rw [hsplit_q]
        exact (abs_add_sub_add_add_le _ _ _ _ _).trans
          (by linarith [hP1, hI1_J, hI2_bar, hD_dep, hD_J])
      refine hstep_bd.trans ?_
      let m : ℕ := H - (i + 1)
      have hm1 : H - i = m + 1 := by omega
      have h1K : 1 + K₁ * Δt ≤ Real.exp (K₁ * Δt) := by linarith [Real.add_one_le_exp (K₁ * Δt)]
      have h1exp : 1 ≤ Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) := Real.one_le_exp (by positivity)
      have hexp_mul : Real.exp (K₁ * Δt) * Real.exp (K₁ * (m : ℝ) * Δt) =
          Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      simp only [E, hm1]
      have hmul1 : (1 + K₁ * Δt) *
            ((m : ℝ) * Real.exp (K₁ * (m : ℝ) * Δt) * (K₂ * Δt ^ 2)) ≤
          (m : ℝ) * Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) * (K₂ * Δt ^ 2) := by
        calc _ ≤ Real.exp (K₁ * Δt) *
                ((m : ℝ) * Real.exp (K₁ * (m : ℝ) * Δt) * (K₂ * Δt ^ 2)) :=
              mul_le_mul_of_nonneg_right h1K (by positivity)
          _ = (m : ℝ) * (Real.exp (K₁ * Δt) * Real.exp (K₁ * (m : ℝ) * Δt)) *
                (K₂ * Δt ^ 2) := by ring
          _ = _ := by rw [hexp_mul]
      have hmul2 : K₂ * Δt ^ 2 ≤ Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) * (K₂ * Δt ^ 2) :=
        le_mul_of_one_le_left (by positivity) h1exp
      linarith [show ((m + 1 : ℕ) : ℝ) * Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) *
        (K₂ * Δt ^ 2) = (m : ℝ) * Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) * (K₂ * Δt ^ 2) +
          Real.exp (K₁ * ((m + 1 : ℕ) : ℝ) * Δt) * (K₂ * Δt ^ 2) by push_cast; ring]
    | self =>
      intro n
      have hq1 : qBar (epochTime tH H H) n = 0 := by
        dsimp only [qBar]
        rw [epochTime_horizon hH, contQRej_terminal lam mu priceLaw htH n]
      have hq2 : qSta H n = 0 := staQRej_terminal lam hlam mu hmu priceLaw htH H n
      simp [hq1, hq2, E]
  intro i hi n
  have hle_tH : ((H - i : ℕ) : ℝ) * Δt ≤ tH := by
    rw [tH_sub_epochTime_eq hH hi]; linarith [epochTime_nonneg htH H i]
  have hexp_le : Real.exp (K₁ * ((H - i : ℕ) : ℝ) * Δt) ≤ Real.exp (K₁ * tH) := by
    rw [mul_assoc]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_tH hK₁_nn)
  calc |qBar (epochTime tH H i) n - qSta i n|
      ≤ E i := hmain i hi n
    _ = Real.exp (K₁ * ((H - i : ℕ) : ℝ) * Δt) * K₂ * (((H - i : ℕ) : ℝ) * Δt * Δt) := by
        simp only [E]; ring
    _ ≤ (Real.exp (K₁ * tH) * K₂) * ((tH - epochTime tH H i) * Δt) := by
        rw [tH_sub_epochTime_eq hH hi]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hexp_le hK₂_nn) le_rfl
          (mul_nonneg (sub_nonneg.mpr (epochTime_le_horizon htH hH hi)) hΔt)
          (mul_nonneg (Real.exp_pos _).le hK₂_nn)

/-- Uniform `O(tH / H)` error bound between `contCritPrice` and `critPrice` across all epochs
`i`, server allocations `n`, and task classes `kPlus`. -/
theorem exists_contCritPrice_sub_critPrice_bound (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ (H : ℕ), 0 < H → ∀ (i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ),
        |contCritPrice lam mu priceLaw tH (epochTime tH H i) n kPlus -
          critPrice lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H i n kPlus| ≤
          C_p * (tH / (H : ℝ)) := by
  let hmu : ∀ k, 0 ≤ mu k := fun k ↦ (hmu_pos k).le
  let htH : 0 ≤ tH := htH_pos.le
  obtain ⟨C_Q, hCQ_nn, hCQ⟩ := exists_contQRej_sub_staQRej_bound (Nserv := Nserv)
    lam hlam hlam_lip mu hmu_pos priceLaw hint htH_pos
  let M_div : ℝ := ∑ k : κ, (1 + mu k * tH) / mu k
  have hM_div_nn : 0 ≤ M_div := Finset.sum_nonneg fun k _ ↦
    div_nonneg (add_nonneg zero_le_one (mul_nonneg (hmu k) htH)) (hmu k)
  refine ⟨2 * C_Q * M_div, by positivity, fun H hH i n kPlus ↦ ?_⟩
  by_cases hi : i < H
  · cases kPlus with
    | none => simp only [contCritPrice_none, critPrice_none, sub_self, abs_zero]; positivity
    | some k =>
      have ht_lt : epochTime tH H i < tH := epochTime_lt_horizon htH_pos hi
      have hfin_pos : 0 < finProb mu tH k (epochTime tH H i) := finProb_pos hmu_pos ht_lt k
      rw [contCritPrice_some_of_lt lam mu priceLaw tH ht_lt n k,
        critPrice_some_of_lt lam hlam mu hmu priceLaw htH H hi n k, ← sub_div, abs_div,
        abs_of_pos hfin_pos]
      have h1 := hCQ H hH i hi.le n
      have h2 := hCQ H hH i hi.le (ServerAllocation.acceptAllocation n k)
      have hnum : |(contQRej lam mu priceLaw tH (epochTime tH H i) n -
            contQRej lam mu priceLaw tH (epochTime tH H i)
              (ServerAllocation.acceptAllocation n k)) -
          (staQRej lam hlam mu hmu priceLaw htH H i n -
            staQRej lam hlam mu hmu priceLaw htH H i
              (ServerAllocation.acceptAllocation n k))| ≤
          2 * C_Q * ((tH - epochTime tH H i) * (tH / (H : ℝ))) := by
        rw [show (contQRej lam mu priceLaw tH (epochTime tH H i) n -
              contQRej lam mu priceLaw tH (epochTime tH H i)
                (ServerAllocation.acceptAllocation n k)) -
            (staQRej lam hlam mu hmu priceLaw htH H i n -
              staQRej lam hlam mu hmu priceLaw htH H i
                (ServerAllocation.acceptAllocation n k)) =
            (contQRej lam mu priceLaw tH (epochTime tH H i) n -
              staQRej lam hlam mu hmu priceLaw htH H i n) -
            (contQRej lam mu priceLaw tH (epochTime tH H i)
                (ServerAllocation.acceptAllocation n k) -
              staQRej lam hlam mu hmu priceLaw htH H i
                (ServerAllocation.acceptAllocation n k)) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hdiv_bd : (tH - epochTime tH H i) / finProb mu tH k (epochTime tH H i) ≤
          (1 + mu k * tH) / mu k := by
        have hx : 0 < (tH - epochTime tH H i) * mu k := mul_pos (sub_pos.mpr ht_lt) (hmu_pos k)
        have hxM : (tH - epochTime tH H i) * mu k ≤ mu k * tH := by
          nlinarith [epochTime_nonneg htH H i, hmu k]
        have heq : (tH - epochTime tH H i) / finProb mu tH k (epochTime tH H i) =
            ((tH - epochTime tH H i) * mu k /
              (1 - Real.exp (-((tH - epochTime tH H i) * mu k)))) / mu k := by
          rw [finProb_def]; field_simp [(hmu_pos k).ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (div_one_sub_exp_neg_le hx hxM) (hmu k)
      have hk_le : (1 + mu k * tH) / mu k ≤ M_div :=
        Finset.single_le_sum (f := fun j ↦ (1 + mu j * tH) / mu j)
          (fun j _ ↦ div_nonneg (add_nonneg zero_le_one (mul_nonneg (hmu j) htH)) (hmu j))
          (Finset.mem_univ k)
      calc _ ≤ (2 * C_Q * ((tH - epochTime tH H i) * (tH / (H : ℝ)))) /
              finProb mu tH k (epochTime tH H i) := div_le_div_of_nonneg_right hnum hfin_pos.le
        _ = 2 * C_Q * ((tH - epochTime tH H i) / finProb mu tH k (epochTime tH H i)) *
              (tH / (H : ℝ)) := by ring
        _ ≤ 2 * C_Q * M_div * (tH / (H : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv_bd.trans hk_le)
              (by positivity)) (div_nonneg htH (Nat.cast_nonneg H))
  · have hi_ge : H ≤ i := not_lt.mp hi
    have ht_ge := tH_le_epochTime_of_le htH hH hi_ge
    rw [contCritPrice_of_le lam mu priceLaw tH ht_ge n kPlus,
      critPrice_of_le lam hlam mu hmu priceLaw htH H hi_ge n kPlus, sub_self, abs_zero]
    positivity

/-- Uniform `O(tH / H)` error bound between `contOptVal` and `staOptVal` across all states
`(n, kPlus, p)` and epochs `i`. -/
theorem exists_contOptVal_sub_staOptVal_bound (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH) :
    ∃ C_V : ℝ, 0 ≤ C_V ∧
      ∀ (H : ℕ), 0 < H →
        ∀ (i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ),
        |contOptVal lam mu priceLaw tH (epochTime tH H i) n kPlus p -
          staOptVal lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H i n kPlus p| ≤
          C_V * (tH / (H : ℝ)) := by
  let hmu : ∀ k, 0 ≤ mu k := fun k ↦ (hmu_pos k).le
  let htH : 0 ≤ tH := htH_pos.le
  obtain ⟨C_Q, hCQ_nn, hCQ⟩ := exists_contQRej_sub_staQRej_bound (Nserv := Nserv)
    lam hlam hlam_lip mu hmu_pos priceLaw hint htH_pos
  refine ⟨C_Q * tH, mul_nonneg hCQ_nn htH, fun H hH i n kPlus p ↦ ?_⟩
  have hΔt_nn : 0 ≤ tH / (H : ℝ) := div_nonneg htH (Nat.cast_nonneg H)
  by_cases hi : i < H
  · have ht_lt : epochTime tH H i < tH := epochTime_lt_horizon htH_pos hi
    have hq_bd : ∀ m : ServerAllocation κ Nserv,
        |contQRej lam mu priceLaw tH (epochTime tH H i) m -
          staQRej lam hlam mu hmu priceLaw htH H i m| ≤ C_Q * tH * (tH / (H : ℝ)) := fun m ↦
      (hCQ H hH i hi.le m).trans (by
        have hsub_le : tH - epochTime tH H i ≤ tH := sub_le_self tH (epochTime_nonneg htH H i)
        calc C_Q * ((tH - epochTime tH H i) * (tH / (H : ℝ)))
            ≤ C_Q * (tH * (tH / (H : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_le hΔt_nn) hCQ_nn
          _ = C_Q * tH * (tH / (H : ℝ)) := by ring)
    cases kPlus with
    | none =>
      rw [contOptVal_none lam mu priceLaw tH htH _ n p,
        staOptVal_none lam hlam mu hmu priceLaw htH H i n p]
      exact hq_bd n
    | some k =>
      rw [contOptVal_def, staOptVal_step lam hlam mu hmu priceLaw htH H hi,
        staBellmanIntegrand_some]
      simp only [ht_lt, ↓reduceIte]
      split_ifs
      · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hq_bd n) ?_)
        rw [show p * finProb mu tH k (epochTime tH H i) +
            contQRej lam mu priceLaw tH (epochTime tH H i)
              (ServerAllocation.acceptAllocation n k) -
          (p * finProb mu tH k (epochTime tH H i) +
            staQRej lam hlam mu hmu priceLaw htH H i
              (ServerAllocation.acceptAllocation n k)) =
          contQRej lam mu priceLaw tH (epochTime tH H i)
              (ServerAllocation.acceptAllocation n k) -
            staQRej lam hlam mu hmu priceLaw htH H i
              (ServerAllocation.acceptAllocation n k) by ring]
        exact hq_bd (ServerAllocation.acceptAllocation n k)
      · exact hq_bd n
  · have hi_ge : H ≤ i := not_lt.mp hi
    have ht_ge := tH_le_epochTime_of_le htH hH hi_ge
    rw [contOptVal_of_le lam mu priceLaw tH ht_ge n kPlus p,
      staOptVal_of_le lam hlam mu hmu priceLaw htH H hi_ge n kPlus p, sub_self, abs_zero]
    positivity

/-- Proposition 4 (, part 1): uniform `H → ∞` (`Δt → 0⁺`) convergence
of `staOptVal` to `contOptVal` at grid epochs `t_i = epochTime tH H (i H)`. -/
theorem tendsto_abs_contOptVal_sub_staOptVal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH)
    (i : ℕ → ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    Tendsto (fun H : ℕ ↦
        |contOptVal lam mu priceLaw tH (epochTime tH H (i H)) n kPlus p -
          staOptVal lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le
            H (i H) n kPlus p|)
      atTop (𝓝 0) := by
  obtain ⟨C_V, _, hCV⟩ := exists_contOptVal_sub_staOptVal_bound (Nserv := Nserv)
    lam hlam hlam_lip mu hmu_pos priceLaw hint htH_pos
  have hlim : Tendsto (fun H : ℕ ↦ C_V * (tH / (H : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul
        ((tendsto_const_nhds (x := tH)).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun H ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨1, fun H hH ↦ hCV H hH (i H) n kPlus p⟩)

/-- Proposition 4 (, part 2): uniform `H → ∞` (`Δt → 0⁺`) convergence
of `critPrice` to `contCritPrice` at grid epochs `t_i = epochTime tH H (i H)`. -/
theorem tendsto_abs_contCritPrice_sub_critPrice (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH)
    (i : ℕ → ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    Tendsto (fun H : ℕ ↦
        |contCritPrice lam mu priceLaw tH (epochTime tH H (i H)) n kPlus -
          critPrice lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le
            H (i H) n kPlus|)
      atTop (𝓝 0) := by
  obtain ⟨C_p, _, hCp⟩ := exists_contCritPrice_sub_critPrice_bound (Nserv := Nserv)
    lam hlam hlam_lip mu hmu_pos priceLaw hint htH_pos
  have hlim : Tendsto (fun H : ℕ ↦ C_p * (tH / (H : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul
        ((tendsto_const_nhds (x := tH)).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun H ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨1, fun H hH ↦ hCp H hH (i H) n kPlus⟩)

/-- Fixed-time value convergence along any grid sequence `epochTime tH H (i H) → t ∈ [0, tH]`. -/
theorem tendsto_staOptVal_of_tendsto_epochTime (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH)
    {t : ℝ} {i : ℕ → ℕ} (hi_lim : Tendsto (fun H ↦ epochTime tH H (i H)) atTop (𝓝 t))
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    Tendsto (fun H : ℕ ↦
        staOptVal lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H (i H) n kPlus p)
      atTop (𝓝 (contOptVal lam mu priceLaw tH t n kPlus p)) := by
  have hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH) := fun k ↦
    (hlam_lip k).choose_spec.continuous.continuousOn
  have hq_cont := continuous_contQRej (Nserv := Nserv) lam mu priceLaw hint htH_pos.le hlam_cont
  have hval_cont : Continuous (fun τ ↦ contOptVal lam mu priceLaw tH τ n kPlus p) := by
    have heq : (fun τ ↦ contOptVal lam mu priceLaw tH τ n kPlus p) = fun τ ↦
        match kPlus with
        | none => contQRej lam mu priceLaw tH (min τ tH) n
        | some k =>
          if ServerAllocation.totalBusy n < Nserv then
            max (contQRej lam mu priceLaw tH (min τ tH) n)
              (p * finProb mu tH k (min τ tH) +
                contQRej lam mu priceLaw tH (min τ tH) (ServerAllocation.acceptAllocation n k))
          else contQRej lam mu priceLaw tH (min τ tH) n := by
      ext τ; rw [contOptVal_def]
      by_cases hτ : τ < tH
      · cases kPlus <;> simp [hτ, min_eq_left hτ.le]
      · have hge := not_lt.mp hτ
        cases kPlus with
        | none => simp [hτ, min_eq_right hge, contQRej_terminal lam mu priceLaw htH_pos.le]
        | some k =>
          simp only [hτ, ↓reduceIte, min_eq_right hge,
            contQRej_terminal lam mu priceLaw htH_pos.le,
            finProb_terminal, mul_zero, add_zero, max_self, ite_self]
    rw [heq]
    have hmin : Continuous (fun τ : ℝ ↦ min τ tH) := continuous_id.min continuous_const
    cases kPlus with
    | none => exact ((continuous_apply n).comp hq_cont).comp hmin
    | some k =>
      split_ifs
      · have hfin : Continuous (fun τ ↦ finProb mu tH k (min τ tH)) := by
          simp_rw [finProb_def]; fun_prop
        exact (((continuous_apply n).comp hq_cont).comp hmin).max
          ((continuous_const.mul hfin).add
            (((continuous_apply (ServerAllocation.acceptAllocation n k)).comp hq_cont).comp hmin))
      · exact ((continuous_apply n).comp hq_cont).comp hmin
  have hdiff := tendsto_abs_contOptVal_sub_staOptVal (Nserv := Nserv)
    lam hlam hlam_lip mu hmu_pos priceLaw hint htH_pos i n kPlus p
  have hcont_t := hval_cont.continuousAt.tendsto.comp hi_lim
  have hsub0 : Tendsto (fun H ↦
      staOptVal lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H (i H) n kPlus p -
        contOptVal lam mu priceLaw tH (epochTime tH H (i H)) n kPlus p) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs, abs_sub_comm] using hdiff)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hsub0.add hcont_t

/-- Fixed-time critical-price convergence along any grid sequence
`epochTime tH H (i H) → t < tH`. -/
theorem tendsto_critPrice_of_tendsto_epochTime (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (hlam_lip : ∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k))
    (mu : κ → ℝ) (hmu_pos : ∀ k, 0 < mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH_pos : 0 < tH)
    {t : ℝ} (ht : t < tH) {i : ℕ → ℕ}
    (hi_lim : Tendsto (fun H ↦ epochTime tH H (i H)) atTop (𝓝 t))
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    Tendsto (fun H : ℕ ↦
        critPrice lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H (i H) n kPlus)
      atTop (𝓝 (contCritPrice lam mu priceLaw tH t n kPlus)) := by
  have hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH) := fun k ↦
    (hlam_lip k).choose_spec.continuous.continuousOn
  have hq_cont := continuous_contQRej (Nserv := Nserv) lam mu priceLaw hint htH_pos.le hlam_cont
  have hcp_cont : ContinuousAt (fun τ ↦ contCritPrice lam mu priceLaw tH τ n kPlus) t := by
    cases kPlus with
    | none => simp only [contCritPrice_none]; exact continuousAt_const
    | some k =>
      have haux : ContinuousAt (fun τ ↦
          (contQRej lam mu priceLaw tH τ n -
            contQRej lam mu priceLaw tH τ (ServerAllocation.acceptAllocation n k)) /
            finProb mu tH k τ) t := by
        have hq1 := ((continuous_apply n).comp hq_cont).continuousAt (x := t)
        have hq2 :=
          ((continuous_apply (ServerAllocation.acceptAllocation n k)).comp hq_cont).continuousAt
            (x := t)
        have hfin : ContinuousAt (fun τ ↦ finProb mu tH k τ) t := by
          simp_rw [finProb_def]; exact Continuous.continuousAt (by fun_prop)
        exact (hq1.sub hq2).div hfin (finProb_pos hmu_pos ht k).ne'
      refine haux.congr ?_
      filter_upwards [isOpen_Iio.mem_nhds ht] with τ (hτ : τ < tH)
      exact (contCritPrice_some_of_lt lam mu priceLaw tH hτ n k).symm
  have hdiff := tendsto_abs_contCritPrice_sub_critPrice (Nserv := Nserv)
    lam hlam hlam_lip mu hmu_pos priceLaw hint htH_pos i n kPlus
  have hcont_t := hcp_cont.tendsto.comp hi_lim
  have hsub0 : Tendsto (fun H ↦
      critPrice lam hlam mu (fun k ↦ (hmu_pos k).le) priceLaw htH_pos.le H (i H) n kPlus -
        contCritPrice lam mu priceLaw tH (epochTime tH H (i H)) n kPlus) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs, abs_sub_comm] using hdiff)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hsub0.add hcont_t

end Proposition4

/-! ### Case-1 counterexamples to `tex/proof_prop4.tex:56, 436` monotonicity claims -/

section Counterexamples

private abbrev cexLam : Unit → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * max (1 / 2 - t) 0
private abbrev cexMu : Unit → ℝ := fun _ ↦ 1
private abbrev cexPriceLaw : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1

private lemma unit_serverAllocation_cases (n : ServerAllocation Unit 1) :
    n = (0 : ServerAllocation Unit 1) ∨ n = ⟨fun _ ↦ 1, by simp⟩ := by
  have hle : n.counts () ≤ 1 := by simpa using n.sum_le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; ext ⟨⟩; exact h0
  · right; ext ⟨⟩; exact h1

private lemma unit_serverAllocation_sum (f : ServerAllocation Unit 1 → ℝ) :
    ∑ n : ServerAllocation Unit 1, f n = f 0 + f ⟨fun _ ↦ 1, by simp⟩ := by
  have hne : (0 : ServerAllocation Unit 1) ≠ ⟨fun _ ↦ 1, by simp⟩ := fun h ↦ by
    have := congrArg (fun x : ServerAllocation Unit 1 ↦ x.counts ()) h; simp at this
  have huniv : (Finset.univ : Finset (ServerAllocation Unit 1)) =
      {0, ⟨fun _ ↦ 1, by simp⟩} := by
    ext n; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact unit_serverAllocation_cases n
  rw [huniv, Finset.sum_pair hne]

private lemma cexLam_nonneg (_ : Unit) (t : ℝ) : 0 ≤ cexLam () t := by
  simp only [cexLam]; positivity

private lemma cexLam_lipschitz : ∃ C : ℝ≥0, LipschitzWith C (cexLam ()) := by
  refine ⟨(⟨1 / 2, by positivity⟩ : ℝ≥0), LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
  dsimp only [cexLam]
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmax : |max (1 / 2 - t₁) 0 - max (1 / 2 - t₂) 0| ≤ |t₁ - t₂| := by
    have hre : (1 / 2 - t₁) - (1 / 2 - t₂) = t₂ - t₁ := by ring
    rw [abs_le]; constructor <;>
      · simp only [max_def]; split_ifs <;>
          linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂), hre]
  exact mul_le_mul_of_nonneg_left hmax (by norm_num)

private lemma cexContQRej_zero_ge_half {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1)
    (n : ServerAllocation Unit 1) : contQRej cexLam cexMu cexPriceLaw 1 t n = 0 := by
  have hint : ∀ k : Unit, Integrable id (cexPriceLaw k) := fun _ ↦ integrable_dirac (by simp)
  have hlam_cont : ∀ k : Unit, ContinuousOn (cexLam k) (Set.Icc 0 1) := fun _ ↦
    cexLam_lipschitz.choose_spec.continuous.continuousOn
  have hduh := contQRej_duhamel (Nserv := 1) cexLam cexMu (fun _ ↦ zero_le_one) cexPriceLaw hint
    zero_le_one hlam_cont (by linarith [ht.1] : (0 : ℝ) ≤ t) ht.2 le_rfl n
  have hterm : ∑ n' : ServerAllocation Unit 1,
      (departurePMF cexMu (fun _ ↦ zero_le_one) (sub_nonneg.mpr ht.2) n n').toReal *
        contQRej cexLam cexMu cexPriceLaw 1 1 n' = 0 :=
    Finset.sum_eq_zero fun n' _ ↦ by
      rw [contQRej_terminal cexLam cexMu cexPriceLaw zero_le_one n', mul_zero]
  have hint0 : ∫ τ in t..1, ∑ n' : ServerAllocation Unit 1,
      (∏ k : Unit, serverFinProb cexMu (τ - t) k (n.counts k) (n'.counts k)) *
        contArrivalDrift cexLam cexMu cexPriceLaw 1 τ
          (contQRej cexLam cexMu cexPriceLaw 1 τ) n' = 0 := by
    have hcongr : intervalIntegral (fun τ ↦ ∑ n' : ServerAllocation Unit 1,
        (∏ k : Unit, serverFinProb cexMu (τ - t) k (n.counts k) (n'.counts k)) *
          contArrivalDrift cexLam cexMu cexPriceLaw 1 τ
            (contQRej cexLam cexMu cexPriceLaw 1 τ) n') t 1 volume =
        ∫ _τ in t..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ Finset.sum_eq_zero fun n' _ ↦ ?_
      rw [Set.uIcc_of_le ht.2] at hτ
      have hlam0 : cexLam () τ = 0 := by
        simp only [cexLam, max_eq_right (sub_nonpos.mpr (ht.1.trans hτ.1)), mul_zero]
      simp only [contArrivalDrift_apply, Fintype.sum_unique, hlam0, zero_mul, ite_self, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  linarith [hduh, hterm, hint0]

private lemma cexContQRej_antitone {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    contQRej cexLam cexMu cexPriceLaw 1 t (⟨fun _ ↦ 1, by simp⟩ : ServerAllocation Unit 1) ≤
      contQRej cexLam cexMu cexPriceLaw 1 t (0 : ServerAllocation Unit 1) := by
  let n₀ : ServerAllocation Unit 1 := 0
  let n₁ : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
  have hint : ∀ k : Unit, Integrable id (cexPriceLaw k) := fun _ ↦ integrable_dirac (by simp)
  have hlam_cont : ∀ k : Unit, ContinuousOn (cexLam k) (Set.Icc 0 1) := fun _ ↦
    cexLam_lipschitz.choose_spec.continuous.continuousOn
  have hq_cont := continuous_contQRej (Nserv := 1) cexLam cexMu cexPriceLaw hint zero_le_one
    hlam_cont
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-s) *
    (contQRej cexLam cexMu cexPriceLaw 1 s n₀ - contQRej cexLam cexMu cexPriceLaw 1 s n₁)
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (-s) *
    (-contArrivalDrift cexLam cexMu cexPriceLaw 1 s (contQRej cexLam cexMu cexPriceLaw 1 s) n₀)
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Set.Icc 0 1) s := fun s hs ↦ by
    have hq_der := contQRej_hasDerivWithinAt_Icc (Nserv := 1) cexLam cexMu cexPriceLaw hint
      zero_le_one hlam_cont hs
    have hq0 := (hasDerivWithinAt_pi.mp hq_der) n₀
    have hq1 := (hasDerivWithinAt_pi.mp hq_der) n₁
    have h0_eq : contHJBDrift cexLam cexMu cexPriceLaw 1 s
        (contQRej cexLam cexMu cexPriceLaw 1 s) n₀ =
        contArrivalDrift cexLam cexMu cexPriceLaw 1 s
          (contQRej cexLam cexMu cexPriceLaw 1 s) n₀ := by
      simp [contHJBDrift_apply, n₀]
    have hrem : contRemoveOne n₁ () = n₀ := by ext ⟨⟩; simp [contRemoveOne_counts, n₀, n₁]
    have hfull : ¬ ServerAllocation.totalBusy n₁ < 1 := by
      simp [n₁, ServerAllocation.totalBusy_def]
    have h1_eq : contHJBDrift cexLam cexMu cexPriceLaw 1 s
        (contQRej cexLam cexMu cexPriceLaw 1 s) n₁ =
        contQRej cexLam cexMu cexPriceLaw 1 s n₀ - contQRej cexLam cexMu cexPriceLaw 1 s n₁ := by
      simp [contHJBDrift_apply, contArrivalDrift_apply, hrem, hfull, cexMu, n₁]
    have hexp : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) (Set.Icc 0 1) s :=
      (hasDerivAt_id' s).neg.exp.hasDerivWithinAt.congr_deriv (by simp)
    refine (hexp.fun_mul (hq0.fun_sub hq1)).congr_deriv ?_
    simp only [Pi.neg_apply, h0_eq, h1_eq, φ']; ring
  have hanti : AntitoneOn φ (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun s _ ↦ ((hasDerivAt_id' s).neg.exp.continuousAt.mul
        (((continuous_apply n₀).comp hq_cont).continuousAt.sub
          ((continuous_apply n₁).comp hq_cont).continuousAt)).continuousWithinAt)
      (fun s hs ↦ (hder s (interior_subset hs)).mono interior_subset)
      (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (neg_nonpos.mpr (contArrivalDrift_nonneg cexLam_nonneg cexMu cexPriceLaw 1 s _ n₀)))
  have h1 := hanti ht ⟨zero_le_one, le_rfl⟩ ht.2
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [hφ1] at h1
  have hsub_nn := nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
  linarith

private lemma cexContQRej_third_le :
    contQRej cexLam cexMu cexPriceLaw 1 (1 / 3) (0 : ServerAllocation Unit 1) ≤ 1 / 216 := by
  let n₀ : ServerAllocation Unit 1 := 0
  let n₁ : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
  have hint : ∀ k : Unit, Integrable id (cexPriceLaw k) := fun _ ↦ integrable_dirac (by simp)
  have hlam_cont : ∀ k : Unit, ContinuousOn (cexLam k) (Set.Icc 0 1) := fun _ ↦
    cexLam_lipschitz.choose_spec.continuous.continuousOn
  have hduh := contQRej_duhamel (Nserv := 1) cexLam cexMu (fun _ ↦ zero_le_one) cexPriceLaw hint
    zero_le_one hlam_cont (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) n₀
  have hterm : ∑ n' : ServerAllocation Unit 1,
      (departurePMF cexMu (fun _ ↦ zero_le_one) (by norm_num : (0 : ℝ) ≤ 1 / 2 - 1 / 3)
        n₀ n').toReal * contQRej cexLam cexMu cexPriceLaw 1 (1 / 2) n' = 0 :=
    Finset.sum_eq_zero fun n' _ ↦ by
      rw [cexContQRej_zero_ge_half (by constructor <;> norm_num) n', mul_zero]
  have hcont_lhs := intervalIntegrable_duhamel_arrival (Nserv := 1) cexLam cexMu cexPriceLaw hint
    zero_le_one hlam_cont (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) n₀
  have hpt : ∀ τ ∈ Set.Icc (1 / 3 : ℝ) (1 / 2),
      ∑ n' : ServerAllocation Unit 1,
        (∏ k : Unit, serverFinProb cexMu (τ - 1 / 3) k (n₀.counts k) (n'.counts k)) *
          contArrivalDrift cexLam cexMu cexPriceLaw 1 τ
            (contQRej cexLam cexMu cexPriceLaw 1 τ) n' ≤ (1 / 3 : ℝ) * (1 / 2 - τ) := by
    intro τ hτ
    rw [unit_serverAllocation_sum]
    have hp0 : ∏ k : Unit, serverFinProb cexMu (τ - 1 / 3) k (n₀.counts k) (n₀.counts k) = 1 := by
      simp [n₀, serverFinProb_def]
    have hp1 : ∏ k : Unit, serverFinProb cexMu (τ - 1 / 3) k (n₀.counts k) (n₁.counts k) = 0 := by
      simp [n₀, n₁, serverFinProb_def]
    rw [hp0, hp1, one_mul, zero_mul, add_zero]
    have hbusy : ServerAllocation.totalBusy n₀ < 1 := by simp [n₀]
    have hacc : ServerAllocation.acceptAllocation n₀ () = n₁ := by ext ⟨⟩; simp [n₀, n₁]
    rw [contArrivalDrift_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hbusy h), Fintype.sum_unique,
      hacc]
    have hanti := cexContQRej_antitone (t := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hlam_eq : cexLam () τ = (1 / 2 : ℝ) * (1 / 2 - τ) := by
      dsimp only [cexLam]; rw [max_eq_left (sub_nonneg.mpr hτ.2)]
    have hbon_le : contArrivalBonus cexMu cexPriceLaw 1 () τ
        (contQRej cexLam cexMu cexPriceLaw 1 τ n₁)
        (contQRej cexLam cexMu cexPriceLaw 1 τ n₀) ≤ 2 / 3 := by
      rw [contArrivalBonus_apply, cexPriceLaw, integral_dirac' (f := fun p : ℝ ↦
          max (p * finProb cexMu 1 () τ + contQRej cexLam cexMu cexPriceLaw 1 τ n₁ -
            contQRej cexLam cexMu cexPriceLaw 1 τ n₀) 0) 1
          (by fun_prop : Continuous fun p : ℝ ↦ _).stronglyMeasurable, one_mul]
      have hfin_le : finProb cexMu 1 () τ ≤ 2 / 3 := by
        rw [finProb_def, cexMu]
        have h1 := one_sub_exp_neg_le ((1 - τ) * 1)
        simp only [neg_mul] at h1 ⊢
        linarith [hτ.1]
      exact max_le (by linarith) (by positivity)
    rw [hlam_eq]
    calc (1 / 2 : ℝ) * (1 / 2 - τ) * contArrivalBonus cexMu cexPriceLaw 1 () τ _ _
        ≤ (1 / 2 : ℝ) * (1 / 2 - τ) * (2 / 3) :=
          mul_le_mul_of_nonneg_left hbon_le (by linarith [hτ.2])
      _ = (1 / 3 : ℝ) * (1 / 2 - τ) := by ring
  have hrhs_int : IntervalIntegrable (fun τ : ℝ ↦ (1 / 3 : ℝ) * (1 / 2 - τ)) volume
      (1 / 3) (1 / 2) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hint_bd := intervalIntegral.integral_mono_on (by norm_num) hcont_lhs hrhs_int hpt
  have hint_val : ∫ τ in (1 / 3 : ℝ)..(1 / 2), (1 / 3 : ℝ) * (1 / 2 - τ) = 1 / 216 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun x ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  linarith [hduh, hterm, hint_bd, hint_val]

private lemma cexStaQRej_diff_gt (hlam : ∀ k s, 0 ≤ cexLam k s) :
    let n₀ : ServerAllocation Unit 1 := 0
    let n₁ : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
    (1 / 216 : ℝ) <
      staQRej (Nserv := 1) cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one
        3 1 n₀ -
      staQRej (Nserv := 1) cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one
        3 1 n₁ := by
  intro n₀ n₁
  have hint : ∀ k : Unit, Integrable id (cexPriceLaw k) := fun _ ↦ integrable_dirac (by simp)
  have hq2 : ∀ n' : ServerAllocation Unit 1,
      staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 2 n' = 0 :=
    fun n' ↦ by
      rw [staQRej_eq_meanShortage cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw hint
        zero_le_one zero_lt_one (fun _ ↦ zero_lt_one) 3 (by omega : 2 < 3) n']
      have ht3 : epochTime 1 3 (2 + 1) = 1 := by simp [epochTime_def]
      refine Finset.sum_eq_zero fun n'' _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun kP _ ↦
        mul_eq_zero_of_right _ ?_)
      cases kP <;> simp [show (2 : ℕ) + 1 = 3 from rfl, staQRej_terminal, ht3, finProb_terminal]
  have hms1 : meanShortage (cexPriceLaw ()) 0 = 1 := by
    rw [meanShortage_eq_callPriceMeasure (hint ()), cexPriceLaw, callPriceMeasure_apply,
      integral_dirac' (f := callPayoff 0) (1 : ℝ)
        (lipschitzWith_one_callPayoff_right 0).continuous.stronglyMeasurable, callPayoff_apply]
    norm_num
  have ht1 : epochTime 1 3 1 = 1 / 3 := by simp [epochTime_def]
  have ht2 : epochTime 1 3 2 = 2 / 3 := by simp only [epochTime_def, Nat.cast_ofNat]; ring
  have harr : arrivalClassProb cexLam (1 / 3) (1 / 3) () = 1 - Real.exp (-1 / 36) := by
    rw [arrivalClassProb_def]
    have hlam_val : cexLam () (1 / 3) = 1 / 12 := by simp only [cexLam, one_div]; norm_num
    simp only [Fintype.sum_unique, hlam_val, noArrivalProb_def]; norm_num
  have hfin2 : finProb cexMu 1 () (2 / 3) = 1 - Real.exp (-1 / 3) := by
    rw [finProb_def]; simp only [cexMu]; norm_num
  have hq_eq (n : ServerAllocation Unit 1) :
      staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 1 n =
        (∏ k : Unit, serverFinProb cexMu (1 / 3) k (n.counts k) (n₀.counts k)) *
          ((1 - Real.exp (-1 / 36)) * (1 - Real.exp (-1 / 3))) := by
    rw [staQRej_step_arrivalBonus cexLam hlam cexMu (fun _ ↦ zero_lt_one) cexPriceLaw hint
      zero_lt_one 3 (by omega : 1 < 3) n]
    have h1 : ∑ n' : ServerAllocation Unit 1,
        (departurePMF cexMu (fun _ ↦ zero_le_one) (by norm_num : (0 : ℝ) ≤ 1 / 3) n n').toReal *
          staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 2 n' = 0 :=
      Finset.sum_eq_zero fun n' _ ↦ by rw [hq2 n', mul_zero]
    rw [h1, zero_add, unit_serverAllocation_sum]
    have hfull : ¬ ServerAllocation.totalBusy n₁ < 1 := by
      simp [n₁, ServerAllocation.totalBusy_def]
    have hbusy0 : ServerAllocation.totalBusy n₀ < 1 := by simp [n₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfull), mul_zero, add_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hbusy0 h), Fintype.sum_unique, departurePMF_toReal]
    simp only [show (1 : ℝ) / (3 : ℕ) = 1 / 3 by norm_num, ht1, ht2, harr]
    have hbon : contArrivalBonus cexMu cexPriceLaw 1 () (2 / 3)
        (staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 2
          (ServerAllocation.acceptAllocation n₀ ()))
        (staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 2 n₀) =
        1 - Real.exp (-1 / 3) := by
      rw [contArrivalBonus_eq_finProb_mul_meanShortage (fun _ ↦ zero_lt_one) cexPriceLaw hint
        (by norm_num : (2 / 3 : ℝ) < 1) (), hq2, hq2, sub_self, zero_div, hms1, mul_one, hfin2]
    rw [hbon]
  have hq10 : staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 1 n₀ =
      (1 - Real.exp (-1 / 36)) * (1 - Real.exp (-1 / 3)) := by
    rw [hq_eq n₀]; simp [n₀, serverFinProb_def]
  have hq11 : staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 1 n₁ =
      (1 - Real.exp (-1 / 3)) * ((1 - Real.exp (-1 / 36)) * (1 - Real.exp (-1 / 3))) := by
    rw [hq_eq n₁]; simp [n₀, n₁, serverFinProb_def, cexMu, neg_div, one_div]
  have hdiff_eq :
      staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 1 n₀ -
        staQRej cexLam hlam cexMu (fun _ ↦ zero_le_one) cexPriceLaw zero_le_one 3 1 n₁ =
      Real.exp (-1 / 3) * (1 - Real.exp (-1 / 36)) * (1 - Real.exp (-1 / 3)) := by
    rw [hq10, hq11]; ring
  have he1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
    have h := one_sub_le_exp_neg (1 / 3 : ℝ)
    rw [show -(1 / 3 : ℝ) = -1 / 3 by ring] at h
    linarith
  have he2 : (5 / 18 : ℝ) ≤ 1 - Real.exp (-1 / 3) := by
    have h := exp_neg_le_one_sub_add_half_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)
    linarith [show (-1 / 3 : ℝ) = -(1 / 3) by ring]
  have he3 : (71 / 2592 : ℝ) ≤ 1 - Real.exp (-1 / 36) := by
    have h := exp_neg_le_one_sub_add_half_sq (by norm_num : (0 : ℝ) ≤ 1 / 36)
    linarith [show (-1 / 36 : ℝ) = -(1 / 36) by ring]
  rw [hdiff_eq]
  have hprod_lb := mul_le_mul (mul_le_mul he1 he3 (by norm_num) (by positivity)) he2
    (by norm_num) (by positivity)
  linarith

/-- Explicit Problem 1 counterexample refuting the claim `\overline{Q}_{\pi^*} \ge Q_{\pi^*}` in
`tex/proof_prop4.tex:56` (`Nserv = 1`, `tH = 1`, `H = 3`, `i = 1`, decreasing Lipschitz arrival
rate `\Lambda(t) = \frac{1}{2} \max(1/2 - t, 0)`). -/
theorem proof_prop4_qRej_le_counterexample :
    let lam : Unit → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * max (1 / 2 - t) 0
    let mu : Unit → ℝ := fun _ ↦ 1
    let priceLaw : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    let n₀ : ServerAllocation Unit 1 := 0
    (0 : ℕ) < 1 ∧ (0 : ℕ) < 3 ∧ (1 : ℕ) < 3 ∧ (0 : ℝ) < 1 ∧ (∀ k, 0 < mu k) ∧
      (∀ k s, 0 ≤ lam k s) ∧ (∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k)) ∧
      (∀ k, IsProbabilityMeasure (priceLaw k)) ∧ (∀ k, Integrable id (priceLaw k)) ∧
      (∀ k, priceLaw k (Set.Iio 0) = 0) ∧
      contQRej lam mu priceLaw 1 (epochTime 1 3 1) n₀ <
        staQRej lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one)
          priceLaw zero_le_one 3 1 n₀ := by
  intro lam mu priceLaw n₀
  let n₁ : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
  have hq1_nn : 0 ≤ staQRej lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one)
      priceLaw zero_le_one 3 1 n₁ :=
    staQRej_nonneg lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one) priceLaw
      (fun _ ↦ by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [Set.indicator])
      zero_le_one 3 1 n₁
  have ht1 : epochTime 1 3 1 = 1 / 3 := by simp [epochTime_def]
  have hlt : contQRej lam mu priceLaw 1 (epochTime 1 3 1) n₀ <
      staQRej lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one)
        priceLaw zero_le_one 3 1 n₀ := by
    rw [ht1]
    linarith [cexContQRej_third_le, cexStaQRej_diff_gt cexLam_nonneg, hq1_nn]
  refine ⟨Nat.zero_lt_one, by omega, by omega, zero_lt_one, fun _ ↦ zero_lt_one, cexLam_nonneg,
    fun _ ↦ cexLam_lipschitz, fun _ ↦ inferInstance, fun _ ↦ integrable_dirac (by simp),
    fun _ ↦ by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [Set.indicator], hlt⟩

/-- Explicit Problem 1 counterexample refuting the claim `p^*_{cr} \le \overline{p}^*_{cr}` in
`tex/proof_prop4.tex:436` (`Nserv = 1`, `tH = 1`, `H = 3`, `i = 1`). -/
theorem proof_prop4_pcrit_le_counterexample :
    let lam : Unit → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * max (1 / 2 - t) 0
    let mu : Unit → ℝ := fun _ ↦ 1
    let priceLaw : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    let n₀ : ServerAllocation Unit 1 := 0
    (0 : ℕ) < 1 ∧ (0 : ℕ) < 3 ∧ (1 : ℕ) < 3 ∧ (0 : ℝ) < 1 ∧ (∀ k, 0 < mu k) ∧
      (∀ k s, 0 ≤ lam k s) ∧ (∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (lam k)) ∧
      (∀ k, IsProbabilityMeasure (priceLaw k)) ∧ (∀ k, Integrable id (priceLaw k)) ∧
      (∀ k, priceLaw k (Set.Iio 0) = 0) ∧
      contCritPrice lam mu priceLaw 1 (epochTime 1 3 1) n₀ (some ()) <
        critPrice lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one)
          priceLaw zero_le_one 3 1 n₀ (some ()) := by
  intro lam mu priceLaw n₀
  let n₁ : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
  have ht1 : epochTime 1 3 1 = 1 / 3 := by simp [epochTime_def]
  have ht1_lt : epochTime 1 3 1 < 1 := epochTime_lt_horizon zero_lt_one (by omega : 1 < 3)
  have hfin : 0 < finProb mu 1 () (epochTime 1 3 1) :=
    finProb_pos (fun _ ↦ zero_lt_one) ht1_lt ()
  have hacc : ServerAllocation.acceptAllocation n₀ () = n₁ := by ext ⟨⟩; simp [n₀, n₁]
  have hq1_nn : 0 ≤ contQRej lam mu priceLaw 1 (1 / 3) n₁ :=
    contQRej_nonneg lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one) priceLaw
      (fun _ ↦ integrable_dirac (by simp)) zero_le_one
      (fun _ ↦ cexLam_lipschitz.choose_spec.continuous.continuousOn)
      (by constructor <;> norm_num) n₁
  have hnum : contQRej lam mu priceLaw 1 (1 / 3) n₀ - contQRej lam mu priceLaw 1 (1 / 3) n₁ <
      staQRej lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one) priceLaw zero_le_one
          3 1 n₀ -
        staQRej lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one) priceLaw zero_le_one
          3 1 n₁ := by
    linarith [cexContQRej_third_le, cexStaQRej_diff_gt cexLam_nonneg, hq1_nn]
  have hlt : contCritPrice lam mu priceLaw 1 (epochTime 1 3 1) n₀ (some ()) <
      critPrice lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one)
        priceLaw zero_le_one 3 1 n₀ (some ()) := by
    rw [contCritPrice_some_of_lt lam mu priceLaw 1 ht1_lt n₀ (),
      critPrice_some_of_lt lam (fun _ _ ↦ by positivity) mu (fun _ ↦ zero_le_one)
        priceLaw zero_le_one 3 (by omega : 1 < 3) n₀ (), hacc, ht1]
    exact div_lt_div_of_pos_right
      (by simpa only [ht1] using hnum) (by simpa only [ht1] using hfin)
  refine ⟨Nat.zero_lt_one, by omega, by omega, zero_lt_one, fun _ ↦ zero_lt_one, cexLam_nonneg,
    fun _ ↦ cexLam_lipschitz, fun _ ↦ inferInstance, fun _ ↦ integrable_dirac (by simp),
    fun _ ↦ by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [Set.indicator], hlt⟩

end Counterexamples

end Papers.arxiv_2203_08019

end
