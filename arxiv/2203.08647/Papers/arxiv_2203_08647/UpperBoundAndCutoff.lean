module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08647.CouplingAndPath
public import Papers.arxiv_2203_08647.DiscreteNormalTV
public import Papers.arxiv_2203_08647.LowerBound

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper Bound, Main Theorem, and Mixing Cutoff for the Bernoulli–Laplace Model

Formalizes Section 5.3 (`Theorem 5.6`, `lines 1098–1143`) and `Theorem 1.1`
(, , , `lines 146–219`) of
`mixing_penultimate.tex` (`arXiv:2203.08647`):

* `blTvDist_le_of_ge_cutoff_add_window`, `blMixingTime_le_cutoff_add_window` (`Theorem 5.6`):
  composition of the three coupled-chain hitting stages ($\tau_1, \tau_3, \tau_4$) via Markov
  decompositions and one-step total variation contraction (`exists_blStep_tvDist_le`,
  ) to prove $d^{(n)}(t) \le \varepsilon$ for $t \ge t_n + 3 s_n + 1$, hence
  $t_{\mathrm{mix}}^{(n)}(\varepsilon) \le t_n + 3 s_n + 1$.
* `blMixingTime_bounds` (`Theorem 1.1`, , ):
  $t_n - c(\varepsilon) \le t_{\mathrm{mix}}^{(n)}(\varepsilon) \le t_n + 3 s_n + 1$.
* `hasCutoff_blTvDist`, `tendsto_blMixingTime_div_cutoffTime`,
  `tendsto_blMixingTime_div_one_sub`, `blWindowScale_isCutoffWindow`:
  cutoff at $t_n$ with cutoff window $s_n$.

## Source correspondence

`mixing_penultimate.tex` (`arXiv:2203.08647`):
* Section 1.1–1.2 (, , , `lines 146–219`).
* Section 5.3 (`Theorem 5.6`, `lines 1098–1143`).

## Formalization Notes

See `Papers/arxiv_2203_08647/Errata.lean` and `README.md#formalization-notes` for two minor
typographical discrepancies in auxiliary lemmas (`Lemma 3.2` and `Lemma 5.3`). None affect
`Theorem 5.6` or `Theorem 1.1`. Notice also that $s_n = \lambda^{-1} \log \log n$ satisfies
$s_n \le 0$ for $n \le 2$ (as $\log 2 < 1$), so `blWindowScale_isCutoffWindow` states the window
inequality for $n \ge N(\varepsilon)$ matching `Theorem 1.1`.
-/

public section

open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2203_08647

/-! ### 1. Finite-Horizon Contraction and Hitting-Time Composition -/

private lemma tvDistVec_mul_le {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} {Q : Matrix (S × S) (S × S) ℝ} (hQ : IsStochasticMatrix Q)
    (hfst : ∀ z : S × S, ∀ x : S, ∑ y : S, Q z (x, y) = P z.1 x)
    (hsnd : ∀ z : S × S, ∀ y : S, ∑ x : S, Q z (x, y) = P z.2 y)
    (R : Matrix S S ℝ) (x₀ y₀ : S) :
    tvDistVec ((P * R) x₀) ((P * R) y₀) ≤
      ∑ z : S × S, Q (x₀, y₀) z * tvDistVec (R z.1) (R z.2) := by
  classical
  have h1 (w : S) : (P * R) x₀ w - (P * R) y₀ w =
      ∑ z : S × S, Q (x₀, y₀) z * (R z.1 w - R z.2 w) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∑ a : S, P x₀ a * R a w = ∑ z : S × S, Q (x₀, y₀) z * R z.1 w := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, hfst (x₀, y₀) a]
    have hR : ∑ b : S, P y₀ b * R b w = ∑ z : S × S, Q (x₀, y₀) z * R z.2 w := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, hsnd (x₀, y₀) b]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [tvDistVec_apply]
  have hsum : ∑ w : S, |(P * R) x₀ w - (P * R) y₀ w| ≤
      ∑ z : S × S, Q (x₀, y₀) z * ∑ w : S, |R z.1 w - R z.2 w| := by
    calc ∑ w : S, |(P * R) x₀ w - (P * R) y₀ w|
        = ∑ w : S, |∑ z : S × S, Q (x₀, y₀) z * (R z.1 w - R z.2 w)| :=
          Finset.sum_congr rfl fun w _ ↦ congrArg abs (h1 w)
      _ ≤ ∑ w : S, ∑ z : S × S, |Q (x₀, y₀) z * (R z.1 w - R z.2 w)| :=
          Finset.sum_le_sum fun w _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : S × S, ∑ w : S, Q (x₀, y₀) z * |R z.1 w - R z.2 w| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hQ.nonneg (x₀, y₀) z)]
      _ = ∑ z : S × S, Q (x₀, y₀) z * ∑ w : S, |R z.1 w - R z.2 w| :=
          Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  calc (1 / 2 : ℝ) * ∑ w : S, |(P * R) x₀ w - (P * R) y₀ w|
      ≤ (1 / 2 : ℝ) * ∑ z : S × S, Q (x₀, y₀) z * ∑ w : S, |R z.1 w - R z.2 w| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ z : S × S, Q (x₀, y₀) z * tvDistVec (R z.1) (R z.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [tvDistVec_apply]; ring

private noncomputable def blNoHitProb {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) (a : α) (T : ℕ) (G : α → Prop) [DecidablePred G] : ℝ :=
  ∑ ω : Fin (T + 1) → α, if ∀ t : Fin (T + 1), ¬ G (ω t) then blPathWeight Q a T ω else 0

private lemma blNoHitProb_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) (a : α) (T : ℕ)
    (G : α → Prop) [DecidablePred G] : 0 ≤ blNoHitProb Q a T G :=
  Finset.sum_nonneg fun ω _ ↦ by
    split_ifs; exacts [(isProbDist_blPathWeight hQ a T).nonneg ω, le_rfl]

private lemma blNoHitProb_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) (a : α) (T : ℕ)
    (G : α → Prop) [DecidablePred G] : blNoHitProb Q a T G ≤ 1 := by
  calc blNoHitProb Q a T G
      ≤ ∑ ω : Fin (T + 1) → α, blPathWeight Q a T ω :=
        Finset.sum_le_sum fun ω _ ↦ by
          split_ifs; exacts [le_rfl, (isProbDist_blPathWeight hQ a T).nonneg ω]
    _ = 1 := (isProbDist_blPathWeight hQ a T).sum_eq_one

private lemma blNoHitProb_zero_eq {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) (a : α) (G : α → Prop) [DecidablePred G] :
    blNoHitProb Q a 0 G = if G a then 0 else 1 := by
  dsimp only [blNoHitProb]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _
    (fun b ↦ if ¬ G b then (if b = a then (1 : ℝ) else 0) else 0)
    (fun ω ↦ by
      have huniq : (∀ t : Fin 1, ¬ G (ω t)) ↔ ¬ G (ω 0) :=
        ⟨fun h ↦ h 0, fun h t ↦ by rw [Subsingleton.elim t 0]; exact h⟩
      simp [blPathWeight_def, Equiv.funUnique, huniq])]
  rw [Finset.sum_eq_single a]
  · by_cases ha : G a <;> simp [ha]
  · intro b _ hba; simp [hba]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

private lemma blNoHitProb_eq_blPathMeasure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) (a : α) (T : ℕ)
    (G : α → Prop) [DecidablePred G] :
    blPathMeasure hQ a T {ω | T < blFirstHit T (fun t ω ↦ G (ω t)) ω} =
      ENNReal.ofReal (blNoHitProb Q a T G) := by
  have heq_set : {ω : Fin (T + 1) → α | T < blFirstHit T (fun t ω ↦ G (ω t)) ω} =
      {ω : Fin (T + 1) → α | ∀ t : Fin (T + 1), ¬ G (ω t)} := by
    ext ω; exact lt_blFirstHit_iff T (fun t ω ↦ G (ω t)) ω
  rw [heq_set, blPathMeasure_apply_eq]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun ω _ ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> ring

private lemma sum_blPathWeight_cons {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) (a : α) (T : ℕ) (f : (Fin (T + 2) → α) → ℝ) :
    ∑ ω : Fin (T + 2) → α, blPathWeight Q a (T + 1) ω * f ω =
      ∑ z : α, Q a z * ∑ ω' : Fin (T + 1) → α, blPathWeight Q z T ω' * f (Fin.cons a ω') := by
  let e := Fin.consEquiv (fun _ : Fin (T + 2) ↦ α)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hcons (z₀ : α) (ω' : Fin (T + 1) → α) :
      blPathWeight Q a (T + 1) (Fin.cons z₀ ω') =
        (if z₀ = a then 1 else 0) * (Q z₀ (ω' 0) * ∏ j : Fin T, Q (ω' j.castSucc) (ω' j.succ)) := by
    rw [blPathWeight_def, Fin.cons_zero, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
  simp only [e, Fin.consEquiv_apply, hcons]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul]
    calc ∑ ω' : Fin (T + 1) → α,
          (Q a (ω' 0) * ∏ j : Fin T, Q (ω' j.castSucc) (ω' j.succ)) * f (Fin.cons a ω')
        = ∑ ω' : Fin (T + 1) → α,
            (∑ z : α, Q a z * ((if ω' 0 = z then 1 else 0) *
              ∏ j : Fin T, Q (ω' j.castSucc) (ω' j.succ))) * f (Fin.cons a ω') := by
          refine Finset.sum_congr rfl fun ω' _ ↦ congrArg (· * f (Fin.cons a ω')) ?_
          rw [Finset.sum_eq_single (ω' 0)]
          · simp
          · intro z _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ (ω' 0)) hmem
      _ = ∑ z : α, Q a z * ∑ ω' : Fin (T + 1) → α,
            blPathWeight Q z T ω' * f (Fin.cons a ω') := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ ↦ ?_
          rw [blPathWeight_def, mul_assoc]
  · intro z₀ _ hne
    exact Finset.sum_eq_zero fun ω' _ ↦ by simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

private lemma blNoHitProb_succ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) {a : α} (T : ℕ) {G : α → Prop} [DecidablePred G] (ha : G a) :
    blNoHitProb Q a (T + 1) G = 0 := by
  dsimp only [blNoHitProb]
  have hrew : ∑ ω : Fin (T + 2) → α,
      (if ∀ t : Fin (T + 2), ¬ G (ω t) then blPathWeight Q a (T + 1) ω else 0) =
      ∑ ω : Fin (T + 2) → α,
        blPathWeight Q a (T + 1) ω * (if ∀ t : Fin (T + 2), ¬ G (ω t) then 1 else 0) :=
    Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  rw [hrew, sum_blPathWeight_cons]
  refine Finset.sum_eq_zero fun z _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω' _ ↦ ?_)
  have hnot : ¬ (∀ t : Fin (T + 2), ¬ G ((Fin.cons a ω' : Fin (T + 2) → α) t)) := fun h ↦ by
    have := h 0; rw [Fin.cons_zero] at this; exact this ha
  simp [hnot]

private lemma blNoHitProb_succ_of_not {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) {a : α} (T : ℕ) {G : α → Prop} [DecidablePred G] (ha : ¬ G a) :
    blNoHitProb Q a (T + 1) G = ∑ z : α, Q a z * blNoHitProb Q z T G := by
  dsimp only [blNoHitProb]
  have hrew : ∑ ω : Fin (T + 2) → α,
      (if ∀ t : Fin (T + 2), ¬ G (ω t) then blPathWeight Q a (T + 1) ω else 0) =
      ∑ ω : Fin (T + 2) → α,
        blPathWeight Q a (T + 1) ω * (if ∀ t : Fin (T + 2), ¬ G (ω t) then 1 else 0) :=
    Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  rw [hrew, sum_blPathWeight_cons]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (Q a z * ·) ?_
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  have hiff : (∀ t : Fin (T + 2), ¬ G ((Fin.cons a ω' : Fin (T + 2) → α) t)) ↔
      ∀ t : Fin (T + 1), ¬ G (ω' t) := by
    refine ⟨fun h t ↦ by simpa using h t.succ, fun h t ↦ Fin.cases ?_ (fun i ↦ h i) t⟩
    simpa using ha
  simp [hiff]

private lemma blNoHitProb_succ_le {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) (a : α) (T : ℕ)
    (G : α → Prop) [DecidablePred G] :
    blNoHitProb Q a (T + 1) G ≤ ∑ z : α, Q a z * blNoHitProb Q z T G := by
  by_cases ha : G a
  · rw [blNoHitProb_succ_eq_zero Q T ha]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hQ.nonneg a z) (blNoHitProb_nonneg hQ z T G)
  · exact (blNoHitProb_succ_of_not Q T ha).le

private lemma blNoHitProb_antitone {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) (a : α) {T₁ T₂ : ℕ} (hle : T₁ ≤ T₂)
    (G : α → Prop) [DecidablePred G] :
    blNoHitProb Q a T₂ G ≤ blNoHitProb Q a T₁ G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction T₁ generalizing a with
  | zero =>
    rw [zero_add, blNoHitProb_zero_eq]
    split_ifs with ha
    · cases m with
      | zero => simp [blNoHitProb_zero_eq, ha]
      | succ m' => rw [blNoHitProb_succ_eq_zero Q m' ha]
    · exact blNoHitProb_le_one hQ a m G
  | succ T₁ ih =>
    rw [Nat.add_right_comm]
    by_cases ha : G a
    · rw [blNoHitProb_succ_eq_zero Q (T₁ + m) ha, blNoHitProb_succ_eq_zero Q T₁ ha]
    · rw [blNoHitProb_succ_of_not Q (T₁ + m) ha, blNoHitProb_succ_of_not Q T₁ ha]
      exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z) (hQ.nonneg a z)

private lemma blNoHitProb_add_le {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) (a : α) (T₁ T₂ : ℕ)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    {p₂ : ℝ} (hp₂_nn : 0 ≤ p₂) (hB : ∀ b : α, A b → blNoHitProb Q b T₂ B ≤ p₂) :
    blNoHitProb Q a (T₁ + T₂) B ≤ blNoHitProb Q a T₁ A + p₂ := by
  induction T₁ generalizing a with
  | zero =>
    rw [zero_add, blNoHitProb_zero_eq]
    by_cases ha : A a
    · simp only [ha, ↓reduceIte, zero_add]; exact hB a ha
    · simp only [ha, ↓reduceIte]; linarith [blNoHitProb_le_one hQ a T₂ B]
  | succ T₁ ih =>
    by_cases ha : A a
    · rw [blNoHitProb_succ_eq_zero Q T₁ ha, zero_add]
      exact (blNoHitProb_antitone hQ a (by omega : T₂ ≤ T₁ + 1 + T₂) B).trans (hB a ha)
    · rw [Nat.add_right_comm, blNoHitProb_succ_of_not Q T₁ ha]
      refine (blNoHitProb_succ_le hQ a (T₁ + T₂) B).trans ?_
      calc ∑ z : α, Q a z * blNoHitProb Q z (T₁ + T₂) B
          ≤ ∑ z : α, Q a z * (blNoHitProb Q z T₁ A + p₂) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z) (hQ.nonneg a z)
        _ = (∑ z : α, Q a z * blNoHitProb Q z T₁ A) + p₂ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.row_sum a, one_mul]

private lemma tvDistVec_pow_add_one_le_of_noHit {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {Q : Matrix (S × S) (S × S) ℝ} (hQ : IsStochasticMatrix Q)
    (hfst : ∀ z : S × S, ∀ x : S, ∑ y : S, Q z (x, y) = P z.1 x)
    (hsnd : ∀ z : S × S, ∀ y : S, ∑ x : S, Q z (x, y) = P z.2 y)
    (G : S × S → Prop) [DecidablePred G] {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hG : ∀ z : S × S, G z → tvDistVec (P z.1) (P z.2) ≤ δ)
    (T : ℕ) (x₀ y₀ : S) :
    tvDistVec ((P ^ (T + 1)) x₀) ((P ^ (T + 1)) y₀) ≤ δ + blNoHitProb Q (x₀, y₀) T G := by
  induction T generalizing x₀ y₀ with
  | zero =>
    rw [zero_add, pow_one, blNoHitProb_zero_eq]
    by_cases h : G (x₀, y₀)
    · simp only [h, ↓reduceIte, add_zero]; exact hG (x₀, y₀) h
    · simp only [h, ↓reduceIte]
      have h1 : IsProbDist (P x₀) := ⟨hP.nonneg x₀, hP.row_sum x₀⟩
      have h2 : IsProbDist (P y₀) := ⟨hP.nonneg y₀, hP.row_sum y₀⟩
      linarith [tvDistVec_le_one h1 h2]
  | succ T ih =>
    by_cases h : G (x₀, y₀)
    · have hmul_x : (P ^ (T + 2)) x₀ = P x₀ ᵥ* P ^ (T + 1) := by
        ext w; rw [pow_succ', Matrix.mul_apply]; rfl
      have hmul_y : (P ^ (T + 2)) y₀ = P y₀ ᵥ* P ^ (T + 1) := by
        ext w; rw [pow_succ', Matrix.mul_apply]; rfl
      rw [hmul_x, hmul_y]
      refine ((hP.pow (T + 1)).tvDistVec_vecMul_le (P x₀) (P y₀)).trans ?_
      exact (hG (x₀, y₀) h).trans
        (le_add_of_nonneg_right (blNoHitProb_nonneg hQ (x₀, y₀) (T + 1) G))
    · rw [pow_succ' P (T + 1)]
      refine (tvDistVec_mul_le hQ hfst hsnd (P ^ (T + 1)) x₀ y₀).trans ?_
      calc ∑ z : S × S, Q (x₀, y₀) z * tvDistVec ((P ^ (T + 1)) z.1) ((P ^ (T + 1)) z.2)
          ≤ ∑ z : S × S, Q (x₀, y₀) z * (δ + blNoHitProb Q z T G) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z.1 z.2) (hQ.nonneg _ _)
        _ = δ + ∑ z : S × S, Q (x₀, y₀) z * blNoHitProb Q z T G := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.row_sum (x₀, y₀),
              one_mul]
        _ = δ + blNoHitProb Q (x₀, y₀) (T + 1) G := by
            rw [blNoHitProb_succ_of_not Q T h]

private lemma tvDistVec_stationary_le_sum {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {mu : S → ℝ} (hmu_stat : IsStationaryMeasure P mu)
    (hmu_prob : IsProbDist mu) (t : ℕ) (x₀ : S) :
    tvDistVec ((P ^ t) x₀) mu ≤ ∑ y₀ : S, mu y₀ * tvDistVec ((P ^ t) x₀) ((P ^ t) y₀) := by
  have hst := hmu_stat.pow t
  have h1 (w : S) : (P ^ t) x₀ w - mu w = ∑ y₀ : S, mu y₀ * ((P ^ t) x₀ w - (P ^ t) y₀ w) := by
    have hmuw : mu w = ∑ y₀ : S, mu y₀ * (P ^ t) y₀ w := by
      have hw := congrFun hst w
      simpa [Matrix.vecMul, dotProduct] using hw.symm
    have hPx : (P ^ t) x₀ w = ∑ y₀ : S, mu y₀ * (P ^ t) x₀ w := by
      rw [← Finset.sum_mul, hmu_prob.sum_eq_one, one_mul]
    nth_rw 1 [hPx]; rw [hmuw, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y₀ _ ↦ by ring
  rw [tvDistVec_apply]
  have hsum : ∑ w : S, |(P ^ t) x₀ w - mu w| ≤
      ∑ y₀ : S, mu y₀ * ∑ w : S, |(P ^ t) x₀ w - (P ^ t) y₀ w| := by
    calc ∑ w : S, |(P ^ t) x₀ w - mu w|
        = ∑ w : S, |∑ y₀ : S, mu y₀ * ((P ^ t) x₀ w - (P ^ t) y₀ w)| :=
          Finset.sum_congr rfl fun w _ ↦ congrArg abs (h1 w)
      _ ≤ ∑ w : S, ∑ y₀ : S, |mu y₀ * ((P ^ t) x₀ w - (P ^ t) y₀ w)| :=
          Finset.sum_le_sum fun w _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y₀ : S, ∑ w : S, mu y₀ * |(P ^ t) x₀ w - (P ^ t) y₀ w| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hmu_prob.nonneg y₀)]
      _ = ∑ y₀ : S, mu y₀ * ∑ w : S, |(P ^ t) x₀ w - (P ^ t) y₀ w| :=
          Finset.sum_congr rfl fun y₀ _ ↦ (Finset.mul_sum _ _ _).symm
  calc (1 / 2 : ℝ) * ∑ w : S, |(P ^ t) x₀ w - mu w|
      ≤ (1 / 2 : ℝ) * ∑ y₀ : S, mu y₀ * ∑ w : S, |(P ^ t) x₀ w - (P ^ t) y₀ w| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ y₀ : S, mu y₀ * tvDistVec ((P ^ t) x₀) ((P ^ t) y₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
        rw [tvDistVec_apply]; ring

/-! ### 2. Section 5.3: Upper Bound on Total Variation and Mixing Time (`Theorem 5.6`) -/

private lemma hexp1_lt_three_ub : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, abs_le] at hb; norm_num at hb; linarith

private lemma one_le_log_of_three_le_ub {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp1_lt_three_ub.le.trans hnR)

private lemma tendsto_blCutoffTime_atTop_ub {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    Tendsto (blCutoffTime lam) atTop atTop := by
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  have hden : 0 < 2 * |Real.log (1 - 2 * lam)| :=
    mul_pos (by norm_num) (abs_pos.mpr hlog_neg.ne)
  simpa [funext (blCutoffTime_def lam)] using
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hden

private lemma tendsto_blWindowScale_atTop {lam : ℝ} (hlam0 : 0 < lam) :
    Tendsto (blWindowScale lam) atTop atTop := by
  simpa [funext (blWindowScale_def lam)] using Tendsto.const_mul_atTop (inv_pos.mpr hlam0)
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tendsto_blWindowScale_div_blCutoffTime {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    Tendsto (fun n : ℕ ↦ blWindowScale lam n / blCutoffTime lam n) atTop (𝓝 0) := by
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h0
  have hconst := (tendsto_const_nhds (x := 2 * |Real.log (1 - 2 * lam)| / lam)).mul hratio
  rw [mul_zero] at hconst
  refine hconst.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hlog0 : Real.log n ≠ 0 := (by linarith [one_le_log_of_three_le_ub hn3] : 0 < Real.log n).ne'
  rw [blWindowScale_def, blCutoffTime_def]
  field_simp [hlam0.ne', hlog0]

private lemma blTvDist_floor_add_one_le {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      blTvDist n (k n) (Nat.floor (blCutoffTime lam n) + 3 * Nat.floor (blWindowScale lam n) + 1) ≤
        ε := by
  classical
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  obtain ⟨C₁, hC₁, hτ₁⟩ := blCoupled_prob_tau1_gt_le hk
  obtain ⟨C₃, hC₃, hτ₃⟩ := blCoupled_prob_tau3_gt_le hk
  obtain ⟨C₄, hC₄, hτ₄⟩ := blCoupled_prob_tau4_gt_le hk
  set κ₁ : ℝ := Real.sqrt (4 * C₁ / ε)
  set κ₃ : ℝ := Real.sqrt (4 * C₃ / ε)
  set κ₄ : ℝ := Real.sqrt (4 * C₄ / ε)
  have hκ₁ : 0 < κ₁ := Real.sqrt_pos.mpr (by positivity)
  have hκ₃ : 0 < κ₃ := Real.sqrt_pos.mpr (by positivity)
  have hκ₄ : 0 < κ₄ := Real.sqrt_pos.mpr (by positivity)
  have hc₁ : C₁ / κ₁ ^ 2 = ε / 4 := by
    dsimp [κ₁]; rw [Real.sq_sqrt (by positivity)]; field_simp [hC₁.ne', hε.ne']
  have hc₃ : C₃ / κ₃ ^ 2 = ε / 4 := by
    dsimp [κ₃]; rw [Real.sq_sqrt (by positivity)]; field_simp [hC₃.ne', hε.ne']
  have hc₄ : C₄ / κ₄ ^ 2 = ε / 4 := by
    dsimp [κ₄]; rw [Real.sq_sqrt (by positivity)]; field_simp [hC₄.ne', hε.ne']
  obtain ⟨Nstep, hNstep⟩ := exists_blStep_tvDist_le hk hκ₄ (by positivity : 0 < ε / 4)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hτ₁ κ₁ hκ₁).and ((hτ₃ κ₁ hκ₁ κ₃ hκ₃).and
    ((hτ₄ κ₃ hκ₃ κ₄ hκ₄).and ((eventually_ge_atTop Nstep).and (eventually_ge_atTop 3)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htau1, htau3, htau4, hn_step, hn3⟩ := hN n hn
  set T₁ := Nat.floor (blCutoffTime lam n)
  set S_n := Nat.floor (blWindowScale lam n)
  set P_lam := Real.log (1 - 2 * lam) * (2 / lam)
  set r_n := Real.sqrt n * (Real.log n) ^ (|P_lam| / 2)
  let G₁ (z : Fin (n + 1) × Fin (n + 1)) : Prop :=
    |(z.1 : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n ∧ |(z.2 : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n
  let G₃ (z : Fin (n + 1) × Fin (n + 1)) : Prop :=
    |(z.1 : ℤ) - (z.2 : ℤ)| ≤ Real.sqrt n / Real.log (Real.log n) ∧
      |(z.1 : ℝ) - (n : ℝ) / 2| < κ₃ * r_n ∧ |(z.2 : ℝ) - (n : ℝ) / 2| < κ₃ * r_n
  let G₄ (z : Fin (n + 1) × Fin (n + 1)) : Prop :=
    |(z.1 : ℤ) - (z.2 : ℤ)| ≤ Real.sqrt n / Real.log (Real.log n) ∧
      |(z.1 : ℝ) - (n : ℝ) / 2| < κ₄ * Real.sqrt n ∧ |(z.2 : ℝ) - (n : ℝ) / 2| < κ₄ * Real.sqrt n
  let Q := blCoupledMatrix n (k n)
  let P := blMatrix n (k n)
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_blCoupledMatrix n (k n)
  have hP : IsStochasticMatrix P := isStochasticMatrix_blMatrix n (k n)
  have hbd1 : ∀ x₀ y₀ : Fin (n + 1), blNoHitProb Q (x₀, y₀) T₁ G₁ ≤ ε / 4 := fun x₀ y₀ ↦ by
    have hpm := htau1 x₀ y₀
    dsimp only at hpm
    have htau_eq : {ω : Fin (T₁ + 1) → Fin (n + 1) × Fin (n + 1) | T₁ < blTau1 n κ₁ T₁ ω} =
        {ω | T₁ < blFirstHit T₁ (fun s ω ↦ G₁ (ω s)) ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, lt_blTau1_iff, lt_blFirstHit_iff, G₁]
    rw [htau_eq, blNoHitProb_eq_blPathMeasure hQ (x₀, y₀) T₁ G₁, ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at hpm
    exact hpm.trans_eq hc₁
  have hbd3 : ∀ z : Fin (n + 1) × Fin (n + 1), G₁ z → blNoHitProb Q z S_n G₃ ≤ ε / 4 := by
    intro z hz
    have hpm := htau3 z.1 z.2 hz.1 hz.2
    dsimp only at hpm
    have htau_eq : {ω : Fin (S_n + 1) → Fin (n + 1) × Fin (n + 1) | S_n < blTau3 n lam κ₃ S_n ω} =
        {ω | S_n < blFirstHit S_n (fun s ω ↦ G₃ (ω s)) ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, lt_blTau3_iff, lt_blFirstHit_iff, G₃, r_n, P_lam]
    rw [htau_eq, blNoHitProb_eq_blPathMeasure hQ z S_n G₃, ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at hpm
    exact hpm.trans_eq hc₃
  have hbd4 : ∀ z : Fin (n + 1) × Fin (n + 1), G₃ z → blNoHitProb Q z (2 * S_n) G₄ ≤ ε / 4 := by
    intro z hz
    have hdist_R : |(z.1 : ℝ) - (z.2 : ℝ)| ≤ Real.sqrt n / Real.log (Real.log n) := by
      have hcast : |(z.1 : ℝ) - (z.2 : ℝ)| = ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ) := by
        rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rw [hcast]; exact hz.1
    have hpm := htau4 z.1 z.2 hz.2.1 hz.2.2 hdist_R
    have htau_eq :
        {ω : Fin (2 * S_n + 1) → Fin (n + 1) × Fin (n + 1) | 2 * S_n < blTau4 n κ₄ (2 * S_n) ω} =
          {ω | 2 * S_n < blFirstHit (2 * S_n) (fun s ω ↦ G₄ (ω s)) ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, lt_blTau4_iff, lt_blFirstHit_iff, G₄]
    rw [htau_eq, blNoHitProb_eq_blPathMeasure hQ z (2 * S_n) G₄, ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at hpm
    exact hpm.trans_eq hc₄
  let T : ℕ := T₁ + S_n + 2 * S_n
  have hnoHit_T (x₀ y₀ : Fin (n + 1)) : blNoHitProb Q (x₀, y₀) T G₄ ≤ 3 * ε / 4 := by
    have h13 : blNoHitProb Q (x₀, y₀) (T₁ + S_n) G₃ ≤ ε / 4 + ε / 4 :=
      (blNoHitProb_add_le hQ (x₀, y₀) T₁ S_n G₁ G₃ (by positivity) hbd3).trans
        (add_le_add (hbd1 x₀ y₀) le_rfl)
    have h134 : blNoHitProb Q (x₀, y₀) (T₁ + S_n + 2 * S_n) G₄ ≤
        blNoHitProb Q (x₀, y₀) (T₁ + S_n) G₃ + ε / 4 :=
      blNoHitProb_add_le hQ (x₀, y₀) (T₁ + S_n) (2 * S_n) G₃ G₄ (by positivity) hbd4
    linarith
  have hG₄_step : ∀ z : Fin (n + 1) × Fin (n + 1), G₄ z → tvDistVec (P z.1) (P z.2) ≤ ε / 4 := by
    intro z hz
    have hdist_int : |((z.1 : ℤ) - (z.2 : ℤ))| ≤ Real.sqrt n / Real.log (Real.log n) := by
      simpa using hz.1
    exact hNstep n hn_step z.1 z.2 hz.2.1 hz.2.2 hdist_int
  have hpair (x₀ y₀ : Fin (n + 1)) :
      tvDistVec ((P ^ (T + 1)) x₀) ((P ^ (T + 1)) y₀) ≤ ε := by
    have hstep := tvDistVec_pow_add_one_le_of_noHit hP hQ
      (fun z x ↦ blCoupledMatrix_marginal_fst n (k n) z.1 z.2 x)
      (fun z y ↦ blCoupledMatrix_marginal_snd n (k n) z.1 z.2 y)
      G₄ (by positivity) hG₄_step T x₀ y₀
    linarith [hnoHit_T x₀ y₀]
  have hT_eq : T + 1 = T₁ + 3 * S_n + 1 := by dsimp [T]; omega
  rw [← hT_eq, blTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x₀ _ ↦ ?_
  refine (tvDistVec_stationary_le_sum (isStationaryMeasure_blMatrix n (k n))
    (isProbDist_blStationary n) (T + 1) x₀).trans ?_
  calc ∑ y₀ : Fin (n + 1), blStationary n y₀ * tvDistVec ((P ^ (T + 1)) x₀) ((P ^ (T + 1)) y₀)
      ≤ ∑ y₀ : Fin (n + 1), blStationary n y₀ * ε :=
        Finset.sum_le_sum fun y₀ _ ↦
          mul_le_mul_of_nonneg_left (hpair x₀ y₀) ((isProbDist_blStationary n).nonneg y₀)
    _ = ε := by rw [← Finset.sum_mul, (isProbDist_blStationary n).sum_eq_one, one_mul]

/-- Upper bound on the worst-case total variation distance past $t_n + 3 s_n + 1$. -/
theorem blTvDist_le_of_ge_cutoff_add_window {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ,
      blCutoffTime lam n + 3 * blWindowScale lam n + 1 ≤ (t : ℝ) →
      blTvDist n (k n) t ≤ ε := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  obtain ⟨N₀, hN₀⟩ := blTvDist_floor_add_one_le hk hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_blCutoffTime_atTop_ub hlam0 hlam1).eventually
    (eventually_ge_atTop 0) |>.and ((tendsto_blWindowScale_atTop hlam0).eventually
      (eventually_ge_atTop 0)))
  refine ⟨max N₀ N₁, fun n hn t ht ↦ ?_⟩
  obtain ⟨hct_nn, hws_nn⟩ := hN₁ n (le_of_max_le_right hn)
  have hle_real : ((Nat.floor (blCutoffTime lam n) + 3 * Nat.floor (blWindowScale lam n) + 1 : ℕ) :
      ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n + 1 := by
    push_cast; linarith [Nat.floor_le hct_nn, Nat.floor_le hws_nn]
  have hle_nat : Nat.floor (blCutoffTime lam n) + 3 * Nat.floor (blWindowScale lam n) + 1 ≤ t := by
    exact_mod_cast hle_real.trans ht
  exact (blTvDist_antitone n (k n) hle_nat).trans (hN₀ n (le_of_max_le_left hn))

/-- Upper bound on the $\varepsilon$-mixing time $t_{\mathrm{mix}}^{(n)}(\varepsilon) \le
t_n + 3 s_n + 1$. -/
theorem blMixingTime_le_cutoff_add_window {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (blMixingTime n (k n) ε : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n + 1 := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  obtain ⟨N₀, hN₀⟩ := blTvDist_floor_add_one_le hk hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_blCutoffTime_atTop_ub hlam0 hlam1).eventually
    (eventually_ge_atTop 0) |>.and ((tendsto_blWindowScale_atTop hlam0).eventually
      (eventually_ge_atTop 0)))
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  obtain ⟨hct_nn, hws_nn⟩ := hN₁ n (le_of_max_le_right hn)
  have hmix : blMixingTime n (k n) ε ≤
      Nat.floor (blCutoffTime lam n) + 3 * Nat.floor (blWindowScale lam n) + 1 :=
    Matrix.mixingTime_le_of_le (hN₀ n (le_of_max_le_left hn))
  have hmixR : (blMixingTime n (k n) ε : ℝ) ≤
      (Nat.floor (blCutoffTime lam n) : ℝ) + 3 * (Nat.floor (blWindowScale lam n) : ℝ) + 1 := by
    exact_mod_cast hmix
  linarith [Nat.floor_le hct_nn, Nat.floor_le hws_nn]

/-! ### 3. Main Mixing-Time Bounds, Cutoff, and Cutoff Window (`Theorem 1.1`) -/

/-- Two-sided mixing-time bounds $t_n - c(\varepsilon) \le t_{\mathrm{mix}}^{(n)}(\varepsilon)
\le t_n + 3 s_n + 1$ for sufficiently large $n$. -/
theorem blMixingTime_bounds {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      blCutoffTime lam n - c ≤ (blMixingTime n (k n) ε : ℝ) ∧
        (blMixingTime n (k n) ε : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n + 1 := by
  obtain ⟨c, hc, N₁, hN₁⟩ := blMixingTime_ge_sub_const hk hε
  obtain ⟨N₂, hN₂⟩ := blMixingTime_le_cutoff_add_window hk hε.1
  exact ⟨c, hc, max N₁ N₂, fun n hn ↦
    ⟨hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)⟩⟩

private lemma blTvDist_bounds (n k t : ℕ) : 0 ≤ blTvDist n k t ∧ blTvDist n k t ≤ 1 := by
  rw [blTvDist_eq_sup']
  refine ⟨(tvDistVec_nonneg _ _).trans (Finset.le_sup'
    (fun x : Fin (n + 1) ↦ tvDistVec ((blMatrix n k ^ t) x) (blStationary n))
    (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)), Finset.sup'_le _ _ fun x _ ↦ ?_⟩
  exact tvDistVec_le_one
    ⟨((isStochasticMatrix_blMatrix n k).pow t).nonneg x,
      ((isStochasticMatrix_blMatrix n k).pow t).row_sum x⟩
    (isProbDist_blStationary n)

/-- The $(n, k(n))$-Bernoulli–Laplace chain exhibits Aldous–Diaconis cutoff at $t_n =
\frac{\log n}{2 |\log(1 - 2\lambda)|}$. -/
theorem hasCutoff_blTvDist {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    HasCutoff (fun n t ↦ blTvDist n (k n) t) (blCutoffTime lam) := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  let f_hi : ℝ → ℝ := fun c ↦ if c < 4 then 1 else 1 / c
  let f_lo : ℝ → ℝ := fun c ↦ 1 - 1 / (c + 1)
  have hwt := tendsto_blWindowScale_div_blCutoffTime hlam0 hlam1
  have ht := tendsto_blCutoffTime_atTop_ub hlam0 hlam1
  have hw := tendsto_blWindowScale_atTop hlam0
  refine hasCutoff_of_window ht hwt (fun n ↦ blTvDist_antitone n (k n))
    (fun n m ↦ blTvDist_bounds n (k n) m) (f_hi := f_hi) (f_lo := f_lo) ?_ ?_ ?_ ?_
  · intro c hc
    by_cases hc4 : c < 4
    · exact Eventually.of_forall fun n ↦
        (blTvDist_bounds n (k n) _).2.trans_eq (by dsimp [f_hi]; simp [hc4])
    · have hc_ge : 4 ≤ c := not_lt.mp hc4
      obtain ⟨N, hN⟩ := blTvDist_le_of_ge_cutoff_add_window hk (by positivity : 0 < 1 / c)
      filter_upwards [eventually_ge_atTop N, ht.eventually (eventually_ge_atTop 0),
        hw.eventually (eventually_ge_atTop 2)] with n hn hct_nn hws_ge2
      have harg_le : blCutoffTime lam n + 3 * blWindowScale lam n + 1 ≤
          (Nat.floor (blCutoffTime lam n + c * blWindowScale lam n) : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (blCutoffTime lam n + c * blWindowScale lam n)
        nlinarith
      dsimp only [f_hi]; rw [ite_eq_right fun h ↦ absurd h hc4]
      exact hN n hn _ harg_le
  · have hlim : Tendsto (fun c : ℝ ↦ 1 / c) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with c hc
    dsimp [f_hi]; rw [ite_eq_right fun h ↦ absurd h (not_lt.mpr hc)]
  · intro c hc
    set ε' : ℝ := 1 / (c + 1)
    have hε' : 0 < ε' := by positivity
    obtain ⟨N, hN⟩ := blTvDist_ge_one_sub_of_le hk hε'
    filter_upwards [eventually_ge_atTop N, ht.eventually (eventually_gt_atTop 0),
      hwt.eventually (Iio_mem_nhds (by positivity : 0 < 1 / c)),
      hw.eventually (eventually_ge_atTop (blLowerBoundConst lam ε' / c))]
      with n hn hct_pos hwt_lt hws_ge
    have hcw_lt : c * blWindowScale lam n < blCutoffTime lam n := by
      have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hct_pos).mp hwt_lt) hc
      rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne', one_mul] at h1
    have hc_bd : blLowerBoundConst lam ε' ≤ c * blWindowScale lam n := by
      have h1 := mul_le_mul_of_nonneg_left hws_ge hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h1
    have hfl_le : (Nat.floor (blCutoffTime lam n - c * blWindowScale lam n) : ℝ) ≤
        blCutoffTime lam n - blLowerBoundConst lam ε' := by
      have hfl := Nat.floor_le (sub_nonneg.mpr hcw_lt.le)
      linarith
    exact hN n hn _ hfl_le
  · have hlim : Tendsto (fun c : ℝ ↦ 1 - 1 / (c + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
    simpa [f_lo] using hlim

/-- Asymptotic equivalence $t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_n \to 1$ for every
$\varepsilon \in (0, 1)$. -/
theorem tendsto_blMixingTime_div_cutoffTime {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ (blMixingTime n (k n) ε : ℝ) / blCutoffTime lam n) atTop (𝓝 1) := by
  simpa only [blMixingTime_eq_profileMixingTime] using
    (hasCutoff_blTvDist hk).tendsto_profileMixingTime_div
      (fun n ↦ blTvDist_antitone n (k n)) hε0 hε1

/-- Cutoff ratio limit: for all $\varepsilon \in (0, 1)$,
$\lim_{n \to \infty} t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{mix}}^{(n)}(1 - \varepsilon)
= 1$. -/
theorem tendsto_blMixingTime_div_one_sub {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      (blMixingTime n (k n) ε : ℝ) / (blMixingTime n (k n) (1 - ε) : ℝ)) atTop (𝓝 1) := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  have h1 := tendsto_blMixingTime_div_cutoffTime hk hε0 hε1
  have h2 := tendsto_blMixingTime_div_cutoffTime hk (sub_pos.mpr hε1) (sub_lt_self _ hε0)
  have hdiv := h1.div h2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_blCutoffTime_atTop_ub hlam0 hlam1).eventually (eventually_gt_atTop 0)]
    with n htn
  exact div_div_div_cancel_right₀ htn.ne' _ _

/-- The sequence $s_n = \lambda^{-1} \log \log n$ is a cutoff window for the
$(n, k(n))$-Bernoulli–Laplace chain: $s_n = o(t_{\mathrm{mix}}^{(n)}(1/2))$ and for each
$\varepsilon \in (0, 1)$ there exist $c_\varepsilon > 0$ and $N(\varepsilon)$ with
$t_{\mathrm{mix}}^{(n)}(\varepsilon) - t_{\mathrm{mix}}^{(n)}(1 - \varepsilon)
\le c_\varepsilon s_n$ for all $n \ge N(\varepsilon)$. -/
theorem blWindowScale_isCutoffWindow {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    Tendsto (fun n : ℕ ↦ blWindowScale lam n / (blMixingTime n (k n) (1 / 2) : ℝ)) atTop (𝓝 0) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (blMixingTime n (k n) ε : ℝ) - (blMixingTime n (k n) (1 - ε) : ℝ) ≤
        c * blWindowScale lam n) := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · have hwt := tendsto_blWindowScale_div_blCutoffTime hlam0 hlam1
    have hhalf := tendsto_blMixingTime_div_cutoffTime hk (ε := 1 / 2) (by norm_num) (by norm_num)
    have hdiv := hwt.div hhalf one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [(tendsto_blCutoffTime_atTop_ub hlam0 hlam1).eventually (eventually_gt_atTop 0)]
      with n htn
    exact div_div_div_cancel_right₀ htn.ne' _ _
  · obtain ⟨_, _, N₁, hN₁⟩ := blMixingTime_bounds hk hε
    obtain ⟨c₂, _, N₂, hN₂⟩ := blMixingTime_bounds hk ⟨sub_pos.mpr hε.2, sub_lt_self _ hε.1⟩
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      ((tendsto_blWindowScale_atTop hlam0).eventually (eventually_ge_atTop (c₂ + 1)))
    refine ⟨4, by norm_num, max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hhi := (hN₁ n (le_of_max_le_left hn)).2
    have hlo := (hN₂ n (le_trans (le_max_left _ _) (le_of_max_le_right hn))).1
    have hws := hN₃ n (le_trans (le_max_right _ _) (le_of_max_le_right hn))
    linarith

end Papers.arxiv_2203_08647
