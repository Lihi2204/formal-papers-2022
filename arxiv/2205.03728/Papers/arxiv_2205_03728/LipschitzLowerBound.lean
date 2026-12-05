module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2205_03728.BayesianPredictor

/-!
# Lipschitz Parametric Lower Bound (`arXiv:2205.03728v1`, Section 3 & Appendix C)

Formalizes the Shtarkov-sum identification lower bound (Lemma 5 `\label{lem4}`), existence of
`T/4`-Hamming-separated binary codes via moment generating functions (Lemma 6 `\label{lem5}`),
maximal $\ell_2$-ball packings, McShane–Whitney Lipschitz extensions, and the
$d \log(RLT / (64 d \log(RLT)))$ sequential minimax regret lower bound for $L$-Lipschitz classes on
$\mathcal{B}_2^d(R)$ (Theorem 3 `\label{th3}` / `\label{eq-th3}`) from
`nips22.tex` (`arXiv:2205.03728v1`, lines 880–888 & Appendix C
lines 1217–1320).

## Main declarations

- `Papers.«arxiv-2205.03728».lem4_shtarkov_identification_lower` (Lemma 5 `\label{lem4}`)
- `Papers.«arxiv-2205.03728».lem4_shtarkov_ge_of_identifiable` (Lemma 5 corollary)
- `Papers.«arxiv-2205.03728».lem5_exists_hamming_separated_code` (Lemma 6 `\label{lem5}`)
- `Papers.«arxiv-2205.03728».lem5_exists_hamming_separated_code_of_log` (Lemma 6 log form)
- `Papers.«arxiv-2205.03728».th3_lipschitz_seqRegret_ge` (Theorem 3 `\label{th3}`)
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Shtarkov Identification Lower Bound (Lemma 5 `\label{lem4}`) -/

/-- Lemma 5 (`\label{lem4}`, Appendix C lines 1217–1234): for any finite nonempty family of
probability distributions indexed by `P : Finset ι` on `[Fintype Ω]` with Shtarkov sum
$S = \sum_{x \in \Omega} \max_{p \in P} p(x)$, any estimator $\Phi : \Omega \to \iota$ incurs
worst-case error probability $\max_{p \in P} p(\Phi(x) \ne p) \ge 1 - S / |P|$. -/
theorem lem4_shtarkov_identification_lower {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]
    {P : Finset ι} (hP : P.Nonempty) (p : ι → Ω → ℝ)
    (hp_nonneg : ∀ i ∈ P, ∀ x : Ω, 0 ≤ p i x)
    (hp_sum : ∀ i ∈ P, (∑ x : Ω, p i x) = 1)
    (Φ : Ω → ι) :
    ∃ i ∈ P,
      1 - (∑ x : Ω, ⨆ j : P, p j.1 x) / (P.card : ℝ) ≤
        ∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x ≠ i), p i x := by
  have : Nonempty P := hP.to_subtype
  let S : ℝ := ∑ x : Ω, ⨆ j : P, p j.1 x
  have hCorrectLe :
      (∑ i ∈ P, ∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x = i), p i x) ≤ S := by
    have hSwap :
        (∑ i ∈ P, ∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x = i), p i x) =
          ∑ x : Ω, ∑ i ∈ P, if Φ x = i then p i x else 0 := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hSwap]; refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hxP : Φ x ∈ P
    · have hSingle : (∑ i ∈ P, if Φ x = i then p i x else 0) = p (Φ x) x := by
        rw [Finset.sum_eq_single (Φ x)]
        · simp
        · intro i _ hi; exact ite_eq_right_iff.mpr fun hEq ↦ False.elim (hi hEq.symm)
        · intro hNotMem; exact False.elim (hNotMem hxP)
      rw [hSingle]
      exact le_ciSup (f := fun j : P ↦ p j.1 x) (Set.finite_range _).bddAbove ⟨Φ x, hxP⟩
    · have hZero : (∑ i ∈ P, if Φ x = i then p i x else 0) = 0 := Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun hEq ↦ by rw [hEq] at hxP; contradiction
      rw [hZero]; obtain ⟨j₀, hj₀⟩ := hP
      exact (hp_nonneg j₀ hj₀ x).trans
        (le_ciSup (f := fun j : P ↦ p j.1 x) (Set.finite_range _).bddAbove ⟨j₀, hj₀⟩)
  have hPartition :
      (∑ i ∈ P, ∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x = i), p i x) +
        (∑ i ∈ P, ∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x ≠ i), p i x) = (P.card : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.sum_filter_add_sum_filter_not, hp_sum i hi],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  by_contra hAllLt; push Not at hAllLt
  have hCardPos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hSumErrLt :
      (∑ i ∈ P, ∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x ≠ i), p i x) <
        (P.card : ℝ) * (1 - S / (P.card : ℝ)) :=
    (Finset.sum_lt_sum_of_nonempty hP hAllLt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hProdEq : (P.card : ℝ) * (1 - S / (P.card : ℝ)) = (P.card : ℝ) - S := by
    field_simp [hCardPos.ne']
  linarith

/-- Corollary of Lemma 5 (`\label{lem4}`): if an estimator $\Phi$ identifies every distribution
$i \in P$ with error probability at most $\varepsilon$, then $S \ge |P| (1 - \varepsilon)$. -/
theorem lem4_shtarkov_ge_of_identifiable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]
    {P : Finset ι} (hP : P.Nonempty) (p : ι → Ω → ℝ)
    (hp_nonneg : ∀ i ∈ P, ∀ x : Ω, 0 ≤ p i x)
    (hp_sum : ∀ i ∈ P, (∑ x : Ω, p i x) = 1)
    (Φ : Ω → ι) {ε : ℝ}
    (hErr : ∀ i ∈ P, (∑ x ∈ Finset.univ.filter (fun x : Ω ↦ Φ x ≠ i), p i x) ≤ ε) :
    (P.card : ℝ) * (1 - ε) ≤ ∑ x : Ω, ⨆ j : P, p j.1 x := by
  obtain ⟨i, hi, hLow⟩ := lem4_shtarkov_identification_lower hP p hp_nonneg hp_sum Φ
  have hCardPos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hMul := mul_le_mul_of_nonneg_left (hLow.trans (hErr i hi)) hCardPos.le
  have hEq : (P.card : ℝ) * (1 - (∑ x : Ω, ⨆ j : P, p j.1 x) / (P.card : ℝ)) =
      (P.card : ℝ) - ∑ x : Ω, ⨆ j : P, p j.1 x := by field_simp [hCardPos.ne']
  linarith

/-! ### 2. Hamming-Separated Binary Code Existence (Lemma 6 `\label{lem5}`) -/

private lemma mgf_step_le_exp_neg_eighth :
    Real.exp (Real.log 3 / 4) * ((1 + Real.exp (-Real.log 3)) / 2) ≤ Real.exp (-(1 / 8 : ℝ)) := by
  have hStep : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
  have hExp16 : (15 / 16 : ℝ) ^ 16 ≤ Real.exp (-(1 : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) hStep 16).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hRatioLe : (256 / 729 : ℝ) ≤ Real.exp (-(1 : ℝ)) := by
    linarith [show (256 / 729 : ℝ) ≤ (15 / 16 : ℝ) ^ 16 by norm_num]
  have hPow8 :
      (Real.exp (Real.log 3 / 4) * ((1 + Real.exp (-Real.log 3)) / 2)) ^ 8 ≤
        (Real.exp (-(1 / 8 : ℝ))) ^ 8 := by
    have hExpLog : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
    have hExpNegLog : Real.exp (-Real.log 3) = 1 / 3 := by rw [Real.exp_neg, hExpLog]; norm_num
    rw [hExpNegLog, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      show (8 : ℕ) * (Real.log 3 / 4) = (2 : ℕ) * Real.log 3 by push_cast; ring,
      show (8 : ℕ) * (-(1 / 8 : ℝ)) = -(1 : ℝ) by norm_num, Real.exp_nat_mul, hExpLog]
    nlinarith [show (3 : ℝ) ^ 2 * ((1 + 1 / 3) / 2) ^ 8 = 256 / 729 by norm_num]
  by_contra hGt; push Not at hGt
  exact not_lt_of_ge hPow8 (pow_lt_pow_left₀ hGt (Real.exp_pos _).le (by norm_num))

private lemma sum_choose_lt_quarter_le (T : ℕ) :
    ((∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T),
      Nat.choose T k.1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ T * Real.exp (-(T : ℝ) / 8) := by
  let lam : ℝ := Real.log 3
  have hLamNonneg : 0 ≤ lam := Real.log_nonneg (by norm_num)
  have hBinom :
      (∑ k ∈ Finset.range (T + 1), (Nat.choose T k : ℝ) * Real.exp (-lam * k)) =
        (1 + Real.exp (-lam)) ^ T := by
    have hAdd := add_pow (Real.exp (-lam)) (1 : ℝ) T
    simp only [one_pow, mul_one] at hAdd; rw [add_comm] at hAdd; rw [hAdd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, ← Real.exp_nat_mul]; congr 2; ring
  have hSubSum :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T),
        (Nat.choose T k.1 : ℝ) * Real.exp (-lam * k.1)) ≤ (1 + Real.exp (-lam)) ^ T := by
    rw [← hBinom, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hTermBound :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T),
        (Nat.choose T k.1 : ℝ) * Real.exp (-lam * (T : ℝ) / 4)) ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T),
        (Nat.choose T k.1 : ℝ) * Real.exp (-lam * k.1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkLe : (k.1 : ℝ) ≤ (T : ℝ) / 4 := by
      have : (4 : ℝ) * k.1 ≤ T := by exact_mod_cast (Finset.mem_filter.mp hk).2.le
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Nat.cast_nonneg _)
  have hMul :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T), (Nat.choose T k.1 : ℝ)) *
        Real.exp (-lam * (T : ℝ) / 4) ≤ (1 + Real.exp (-lam)) ^ T := by
    rw [Finset.sum_mul]; exact hTermBound.trans hSubSum
  have hFactor :
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T),
        Nat.choose T k.1 : ℕ) : ℝ) ≤
      (Real.exp (lam / 4) * ((1 + Real.exp (-lam)) / 2)) ^ T * (2 : ℝ) ^ T := by
    rw [Nat.cast_sum, ← mul_pow,
      show Real.exp (lam / 4) * ((1 + Real.exp (-lam)) / 2) * 2 =
        Real.exp (lam / 4) * (1 + Real.exp (-lam)) by ring, mul_pow, ← Real.exp_nat_mul]
    calc
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T), (Nat.choose T k.1 : ℝ)) =
          ((∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T), (Nat.choose T k.1 : ℝ)) *
            Real.exp (-lam * (T : ℝ) / 4)) * Real.exp ((T : ℕ) * (lam / 4)) := by
        rw [mul_assoc, ← Real.exp_add,
          show -lam * (T : ℝ) / 4 + (T : ℕ) * (lam / 4) = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (1 + Real.exp (-lam)) ^ T * Real.exp ((T : ℕ) * (lam / 4)) :=
        mul_le_mul_of_nonneg_right hMul (Real.exp_pos _).le
      _ = Real.exp ((T : ℕ) * (lam / 4)) * (1 + Real.exp (-lam)) ^ T := mul_comm _ _
  exact hFactor.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) mgf_step_le_exp_neg_eighth T) (by positivity)).trans_eq
    (by rw [← Real.exp_nat_mul, mul_comm]; congr 2; ring))

private lemma card_hammingBall_lt_quarter (T : ℕ) (u : Fin T → Bool) :
    (Finset.univ.filter (fun w : Fin T → Bool ↦ 4 * hammingDist u w < T)).card =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T), Nat.choose T k.1 := by
  let weight : (Fin T → Bool) → Fin (T + 1) := fun d ↦
    ⟨(Finset.univ.filter (fun t : Fin T ↦ d t = true)).card,
      Nat.lt_succ_of_le
        ((Finset.card_le_univ (Finset.univ.filter fun t : Fin T ↦ d t = true)).trans (by simp))⟩
  have hBij :
      (Finset.univ.filter (fun w : Fin T → Bool ↦ 4 * hammingDist u w < T)).card =
        (Finset.univ.filter (fun d : Fin T → Bool ↦ 4 * (weight d).1 < T)).card := by
    refine Finset.card_bij (fun w _ t ↦ xor (u t) (w t)) ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_filter] at hw ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have hCard : (Finset.univ.filter (fun t : Fin T ↦ xor (u t) (w t) = true)).card =
          hammingDist u w := by
        dsimp [hammingDist]; congr 1
      dsimp [weight]; rw [hCard]; exact hw.2
    · intro w₁ _ w₂ _ hEq; ext t
      have ht := congrFun hEq t
      cases h1 : w₁ t <;> cases h2 : w₂ t <;> cases hu : u t <;> simp_all
    · intro d hd
      refine ⟨fun t ↦ xor (u t) (d t), ?_, funext fun t ↦ by
        cases h1 : u t <;> cases h2 : d t <;> simp [h1, h2]⟩
      rw [Finset.mem_filter] at hd ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have hCard : hammingDist u (fun t ↦ xor (u t) (d t)) =
          (Finset.univ.filter (fun t : Fin T ↦ d t = true)).card := by
        dsimp [hammingDist]; congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases u t <;> cases d t <;> simp
      rw [hCard]; exact hd.2
  rw [hBij, Finset.card_eq_sum_card_fiberwise (f := weight)
    (s := Finset.univ.filter (fun d : Fin T → Bool ↦ 4 * (weight d).1 < T))
    (t := Finset.univ.filter (fun k : Fin (T + 1) ↦ 4 * k.1 < T))
    (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hSubFilter :
      (Finset.univ.filter (fun d : Fin T → Bool ↦ 4 * (weight d).1 < T)).filter
        (fun d ↦ weight d = k) =
      Finset.univ.filter (fun d : Fin T → Bool ↦ weight d = k) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hk).2, h⟩⟩
  rw [hSubFilter]
  have hFiber :
      (Finset.univ.filter (fun d : Fin T → Bool ↦ weight d = k)).card =
        ((Finset.univ : Finset (Fin T)).powersetCard k.1).card := by
    refine Finset.card_bij (fun d _ ↦ Finset.univ.filter (fun t : Fin T ↦ d t = true)) ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd; rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, congrArg Fin.val hd.2⟩
    · intro d₁ _ d₂ _ hEq; ext t
      have ht : t ∈ Finset.univ.filter (fun t : Fin T ↦ d₁ t = true) ↔
          t ∈ Finset.univ.filter (fun t : Fin T ↦ d₂ t = true) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      cases h1 : d₁ t <;> cases h2 : d₂ t <;> simp_all
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      refine ⟨fun t ↦ decide (t ∈ S), ?_, Finset.ext fun t ↦ by simp⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
      dsimp [weight]
      have hSet : Finset.univ.filter (fun t : Fin T ↦ decide (t ∈ S) = true) = S := by ext t; simp
      rw [hSet, hS.2]
  rw [hFiber, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Lemma 6 (`\label{lem5}`, Appendix C lines 1237–1251): whenever $M^2 e^{-T / 8} < 1$, there
exist $M$ binary vectors $v_1, \dots, v_M \in \{0, 1\}^T$ pairwise separated in Hamming distance by
at least $T / 4$ (i.e. $T \le 4 \cdot \mathrm{hammingDist}(v_i, v_j)$ for all $i \ne j$). -/
theorem lem5_exists_hamming_separated_code {M T : ℕ}
    (hCond : (M : ℝ) ^ 2 * Real.exp (-(T : ℝ) / 8) < 1) :
    ∃ v : Fin M → (Fin T → Bool),
      ∀ i j : Fin M, i ≠ j →
        T ≤ 4 * (Finset.univ.filter (fun t : Fin T ↦ v i t ≠ v j t)).card := by
  by_cases hT0 : T = 0
  · subst hT0; exact ⟨fun _ _ ↦ false, fun _ _ _ ↦ Nat.zero_le _⟩
  · have hStep : ∀ m ≤ M, ∃ v : Fin m → (Fin T → Bool),
        ∀ i j : Fin m, i ≠ j → T ≤ 4 * hammingDist (v i) (v j) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      | succ k ih =>
        intro hkM
        obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hkM)
        let ball : (Fin T → Bool) → Finset (Fin T → Bool) := fun u ↦
          Finset.univ.filter (fun w : Fin T → Bool ↦ 4 * hammingDist u w < T)
        let covered : Finset (Fin T → Bool) := Finset.univ.biUnion fun i : Fin k ↦ ball (v i)
        have hCovCard : (covered.card : ℝ) < (Fintype.card (Fin T → Bool) : ℝ) := by
          have hSumLe : (covered.card : ℝ) ≤ (k : ℝ) * ((2 : ℝ) ^ T * Real.exp (-(T : ℝ) / 8)) := by
            calc
              (covered.card : ℝ) ≤ ((∑ i : Fin k, (ball (v i)).card : ℕ) : ℝ) :=
                Nat.cast_le.mpr Finset.card_biUnion_le
              _ = ∑ i : Fin k, ((ball (v i)).card : ℝ) := Nat.cast_sum _ _
              _ ≤ ∑ _i : Fin k, ((2 : ℝ) ^ T * Real.exp (-(T : ℝ) / 8)) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                dsimp [ball]; rw [card_hammingBall_lt_quarter]; exact sum_choose_lt_quarter_le T
              _ = (k : ℝ) * ((2 : ℝ) ^ T * Real.exp (-(T : ℝ) / 8)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hkLtM : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hkM)
          have hMLeSq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
            have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (by omega); nlinarith
          have h2TPos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
          rw [show (Fintype.card (Fin T → Bool) : ℝ) = (2 : ℝ) ^ T by simp]
          exact hSumLe.trans_lt (lt_of_lt_of_le
            (mul_lt_mul_of_pos_right (lt_of_lt_of_le hkLtM hMLeSq)
              (mul_pos h2TPos (Real.exp_pos _)))
            (by
              rw [show (M : ℝ) ^ 2 * ((2 : ℝ) ^ T * Real.exp (-(T : ℝ) / 8)) =
                ((M : ℝ) ^ 2 * Real.exp (-(T : ℝ) / 8)) * (2 : ℝ) ^ T by ring]
              exact ((mul_lt_mul_of_pos_right hCond h2TPos).trans_eq (one_mul _)).le))
        have hLtUniv : covered.card < (Finset.univ : Finset (Fin T → Bool)).card := by
          rw [Finset.card_univ]; exact Nat.cast_lt.mp hCovCard
        obtain ⟨wStar, _, hwNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hLtUniv
        refine ⟨Fin.snoc v wStar, fun i j ↦ ?_⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro hij; exact False.elim (hij rfl)
          · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, hammingDist_comm]
            have hNotBall := Finset.mem_filter.not.mp fun hMem ↦
              hwNotMem (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hMem⟩)
            push Not at hNotBall; exact hNotBall (Finset.mem_univ _)
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _; rw [Fin.snoc_castSucc, Fin.snoc_last]
            have hNotBall := Finset.mem_filter.not.mp fun hMem ↦
              hwNotMem (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hMem⟩)
            push Not at hNotBall; exact hNotBall (Finset.mem_univ _)
          · intro hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hv i' j' fun hEq ↦ hij (congrArg Fin.castSucc hEq)
    simpa [hammingDist] using hStep M le_rfl

/-- Convenient logarithmic form of Lemma 6 (`\label{lem5}`): for $M \ge 1$ and
$T \ge 16 \log M + 1$, there exist $M$ binary vectors in $\{0, 1\}^T$ pairwise separated in
Hamming distance by at least $T / 4$. -/
theorem lem5_exists_hamming_separated_code_of_log {M T : ℕ} (hM : 1 ≤ M)
    (hT : (T : ℝ) ≥ 16 * Real.log M + 1) :
    ∃ v : Fin M → (Fin T → Bool),
      ∀ i j : Fin M, i ≠ j →
        T ≤ 4 * (Finset.univ.filter (fun t : Fin T ↦ v i t ≠ v j t)).card := by
  refine lem5_exists_hamming_separated_code ?_
  have hMPos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [show (M : ℝ) ^ 2 * Real.exp (-(T : ℝ) / 8) =
      Real.exp (2 * Real.log M + -(T : ℝ) / 8) by
    rw [Real.exp_add, show (2 : ℝ) * Real.log M = (2 : ℕ) * Real.log M by norm_num,
      Real.exp_nat_mul, Real.exp_log hMPos], Real.exp_lt_one_iff]
  linarith

/-! ### 3. Packing, McShane–Whitney Extension, and Code Identification Helpers -/

private lemma card_le_of_separated_closedBall {d : ℕ} (hd : 1 ≤ d) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ)
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hSub : ∀ w ∈ S, w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hSep : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → δ ≤ dist w₁ w₂) :
    (S.card : ℝ) ≤ ((R + δ / 2) / (δ / 2)) ^ d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  open MeasureTheory in
  have hDisj : (S : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun w ↦ Metric.ball w (δ / 2)) := fun w₁ hw₁ w₂ hw₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rw [Metric.mem_ball] at hz₁ hz₂
      linarith [hSep w₁ hw₁ w₂ hw₂ hne, dist_triangle_left w₁ w₂ z]
  have hUnionSub : (⋃ w ∈ S, Metric.ball w (δ / 2)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + δ / 2) := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
    rw [Metric.mem_ball] at hzw; rw [Metric.mem_closedBall]
    exact (dist_triangle z w 0).trans (by linarith [Metric.mem_closedBall.mp (hSub w hw)])
  have hMeasLe : (∑ w ∈ S, volume (Metric.ball w (δ / 2))) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + δ / 2)) :=
    (measure_biUnion_finset hDisj fun _ _ ↦ measurableSet_ball).symm.trans_le
      (measure_mono hUnionSub)
  simp only [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall, Fintype.card_fin]
    at hMeasLe
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hMeasLe
  have hGamPos : 0 < Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    have : 0 < Real.Gamma (d / 2 + 1) := Real.Gamma_pos_of_pos (by positivity); positivity
  have hCancel := (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr hGamPos).ne' ENNReal.ofReal_ne_top).mp hMeasLe
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hCancel
  rw [div_pow, le_div_iff₀ (by positivity)]; exact hCancel

private lemma exists_maximal_separated_finset {d : ℕ} (hd : 1 ≤ d) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) :
    ∃ M₀ : Finset (EuclideanSpace ℝ (Fin d)),
      M₀.Nonempty ∧
      (∀ w ∈ M₀, w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ∧
      (∀ w₁ ∈ M₀, ∀ w₂ ∈ M₀, w₁ ≠ w₂ → δ ≤ dist w₁ w₂) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∃ w ∈ M₀, dist z w < δ) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  let isPack : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun S ↦
    (∀ w ∈ S, w ∈ B) ∧ (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → δ ≤ dist w₁ w₂)
  obtain ⟨N, hN⟩ := exists_nat_gt (((R + δ / 2) / (δ / 2)) ^ d)
  have hCardBound : ∀ S, isPack S → S.card ≤ N := fun S hS ↦
    Nat.cast_le.mp ((card_le_of_separated_closedBall hd hR hδ S hS.1 hS.2).trans hN.le)
  have hInsPack : ∀ {S z}, isPack S → z ∈ B → (∀ w ∈ S, δ ≤ dist z w) → isPack (insert z S) :=
    fun hS hzB hFar ↦ ⟨fun w hw ↦ (Finset.mem_insert.mp hw).elim (· ▸ hzB) (hS.1 w),
      fun w₁ hw₁ w₂ hw₂ hne ↦ by
        rcases Finset.mem_insert.mp hw₁ with rfl | hw₁S <;>
          rcases Finset.mem_insert.mp hw₂ with rfl | hw₂S
        · exact False.elim (hne rfl)
        · exact hFar w₂ hw₂S
        · rw [dist_comm]; exact hFar w₁ hw₁S
        · exact hS.2 w₁ hw₁S w₂ hw₂S hne⟩
  have hGrow : ∀ k : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      isPack S → N - S.card ≤ k →
      ∃ M₀ : Finset (EuclideanSpace ℝ (Fin d)),
        S ⊆ M₀ ∧ isPack M₀ ∧ (∀ z ∈ B, ∃ w ∈ M₀, dist z w < δ) := by
    intro k; induction k with
    | zero =>
      intro S hS hk0; refine ⟨S, Finset.Subset.rfl, hS, fun z hzB ↦ ?_⟩
      by_contra hFar; push Not at hFar
      have hzNot : z ∉ S := fun hzS ↦ not_lt_of_ge (hFar z hzS) (by simpa [dist_self] using hδ)
      have hB1 := hCardBound S hS; have hB2 := hCardBound (insert z S) (hInsPack hS hzB hFar)
      rw [Finset.card_insert_of_notMem hzNot] at hB2; omega
    | succ k ih =>
      intro S hS hkSucc
      by_cases hCov : ∀ z ∈ B, ∃ w ∈ S, dist z w < δ
      · exact ⟨S, Finset.Subset.rfl, hS, hCov⟩
      · push Not at hCov; rcases hCov with ⟨z, hzB, hFar⟩
        have hzNot : z ∉ S := fun hzS ↦ not_lt_of_ge (hFar z hzS) (by simpa [dist_self] using hδ)
        have hCardIns : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hzNot
        have hB1 := hCardBound S hS; have hB2 := hCardBound (insert z S) (hInsPack hS hzB hFar)
        rw [hCardIns] at hB2
        obtain ⟨M₀, hSub, hM₀Pack, hM₀Cov⟩ :=
          ih (insert z S) (hInsPack hS hzB hFar) (by rw [hCardIns]; omega)
        exact ⟨M₀, (Finset.subset_insert z S).trans hSub, hM₀Pack, hM₀Cov⟩
  have hZeroPack : isPack {0} :=
    ⟨fun w hw ↦ Finset.mem_singleton.mp hw ▸ Metric.mem_closedBall_self hR.le,
     fun w₁ hw₁ w₂ hw₂ hne ↦ False.elim (hne ((Finset.mem_singleton.mp hw₁).trans
       (Finset.mem_singleton.mp hw₂).symm))⟩
  obtain ⟨M₀, hSub0, hM₀Pack, hM₀Cov⟩ := hGrow N {0} hZeroPack (Nat.sub_le N 1)
  exact ⟨M₀, ⟨0, hSub0 (Finset.mem_singleton_self 0)⟩, hM₀Pack.1, hM₀Pack.2, hM₀Cov⟩

private lemma card_ge_of_maximal_separated_closedBall {d : ℕ} (hd : 1 ≤ d) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ)
    (M₀ : Finset (EuclideanSpace ℝ (Fin d)))
    (hCov : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∃ w ∈ M₀, dist z w < δ) :
    (R / δ) ^ d ≤ (M₀.card : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  open MeasureTheory in
  have hSubUnion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      ⋃ w ∈ M₀, Metric.closedBall w δ := fun z hz ↦ by
    obtain ⟨w, hw, hlt⟩ := hCov z hz
    exact Set.mem_iUnion₂.mpr ⟨w, hw, Metric.mem_closedBall.mpr hlt.le⟩
  have hMeasLe : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
      ∑ w ∈ M₀, volume (Metric.closedBall w δ) :=
    (measure_mono hSubUnion).trans (measure_biUnion_finset_le M₀ _)
  simp only [EuclideanSpace.volume_closedBall, Fintype.card_fin] at hMeasLe
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hMeasLe
  have hGamPos : 0 < Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    have : 0 < Real.Gamma (d / 2 + 1) := Real.Gamma_pos_of_pos (by positivity); positivity
  have hCancel := (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr hGamPos).ne' ENNReal.ofReal_ne_top).mp hMeasLe
  rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_pow hδ.le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hCancel
  rw [div_pow, div_le_iff₀ (by positivity)]; exact hCancel

private noncomputable def mcshaneWhitneyExtend {d : ℕ}
    (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (L α : ℝ) (vals : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.sup' hM fun w' ↦ max 0 (min α (vals w' - L * dist w w'))

private lemma mcshaneWhitneyExtend_mem_Icc {d : ℕ}
    (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty) {L α : ℝ} (hα1 : α ≤ 1)
    (vals : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    mcshaneWhitneyExtend M hM L α vals w ∈ Set.Icc (0 : ℝ) 1 := by
  have ⟨w₀, hw₀⟩ := hM; dsimp [mcshaneWhitneyExtend]
  exact ⟨(le_max_left 0 _).trans
    (Finset.le_sup' (fun w' ↦ max 0 (min α (vals w' - L * dist w w'))) hw₀),
    Finset.sup'_le hM (fun w' ↦ max 0 (min α (vals w' - L * dist w w'))) fun w' _ ↦
      max_le (by linarith) ((min_le_left _ _).trans hα1)⟩

private lemma mcshaneWhitneyExtend_lipschitz {d : ℕ}
    (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty) {L α : ℝ} (hL : 0 ≤ L)
    (vals : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    |mcshaneWhitneyExtend M hM L α vals w₁ - mcshaneWhitneyExtend M hM L α vals w₂| ≤
      L * dist w₁ w₂ := by
  have hOneSide : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin d),
      mcshaneWhitneyExtend M hM L α vals u₁ ≤
        mcshaneWhitneyExtend M hM L α vals u₂ + L * dist u₁ u₂ := by
    intro u₁ u₂; dsimp [mcshaneWhitneyExtend]
    refine Finset.sup'_le hM (fun w' ↦ max 0 (min α (vals w' - L * dist u₁ w'))) fun w' hw' ↦ ?_
    have hMulDist : L * dist u₂ w' ≤ L * dist u₁ u₂ + L * dist u₁ w' := by
      have hTri : dist u₂ w' ≤ dist u₁ u₂ + dist u₁ w' := by
        rw [dist_comm u₁ u₂]; exact dist_triangle u₂ u₁ w'
      have := mul_le_mul_of_nonneg_left hTri hL; linarith
    have hNonneg : 0 ≤ L * dist u₁ u₂ := mul_nonneg hL dist_nonneg
    have hTerm : max 0 (min α (vals w' - L * dist u₁ w')) ≤
        max 0 (min α (vals w' - L * dist u₂ w')) + L * dist u₁ u₂ := by
      refine max_le (by linarith [le_max_left (0 : ℝ) (min α (vals w' - L * dist u₂ w'))]) ?_
      by_cases hMin : α ≤ vals w' - L * dist u₂ w'
      · exact ((min_le_left _ _).trans ((le_min le_rfl hMin).trans (le_max_right _ _))).trans
          (by linarith)
      · push Not at hMin
        rw [min_eq_right hMin.le]
        linarith [min_le_right α (vals w' - L * dist u₁ w'),
          le_max_right (0 : ℝ) (vals w' - L * dist u₂ w')]
    have hSup := Finset.le_sup' (fun w' ↦ max 0 (min α (vals w' - L * dist u₂ w'))) hw'
    linarith
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hOneSide w₁ w₂], by rw [dist_comm]; linarith [hOneSide w₂ w₁]⟩

private lemma mcshaneWhitneyExtend_eq_of_mem {d : ℕ}
    (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    {L α : ℝ} (hL : 0 < L)
    (hSep : ∀ w₁ ∈ M, ∀ w₂ ∈ M, w₁ ≠ w₂ → α / L ≤ dist w₁ w₂)
    {vals : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVals : ∀ w ∈ M, vals w ∈ Set.Icc (0 : ℝ) α)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ M) :
    mcshaneWhitneyExtend M hM L α vals w = vals w := by
  refine le_antisymm ?_ ?_
  · dsimp [mcshaneWhitneyExtend]
    refine Finset.sup'_le hM (fun w' ↦ max 0 (min α (vals w' - L * dist w w'))) fun w' hw' ↦ ?_
    by_cases hEq : w' = w
    · subst hEq; simp only [dist_self, mul_zero, sub_zero]
      rw [min_eq_right (hVals w' hw').2, max_eq_right (hVals w' hw').1]
    · have hDist : α ≤ L * dist w w' := by
        have := (div_le_iff₀ hL).mp (hSep w hw w' hw' (Ne.symm hEq)); linarith
      have hMinLe0 : min α (vals w' - L * dist w w') ≤ 0 :=
        (min_le_right _ _).trans (by linarith [(hVals w' hw').2])
      rw [max_eq_left hMinLe0]; exact (hVals w hw).1
  · dsimp [mcshaneWhitneyExtend]
    refine le_trans ?_ (Finset.le_sup' (fun w' ↦ max 0 (min α (vals w' - L * dist w w'))) hw)
    simp only [dist_self, mul_zero, sub_zero]
    rw [min_eq_right (hVals w hw).2, max_eq_right (hVals w hw).1]

private lemma sum_seqProb_filter_forall_eq {T : ℕ} (u : Fin T → ℝ)
    (I : Finset (Fin T)) (b₀ : Bool) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ ∀ t ∈ I, y t = b₀), seqProb u y) =
      ∏ t ∈ I, bernProb (u t) b₀ := by
  let step : Fin T → Bool → ℝ := fun t b ↦ if t ∈ I ∧ b ≠ b₀ then 0 else bernProb (u t) b
  have hLhs :
      (∑ y : Fin T → Bool, ∏ t : Fin T, step t (y t)) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ ∀ t ∈ I, y t = b₀), seqProb u y := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ t ∈ I, y t = b₀
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy), seqProb_def]
      exact Finset.prod_congr rfl fun t _ ↦
        ite_eq_right_iff.mpr fun ⟨htI, hne⟩ ↦ False.elim (hne (hy t htI))
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)]
      push Not at hy; rcases hy with ⟨t₀, ht₀I, ht₀ne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t₀)
        (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht₀I, ht₀ne⟩))
  have hRhs : (∏ t : Fin T, ∑ b : Bool, step t b) = ∏ t ∈ I, bernProb (u t) b₀ := by
    have hEach : ∀ t : Fin T,
        (∑ b : Bool, step t b) = if t ∈ I then bernProb (u t) b₀ else 1 := fun t ↦ by
      by_cases htI : t ∈ I
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htI)]; cases b₀ <;> simp [step, htI]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htI h)]; simp [step, htI]
    simp_rw [hEach, ← Finset.prod_filter]; congr 1; ext t; simp
  rw [← hLhs, (Fintype.prod_sum step).symm, hRhs]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hInter := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hNonneg : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

private lemma hamming_code_shtarkov_lower {m T : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (code : Fin m → (Fin T → Bool))
    (hCodeSep : ∀ i j : Fin m, i ≠ j →
      T ≤ 4 * (Finset.univ.filter (fun t : Fin T ↦ code i t ≠ code j t)).card)
    (hErrSmall : (m : ℝ) * Real.exp (-α * T / 8) ≤ 1 / 2) :
    (m : ℝ) / 2 ≤ ∑ y : Fin T → Bool, ⨆ i : Fin m,
      seqProb (fun t : Fin T ↦ if code i t then α else 0) y := by
  let u : Fin m → Fin T → ℝ := fun i t ↦ if code i t then α else 0
  let pDist : Fin m → (Fin T → Bool) → ℝ := fun i y ↦ seqProb (u i) y
  have hpNonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ y : Fin T → Bool, 0 ≤ pDist i y :=
    fun i _ y ↦ seqProb_nonneg (fun t ↦ by by_cases hc : code i t <;> simp [u, hc, hα0, hα1]) y
  have hpSum : ∀ i ∈ (Finset.univ : Finset (Fin m)), (∑ y : Fin T → Bool, pDist i y) = 1 :=
    fun i _ ↦ sum_seqProb_evalFixedStrategy (fun t _ ↦ u i t)
  have hFalseTail : ∀ (i : Fin m) (J : Finset (Fin T)),
      (∀ t ∈ J, code i t = true) → T ≤ 8 * J.card →
      (∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ ∀ t ∈ J, y t = false), pDist i y) ≤
        Real.exp (-α * T / 8) := by
    intro i J hJTrue hJBig
    have hEach : ∀ t ∈ J, bernProb (u i t) false = 1 - α := fun t ht ↦ by
      simp [u, hJTrue t ht, bernProb_false]
    rw [sum_seqProb_filter_forall_eq (u i) J false, Finset.prod_congr rfl hEach, Finset.prod_const]
    have h1aNonneg : (0 : ℝ) ≤ 1 - α := by linarith
    have h1aLeExp : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have h8 : (T : ℝ) ≤ 8 * (J.card : ℝ) := by exact_mod_cast hJBig
    exact ((pow_le_pow_left₀ h1aNonneg h1aLeExp J.card).trans_eq
      (by rw [← Real.exp_nat_mul])).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hZeroOutside : ∀ (i : Fin m) (J : Finset (Fin T)),
      (∀ t ∈ J, code i t = false) →
      (∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ ¬∀ t ∈ J, y t = false), pDist i y) = 0 := by
    intro i J hJFalse; refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyNot : ¬∀ t ∈ J, y t = false := (Finset.mem_filter.mp hy).2
    push Not at hyNot; rcases hyNot with ⟨t₀, ht₀J, hyTrue⟩
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    simp [u, hJFalse t₀ ht₀J, Bool.eq_true_of_not_eq_false hyTrue]
  have hPairTest : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      ∃ A : Finset (Fin T → Bool),
        (∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ A), pDist i₁ y) ≤ Real.exp (-α * T / 8) ∧
        (∑ y ∈ Finset.univ.filter (fun y ↦ y ∈ A), pDist i₂ y) ≤ Real.exp (-α * T / 8) := by
    intro i₁ i₂ hiNe
    let I : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ code i₁ t ≠ code i₂ t)
    have hHam : T ≤ 4 * I.card := hCodeSep i₁ i₂ hiNe
    let I₀ : Finset (Fin T) := I.filter (fun t ↦ code i₁ t = false)
    let I₁ : Finset (Fin T) := I.filter (fun t ↦ code i₁ t = true)
    have hPartI : I₀.card + I₁.card = I.card := by
      have hNot : I.filter (fun t ↦ ¬code i₁ t = false) = I₁ := by ext t; simp [I₁]
      rw [← hNot]; exact Finset.card_filter_add_card_filter_not (fun t ↦ code i₁ t = false)
    by_cases hI₀Big : T ≤ 8 * I₀.card
    · let A := Finset.univ.filter (fun y : Fin T → Bool ↦ ∀ t ∈ I₀, y t = false)
      refine ⟨A, ?_, ?_⟩
      · have hEq : Finset.univ.filter (fun y ↦ y ∉ A) =
            Finset.univ.filter (fun y : Fin T → Bool ↦ ¬∀ t ∈ I₀, y t = false) := by ext y; simp [A]
        rw [hEq, hZeroOutside i₁ I₀ fun t ht ↦ (Finset.mem_filter.mp ht).2]
        exact (Real.exp_pos _).le
      · have hEq : Finset.univ.filter (fun y ↦ y ∈ A) =
            Finset.univ.filter (fun y : Fin T → Bool ↦ ∀ t ∈ I₀, y t = false) := by ext y; simp [A]
        rw [hEq]; refine hFalseTail i₂ I₀ (fun t ht ↦ ?_) hI₀Big
        have htMem := Finset.mem_filter.mp ht; have htDiff := (Finset.mem_filter.mp htMem.1).2
        have ht1 := htMem.2; cases h2 : code i₂ t <;> simp_all
    · have hI₁Big : T ≤ 8 * I₁.card := by omega
      let A := Finset.univ.filter (fun y : Fin T → Bool ↦ ¬∀ t ∈ I₁, y t = false)
      refine ⟨A, ?_, ?_⟩
      · have hEq : Finset.univ.filter (fun y ↦ y ∉ A) =
            Finset.univ.filter (fun y : Fin T → Bool ↦ ∀ t ∈ I₁, y t = false) := by ext y; simp [A]
        rw [hEq]; exact hFalseTail i₁ I₁ (fun t ht ↦ (Finset.mem_filter.mp ht).2) hI₁Big
      · have hEq : Finset.univ.filter (fun y ↦ y ∈ A) =
            Finset.univ.filter (fun y : Fin T → Bool ↦ ¬∀ t ∈ I₁, y t = false) := by ext y; simp [A]
        rw [hEq, hZeroOutside i₂ I₁ fun t ht ↦ ?_]
        · exact (Real.exp_pos _).le
        · have htMem := Finset.mem_filter.mp ht; have htDiff := (Finset.mem_filter.mp htMem.1).2
          have ht1 := htMem.2; cases h2 : code i₂ t <;> simp_all
  choose ATest hATest using hPairTest
  let ASym : (i j : Fin m) → i ≠ j → Finset (Fin T → Bool) := fun i j hij ↦
    if hlt : i < j then ATest i j hij else Finset.univ \ ATest j i hij.symm
  have hASym_disj : ∀ (i j : Fin m) (hij : i ≠ j) (y : Fin T → Bool),
      y ∈ ASym i j hij → y ∉ ASym j i hij.symm := by
    intro i j hij y hy; by_cases hlt : i < j
    · have h1 : ASym i j hij = ATest i j hij := by dsimp [ASym]; split_ifs; rfl
      have h2 : ASym j i hij.symm = Finset.univ \ ATest i j hij := by
        dsimp [ASym]; split_ifs with hgt <;> [exact absurd hgt (not_lt.mpr hlt.le); rfl]
      rw [h1] at hy; rw [h2]; simp [hy]
    · have h1 : ASym i j hij = Finset.univ \ ATest j i hij.symm := by dsimp [ASym]; split_ifs; rfl
      have h2 : ASym j i hij.symm = ATest j i hij.symm := by
        have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm; dsimp [ASym]; split_ifs; rfl
      rw [h1] at hy; rw [h2]; exact (Finset.mem_sdiff.mp hy).2
  have hASym_err : ∀ (i j : Fin m) (hij : i ≠ j),
      (∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ y ∉ ASym i j hij), pDist i y) ≤
        Real.exp (-α * T / 8) := by
    intro i j hij; dsimp [ASym]; split_ifs with hlt
    · exact (hATest i j hij).1
    · have hFilterEq :
          Finset.univ.filter (fun y : Fin T → Bool ↦ y ∉ Finset.univ \ ATest j i hij.symm) =
          Finset.univ.filter (fun y : Fin T → Bool ↦ y ∈ ATest j i hij.symm) := by ext y; simp
      rw [hFilterEq]; exact (hATest j i hij.symm).2
  let idx0 : Fin m := ⟨0, hm⟩
  let Φ : (Fin T → Bool) → Fin m := fun y ↦
    let cand := Finset.univ.filter fun i : Fin m ↦
      ∀ (j : Fin m) (hj : j ≠ i), y ∈ ASym i j hj.symm
    if hCand : cand.Nonempty then cand.min' hCand else idx0
  have hErrBound : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ Φ y ≠ i), pDist i y) ≤
        (m : ℝ) * Real.exp (-α * T / 8) := by
    intro i _
    have hSub :
        Finset.univ.filter (fun y : Fin T → Bool ↦ Φ y ≠ i) ⊆
          Finset.univ.biUnion fun j : {j : Fin m // j ≠ i} ↦
            Finset.univ.filter fun y : Fin T → Bool ↦ y ∉ ASym i j.1 j.2.symm := by
      intro y hy; have hPhiNe : Φ y ≠ i := (Finset.mem_filter.mp hy).2
      have hNotAll : ¬∀ (j : Fin m) (hj : j ≠ i), y ∈ ASym i j hj.symm := by
        intro hAll
        let cand := Finset.univ.filter fun i' : Fin m ↦
          ∀ (j : Fin m) (hj : j ≠ i'), y ∈ ASym i' j hj.symm
        have hCandNonempty : cand.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hAll⟩⟩
        have hMinMem := Finset.mem_filter.mp (Finset.min'_mem cand hCandNonempty)
        have hEqI : cand.min' hCandNonempty = i := by
          by_contra hMinNe
          exact hASym_disj i (cand.min' hCandNonempty) (Ne.symm hMinNe) y
            (hAll (cand.min' hCandNonempty) hMinNe) (hMinMem.2 i (Ne.symm hMinNe))
        have hPhiEq : Φ y = i := by
          change (if hCand : cand.Nonempty then cand.min' hCand else idx0) = i
          split_ifs; exact hEqI
        exact hPhiNe hPhiEq
      push Not at hNotAll; rcases hNotAll with ⟨j, hjNe, hyNotA⟩
      exact Finset.mem_biUnion.mpr ⟨⟨j, hjNe⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyNotA⟩⟩
    calc
      (∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ Φ y ≠ i), pDist i y) ≤
          ∑ y ∈ Finset.univ.biUnion (fun j : {j : Fin m // j ≠ i} ↦
            Finset.univ.filter fun y : Fin T → Bool ↦ y ∉ ASym i j.1 j.2.symm), pDist i y :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun y _ _ ↦ hpNonneg i (Finset.mem_univ i) y
      _ ≤ ∑ j : {j : Fin m // j ≠ i},
          ∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool ↦ y ∉ ASym i j.1 j.2.symm), pDist i y :=
        sum_biUnion_le_of_nonneg _ _ _ fun y ↦ hpNonneg i (Finset.mem_univ i) y
      _ ≤ ∑ _j : {j : Fin m // j ≠ i}, Real.exp (-α * T / 8) :=
        Finset.sum_le_sum fun j _ ↦ hASym_err i j.1 j.2.symm
      _ = (Fintype.card {j : Fin m // j ≠ i} : ℝ) * Real.exp (-α * T / 8) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (m : ℝ) * Real.exp (-α * T / 8) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans (by simp))) (Real.exp_pos _).le
  have hIdent := lem4_shtarkov_ge_of_identifiable
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) pDist hpNonneg hpSum Φ hErrBound
  simp only [Finset.card_univ, Fintype.card_fin] at hIdent
  have hmNonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hFinal : (m : ℝ) / 2 ≤
      ∑ y : Fin T → Bool, ⨆ j : {x // x ∈ (Finset.univ : Finset (Fin m))}, pDist j.1 y := by
    nlinarith
  refine hFinal.trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let eUniv : {x // x ∈ (Finset.univ : Finset (Fin m))} ≃ Fin m :=
    { toFun := Subtype.val, invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact eUniv.iSup_congr fun _ ↦ rfl

private lemma four_lt_log_of_ge_64 {x : ℝ} (hx : 64 ≤ x) : 4 < Real.log x := by
  have hStep : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
  have hPow : (19 / 20 : ℝ) ^ 20 ≤ Real.exp (-(1 : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) hStep 20).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hExp1 : Real.exp 1 ≤ (280 / 100 : ℝ) := by
    have hInv : Real.exp 1 ≤ (20 / 19 : ℝ) ^ 20 := by
      rw [← inv_le_inv₀ (by positivity) (Real.exp_pos _), ← Real.exp_neg, ← inv_pow]
      exact (show ((20 / 19 : ℝ)⁻¹) ^ 20 = (19 / 20 : ℝ) ^ 20 by norm_num).trans_le hPow
    exact hInv.trans (by norm_num)
  have hExp4 : Real.exp 4 < 64 :=
    ((show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le hExp1 4)).trans_lt (by norm_num)
  rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
  exact hExp4.trans_le hx

/-! ### 4. Lipschitz Parametric Minimax Regret Lower Bound (Theorem 3 `\label{th3}`) -/

/-- Theorem 3 (`\label{th3}` / `\label{eq-th3}`, lines 880–888 & Appendix C lines 1253–1320):
for any $d \ge 1$, $R > 0$, $L > 0$, and $T \in \mathbb{N}$ satisfying $R L T / d \ge 64$ and
$T \ge 16 d \log(R L T) + 1$, there exists an $L$-Lipschitz function
$f : \mathbb{R}^d \times \mathbb{R}^d \to [0, 1]$ (with respect to the Euclidean metric on
$\mathcal{B}_2^d(R)$) whose sequential minimax regret satisfies
$$r_T^a(\mathcal{H}_f) \ge d \log\left(\frac{R L T}{d}\right) - d \log 64 - d \log \log(R L T).$$ -/
theorem th3_lipschitz_seqRegret_ge {d T : ℕ} (hd : 1 ≤ d) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hScale : 64 ≤ R * L * T / d)
    (hT : (T : ℝ) ≥ 16 * d * Real.log (R * L * T) + 1) :
    ∃ f : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ,
      (∀ w x, f w x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x w₁ w₂, |f w₁ x - f w₂ x| ≤ L * dist w₁ w₂) ∧
      d * Real.log (R * L * T / d) - d * Real.log 64 - d * Real.log (Real.log (R * L * T)) ≤
        seqRegret T {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, h = f w} := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hRLT_ge_64d : 64 * (d : ℝ) ≤ R * L * T := by rwa [le_div_iff₀ hdPos] at hScale
  have hRLT_ge_64 : (64 : ℝ) ≤ R * L * T := by nlinarith
  have hLogRLT_gt_4 : 4 < Real.log (R * L * T) := four_lt_log_of_ge_64 hRLT_ge_64
  have hTPosR : (0 : ℝ) < T := by nlinarith
  have hTPos : 0 < T := Nat.cast_lt.mp (show ((0 : ℕ) : ℝ) < T by simpa using hTPosR)
  let B : ℝ := R * L * T / (32 * d * Real.log (R * L * T))
  have hBPos : 0 < B := by positivity
  have hRhsEq :
      (d : ℝ) * Real.log (R * L * T / d) - (d : ℝ) * Real.log 64 -
        (d : ℝ) * Real.log (Real.log (R * L * T)) = (d : ℝ) * Real.log (B / 2) := by
    have hLogB : Real.log (B / 2) =
        Real.log (R * L * T / d) - Real.log 64 - Real.log (Real.log (R * L * T)) := by
      have hDivEq : B / 2 = (R * L * T / d) / 64 / Real.log (R * L * T) := by dsimp [B]; ring
      rw [hDivEq, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by norm_num)]
    rw [hLogB]; ring
  by_cases hB2 : B < 2
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ ↦ by simp [mul_nonneg hL.le dist_nonneg], ?_⟩
    have hRhsNeg : (d : ℝ) * Real.log (B / 2) < 0 :=
      mul_neg_of_pos_of_neg hdPos (Real.log_neg (by positivity) (by linarith))
    have hHNonempty :
        {h : (Fin d → ℝ) → ℝ |
          ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, h = fun _ ↦ 0}.Nonempty :=
      ⟨fun _ ↦ 0, 0, Metric.mem_closedBall_self hR.le, rfl⟩
    have hHBound :
        ∀ h ∈ {h : (Fin d → ℝ) → ℝ |
          ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, h = fun _ ↦ 0},
        ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by rintro _ ⟨w, _, rfl⟩ x; exact ⟨le_rfl, zero_le_one⟩
    have hRegNonneg :
        0 ≤ seqRegret T {h : (Fin d → ℝ) → ℝ |
          ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, h = fun _ ↦ 0} := by
      have hx0 : Fin T → (Fin d → ℝ) := fun _ _ ↦ 0
      exact (Real.log_one.symm.trans_le
        (Real.log_le_log zero_lt_one (one_le_shtarkovSum hHNonempty hHBound hx0))).trans
        (log_shtarkovSum_le_seqRegret hHNonempty hHBound hx0)
    rw [hRhsEq]; linarith
  · push Not at hB2
    let α : ℝ := 16 * d * Real.log (R * L * T) / T
    have hαPos : 0 < α := by positivity
    have hαLtOne : α < 1 := by dsimp [α]; rw [div_lt_one hTPosR]; linarith
    have hRatioEq : L * R / α = 2 * B := by
      dsimp [α, B]; field_simp [hdPos.ne', hLogRLT_gt_4.ne', hTPosR.ne']; ring
    let δ : ℝ := α / L
    have hδPos : 0 < δ := div_pos hαPos hL
    obtain ⟨M₀, _, hM₀Sub, hM₀Sep, hM₀Cov⟩ := exists_maximal_separated_finset hd hR hδPos
    have hM₀CardGe : (2 * B) ^ d ≤ (M₀.card : ℝ) := by
      have hGe := card_ge_of_maximal_separated_closedBall hd hR hδPos M₀ hM₀Cov
      have hRδ : R / δ = L * R / α := by dsimp [δ]; field_simp [hL.ne', hαPos.ne']
      rwa [hRδ, hRatioEq] at hGe
    let kTarget : ℕ := Nat.floor ((2 * B) ^ d)
    have h2BdGe4 : (4 : ℝ) ≤ (2 * B) ^ d := (pow_one (4 : ℝ)).symm.trans_le
      ((pow_le_pow_right₀ (by norm_num) hd).trans (pow_le_pow_left₀ (by norm_num) (by linarith) d))
    have hkTargetGe4 : 4 ≤ kTarget := Nat.le_floor h2BdGe4
    have hkTargetLeM₀ : kTarget ≤ M₀.card :=
      Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans hM₀CardGe)
    obtain ⟨M, hMSubM₀, hMCard⟩ := Finset.exists_subset_card_eq hkTargetLeM₀
    have hMNonempty : M.Nonempty := Finset.card_pos.mp (by omega)
    have hMCardLe2Bd : (M.card : ℝ) ≤ (2 * B) ^ d := hMCard ▸ Nat.floor_le (by positivity)
    have hMCardGeHalf2Bd : (2 * B) ^ d / 2 ≤ (M.card : ℝ) := by
      rw [hMCard]; linarith [Nat.sub_one_lt_floor ((2 * B) ^ d)]
    have h2BEq : 2 * B = R * L * T / (16 * d * Real.log (R * L * T)) := by dsimp [B]; ring
    have h2BLe : 2 * B ≤ R * L * T := by
      rw [h2BEq]; exact div_le_self (by positivity) (by nlinarith [hd1, hLogRLT_gt_4])
    have hMCardLeRLTd : (M.card : ℝ) ≤ (R * L * T) ^ d :=
      hMCardLe2Bd.trans (pow_le_pow_left₀ (by positivity) h2BLe d)
    have h2dLog : (2 : ℝ) * (d : ℝ) * Real.log (R * L * T) =
        ((2 * d : ℕ) : ℝ) * Real.log (R * L * T) := by push_cast; ring
    have hCodeCond : (M.card : ℝ) ^ 2 * Real.exp (-(T : ℝ) / 8) < 1 := by
      have hSqLe : (M.card : ℝ) ^ 2 ≤ (R * L * T) ^ (2 * d) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hMCardLeRLTd 2).trans_eq
          (by rw [← pow_mul, mul_comm d 2])
      have hExpEq : (R * L * T) ^ (2 * d) * Real.exp (-(T : ℝ) / 8) =
          Real.exp (2 * d * Real.log (R * L * T) + -(T : ℝ) / 8) := by
        rw [Real.exp_add, h2dLog, Real.exp_nat_mul, Real.exp_log (by linarith)]
      exact ((mul_le_mul_of_nonneg_right hSqLe (Real.exp_pos _).le).trans_eq hExpEq).trans_lt
        ((Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero)
    obtain ⟨code, hCodeSep⟩ := lem5_exists_hamming_separated_code hCodeCond
    have hErrSmall : (M.card : ℝ) * Real.exp (-α * T / 8) ≤ 1 / 2 := by
      have hAlphaT : -α * T / 8 = -(2 * d * Real.log (R * L * T)) := by
        dsimp [α]; field_simp [hTPosR.ne']; ring
      have hExpAlpha : Real.exp (-α * T / 8) = ((R * L * T) ^ (2 * d))⁻¹ := by
        rw [hAlphaT, Real.exp_neg, h2dLog, Real.exp_nat_mul, Real.exp_log (by linarith)]
      have hMLe2B : (M.card : ℝ) ≤ (R * L * T) ^ d / (16 * d * Real.log (R * L * T)) ^ d := by
        rw [← div_pow, ← h2BEq]; exact hMCardLe2Bd
      have hDenGe : (64 : ℝ) ^ d ≤ (16 * d * Real.log (R * L * T)) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by nlinarith [hd1, hLogRLT_gt_4]) d
      rw [hExpAlpha]; have hRLT2dPos : (0 : ℝ) < (R * L * T) ^ (2 * d) := by positivity
      calc
        (M.card : ℝ) * ((R * L * T) ^ (2 * d))⁻¹ ≤
            ((R * L * T) ^ d / (16 * d * Real.log (R * L * T)) ^ d) *
              ((R * L * T) ^ (2 * d))⁻¹ := mul_le_mul_of_nonneg_right hMLe2B (by positivity)
        _ ≤ ((R * L * T) ^ (2 * d) / (16 * d * Real.log (R * L * T)) ^ d) *
              ((R * L * T) ^ (2 * d))⁻¹ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)) (by positivity)
        _ = ((16 * d * Real.log (R * L * T)) ^ d)⁻¹ := by field_simp [hRLT2dPos.ne']
        _ ≤ ((64 : ℝ) ^ d)⁻¹ := inv_anti₀ (by positivity) hDenGe
        _ ≤ ((64 : ℝ) ^ 1)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) hd)
        _ ≤ 1 / 2 := by norm_num
    have hCodeShtarkov := hamming_code_shtarkov_lower hMNonempty.card_pos hαPos.le hαLtOne.le
      code hCodeSep hErrSmall
    let eM : Fin M.card ≃ M := M.equivFin.symm
    let xPts : Fin T → (Fin d → ℝ) := fun t _ ↦ (t.1 : ℝ)
    have hxPtsInj : Function.Injective xPts := fun t₁ t₂ hEq ↦
      Fin.ext (Nat.cast_injective (congrFun hEq ⟨0, hd⟩))
    let uVal : EuclideanSpace ℝ (Fin d) → Fin T → ℝ := fun w t ↦
      if hw : w ∈ M then (if code (eM.symm ⟨w, hw⟩) t then α else 0) else 0
    let f : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ := fun w z ↦
      if hz : ∃ t : Fin T, xPts t = z then
        mcshaneWhitneyExtend M hMNonempty L α (fun w' ↦ uVal w' hz.choose) w
      else 0
    have hfRange : ∀ w x, f w x ∈ Set.Icc (0 : ℝ) 1 := fun w z ↦ by
      dsimp [f]; split_ifs with hz
      · exact mcshaneWhitneyExtend_mem_Icc M hMNonempty hαLtOne.le _ w
      · exact ⟨le_rfl, zero_le_one⟩
    have hfLip : ∀ x w₁ w₂, |f w₁ x - f w₂ x| ≤ L * dist w₁ w₂ := fun z w₁ w₂ ↦ by
      dsimp [f]; split_ifs with hz
      · exact mcshaneWhitneyExtend_lipschitz M hMNonempty hL.le _ w₁ w₂
      · simp [mul_nonneg hL.le dist_nonneg]
    have hfAgree : ∀ w ∈ M, ∀ t : Fin T, f w (xPts t) = uVal w t := by
      intro w hw t; have hex : ∃ s : Fin T, xPts s = xPts t := ⟨t, rfl⟩
      dsimp [f]; split_ifs; rw [hxPtsInj hex.choose_spec]
      refine mcshaneWhitneyExtend_eq_of_mem M hMNonempty hL
        (fun w₁ hw₁ w₂ hw₂ hne ↦ hM₀Sep w₁ (hMSubM₀ hw₁) w₂ (hMSubM₀ hw₂) hne)
        (fun w' hw' ↦ ?_) hw
      dsimp [uVal]; split_ifs <;> simp [hαPos.le]
    let Hf : Set ((Fin d → ℝ) → ℝ) :=
      {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, h = f w}
    have hHfNonempty : Hf.Nonempty := ⟨f 0, ⟨0, Metric.mem_closedBall_self hR.le, rfl⟩⟩
    have hHfBound : ∀ h ∈ Hf, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨w, _, rfl⟩ x; exact hfRange w x
    have hShtarkovLe :
        (∑ y : Fin T → Bool, ⨆ i : Fin M.card,
          seqProb (fun t : Fin T ↦ if code i t then α else 0) y) ≤ shtarkovSum T Hf xPts := by
      have : Nonempty (Fin M.card) := Fin.pos_iff_nonempty.mp hMNonempty.card_pos
      have : Nonempty Hf := hHfNonempty.to_subtype
      change (∑ y : Fin T → Bool, ⨆ i : Fin M.card,
          seqProb (fun t : Fin T ↦ if code i t then α else 0) y) ≤
        ∑ y : Fin T → Bool, ⨆ h : Hf, expertProb h.1 xPts y
      refine Finset.sum_le_sum fun y _ ↦ ciSup_le fun i ↦ ?_
      let w : EuclideanSpace ℝ (Fin d) := (eM i).1; have hwM : w ∈ M := (eM i).2
      have hProbEq :
          seqProb (fun t : Fin T ↦ if code i t then α else 0) y = expertProb (f w) xPts y := by
        rw [expertProb_def, seqProb_def, seqProb_def]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [hfAgree w hwM t]; dsimp [uVal]; split_ifs <;> simp_all [w]
      rw [hProbEq]; exact le_ciSup (f := fun h : Hf ↦ expertProb h.1 xPts y)
        (bddAbove_expertProb hHfBound xPts y) ⟨f w, w, hM₀Sub w (hMSubM₀ hwM), rfl⟩
    have h2PowGe2 : (2 : ℝ) ≤ 2 ^ d :=
      (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
    have hHalfMGe : (B / 2) ^ d ≤ (M.card : ℝ) / 2 :=
      ((div_pow B 2 d).trans_le
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2PowGe2)).trans
        ((by nlinarith [show (0 : ℝ) ≤ B ^ d by positivity] :
          B ^ d / 2 ≤ (2 ^ d * B ^ d) / 4).trans
          ((by rw [mul_pow]; ring : (2 ^ d * B ^ d) / 4 = ((2 * B) ^ d / 2) / 2).trans_le
            (div_le_div_of_nonneg_right hMCardGeHalf2Bd (by norm_num))))
    exact ⟨f, hfRange, hfLip, hRhsEq ▸
      ((Real.log_pow _ _).symm.trans_le (Real.log_le_log (by positivity) hHalfMGe)).trans
        ((Real.log_le_log (by positivity) (hCodeShtarkov.trans hShtarkovLe)).trans
          (log_shtarkovSum_le_seqRegret hHfNonempty hHfBound xPts))⟩

end Papers.arxiv_2205_03728
