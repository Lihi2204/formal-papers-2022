module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii, Nikolay V. Proskurin,
   "Polynomial Threshold Functions for Decision Lists", arXiv:2207.09371,
   https://arxiv.org/abs/2207.09371, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09371.BooleanCube
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decision Lists on Hamming Balls: Upper and Lower Bounds

This module formalizes Section 4 (upper and lower bounds on Hamming balls $\{0, 1\}^n_{\le k}$)
and Beigel's full-cube lower bound (Theorem , Section 3, lines 214–216) of
Podolskii and Proskurin, *Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`).

## Main results

* `Papers.arxiv_2207_09371.modifiedDecisionList_hammingBall_zero_counterexample`: counterexample
  to the literal $p(0^n) = 0$ clause in the Hamming-ball approximation theorem (Section 4.1,
  line 240).
* `Papers.arxiv_2207_09371.approximate_modifiedDecisionList_hammingBall`: Theorem (Section 4.1,
  lines 239–241), $\varepsilon$-approximation of modified decision lists on $\{0, 1\}^n_{\le k}$
  with degree $O(\sqrt{k})$ and weight $n^{O(\sqrt{k})}$ (with sharp vanishing repair).
* `Papers.arxiv_2207_09371.ptf_decisionList_hammingBall`: Corollary
  (Section 4.1, lines 251–253), integer PTF for decision lists on $\{0, 1\}^n_{\le k}$ of degree
  $O(\sqrt{k})$ and weight $n^{O(\sqrt{k})}$.
* `Papers.arxiv_2207_09371.oddMaxBit_hammingBall_weight_lower_bound_nat`,
  `Papers.arxiv_2207_09371.oddMaxBit_hammingBall_weight_lower_bound`: Theorem
  (Section 4.2, lines 270–272), $|||p||| = 2^{\Omega(n / d^2)}$ for degree-$d$ integer PTFs
  computing $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ on $\{0, 1\}^n_{\le k}$ when $6 d^2 + 1 \le k$.
* `Papers.arxiv_2207_09371.beigel_oddMaxBit_weight_lower_bound`: Theorem
  (Section 3, lines 214–216), Beigel's lower bound $|||p||| = 2^{\Omega(n / d^2)}$ on the full
  Boolean cube $\{0, 1\}^n$.
-/

public section

namespace Papers.arxiv_2207_09371

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Section 4.1: Upper Bounds on Hamming Balls $\{0, 1\}^n_{\le k}$ -/

/-- Counterexample to the literal $p(0^n) = 0$ clause in the Hamming-ball approximation theorem
(Section 4.1, line 240): since $0^n \in \{0, 1\}^n_{\le k}$ for every $k$, the length-1 modified
decision list $L = ((\neg x_0, +1))$ has $L(0^n) = 1$, so no $\varepsilon$-approximator
($\varepsilon < 1$) on $\{0, 1\}^n_{\le k}$ can vanish at $0^n$. -/
theorem modifiedDecisionList_hammingBall_zero_counterexample {n k : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : ε < 1) :
    ∃ L : ModifiedDecisionList n, L.length = 1 ∧
      ∀ p : MvPolynomial (Fin n) ℝ,
        EpsApproxOn (hammingBall n k) ε p L.evalReal →
        MvPolynomial.eval (bitPoint (fun _ : Fin n => false)) p ≠ 0 := by
  let L : ModifiedDecisionList n := ⟨[⟨⟨⟨0, hn⟩, true⟩, false⟩]⟩
  refine ⟨L, by simp [L, ModifiedDecisionList.length_eq_rules_length], fun p hp hzero => ?_⟩
  have h0 := (epsApproxOn_iff.mp hp) (fun _ => false) (zero_mem_hammingBall n k)
  have hev : evalRules L.rules (fun _ => false) = some false := by simp [L]
  have hL0 : L.evalReal (fun _ => false) = 1 := by
    rw [ModifiedDecisionList.evalReal_of_evalRules_some hev, signVal_false]
  rw [hL0, hzero, sub_zero, abs_one] at h0
  linarith

/-- Helper: if a deduplicated modified decision list `L'` has a witness `x' ∈ hammingBall n k`
where all literals before index `i` are false, then for every `x ∈ hammingBall n k` at most
`min n (2 * k)` literals before `i` are true on `x`. -/
private theorem hammingBall_prefix_count_le {n k : ℕ} {L' : ModifiedDecisionList n}
    (hnodup : (L'.rules.map Rule.lit).Nodup) {i : Fin L'.rules.length}
    {x' : BitString n} (hx' : x' ∈ hammingBall n k)
    (hfalse : ∀ j : Fin L'.rules.length, j < i → (L'.rules[j]).lit.eval x' = false)
    {x : BitString n} (hx : x ∈ hammingBall n k) :
    (Finset.univ.filter fun j : Fin L'.rules.length =>
      j < i ∧ (L'.rules[j]).lit.eval x = true).card ≤ min n (2 * k) := by
  classical
  let s := Finset.univ.filter fun j : Fin L'.rules.length =>
    j < i ∧ (L'.rules[j]).lit.eval x = true
  let diff := Finset.univ.filter fun v : Fin n => x v ≠ x' v
  -- The variable map `j ↦ (L'.rules[j]).lit.var` injects `s` into `diff`.
  have hmaps : ∀ j ∈ s, (L'.rules[j]).lit.var ∈ diff := by
    intro j hj
    obtain ⟨hji, htrue⟩ := (Finset.mem_filter.mp hj).2
    have hfx' : (L'.rules[j]).lit.eval x' = false := hfalse j hji
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq => ?_⟩
    have heval : (L'.rules[j]).lit.eval x = (L'.rules[j]).lit.eval x' := by
      cases hb : (L'.rules[j]).lit.negated
      · rw [Literal.eval_of_negated_false hb, Literal.eval_of_negated_false hb, hEq]
      · rw [Literal.eval_of_negated_true hb, Literal.eval_of_negated_true hb, hEq]
    rw [htrue, hfx'] at heval
    exact Bool.noConfusion heval
  have hinj : Set.InjOn (fun j : Fin L'.rules.length => (L'.rules[j]).lit.var)
      (s : Set (Fin L'.rules.length)) := by
    intro j₁ hj₁ j₂ hj₂ hvar
    by_contra hne
    have hlt1 : j₁ < i := (Finset.mem_filter.mp hj₁).2.1
    have hlt2 : j₂ < i := (Finset.mem_filter.mp hj₂).2.1
    have hf1 : (L'.rules[j₁]).lit.eval x' = false := hfalse j₁ hlt1
    have hf2 : (L'.rules[j₂]).lit.eval x' = false := hfalse j₂ hlt2
    have hlit_ne : (L'.rules[j₁]).lit ≠ (L'.rules[j₂]).lit := by
      intro heq
      have hidx : (⟨j₁.1, by simp⟩ : Fin (L'.rules.map Rule.lit).length) = ⟨j₂.1, by simp⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (by simpa using heq)
      have hval : j₁.1 = j₂.1 := Fin.mk.inj hidx
      exact hne (Fin.ext hval)
    have hneg_ne : (L'.rules[j₁]).lit.negated ≠ (L'.rules[j₂]).lit.negated := by
      intro hneg
      exact hlit_ne (Literal.ext hvar hneg)
    -- Two literals on the same variable with opposite polarities cannot both be false at `x'`.
    cases hb1 : (L'.rules[j₁]).lit.negated <;> cases hb2 : (L'.rules[j₂]).lit.negated
    · exact hneg_ne (by rw [hb1, hb2])
    · rw [Literal.eval_of_negated_false hb1] at hf1
      rw [Literal.eval_of_negated_true hb2] at hf2
      have hvar' : (L'.rules[j₁]).lit.var = (L'.rules[j₂]).lit.var := hvar
      rw [hvar'] at hf1
      cases hx'v : x' (L'.rules[j₂]).lit.var <;> simp_all
    · rw [Literal.eval_of_negated_true hb1] at hf1
      rw [Literal.eval_of_negated_false hb2] at hf2
      have hvar' : (L'.rules[j₁]).lit.var = (L'.rules[j₂]).lit.var := hvar
      rw [hvar'] at hf1
      cases hx'v : x' (L'.rules[j₂]).lit.var <;> simp_all
    · exact hneg_ne (by rw [hb1, hb2])
  have hcard_le_diff : s.card ≤ diff.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hdiff_le_n : diff.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hdiff_le_2k : diff.card ≤ 2 * k := by
    have hsub : diff ⊆ (Finset.univ.filter fun v : Fin n => x v = true) ∪
        (Finset.univ.filter fun v : Fin n => x' v = true) := by
      intro v hv
      have hne : x v ≠ x' v := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_union]
      cases hxv : x v <;> cases hx'v : x' v <;> simp_all
    calc diff.card
        ≤ ((Finset.univ.filter fun v : Fin n => x v = true) ∪
            (Finset.univ.filter fun v : Fin n => x' v = true)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun v : Fin n => x v = true).card +
            (Finset.univ.filter fun v : Fin n => x' v = true).card := Finset.card_union_le _ _
      _ = weight x + weight x' := rfl
      _ ≤ k + k := Nat.add_le_add (mem_hammingBall_iff.mp hx) (mem_hammingBall_iff.mp hx')
      _ = 2 * k := by omega
  exact hcard_le_diff.trans (le_min hdiff_le_n hdiff_le_2k)

/-- **Theorem (Section 4.1, lines 239–241)** (with sharp vanishing repair and integer scaling):
For every $\varepsilon > 0$, there exist constants $c_d, c_w > 0$ such that every modified decision
list $L$ of length $h$ on $\{0, 1\}^n$ is $\varepsilon$-approximated on the Hamming ball
$\{0, 1\}^n_{\le k}$ by a real polynomial $p$ of degree at most $c_d \sqrt{k}$ and weight at most
$(\max(n, 2))^{c_w \sqrt{k}}$, vanishing on $\{0, 1\}^n_{\le k}$ wherever $L(x) = 0$, together with
a positive integer $C \le (\max(n, 2))^{c_w \sqrt{k}}$ clearing all denominators of $p$. -/
theorem approximate_modifiedDecisionList_hammingBall {ε : ℝ} (hε : 0 < ε) :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n h k : ℕ) (L : ModifiedDecisionList n), L.length = h →
        ∃ (p : MvPolynomial (Fin n) ℝ) (C : ℕ),
          0 < C ∧
          (p.totalDegree : ℝ) ≤ c_d * Real.sqrt k ∧
          mvPolyWeight p ≤ (max (n : ℝ) 2) ^ (c_w * Real.sqrt k) ∧
          (C : ℝ) ≤ (max (n : ℝ) 2) ^ (c_w * Real.sqrt k) ∧
          EpsApproxOn (hammingBall n k) ε p L.evalReal ∧
          (∀ x ∈ hammingBall n k, L.evalInt x = 0 → MvPolynomial.eval (bitPoint x) p = 0) ∧
          (∃ q : MvPolynomial (Fin n) ℤ,
            MvPolynomial.C (C : ℝ) * p = MvPolynomial.map (Int.castRingHom ℝ) q) := by
  classical
  obtain ⟨u_d, u_w, u_c, hu_d, hu_w, hu_c, hU⟩ := exists_univariate_approximator 2 (half_pos hε)
  set c_d : ℝ := 3 * u_d + 1
  set c_w : ℝ := 3 * u_w + 15 * u_d + 9 * u_c + 4
  refine ⟨c_d, c_w, by positivity, by positivity, fun n h k L _ => ?_⟩
  by_cases hk0 : k = 0
  · -- On `{0, 1}^n_{\le 0} = {0^n}`, the constant polynomial `C (L.evalReal 0^n)` is exact.
    subst hk0
    let c0 : ℤ := L.evalInt (fun _ => false)
    refine ⟨MvPolynomial.C (c0 : ℝ), 1, one_pos, ?_, ?_, ?_, ?_, ?_,
      ⟨MvPolynomial.C c0, by simp⟩⟩
    · simp only [MvPolynomial.totalDegree_C, Nat.cast_zero, Real.sqrt_zero, mul_zero, le_refl]
    · rw [mvPolyWeight_C]
      have h1 : |(c0 : ℝ)| ≤ 1 := by exact_mod_cast L.abs_evalInt_le_one (fun _ => false)
      simpa using h1
    · simp
    · rw [epsApproxOn_iff]
      intro x hx
      have hx0 : x = fun _ => false := by
        funext i
        by_contra hne
        have htrue : x i = true := by cases h' : x i <;> simp_all
        have hpos : 0 < weight x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, htrue⟩⟩
        have hle : weight x ≤ 0 := mem_hammingBall_iff.mp hx
        omega
      subst hx0
      rw [L.evalReal_eq_cast, MvPolynomial.eval_C]
      simp [c0, hε.le]
    · intro x hx hLx0
      have hx0 : x = fun _ => false := by
        funext i
        by_contra hne
        have htrue : x i = true := by cases h' : x i <;> simp_all
        have hpos : 0 < weight x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, htrue⟩⟩
        have hle : weight x ≤ 0 := mem_hammingBall_iff.mp hx
        omega
      subst hx0
      simp [c0, hLx0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hsqrt_k_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hk1
    set L' := L.dedup
    set N := 3 * min n (2 * k)
    obtain ⟨P, C, hCpos, hPdeg, hPwt, hP01, hP2N, hPC, hC_le⟩ := hU N
    let live : Fin L'.rules.length → Prop := fun i =>
      ∃ x' ∈ hammingBall n k, ∀ j : Fin L'.rules.length, j < i → (L'.rules[j]).lit.eval x' = false
    obtain ⟨p, hpdeg, hpwt, hpapp, hpzero, hq_clear⟩ :=
      approx_modifiedDecisionList_core hε hP01 hP2N hPC L' (hammingBall n k) live
        (fun x hxS i _ hprev => ⟨x, hxS, hprev⟩)
        (fun x hxS i hi => by
          obtain ⟨x', hx'S, hfalse⟩ := hi
          have hnd : (L'.rules.map Rule.lit).Nodup := L.nodup_dedup
          have hcnt := hammingBall_prefix_count_le hnd hx'S hfalse hxS
          omega)
    have hN_le_6k : (N : ℝ) ≤ 6 * (k : ℝ) := by
      have : N ≤ 6 * k := by omega
      exact_mod_cast this
    have hsqrtN_le : Real.sqrt N ≤ 3 * Real.sqrt k := by
      calc Real.sqrt N ≤ Real.sqrt (6 * (k : ℝ)) := Real.sqrt_le_sqrt hN_le_6k
        _ = Real.sqrt 6 * Real.sqrt k := Real.sqrt_mul (by norm_num) k
        _ ≤ 3 * Real.sqrt k := by
            have h6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg k]
    set B : ℝ := max (n : ℝ) 2
    have hB2 : 2 ≤ B := le_max_right _ _
    have hB1 : 1 ≤ B := by linarith
    have hBpos : 0 < B := by linarith
    have hL'_le_2B : (L'.rules.length : ℝ) ≤ 2 * B := by
      have h1 : L'.rules.length ≤ 2 * n := L'.length_eq_rules_length ▸ L.length_dedup_le_two_mul
      have h2 : (L'.rules.length : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
      linarith [le_max_left (n : ℝ) 2]
    have hPdeg_le : (P.natDegree : ℝ) ≤ 3 * u_d * Real.sqrt k := by
      calc (P.natDegree : ℝ) ≤ u_d * Real.sqrt N := hPdeg
        _ ≤ u_d * (3 * Real.sqrt k) := by gcongr
        _ = 3 * u_d * Real.sqrt k := by ring
    have hpdeg_r : (p.totalDegree : ℝ) ≤ c_d * Real.sqrt k := by
      have h1 : (p.totalDegree : ℝ) ≤ (P.natDegree : ℝ) + 1 := by exact_mod_cast hpdeg
      simp only [c_d]; nlinarith
    have hN_le_B3 : max (N : ℝ) 2 ≤ B ^ 3 := by
      have hN3n : (N : ℝ) ≤ 3 * (n : ℝ) := by
        have : N ≤ 3 * n := by omega
        exact_mod_cast this
      have h3B : 3 * B ≤ B ^ 3 := by
        have h4 : (4 : ℝ) ≤ B ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
        have : B ^ 3 = B ^ 2 * B := by ring
        nlinarith
      exact max_le ((hN3n.trans (by linarith [le_max_left (n : ℝ) 2])).trans h3B) (by nlinarith)
    have hC_B : (C : ℝ) ≤ B ^ (c_w * Real.sqrt k) := by
      calc (C : ℝ) ≤ (max (N : ℝ) 2) ^ (u_c * Real.sqrt N) := hC_le
        _ ≤ (B ^ 3) ^ (u_c * Real.sqrt N) :=
            Real.rpow_le_rpow (by positivity) hN_le_B3 (by positivity)
        _ = B ^ (3 * (u_c * Real.sqrt N)) := by
            rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hBpos.le]; push_cast; rfl
        _ ≤ B ^ (9 * u_c * Real.sqrt k) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by nlinarith)
        _ ≤ B ^ (c_w * Real.sqrt k) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by simp only [c_w]; nlinarith)
    have hpwt_B : mvPolyWeight p ≤ B ^ (c_w * Real.sqrt k) := by
      have h6L_le : max (1 : ℝ) (6 * (L'.rules.length : ℝ)) ≤ B ^ 5 := by
        have h16 : (16 : ℝ) ≤ B ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ B ^ 4 := pow_le_pow_left₀ (by norm_num) hB2 4
        have : B ^ 5 = B ^ 4 * B := by ring
        exact max_le (one_le_pow₀ hB1) (by nlinarith)
      have h2L_le : (L'.rules.length : ℝ) * 2 ≤ B ^ 3 := by
        have h4 : (4 : ℝ) ≤ B ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
        have : B ^ 3 = B ^ 2 * B := by ring
        nlinarith
      have hPwt_le : polyWeight P ≤ B ^ (3 * u_w * Real.sqrt k) := by
        calc polyWeight P ≤ (2 : ℝ) ^ (u_w * Real.sqrt N) := hPwt
          _ ≤ (2 : ℝ) ^ (3 * u_w * Real.sqrt k) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
          _ ≤ B ^ (3 * u_w * Real.sqrt k) :=
              Real.rpow_le_rpow (by norm_num) hB2 (by positivity)
      have hpow_le : max (1 : ℝ) (6 * (L'.rules.length : ℝ)) ^ P.natDegree ≤
          B ^ (15 * u_d * Real.sqrt k) := by
        calc max (1 : ℝ) (6 * (L'.rules.length : ℝ)) ^ P.natDegree
            ≤ (B ^ 5) ^ P.natDegree := pow_le_pow_left₀ (by positivity) h6L_le _
          _ = B ^ (5 * P.natDegree) := by rw [← pow_mul]
          _ = B ^ ((5 * P.natDegree : ℕ) : ℝ) := (Real.rpow_natCast B _).symm
          _ ≤ B ^ (15 * u_d * Real.sqrt k) :=
              Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      have hB3_le : B ^ (3 : ℕ) ≤ B ^ (4 * Real.sqrt k) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      calc mvPolyWeight p
          ≤ ((L'.rules.length : ℝ) * 2) * polyWeight P *
              max 1 (6 * (L'.rules.length : ℝ)) ^ P.natDegree := hpwt
        _ ≤ B ^ (3 : ℕ) * B ^ (3 * u_w * Real.sqrt k) * B ^ (15 * u_d * Real.sqrt k) := by
            have h1 := mul_le_mul h2L_le hPwt_le (polyWeight_nonneg P) (by positivity)
            exact mul_le_mul h1 hpow_le (by positivity) (by positivity)
        _ ≤ B ^ (4 * Real.sqrt k) * B ^ (3 * u_w * Real.sqrt k) *
              B ^ (15 * u_d * Real.sqrt k) := by gcongr
        _ = B ^ (4 * Real.sqrt k + 3 * u_w * Real.sqrt k + 15 * u_d * Real.sqrt k) := by
            rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        _ ≤ B ^ (c_w * Real.sqrt k) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by simp only [c_w]; nlinarith)
    refine ⟨p, C, hCpos, hpdeg_r, hpwt_B, hC_B, ?_, ?_, hq_clear⟩
    · rw [epsApproxOn_iff]
      intro x hx
      rw [← L.evalReal_dedup x]
      exact (epsApproxOn_iff.mp hpapp) x hx
    · intro x _ hx0
      exact hpzero x (by simpa [L', L.evalInt_dedup] using hx0)

/-- **Corollary  (Section 4.1, lines 251–253)**:
There exist universal constants `c_d, c_w > 0` such that for any `n, k : ℕ` and any decision list
`L` on `{0, 1}^n` (in particular of length `n`), `L` is computed on the Hamming ball
$\{0, 1\}^n_{\le k}$ by an integer PTF of degree at most $c_d \sqrt{k}$ and weight at most
$(\max(n, 2))^{c_w \sqrt{k}}$ (with $W = n^{O(\sqrt{k})}$ for $n \ge 2$). -/
theorem ptf_decisionList_hammingBall :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n k : ℕ) (L : DecisionList n),
        ∃ d : ℕ, (d : ℝ) ≤ c_d * Real.sqrt k ∧
          IsIntPTFOn (hammingBall n k) d
            ((max (n : ℝ) 2) ^ (c_w * Real.sqrt k)) L.eval := by
  obtain ⟨m_d, m_w, hm_d, hm_w, hH⟩ :=
    approximate_modifiedDecisionList_hammingBall (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨m_d, 2 * m_w + 3, hm_d, by positivity, fun n k L => ?_⟩
  let Lmod : ModifiedDecisionList n := ⟨L.rules⟩
  obtain ⟨pR, C, hCpos, hpRdeg, hpRwt, hC_le, hpRapp, hpRzero, ⟨q, hq⟩⟩ :=
    hH n Lmod.length k Lmod rfl
  let H : MvPolynomial (Fin n) ℤ :=
    MvPolynomial.C 2 * q + MvPolynomial.C ((C : ℤ) * signInt L.defaultOut)
  have hq_deg : q.totalDegree ≤ pR.totalDegree := by
    have hsupp : q.support ⊆ pR.support := by
      intro m hm
      have hm' : (MvPolynomial.map (Int.castRingHom ℝ) q).coeff m ≠ 0 := by
        rw [MvPolynomial.coeff_map, Int.coe_castRingHom, Int.cast_ne_zero]
        exact MvPolynomial.mem_support_iff.mp hm
      rw [← hq, MvPolynomial.coeff_C_mul] at hm'
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm')
    exact Finset.sup_mono hsupp
  have hH_deg : H.totalDegree ≤ pR.totalDegree := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hq_deg
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  have hq_wt : ((mvPolyWeight q : ℤ) : ℝ) = (C : ℝ) * mvPolyWeight pR := by
    rw [← mvPolyWeight_map_intCast, ← hq, mvPolyWeight_C_mul, abs_of_pos (by positivity)]
  have hq_eval (x : BitString n) :
      ((MvPolynomial.eval (bitPoint x) q : ℤ) : ℝ) =
        (C : ℝ) * MvPolynomial.eval (bitPoint x) pR := by
    have h1 := congrArg (MvPolynomial.eval (bitPoint x)) hq
    rw [eval_map_intCast_bitPoint q x, map_mul, MvPolynomial.eval_C] at h1
    exact h1.symm
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, by simp, isIntPTFOn_iff.mpr
      ⟨MvPolynomial.C (signInt (L.eval (fun _ => false))), (MvPolynomial.totalDegree_C _).le,
        ?_, ?_⟩⟩
    · rw [mvPolyWeight_C, abs_signInt]; simp
    · rw [computesOn_iff]
      intro x hx
      have hx0 : x = fun _ => false := by
        funext i
        by_contra hne
        have htrue : x i = true := by cases h' : x i <;> simp_all
        have hpos : 0 < weight x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, htrue⟩⟩
        have hle : weight x ≤ 0 := mem_hammingBall_iff.mp hx
        omega
      subst hx0
      simp [signVal_mul_self]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hk1
    set B : ℝ := max (n : ℝ) 2
    have hB2 : 2 ≤ B := le_max_right _ _
    have hB1 : 1 ≤ B := by linarith
    have hBpos : 0 < B := by linarith
    refine ⟨H.totalDegree, (by exact_mod_cast hH_deg : (H.totalDegree : ℝ) ≤ _).trans hpRdeg,
      isIntPTFOn_iff.mpr ⟨H, le_rfl, ?_, ?_⟩⟩
    · -- Weight bound for `k ≥ 1`
      have hHwt : mvPolyWeight H ≤ 2 * mvPolyWeight q + (C : ℤ) := by
        refine (mvPolyWeight_add_le _ _).trans ?_
        rw [mvPolyWeight_C_mul, mvPolyWeight_C, abs_mul, abs_signInt, mul_one,
          abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos (by positivity)]
      have hHwt_r : ((mvPolyWeight H : ℤ) : ℝ) ≤ 2 * ((C : ℝ) * mvPolyWeight pR) + (C : ℝ) := by
        have h1 : ((mvPolyWeight H : ℤ) : ℝ) ≤ 2 * ((mvPolyWeight q : ℤ) : ℝ) + (C : ℝ) := by
          exact_mod_cast hHwt
        linarith
      have hB_ge1 : (1 : ℝ) ≤ B ^ (m_w * Real.sqrt k) := Real.one_le_rpow hB1 (by positivity)
      have hB3 : (3 : ℝ) ≤ B ^ (3 * Real.sqrt k) := by
        calc (3 : ℝ) ≤ 2 ^ (3 : ℕ) := by norm_num
          _ ≤ B ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hB2 3
          _ = B ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast B 3).symm
          _ ≤ B ^ (3 * Real.sqrt k) :=
              Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      calc ((mvPolyWeight H : ℤ) : ℝ)
          ≤ 2 * (B ^ (m_w * Real.sqrt k) * B ^ (m_w * Real.sqrt k)) + B ^ (m_w * Real.sqrt k) := by
            have hmul := mul_le_mul hC_le hpRwt (mvPolyWeight_nonneg pR) (by positivity)
            linarith
        _ ≤ 3 * (B ^ (m_w * Real.sqrt k) * B ^ (m_w * Real.sqrt k)) := by nlinarith
        _ ≤ B ^ (3 * Real.sqrt k) * (B ^ (m_w * Real.sqrt k) * B ^ (m_w * Real.sqrt k)) := by
            gcongr
        _ = B ^ ((2 * m_w + 3) * Real.sqrt k) := by
            rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
            congr 1; ring
    · -- Correctness on `hammingBall n k`
      rw [computesOn_iff]
      intro x hx
      have hHeval : ((MvPolynomial.eval (bitPoint x) H : ℤ) : ℝ) =
          2 * (C : ℝ) * MvPolynomial.eval (bitPoint x) pR + (C : ℝ) * signVal L.defaultOut := by
        simp only [H, map_add, map_mul, MvPolynomial.eval_C, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast, signInt_cast, hq_eval x]
        ring
      rw [hHeval]
      have hC_r : (0 : ℝ) < C := by positivity
      cases hev : evalRules L.rules x with
      | none =>
        have h0 : Lmod.evalInt x = 0 :=
          ModifiedDecisionList.evalInt_of_evalRules_none (L := Lmod) hev
        rw [hpRzero x hx h0, mul_zero, zero_add, DecisionList.eval_of_evalRules_none hev]
        rw [show signVal L.defaultOut * ((C : ℝ) * signVal L.defaultOut) =
            (C : ℝ) * (signVal L.defaultOut * signVal L.defaultOut) by ring,
          signVal_mul_self, mul_one]
        exact hC_r
      | some b =>
        have hLeval : L.eval x = b := DecisionList.eval_of_evalRules_some hev
        have hLmod : Lmod.evalReal x = signVal b :=
          ModifiedDecisionList.evalReal_of_evalRules_some (L := Lmod) hev
        rw [hLeval]
        have happ := (epsApproxOn_iff.mp hpRapp) x hx
        rw [hLmod] at happ
        have hsq : signVal b * signVal b = 1 := signVal_mul_self b
        have h1 : |signVal b * MvPolynomial.eval (bitPoint x) pR - 1| ≤ 1 / 100 := by
          have heq : signVal b * MvPolynomial.eval (bitPoint x) pR - 1 =
              -(signVal b * (signVal b - MvPolynomial.eval (bitPoint x) pR)) := by
            calc signVal b * MvPolynomial.eval (bitPoint x) pR - 1
                = signVal b * MvPolynomial.eval (bitPoint x) pR - signVal b * signVal b := by
                    rw [hsq]
              _ = -(signVal b * (signVal b - MvPolynomial.eval (bitPoint x) pR)) := by ring
          rw [heq, abs_neg, abs_mul, abs_signVal, one_mul]
          exact happ
        have h2 : |signVal b * signVal L.defaultOut| = 1 := by
          rw [abs_mul, abs_signVal, abs_signVal, mul_one]
        have h3 := (abs_le.mp h1).1
        have h4 := (abs_le.mp h2.le).1
        nlinarith

/-! ### Section 4.2: Lower Bound on Hamming Balls (Theorem ) and Beigel's Bound -/

/-- One inductive block-doubling step of Theorem  (Section 4.2, lines 279–294):
given `y` of weight `m = 6 d^2 + 1 ≤ k` supported in `[0, B)` with `|p(y)| ≥ 2^i`, finds `y'` of
weight `m` supported in `[0, B + 2 m)` with `|p(y')| ≥ 2^(i + 1)`. -/
private theorem oddMaxBit_hammingBall_step {n k d : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hdeg : p.totalDegree ≤ d) (hcomp : ComputesOn (hammingBall n k) p (oddMaxBit n))
    (hk : 6 * d ^ 2 + 1 ≤ k) {B i : ℕ} (hBn : B + 2 * (6 * d ^ 2 + 1) ≤ n)
    {y : BitString n} (hy_wt : weight y = 6 * d ^ 2 + 1)
    (hy_supp : ∀ j : Fin n, y j = true → j.1 < B)
    (hy_val : (2 : ℤ) ^ i ≤ |MvPolynomial.eval (bitPoint y) p|) :
    ∃ y' : BitString n,
      weight y' = 6 * d ^ 2 + 1 ∧
      (∀ j : Fin n, y' j = true → j.1 < B + 2 * (6 * d ^ 2 + 1)) ∧
      (2 : ℤ) ^ (i + 1) ≤ |MvPolynomial.eval (bitPoint y') p| := by
  classical
  set m : ℕ := 6 * d ^ 2 + 1
  set M0 : ℤ := MvPolynomial.eval (bitPoint y) p
  have hM0_abs_pos : (0 : ℤ) < |M0| := lt_of_lt_of_le (by positivity) hy_val
  have hM0_ne : M0 ≠ 0 := abs_pos.mp hM0_abs_pos
  -- Choose the target parity of 0-based indices in `[B, B + 2 m)` so `oddMaxBit` flips sign.
  let par : ℕ := if 0 < M0 then 0 else 1
  let offset : ℕ := if B % 2 = par then 0 else 1
  have hoffset_le : offset ≤ 1 := by dsimp only [offset]; split_ifs <;> omega
  let tgt : Fin m → Fin n := fun r => ⟨B + 2 * r.1 + offset, by have := r.isLt; omega⟩
  have htgt_ge : ∀ r : Fin m, B ≤ (tgt r).1 := fun r => by dsimp only [tgt]; omega
  have htgt_lt : ∀ r : Fin m, (tgt r).1 < B + 2 * m := fun r => by
    simp only [tgt]
    have hr := r.isLt
    have ho : offset ≤ 1 := by unfold offset; split_ifs <;> omega
    omega
  have htgt_mono : StrictMono tgt := by
    intro r₁ r₂ hlt
    change B + 2 * r₁.1 + offset < B + 2 * r₂.1 + offset
    have : r₁.1 < r₂.1 := hlt
    omega
  have htgt_par : ∀ r : Fin m, (tgt r).1 % 2 = par := by
    intro r
    simp only [tgt, offset, par]
    split_ifs <;> omega
  -- Enumerate the `m` true coordinates of `y` (all `< B`).
  let onesY : Finset (Fin n) := Finset.univ.filter fun j : Fin n => y j = true
  have honesY_card : onesY.card = m := hy_wt
  let eOnes : Fin m ≃ onesY := (onesY.equivFin.trans (finCongr honesY_card)).symm
  let src : Fin m → Fin n := fun r => (eOnes r).1
  have hsrc_true : ∀ r : Fin m, y (src r) = true := fun r =>
    (Finset.mem_filter.mp (eOnes r).2).2
  have hsrc_lt : ∀ r : Fin m, (src r).1 < B := fun r => hy_supp (src r) (hsrc_true r)
  have hsrc_inj : Function.Injective src := fun r₁ r₂ h =>
    eOnes.injective (Subtype.ext h)
  have hdisj : ∀ r₁ r₂ : Fin m, src r₁ ≠ tgt r₂ := fun r₁ r₂ h => by
    have h1 := hsrc_lt r₁
    have h2 := htgt_ge r₂
    rw [h] at h1
    omega
  -- Define `embed z : BitString n`: `src r ↦ !z r`, `tgt r ↦ z r`, elsewhere `false`.
  let embed (z : BitString m) : BitString n := fun j =>
    if h1 : ∃ r : Fin m, src r = j then !z h1.choose
    else if h2 : ∃ r : Fin m, tgt r = j then z h2.choose
    else false
  have hembed_src (z : BitString m) (r : Fin m) : embed z (src r) = !z r := by
    have hex : ∃ r' : Fin m, src r' = src r := ⟨r, rfl⟩
    simp only [embed, hex, ↓reduceDIte]
    rw [hsrc_inj hex.choose_spec]
  have hembed_tgt (z : BitString m) (r : Fin m) : embed z (tgt r) = z r := by
    have hno : ¬ ∃ r' : Fin m, src r' = tgt r := by
      rintro ⟨r', hr'⟩; exact hdisj r' r hr'
    have hex : ∃ r' : Fin m, tgt r' = tgt r := ⟨r, rfl⟩
    simp only [embed, hno, ↓reduceDIte, hex]
    rw [htgt_mono.injective hex.choose_spec]
  have hembed_other (z : BitString m) (j : Fin n)
      (h1 : ¬ ∃ r, src r = j) (h2 : ¬ ∃ r, tgt r = j) : embed z j = false := by
    simp [embed, h1, h2]
  have hembed_zero : embed (fun _ => false) = y := by
    funext j
    by_cases h1 : ∃ r : Fin m, src r = j
    · obtain ⟨r, rfl⟩ := h1
      rw [hembed_src (fun _ => false) r, Bool.not_false, hsrc_true r]
    · by_cases h2 : ∃ r : Fin m, tgt r = j
      · obtain ⟨r, rfl⟩ := h2
        rw [hembed_tgt (fun _ => false) r]
        by_contra hne
        have hyt : y (tgt r) = true := by cases h' : y (tgt r) <;> simp_all
        have := hy_supp (tgt r) hyt
        have := htgt_ge r
        omega
      · rw [hembed_other (fun _ => false) j h1 h2]
        by_contra hne
        have hyt : y j = true := by cases h' : y j <;> simp_all
        have hjmem : j ∈ onesY := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyt⟩
        exact h1 ⟨eOnes.symm ⟨j, hjmem⟩, by simp [src]⟩
  have hembed_wt (z : BitString m) : weight (embed z) = m := by
    have hset : (Finset.univ.filter fun j : Fin n => embed z j = true) =
        ((Finset.univ.filter fun r : Fin m => z r = false).image src) ∪
        ((Finset.univ.filter fun r : Fin m => z r = true).image tgt) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        by_cases h1 : ∃ r : Fin m, src r = j
        · obtain ⟨r, rfl⟩ := h1
          rw [hembed_src] at hj
          left; exact ⟨r, by cases hzr : z r <;> simp_all, rfl⟩
        · by_cases h2 : ∃ r : Fin m, tgt r = j
          · obtain ⟨r, rfl⟩ := h2
            rw [hembed_tgt] at hj
            right; exact ⟨r, hj, rfl⟩
          · rw [hembed_other z j h1 h2] at hj
            exact Bool.noConfusion hj
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · rw [hembed_src, hr]; rfl
        · rw [hembed_tgt, hr]
    have hdisj_img : Disjoint
        ((Finset.univ.filter fun r : Fin m => z r = false).image src)
        ((Finset.univ.filter fun r : Fin m => z r = true).image tgt) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp hj1
      obtain ⟨r₂, -, hr⟩ := Finset.mem_image.mp hj2
      exact hdisj r₁ r₂ hr.symm
    rw [weight, hset, Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injective _ hsrc_inj,
      Finset.card_image_of_injective _ htgt_mono.injective]
    have hcomp_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun r => z r = true)
    simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hcomp_card
    omega
  have hembed_supp (z : BitString m) : ∀ j : Fin n, embed z j = true → j.1 < B + 2 * m := by
    intro j hj
    by_cases h1 : ∃ r : Fin m, src r = j
    · obtain ⟨r, rfl⟩ := h1; exact (hsrc_lt r).trans (by omega)
    · by_cases h2 : ∃ r : Fin m, tgt r = j
      · obtain ⟨r, rfl⟩ := h2; exact htgt_lt r
      · rw [hembed_other z j h1 h2] at hj; exact Bool.noConfusion hj
  -- By contradiction: assume `|p(embed z)| < 2 * |M0|` for every `z : BitString m`.
  by_contra hcontra
  push Not at hcontra
  have hbound : ∀ z : BitString m, |MvPolynomial.eval (bitPoint (embed z)) p| < 2 * |M0| := by
    intro z
    have h1 := hcontra (embed z) (hembed_wt z) (hembed_supp z)
    have h2 : (2 : ℤ) ^ (i + 1) ≤ 2 * |M0| := by rw [pow_succ]; linarith
    -- Wait: we only know `|p(embed z)| < 2^(i+1) ≤ 2 * |M0|`!
    exact lt_of_lt_of_le h1 h2
  -- Define `P(z) = p(embed z)` and show `P ∈ lowDegree ℝ (Fin m) d`.
  let Pfn : BitString m → ℝ := fun z => ((MvPolynomial.eval (bitPoint (embed z)) p : ℤ) : ℝ)
  have hP_low : Pfn ∈ lowDegree ℝ (Fin m) d := by
    have hcoord (j : Fin n) :
        (fun z : BitString m => bitVal ℝ (embed z j)) ∈ lowDegree ℝ (Fin m) 1 := by
      by_cases h1 : ∃ r : Fin m, src r = j
      · obtain ⟨r, rfl⟩ := h1
        have heq : (fun z : BitString m => bitVal ℝ (embed z (src r))) =
            1 - fun z : BitString m => bitVal ℝ (z r) := by
          funext z; simp [hembed_src, bitVal_not]
        rw [heq]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree r)
      · by_cases h2 : ∃ r : Fin m, tgt r = j
        · obtain ⟨r, rfl⟩ := h2
          have heq : (fun z : BitString m => bitVal ℝ (embed z (tgt r))) =
              fun z : BitString m => bitVal ℝ (z r) := by
            funext z; simp [hembed_tgt]
          rw [heq]
          exact bitVal_mem_lowDegree r
        · have heq : (fun z : BitString m => bitVal ℝ (embed z j)) = fun _ => 0 := by
            funext z; simp [hembed_other z j h1 h2]
          rw [heq]
          exact const_mem_lowDegree 1 0
    have hpeq : Pfn = ∑ a ∈ p.support,
        ((p.coeff a : ℝ) •
          ∏ j ∈ a.support, (fun z : BitString m => bitVal ℝ (embed z j)) ^ a j) := by
      funext z
      simp only [Pfn, MvPolynomial.eval_eq, Int.cast_sum, Int.cast_mul,
        Int.cast_prod, Int.cast_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.prod_apply, Pi.pow_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [bitPoint]
      cases embed z j <;> simp [bitVal]
    rw [hpeq]
    refine sum_mem_lowDegree p.support fun a ha => Submodule.smul_mem _ _ ?_
    have ha_deg : a.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree ha).trans hdeg
    have hprod_mem : ∀ s : Finset (Fin n),
        (∏ j ∈ s, (fun z : BitString m => bitVal ℝ (embed z j)) ^ a j) ∈
          lowDegree ℝ (Fin m) (∑ j ∈ s, a j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := Fin m) 0
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        have h1 : (fun z : BitString m => bitVal ℝ (embed z j)) ^ a j ∈
            lowDegree ℝ (Fin m) (a j) := by
          simpa [mul_one] using pow_mem_lowDegree (hcoord j) (a j)
        exact mul_mem_lowDegree h1 ih
    exact lowDegree_mono ha_deg (hprod_mem a.support)
  -- Construct the `1/3`-approximator `Ptilde` of `OR_m = threshold m 1`.
  let s0 : ℝ := if 0 < M0 then 1 else -1
  have hs0_mul : s0 * (M0 : ℝ) = |(M0 : ℝ)| := by
    unfold s0
    split_ifs with h
    · rw [one_mul, abs_of_pos (by exact_mod_cast h)]
    · have hneg : M0 < 0 := lt_of_le_of_ne (not_lt.mp h) hM0_ne
      rw [neg_one_mul, abs_of_neg (by exact_mod_cast hneg)]
  have hM0_r_pos : (0 : ℝ) < |(M0 : ℝ)| := by exact_mod_cast hM0_abs_pos
  let Ptilde : BitString m → ℝ := fun z => 2 / 3 - (s0 / (3 * |(M0 : ℝ)|)) * Pfn z
  have hPtilde_low : Ptilde ∈ lowDegree ℝ (Fin m) d := by
    have hsmul : (fun z => (s0 / (3 * |(M0 : ℝ)|)) * Pfn z) ∈ lowDegree ℝ (Fin m) d :=
      Submodule.smul_mem _ (s0 / (3 * |(M0 : ℝ)|)) hP_low
    exact Submodule.sub_mem _ (const_mem_lowDegree d (2 / 3)) hsmul
  have hPtilde_approx : ∀ z : BitString m,
      |Ptilde z - bitVal ℝ (threshold m 1 z)| ≤ ((1 / 3 : NNReal) : ℝ) := by
    intro z
    have h13 : ((1 / 3 : NNReal) : ℝ) = 1 / 3 := by norm_num
    rw [h13]
    by_cases hz0 : z = fun _ => false
    · subst hz0
      have hth : threshold m 1 (fun _ => false) = false := by
        simp [threshold, weight]
      have hP0 : Pfn (fun _ => false) = (M0 : ℝ) := by
        simp [Pfn, hembed_zero, M0]
      rw [hth, bitVal_false, sub_zero]
      have hval : Ptilde (fun _ => false) = 1 / 3 := by
        simp only [Ptilde, hP0]
        rw [div_mul_eq_mul_div, hs0_mul]
        field_simp [hM0_r_pos.ne']
        ring
      rw [hval]
      norm_num
    · -- `z ≠ 0^m`: `threshold m 1 z = true`, and rightmost 1 of `embed z` is `tgt r_max`.
      obtain ⟨r₀, hr₀⟩ : ∃ r : Fin m, z r = true := by
        by_contra hno
        push Not at hno
        exact hz0 (funext fun r => Bool.eq_false_iff.mpr (hno r))
      have hth : threshold m 1 z = true := by
        rw [threshold_one_right, decide_eq_true_eq]
        exact ⟨r₀, hr₀⟩
      rw [hth, bitVal_true]
      let zOnes : Finset (Fin m) := Finset.univ.filter fun r : Fin m => z r = true
      have hzNe : zOnes.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
      let rMax := zOnes.max' hzNe
      have hrMax_true : z rMax = true := (Finset.mem_filter.mp (Finset.max'_mem _ hzNe)).2
      have hrm_embed : embed z (tgt rMax) = true := by rw [hembed_tgt, hrMax_true]
      have hrm_max : ∀ j : Fin n, embed z j = true → j ≤ tgt rMax := by
        intro j hj
        by_cases h1 : ∃ r : Fin m, src r = j
        · obtain ⟨r, rfl⟩ := h1
          exact le_of_lt ((hsrc_lt r).trans_le (htgt_ge rMax))
        · by_cases h2 : ∃ r : Fin m, tgt r = j
          · obtain ⟨r, rfl⟩ := h2
            rw [hembed_tgt] at hj
            have hrle : r ≤ rMax := Finset.le_max' _ _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hj⟩)
            exact htgt_mono.monotone hrle
          · rw [hembed_other z j h1 h2] at hj; exact Bool.noConfusion hj
      have hsign : signVal (oddMaxBit n (embed z)) = -s0 := by
        rw [signVal_oddMaxBit_eq_of_rightmost hrm_embed hrm_max]
        have hpar := htgt_par rMax
        dsimp only [par] at hpar
        dsimp only [s0]
        split_ifs at hpar ⊢
        · have hev : Even (tgt rMax).1 := Nat.even_iff.mpr hpar
          rw [pow_succ, hev.neg_one_pow]; ring
        · have hodd : Odd (tgt rMax).1 := Nat.odd_iff.mpr hpar
          rw [pow_succ, hodd.neg_one_pow]; ring
      have hcomp_z := (computesOn_iff.mp hcomp) (embed z)
        (by rw [mem_hammingBall_iff, hembed_wt]; exact hk)
      rw [hsign] at hcomp_z
      have hsP_neg : s0 * Pfn z < 0 := by
        change 0 < (-s0) * Pfn z at hcomp_z
        linarith
      have hP_bd : |Pfn z| ≤ 2 * |(M0 : ℝ)| := by
        have := hbound z
        have hr : ((|MvPolynomial.eval (bitPoint (embed z)) p| : ℤ) : ℝ) ≤ (2 * |M0| : ℝ) := by
          exact_mod_cast this.le
        simpa [Pfn] using hr
      have hsP_lo : -2 * |(M0 : ℝ)| ≤ s0 * Pfn z := by
        have habs_s0 : |s0| = 1 := by unfold s0; split_ifs <;> norm_num
        have h1 : |s0 * Pfn z| ≤ 2 * |(M0 : ℝ)| := by
          rw [abs_mul, habs_s0, one_mul]; exact hP_bd
        linarith [(abs_le.mp h1).1]
      have hfrac_lo : 0 ≤ -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z := by
        have : -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z = -(s0 * Pfn z) / (3 * |(M0 : ℝ)|) := by ring
        rw [this]
        exact div_nonneg (by linarith) (by positivity)
      have hfrac_hi : -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z ≤ 2 / 3 := by
        have : -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z = -(s0 * Pfn z) / (3 * |(M0 : ℝ)|) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        linarith
      rw [abs_le]
      simp only [Ptilde]
      constructor <;> linarith
  have hadeg_le : approxDegree (1 / 3) (threshold m 1) ≤ d :=
    approxDegree_le_of_mem_lowDegree hPtilde_low hPtilde_approx
  have hns := card_le_six_mul_approxDegree_threshold_one_right_sq (n := m)
  have hcontra_m : m ≤ 6 * d ^ 2 :=
    hns.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hadeg_le 2))
  omega

/-- **Theorem  (Section 4.2, lines 270–272)** (exact integer form):
if an integer polynomial `p` of total degree at most `d` computes
$\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ on $\{0, 1\}^n_{\le k}$ and $6 d^2 + 1 \le k$, then
$|||p||| \ge 2^{\lfloor (n - (6 d^2 + 1)) / (12 d^2 + 2) \rfloor}$. -/
theorem oddMaxBit_hammingBall_weight_lower_bound_nat {n k d : ℕ}
    {p : MvPolynomial (Fin n) ℤ} (hdeg : p.totalDegree ≤ d)
    (hcomp : ComputesOn (hammingBall n k) p (oddMaxBit n))
    (hk : 6 * d ^ 2 + 1 ≤ k) :
    (2 : ℤ) ^ ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2)) ≤ mvPolyWeight p := by
  set m : ℕ := 6 * d ^ 2 + 1
  set R : ℕ := (n - m) / (2 * m)
  have hR_eq : R = (n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2) := by
    simp only [R, m]; congr 1; ring
  rw [← hR_eq]
  by_cases hmn : n < m
  · have hR0 : R = 0 := by
      have : n - m = 0 := Nat.sub_eq_zero_of_le hmn.le
      simp [R, this]
    rw [hR0, pow_zero]
    have h0 := (computesOn_iff.mp hcomp) (fun _ => false) (zero_mem_hammingBall n k)
    rw [signVal_oddMaxBit_all_false, one_mul] at h0
    have hint : (1 : ℤ) ≤ MvPolynomial.eval (bitPoint (fun _ => false)) p := by
      have : (0 : ℤ) < MvPolynomial.eval (bitPoint (fun _ => false)) p := by exact_mod_cast h0
      omega
    have habs : (1 : ℤ) ≤ |MvPolynomial.eval (bitPoint (fun _ => false)) p| :=
      hint.trans (le_abs_self _)
    exact habs.trans (abs_eval_bitPoint_le_mvPolyWeight p (fun _ => false))
  · push Not at hmn
    -- Base input `y_0 = 1^m 0^(n - m)` of weight `m ≤ k`, supported in `[0, m)`.
    let y0 : BitString n := fun j => decide (j.1 < m)
    have hy0_wt : weight y0 = m := by
      have hcard : (Finset.univ.filter fun j : Fin n => decide (j.1 < m) = true).card = m := by
        refine (Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_).trans (Finset.card_range m)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro a ha
          have ham : a < m := Finset.mem_range.mp ha
          exact ⟨⟨a, lt_of_lt_of_le ham hmn⟩, by simp [ham], rfl⟩
      exact hcard
    have hy0_supp : ∀ j : Fin n, y0 j = true → j.1 < m := by
      intro j hj; simpa [y0] using hj
    have hy0_val : (2 : ℤ) ^ 0 ≤ |MvPolynomial.eval (bitPoint y0) p| := by
      rw [pow_zero]
      have h0 := (computesOn_iff.mp hcomp) y0 (by rw [mem_hammingBall_iff, hy0_wt]; exact hk)
      have hne : MvPolynomial.eval (bitPoint y0) p ≠ 0 := by
        intro hzero
        rw [hzero] at h0
        simp at h0
      exact Int.one_le_abs hne
    -- Run `i` steps up to `R`.
    have hind : ∀ i ≤ R, ∃ y : BitString n,
        weight y = m ∧
        (∀ j : Fin n, y j = true → j.1 < m + 2 * m * i) ∧
        (2 : ℤ) ^ i ≤ |MvPolynomial.eval (bitPoint y) p| := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨y0, hy0_wt, by simpa using hy0_supp, hy0_val⟩
      | succ i ih =>
        intro hiR
        obtain ⟨y, hwt, hsupp, hval⟩ := ih (Nat.le_of_succ_le hiR)
        have hBn : (m + 2 * m * i) + 2 * m ≤ n := by
          have hmul : 2 * m * R ≤ n - m := by
            rw [mul_comm]; exact Nat.div_mul_le_self (n - m) (2 * m)
          have h1 : 2 * m * (i + 1) ≤ 2 * m * R := Nat.mul_le_mul_left (2 * m) hiR
          have h2 : (m + 2 * m * i) + 2 * m = m + 2 * m * (i + 1) := by ring
          omega
        obtain ⟨y', hwt', hsupp', hval'⟩ :=
          oddMaxBit_hammingBall_step hdeg hcomp hk hBn hwt hsupp hval
        refine ⟨y', hwt', fun j hj => ?_, hval'⟩
        have := hsupp' j hj
        have h2 : (m + 2 * m * i) + 2 * m = m + 2 * m * (i + 1) := by ring
        omega
    obtain ⟨yR, -, -, hyR_val⟩ := hind R le_rfl
    exact hyR_val.trans (abs_eval_bitPoint_le_mvPolyWeight p yR)

/-- **Theorem  (Section 4.2, lines 270–272)** (asymptotic form):
if an integer polynomial `p` of degree at most `d ≥ 1` computes
$\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ on $\{0, 1\}^n_{\le k}$ with $6 d^2 + 1 \le k$
(in particular $d \le \sqrt{k / 7}$), then
$|||p||| \ge 2^{n / (14 d^2) - 3/2} = 2^{\Omega(n / d^2)}$. -/
theorem oddMaxBit_hammingBall_weight_lower_bound {n k d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin n) ℤ} (hdeg : p.totalDegree ≤ d)
    (hcomp : ComputesOn (hammingBall n k) p (oddMaxBit n))
    (hk : 6 * d ^ 2 + 1 ≤ k) :
    (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
  have hnat := oddMaxBit_hammingBall_weight_lower_bound_nat hdeg hcomp hk
  have hr : (2 : ℝ) ^ ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2)) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
    exact_mod_cast hnat
  refine le_trans ?_ hr
  rw [← Real.rpow_natCast (2 : ℝ) ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2))]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hd2_ge1 : 1 ≤ d ^ 2 := one_le_pow₀ hd
  have h12_le_14 : (12 * d ^ 2 + 2 : ℝ) ≤ 14 * (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd2_ge1
    linarith
  by_cases hnm : n < 6 * d ^ 2 + 1
  · have hdiv0 : ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2) : ℕ) = 0 := by
      rw [Nat.sub_eq_zero_of_le hnm.le]; simp
    rw [hdiv0, Nat.cast_zero]
    have hn_le : (n : ℝ) ≤ 7 * (d : ℝ) ^ 2 := by
      have : n ≤ 7 * d ^ 2 := by nlinarith
      exact_mod_cast this
    have hfrac : (n : ℝ) / (14 * (d : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · push Not at hnm
    set m := 6 * d ^ 2 + 1
    set q := (n - m) / (2 * m)
    have hq_eq : (n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2) = q := by
      simp only [q, m]; congr 1; ring
    rw [hq_eq]
    have hlt : n - m < (q + 1) * (2 * m) := by
      have hmod : 2 * m * q + (n - m) % (2 * m) = n - m := Nat.div_add_mod (n - m) (2 * m)
      have hmlt := Nat.mod_lt (n - m) (by positivity : 0 < 2 * m)
      have : (q + 1) * (2 * m) = 2 * m * q + 2 * m := by ring
      omega
    have hr1 : (n : ℝ) - (m : ℝ) ≤ ((q : ℝ) + 1) * (2 * (m : ℝ)) := by
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hnm
      rw [← hcast]
      exact_mod_cast hlt.le
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hq_ge : (n : ℝ) / (2 * (m : ℝ)) - 3 / 2 ≤ (q : ℝ) := by
      have hdiv := (div_le_iff₀ h2m_pos).mpr hr1
      have hsplit : ((n : ℝ) - (m : ℝ)) / (2 * (m : ℝ)) = (n : ℝ) / (2 * (m : ℝ)) - 1 / 2 := by
        field_simp [show (m : ℝ) ≠ 0 by positivity]
      linarith
    have h2m_le : 2 * (m : ℝ) ≤ 14 * (d : ℝ) ^ 2 := by
      have : (m : ℝ) = 6 * (d : ℝ) ^ 2 + 1 := by simp [m]
      linarith
    have hdiv_le : (n : ℝ) / (14 * (d : ℝ) ^ 2) ≤ (n : ℝ) / (2 * (m : ℝ)) := by
      gcongr
    linarith

/-- **Theorem  (Beigel 1994; Section 3, lines 214–216)**:
Every degree-$d$ ($d \ge 1$) integer PTF computing $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ on the
full Boolean cube $\{0, 1\}^n$ has weight
$|||p||| \ge 2^{n / (14 d^2) - 3/2} = 2^{\Omega(n / d^2)}$. -/
theorem beigel_oddMaxBit_weight_lower_bound {n d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin n) ℤ} (hdeg : p.totalDegree ≤ d)
    (hcomp : ComputesOn Set.univ p (oddMaxBit n)) :
    (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
  by_cases hkn : 6 * d ^ 2 + 1 ≤ n
  · exact oddMaxBit_hammingBall_weight_lower_bound hd hdeg
      (computesOn_iff.mpr fun x _ => (computesOn_iff.mp hcomp) x (Set.mem_univ x)) hkn
  · push Not at hkn
    have h0 := (computesOn_iff.mp hcomp) (fun _ => false) (Set.mem_univ _)
    rw [signVal_oddMaxBit_all_false, one_mul] at h0
    have hint : (1 : ℤ) ≤ MvPolynomial.eval (bitPoint (fun _ => false)) p := by
      have : (0 : ℤ) < MvPolynomial.eval (bitPoint (fun _ => false)) p := by exact_mod_cast h0
      omega
    have hwt1 : (1 : ℝ) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
      have h1 : (1 : ℤ) ≤ mvPolyWeight p :=
        (hint.trans (le_abs_self _)).trans (abs_eval_bitPoint_le_mvPolyWeight p _)
      exact_mod_cast h1
    have hd2_ge1 : 1 ≤ d ^ 2 := one_le_pow₀ hd
    have hn_le : (n : ℝ) ≤ 7 * (d : ℝ) ^ 2 := by
      have : n ≤ 7 * d ^ 2 := by nlinarith
      exact_mod_cast this
    have hexp_neg : (n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2 ≤ 0 := by
      have hfrac : (n : ℝ) / (14 * (d : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hpow_le1 : (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2) ≤ 1 := by
      calc (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2)
          ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_neg
        _ = 1 := Real.rpow_zero 2
    exact hpow_le1.trans hwt1

end Papers.arxiv_2207_09371
