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

public import Papers.arxiv_2207_09371.ChebyshevApprox
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating and Threshold-Representing Modified Decision Lists

This module formalizes the modified-decision-list approximation and PTF results of Section 3 of
Podolskii and Proskurin, *Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`):

* Counterexamples `modifiedDecisionList_approx_zero_counterexample` and
  `modifiedDecisionList_ptf_zero_counterexample` showing that the literal claim $p(0^n) = 0$
  in Theorem  (line 177) and Corollary  (line 195) fails when a
  negated literal fires at $0^n$, paired with the sharp repair (`∀ x, L.evalInt x = 0 → p(x) = 0`,
  which yields $p(0^n) = 0$ for positive-literal decision lists and suffices for all downstream
  results).
* Shared approximation engine `approx_modifiedDecisionList_core` (reused in `HammingBall.lean`).
* Theorem  (lines 176–178): $\varepsilon$-approximation of modified decision
  lists of length $h$ on $\{0, 1\}^n$ with degree $O(\sqrt{h})$ and weight
  $\min(n, h)^{O(\sqrt{h})}$.
* Shared-constant and standard Corollary  (lines 194–196): integer PTF for modified
  decision lists of length $h$ with degree $O(\sqrt{h})$ and weight $h^{O(\sqrt{h})}$.

## Main results

* `Papers.arxiv_2207_09371.modifiedDecisionList_approx_zero_counterexample`
* `Papers.arxiv_2207_09371.modifiedDecisionList_ptf_zero_counterexample`
* `Papers.arxiv_2207_09371.approx_modifiedDecisionList_core`
* `Papers.arxiv_2207_09371.approximate_modifiedDecisionList`
* `Papers.arxiv_2207_09371.ptf_modifiedDecisionList_sharedC`
* `Papers.arxiv_2207_09371.ptf_modifiedDecisionList`
-/

public section

namespace Papers.arxiv_2207_09371

open Cslib Cslib.BitString Finset

/-! ### Counterexamples to Literal $p(0^n) = 0$ on Modified Decision Lists -/

/-- Counterexample to the literal $p(0^n) = 0$ clause of Theorem  (line 177):
for every $n \ge 1$ and $\varepsilon < 1$, the length-1 modified decision list
$L = ((\neg x_0, +1))$ satisfies $L(0^n) = 1$, so no real polynomial $p$ can simultaneously
$\varepsilon$-approximate $L$ on $\{0, 1\}^n$ and satisfy $p(0^n) = 0$. -/
theorem modifiedDecisionList_approx_zero_counterexample {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : ε < 1) :
    ∃ L : ModifiedDecisionList n, L.length = 1 ∧
      ∀ p : MvPolynomial (Fin n) ℝ,
        EpsApproxOn Set.univ ε p L.evalReal →
        MvPolynomial.eval (bitPoint (fun _ : Fin n => false)) p ≠ 0 := by
  let L : ModifiedDecisionList n := ⟨[⟨⟨⟨0, hn⟩, true⟩, false⟩]⟩
  refine ⟨L, by simp [L, ModifiedDecisionList.length_eq_rules_length], fun p hp hzero => ?_⟩
  have h0 := (epsApproxOn_iff.mp hp) (fun _ => false) (Set.mem_univ _)
  have hev : evalRules L.rules (fun _ => false) = some false := by simp [L]
  have hL0 : L.evalReal (fun _ => false) = 1 := by
    rw [ModifiedDecisionList.evalReal_of_evalRules_some hev, signVal_false]
  rw [hL0, hzero, sub_zero, abs_one] at h0
  linarith

/-- Counterexample to the literal $p(0^n) = 0$ clause of Corollary  (line 195):
for every $n \ge 1$, the length-1 modified decision list $L = ((\neg x_0, +1))$ has $L(0^n) = 1$,
so no integer polynomial $p$ computing $L$ on nonzero inputs can satisfy $p(0^n) = 0$. -/
theorem modifiedDecisionList_ptf_zero_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : ModifiedDecisionList n, L.length = 1 ∧
      ∀ p : MvPolynomial (Fin n) ℤ,
        (∀ x, L.evalInt x ≠ 0 →
          0 < L.evalReal x * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) →
        MvPolynomial.eval (bitPoint (fun _ : Fin n => false)) p ≠ 0 := by
  let L : ModifiedDecisionList n := ⟨[⟨⟨⟨0, hn⟩, true⟩, false⟩]⟩
  refine ⟨L, by simp [L, ModifiedDecisionList.length_eq_rules_length], fun p hp hzero => ?_⟩
  have hev : evalRules L.rules (fun _ => false) = some false := by simp [L]
  have hL0_int : L.evalInt (fun _ => false) = 1 := by
    rw [ModifiedDecisionList.evalInt_of_evalRules_some hev, signInt_false]
  have hpos := hp (fun _ => false) (by rw [hL0_int]; norm_num)
  rw [hzero] at hpos
  simp at hpos

/-! ### Shared Modified-Decision-List Approximation Engine -/

private theorem inv_sq_sum_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m _ =>
    cases m with
    | zero => norm_num
    | succ m =>
      have htele : ∀ N : ℕ,
          ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
            2 - 1 / ((N + 1 : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => norm_num
        | succ N ihN =>
          rw [Finset.sum_range_succ]
          have h1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
          have h2 : (0 : ℝ) < (N + 2 : ℕ) := by positivity
          have hstep : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) := by
            have heq : 1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) =
                1 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) := by
              field_simp [h1.ne', h2.ne']
              push_cast; ring
            rw [heq]
            have hle : ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2 := by
              have : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
              nlinarith
            exact one_div_le_one_div_of_le (by positivity) hle
          linarith
      have := htele (m + 1)
      have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith

/-- Characterization of `evalRules rs x = some b` via the first satisfied rule index. -/
theorem evalRules_eq_some_iff_first {n : ℕ} (rs : List (Rule n)) (x : BitString n)
    (b : Bool) :
    evalRules rs x = some b ↔
      ∃ i : Fin rs.length, (rs[i]).lit.eval x = true ∧ (rs[i]).out = b ∧
        ∀ j : Fin rs.length, j < i → (rs[j]).lit.eval x = false := by
  induction rs with
  | nil =>
    simp
  | cons r rs ih =>
    simp only [evalRules_cons]
    cases hrx : r.lit.eval x with
    | true =>
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨⟨0, Nat.succ_pos _⟩, hrx, rfl, fun j hj => ?_⟩
        exact absurd hj (Fin.not_lt_zero j)
      · rintro ⟨i, hi, hout, hprev⟩
        cases i using Fin.cases with
        | zero => exact hout
        | succ i' =>
          have h0 := hprev ⟨0, Nat.succ_pos _⟩ (Fin.mk_lt_mk.mpr (Nat.succ_pos i'.1))
          change r.lit.eval x = false at h0
          rw [hrx] at h0
          cases h0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨i, hi, hout, hprev⟩
        refine ⟨i.succ, hi, hout, fun j hj => ?_⟩
        cases j using Fin.cases with
        | zero => exact hrx
        | succ j' => exact hprev j' (Fin.succ_lt_succ_iff.mp hj)
      · rintro ⟨i, hi, hout, hprev⟩
        cases i using Fin.cases with
        | zero => simp [hrx] at hi
        | succ i' =>
          refine ⟨i', hi, hout, fun j' hj' => hprev j'.succ (Fin.succ_lt_succ_iff.mpr hj')⟩

/-- Shared modified-decision-list approximation core (Sections 3 & 4.1):
given a univariate approximator `P` with quadratic decay `ε / (2 t^2)` on `(2, N]` and error
`ε / 2` on `[0, 1]`, integer denominator-clearing constant `C`, and any subset `live` of rule
indices that includes every first-firing rule on `S` and keeps prefix counts `3 * count ≤ N` on `S`,
the linear combination
$\sum_{i \in \mathrm{live}} b_i \tilde{\ell}_i P(3 \sum_{j < i} \tilde{\ell}_j)$
achieves all five desired properties simultaneously. -/
theorem approx_modifiedDecisionList_core {n N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {P : Polynomial ℝ} {C : ℕ}
    (hP01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t - 1| ≤ ε / 2)
    (hP2N : ∀ t ∈ Set.Ioc (2 : ℝ) N, |P.eval t| ≤ (ε / 2) / t ^ 2)
    (hPC : ∃ Q : Polynomial ℤ, Polynomial.C (C : ℝ) * P = Q.map (Int.castRingHom ℝ))
    (L : ModifiedDecisionList n) (S : Set (BitString n))
    (live : Fin L.rules.length → Prop)
    (hlive_first : ∀ x ∈ S, ∀ i : Fin L.rules.length,
      (L.rules[i]).lit.eval x = true →
      (∀ j : Fin L.rules.length, j < i → (L.rules[j]).lit.eval x = false) →
      live i)
    (hlive_bound : ∀ x ∈ S, ∀ i : Fin L.rules.length, live i →
      3 * (Finset.univ.filter fun j : Fin L.rules.length =>
        j < i ∧ (L.rules[j]).lit.eval x = true).card ≤ N) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ P.natDegree + 1 ∧
      mvPolyWeight p ≤
        (L.rules.length : ℝ) * 2 * polyWeight P *
          max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree ∧
      EpsApproxOn S ε p L.evalReal ∧
      (∀ x, L.evalInt x = 0 → MvPolynomial.eval (bitPoint x) p = 0) ∧
      (∃ q : MvPolynomial (Fin n) ℤ,
        MvPolynomial.C (C : ℝ) * p = MvPolynomial.map (Int.castRingHom ℝ) q) := by
  classical
  let A (i : Fin L.rules.length) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (3 : ℝ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin L.rules.length => j < i),
        (L.rules[j]).lit.arith ℝ
  let term (i : Fin L.rules.length) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (signVal (L.rules[i]).out) * (L.rules[i]).lit.arith ℝ *
      Polynomial.aeval (A i) P
  let p : MvPolynomial (Fin n) ℝ :=
    ∑ i ∈ Finset.univ.filter live, term i
  have hA_deg (i : Fin L.rules.length) : (A i).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun j _ => Literal.totalDegree_arith_le _)
  have hA_wt (i : Fin L.rules.length) : mvPolyWeight (A i) ≤ 6 * (L.rules.length : ℝ) := by
    rw [mvPolyWeight_C_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsum : mvPolyWeight (∑ j ∈ Finset.univ.filter (fun j : Fin L.rules.length => j < i),
        (L.rules[j]).lit.arith ℝ) ≤ 2 * (L.rules.length : ℝ) := by
      refine (mvPolyWeight_sum_le (R := ℝ) _ _).trans ?_
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin L.rules.length => j < i),
              mvPolyWeight ((L.rules[j]).lit.arith ℝ)
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin L.rules.length => j < i), (2 : ℝ) :=
            Finset.sum_le_sum fun j _ => Literal.mvPolyWeight_arith_le _
        _ = ((Finset.univ.filter (fun j : Fin L.rules.length => j < i)).card : ℝ) * 2 := by
            simp
        _ ≤ (L.rules.length : ℝ) * 2 := by
            have hcard : (Finset.univ.filter (fun j : Fin L.rules.length => j < i)).card ≤
                L.rules.length := by
              simpa [Fintype.card_fin] using Finset.card_filter_le
                (Finset.univ : Finset (Fin L.rules.length)) (fun j => j < i)
            gcongr
        _ = 2 * (L.rules.length : ℝ) := by ring
    linarith
  have hA_eval (i : Fin L.rules.length) (x : BitString n) :
      MvPolynomial.eval (bitPoint x) (A i) =
        3 * ((Finset.univ.filter fun j : Fin L.rules.length =>
          j < i ∧ (L.rules[j]).lit.eval x = true).card : ℝ) := by
    simp only [A, map_mul, MvPolynomial.eval_C, map_sum, Literal.eval_arith]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j < i <;> cases (L.rules[j]).lit.eval x <;> simp [hji, bitVal]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · -- Degree bound: `p.totalDegree ≤ P.natDegree + 1`
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (signVal (L.rules[i]).out) * (L.rules[i]).lit.arith ℝ).totalDegree ≤
        1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact Literal.totalDegree_arith_le _
    have h2 : (Polynomial.aeval (A i) P).totalDegree ≤ P.natDegree := by
      exact (totalDegree_aeval_le P (A i)).trans
        ((Nat.mul_le_mul_left P.natDegree (hA_deg i)).trans (by simp))
    omega
  · -- Weight bound
    refine (mvPolyWeight_sum_le (R := ℝ) _ _).trans ?_
    have hterm_wt (i : Fin L.rules.length) :
        mvPolyWeight (term i) ≤
          2 * polyWeight P * max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree := by
      unfold term
      refine (mvPolyWeight_mul_le _ _).trans ?_
      rw [mvPolyWeight_C_mul, abs_signVal, one_mul]
      have hl : mvPolyWeight ((L.rules[i]).lit.arith ℝ) ≤ 2 := Literal.mvPolyWeight_arith_le _
      have haev : mvPolyWeight (Polynomial.aeval (A i) P) ≤
          polyWeight P * max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree := by
        refine (mvPolyWeight_aeval_le P (A i)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (polyWeight_nonneg P)
        refine pow_le_pow_left₀ (by positivity) ?_ P.natDegree
        exact max_le (le_max_left 1 _) ((hA_wt i).trans (le_max_right 1 _))
      have hmul := mul_le_mul hl haev (mvPolyWeight_nonneg _) (by norm_num)
      linarith
    calc ∑ i ∈ Finset.univ.filter live, mvPolyWeight (term i)
        ≤ ∑ _i ∈ Finset.univ.filter live,
            (2 * polyWeight P * max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree) :=
          Finset.sum_le_sum fun i _ => hterm_wt i
      _ = ((Finset.univ.filter live).card : ℝ) *
            (2 * polyWeight P * max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree) := by
          simp
      _ ≤ (L.rules.length : ℝ) *
            (2 * polyWeight P * max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree) := by
          have hcard : (Finset.univ.filter live).card ≤ L.rules.length := by
            simpa [Fintype.card_fin] using Finset.card_filter_le
              (Finset.univ : Finset (Fin L.rules.length)) live
          have hnn : 0 ≤ 2 * polyWeight P * max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree := by
            have := polyWeight_nonneg P
            positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
      _ = (L.rules.length : ℝ) * 2 * polyWeight P *
            max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree := by ring
  · -- Pointwise `ε`-approximation on `S`
    rw [epsApproxOn_iff]
    intro x hxS
    have hpeval : MvPolynomial.eval (bitPoint x) p =
        ∑ i ∈ Finset.univ.filter live,
          signVal (L.rules[i]).out * bitVal ℝ ((L.rules[i]).lit.eval x) *
            P.eval (MvPolynomial.eval (bitPoint x) (A i)) := by
      simp only [p, term, map_sum, map_mul, MvPolynomial.eval_C, Literal.eval_arith, eval_aeval_eq]
    rw [hpeval]
    cases hev : evalRules L.rules x with
    | none =>
      have hall := (evalRules_eq_none_iff L.rules x).mp hev
      have hzero : ∀ i ∈ Finset.univ.filter live,
          signVal (L.rules[i]).out * bitVal ℝ ((L.rules[i]).lit.eval x) *
            P.eval (MvPolynomial.eval (bitPoint x) (A i)) = 0 := by
        intro i _
        rw [hall (L.rules[i]) (List.getElem_mem i.isLt)]
        simp [bitVal]
      rw [Finset.sum_eq_zero hzero, ModifiedDecisionList.evalReal_of_evalRules_none hev]
      simp [hε.le]
    | some b =>
      obtain ⟨i₀, hi₀_true, hi₀_out, hi₀_first⟩ := (evalRules_eq_some_iff_first L.rules x b).mp hev
      have hi₀_live : i₀ ∈ Finset.univ.filter live :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlive_first x hxS i₀ hi₀_true hi₀_first⟩
      have hLval : L.evalReal x = signVal b :=
        ModifiedDecisionList.evalReal_of_evalRules_some hev
      rw [hLval, ← Finset.add_sum_erase _ _ hi₀_live]
      have hA0 : MvPolynomial.eval (bitPoint x) (A i₀) = 0 := by
        rw [hA_eval]
        have hempty : (Finset.univ.filter fun j : Fin L.rules.length =>
            j < i₀ ∧ (L.rules[j]).lit.eval x = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          rintro ⟨hji, hjt⟩
          have hfalse := hi₀_first j hji
          rw [hjt] at hfalse
          cases hfalse
        rw [hempty]
        simp
      have hlead : |signVal b - signVal (L.rules[i₀]).out *
          bitVal ℝ ((L.rules[i₀]).lit.eval x) * P.eval (MvPolynomial.eval (bitPoint x) (A i₀))| ≤
          ε / 2 := by
        rw [hi₀_out, hi₀_true, bitVal_true, mul_one, hA0,
          show signVal b - signVal b * P.eval 0 = -(signVal b * (P.eval 0 - 1)) by ring,
          abs_neg, abs_mul, abs_signVal, one_mul]
        exact hP01 0 ⟨le_rfl, zero_le_one⟩
      let activeTail := ((Finset.univ.filter live).erase i₀).filter
        fun i : Fin L.rules.length => (L.rules[i]).lit.eval x = true
      have htail_eq : ∑ i ∈ (Finset.univ.filter live).erase i₀,
          signVal (L.rules[i]).out * bitVal ℝ ((L.rules[i]).lit.eval x) *
            P.eval (MvPolynomial.eval (bitPoint x) (A i)) =
        ∑ i ∈ activeTail, signVal (L.rules[i]).out *
          P.eval (MvPolynomial.eval (bitPoint x) (A i)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases (L.rules[i]).lit.eval x <;> simp [bitVal]
      let cnt (i : Fin L.rules.length) : ℕ :=
        (Finset.univ.filter fun j : Fin L.rules.length =>
          j < i ∧ (L.rules[j]).lit.eval x = true).card
      have hcnt_pos : ∀ i ∈ activeTail, 1 ≤ cnt i := by
        intro i hi
        have hi_er := (Finset.mem_filter.mp hi).1
        have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi_er).1
        have hi_true : (L.rules[i]).lit.eval x = true := (Finset.mem_filter.mp hi).2
        have hi_gt : i₀ < i := by
          rcases lt_trichotomy i i₀ with hlt | heq | hgt
          · have hfalse := hi₀_first i hlt
            rw [hi_true] at hfalse
            cases hfalse
          · exact absurd heq hi_ne
          · exact hgt
        exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi_gt, hi₀_true⟩⟩
      have hcnt_inj : Set.InjOn cnt (activeTail : Set (Fin L.rules.length)) := by
        intro i₁ hi₁ i₂ hi₂ hEq
        have hlt_imp : ∀ a b : Fin L.rules.length,
            a ∈ activeTail → b ∈ activeTail → a < b → cnt a < cnt b := by
          intro a b ha _ hab
          have ha_true : (L.rules[a]).lit.eval x = true := (Finset.mem_filter.mp ha).2
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨hj.1.trans hab, hj.2⟩
          · intro heq
            have ha_mem : a ∈ Finset.univ.filter fun j : Fin L.rules.length =>
                j < b ∧ (L.rules[j]).lit.eval x = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, ha_true⟩
            rw [← heq] at ha_mem
            exact lt_irrefl a (Finset.mem_filter.mp ha_mem).2.1
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · exact absurd hEq (ne_of_lt (hlt_imp i₁ i₂ hi₁ hi₂ hlt))
        · exact heq
        · exact absurd hEq.symm (ne_of_lt (hlt_imp i₂ i₁ hi₂ hi₁ hgt))
      have htail_le : |∑ i ∈ activeTail, signVal (L.rules[i]).out *
          P.eval (MvPolynomial.eval (bitPoint x) (A i))| ≤ ε / 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_le : ∀ i ∈ activeTail,
            |signVal (L.rules[i]).out * P.eval (MvPolynomial.eval (bitPoint x) (A i))| ≤
              (ε / 2) / (9 * ((cnt i : ℝ) ^ 2)) := by
          intro i hi
          rw [abs_mul, abs_signVal, one_mul, hA_eval]
          have hci1 : 1 ≤ cnt i := hcnt_pos i hi
          have hi_live : live i :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).2).2
          have hciN : 3 * cnt i ≤ N := hlive_bound x hxS i hi_live
          have hmem : (3 * (cnt i : ℝ)) ∈ Set.Ioc (2 : ℝ) N := by
            refine ⟨?_, ?_⟩
            · have : (1 : ℝ) ≤ cnt i := by exact_mod_cast hci1
              linarith
            · exact_mod_cast hciN
          have hP := hP2N (3 * (cnt i : ℝ)) hmem
          convert hP using 2
          ring
        refine (Finset.sum_le_sum hterm_le).trans ?_
        have himg : ∑ i ∈ activeTail, (ε / 2) / (9 * ((cnt i : ℝ) ^ 2)) =
            ∑ c ∈ activeTail.image cnt, (ε / 2) / (9 * ((c : ℝ) ^ 2)) := by
          rw [Finset.sum_image (fun a ha b hb h => hcnt_inj ha hb h)]
        rw [himg]
        have hsub : activeTail.image cnt ⊆
            (Finset.range (L.rules.length + 1)).image (fun k : ℕ => k + 1) := by
          intro c hc
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
          have h1 : 1 ≤ cnt i := hcnt_pos i hi
          have hle : cnt i ≤ L.rules.length := by
            dsimp only [cnt]
            exact (Finset.card_filter_le _ _).trans (by simp)
          exact Finset.mem_image.mpr ⟨cnt i - 1, Finset.mem_range.mpr (by omega), by omega⟩
        have hsum_le : ∑ c ∈ activeTail.image cnt, (ε / 2) / (9 * ((c : ℝ) ^ 2)) ≤
            ∑ k ∈ Finset.range (L.rules.length + 1),
              (ε / 2) / (9 * (((k + 1 : ℕ) : ℝ) ^ 2)) := by
          calc ∑ c ∈ activeTail.image cnt, (ε / 2) / (9 * ((c : ℝ) ^ 2))
              ≤ ∑ c ∈ (Finset.range (L.rules.length + 1)).image (fun k : ℕ => k + 1),
                  (ε / 2) / (9 * ((c : ℝ) ^ 2)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ∑ k ∈ Finset.range (L.rules.length + 1),
                  (ε / 2) / (9 * (((k + 1 : ℕ) : ℝ) ^ 2)) := by
                rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        refine hsum_le.trans ?_
        have hfac : ∑ k ∈ Finset.range (L.rules.length + 1),
              (ε / 2) / (9 * (((k + 1 : ℕ) : ℝ) ^ 2)) =
            (ε / 18) * ∑ k ∈ Finset.range (L.rules.length + 1),
              (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac]
        have h2 := inv_sq_sum_le_two (L.rules.length + 1)
        nlinarith only [h2, hε]
      rw [htail_eq]
      have htri : |signVal b - (signVal (L.rules[i₀]).out *
            bitVal ℝ ((L.rules[i₀]).lit.eval x) *
            P.eval (MvPolynomial.eval (bitPoint x) (A i₀)) +
          ∑ i ∈ activeTail, signVal (L.rules[i]).out *
            P.eval (MvPolynomial.eval (bitPoint x) (A i)))| ≤
          |signVal b - signVal (L.rules[i₀]).out *
            bitVal ℝ ((L.rules[i₀]).lit.eval x) *
            P.eval (MvPolynomial.eval (bitPoint x) (A i₀))| +
          |∑ i ∈ activeTail, signVal (L.rules[i]).out *
            P.eval (MvPolynomial.eval (bitPoint x) (A i))| := by
        have hsub : signVal b - (signVal (L.rules[i₀]).out *
              bitVal ℝ ((L.rules[i₀]).lit.eval x) *
              P.eval (MvPolynomial.eval (bitPoint x) (A i₀)) +
            ∑ i ∈ activeTail, signVal (L.rules[i]).out *
              P.eval (MvPolynomial.eval (bitPoint x) (A i))) =
            (signVal b - signVal (L.rules[i₀]).out *
              bitVal ℝ ((L.rules[i₀]).lit.eval x) *
              P.eval (MvPolynomial.eval (bitPoint x) (A i₀))) +
            -(∑ i ∈ activeTail, signVal (L.rules[i]).out *
              P.eval (MvPolynomial.eval (bitPoint x) (A i))) := by ring
        rw [hsub]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      linarith only [htri, hlead, htail_le]
  · -- Vanishes wherever `L.evalInt x = 0`
    intro x hx0
    have hall := (L.evalInt_eq_zero_iff x).mp hx0
    simp only [p, term, map_sum, map_mul, MvPolynomial.eval_C, Literal.eval_arith]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hall (L.rules[i]) (List.getElem_mem i.isLt)]
    simp [bitVal]
  · -- Integer denominator clearing by `C`
    obtain ⟨Q, hQ⟩ := hPC
    let Aint (i : Fin L.rules.length) : MvPolynomial (Fin n) ℤ :=
      MvPolynomial.C (3 : ℤ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin L.rules.length => j < i),
          (L.rules[j]).lit.arith ℤ
    have hAmap (i : Fin L.rules.length) :
        MvPolynomial.map (Int.castRingHom ℝ) (Aint i) = A i := by
      simp only [Aint, A, map_mul, MvPolynomial.map_C, map_sum, Literal.map_intCast_arith,
        Int.coe_castRingHom, Int.cast_ofNat]
    let q : MvPolynomial (Fin n) ℤ :=
      ∑ i ∈ Finset.univ.filter live,
        MvPolynomial.C (signInt (L.rules[i]).out) * (L.rules[i]).lit.arith ℤ *
          Polynomial.aeval (Aint i) Q
    refine ⟨q, ?_⟩
    have hmap_aeval_aux (i : Fin L.rules.length) (R : Polynomial ℤ) :
        MvPolynomial.map (Int.castRingHom ℝ) (Polynomial.aeval (Aint i) R) =
          Polynomial.aeval (A i) (R.map (Int.castRingHom ℝ)) := by
      induction R using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp [map_add, Polynomial.map_add, ih₁, ih₂]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [hAmap i]
    have hmap_aeval (i : Fin L.rules.length) :
        MvPolynomial.map (Int.castRingHom ℝ) (Polynomial.aeval (Aint i) Q) =
          MvPolynomial.C (C : ℝ) * Polynomial.aeval (A i) P := by
      rw [hmap_aeval_aux i Q, ← hQ, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp only [q, p, term, Finset.mul_sum, map_sum, map_mul, MvPolynomial.map_C,
      Int.coe_castRingHom, signInt_cast, Literal.map_intCast_arith, hmap_aeval]
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Theorem  & Corollary  (Section 3) -/

/-- **Theorem  (Section 3, lines 176–178)** (with the sharp vanishing repair):
For every $\varepsilon > 0$, there exist constants $c_d, c_w > 0$ such that every modified decision
list $L$ of length $h$ on $\{0, 1\}^n$ is $\varepsilon$-approximated on $\{0, 1\}^n$ by a real
polynomial $p$ of degree at most $c_d \sqrt{h}$ and weight at most both
$(\max(n, 2))^{c_w \sqrt{h}}$ and $(\max(h, 2))^{c_w \sqrt{h}}$, vanishing wherever $L(x) = 0$
(in particular $p(0^n) = 0$ whenever all literals of $L$ are unnegated). -/
theorem approximate_modifiedDecisionList {ε : ℝ} (hε : 0 < ε) :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n h : ℕ) (L : ModifiedDecisionList n), L.length = h →
        ∃ p : MvPolynomial (Fin n) ℝ,
          (p.totalDegree : ℝ) ≤ c_d * Real.sqrt h ∧
          mvPolyWeight p ≤ (max (n : ℝ) 2) ^ (c_w * Real.sqrt h) ∧
          mvPolyWeight p ≤ (max (h : ℝ) 2) ^ (c_w * Real.sqrt h) ∧
          EpsApproxOn Set.univ ε p L.evalReal ∧
          (∀ x, L.evalInt x = 0 → MvPolynomial.eval (bitPoint x) p = 0) ∧
          ((∀ r ∈ L.rules, r.lit.negated = false) →
            MvPolynomial.eval (bitPoint (fun _ => false)) p = 0) := by
  obtain ⟨u_d, u_w, u_c, hu_d, hu_w, -, hU⟩ := exists_univariate_approximator 2 (half_pos hε)
  set c_d : ℝ := 2 * u_d + 1
  set c_w : ℝ := 2 * u_w + 10 * u_d + 4
  refine ⟨c_d, c_w, by positivity, by positivity, fun n h L hlen => ?_⟩
  set L' := L.dedup
  set h' := L'.length
  have hh'_eq : L'.rules.length = h' := (L'.length_eq_rules_length).symm
  have hh'_le_h : h' ≤ h := hlen ▸ L.length_dedup_le
  have hh'_le_2n : h' ≤ 2 * n := L.length_dedup_le_two_mul
  by_cases hh'0 : h' = 0
  · -- Empty deduplicated list: `L.evalReal = 0`, so `p = 0` works.
    refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [MvPolynomial.totalDegree_zero, CharP.cast_eq_zero]
      positivity
    · rw [mvPolyWeight_zero]; positivity
    · rw [mvPolyWeight_zero]; positivity
    · rw [epsApproxOn_iff]
      intro x _
      have hnil : L'.rules = [] := List.eq_nil_of_length_eq_zero (hh'_eq.trans hh'0)
      have hev : evalRules L'.rules x = none := by simp [hnil]
      have h0 : L.evalReal x = 0 := by
        rw [← L.evalReal_dedup, ModifiedDecisionList.evalReal_of_evalRules_none hev]
      simp [h0, hε.le]
    · intro x _; simp
    · intro _; simp
  · have hh'1 : 1 ≤ h' := Nat.pos_of_ne_zero hh'0
    have hh1 : 1 ≤ h := hh'1.trans hh'_le_h
    have hsqrt_h'_ge1 : (1 : ℝ) ≤ Real.sqrt h' := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hh'1
    have hsqrt_h_ge1 : (1 : ℝ) ≤ Real.sqrt h := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hh1
    have hsqrt_le : Real.sqrt h' ≤ Real.sqrt h := Real.sqrt_le_sqrt (by exact_mod_cast hh'_le_h)
    have hsqrt3 : Real.sqrt (3 * h' : ℕ) ≤ 2 * Real.sqrt h' := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg h']
    obtain ⟨P, C, -, hPdeg, hPwt, hP01, hP2N, hPC, -⟩ := hU (3 * h')
    obtain ⟨p, hpdeg, hpwt, hpapp, hpzero, -⟩ :=
      approx_modifiedDecisionList_core hε hP01 hP2N hPC L' Set.univ (fun _ => True)
        (fun _ _ _ _ _ => trivial) (fun x _ i _ => by
          have hle : (Finset.univ.filter fun j : Fin L'.rules.length =>
              j < i ∧ (L'.rules[j]).lit.eval x = true).card ≤ h' := by
            rw [← hh'_eq]
            simpa [Fintype.card_fin] using Finset.card_filter_le
              (Finset.univ : Finset (Fin L'.rules.length))
              (fun j => j < i ∧ (L'.rules[j]).lit.eval x = true)
          omega)
    have hpdeg_r : (p.totalDegree : ℝ) ≤ c_d * Real.sqrt h := by
      have h1 : (p.totalDegree : ℝ) ≤ (P.natDegree : ℝ) + 1 := by exact_mod_cast hpdeg
      have h2 : (P.natDegree : ℝ) ≤ 2 * u_d * Real.sqrt h' := by
        calc (P.natDegree : ℝ) ≤ u_d * Real.sqrt (3 * h' : ℕ) := hPdeg
          _ ≤ u_d * (2 * Real.sqrt h') := by gcongr
          _ = 2 * u_d * Real.sqrt h' := by ring
      simp only [c_d]
      nlinarith
    have hwt_base : ∀ B : ℝ, 2 ≤ B → (h' : ℝ) ≤ 2 * B →
        mvPolyWeight p ≤ B ^ (c_w * Real.sqrt h) := by
      intro B hB2 hh'B
      have hB1 : 1 ≤ B := by linarith
      have hBpos : 0 < B := by linarith
      have h6h'_le : max (1 : ℝ) (6 * (h' : ℝ)) ≤ B ^ 5 := by
        have h6 : 6 * (h' : ℝ) ≤ 12 * B := by linarith
        have h12 : 12 * B ≤ B ^ 5 := by
          have h16 : (16 : ℝ) ≤ B ^ 4 := by
            calc (16 : ℝ) = 2 ^ 4 := by norm_num
              _ ≤ B ^ 4 := pow_le_pow_left₀ (by norm_num) hB2 4
          have : B ^ 5 = B ^ 4 * B := by ring
          nlinarith
        exact max_le (one_le_pow₀ hB1) (h6.trans h12)
      have h2h'_le : (h' : ℝ) * 2 ≤ B ^ 3 := by
        have h4 : (4 : ℝ) ≤ B ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
        have : B ^ 3 = B ^ 2 * B := by ring
        nlinarith
      have hPdeg_le : (P.natDegree : ℝ) ≤ 2 * u_d * Real.sqrt h := by
        calc (P.natDegree : ℝ) ≤ u_d * Real.sqrt (3 * h' : ℕ) := hPdeg
          _ ≤ u_d * (2 * Real.sqrt h') := by gcongr
          _ ≤ u_d * (2 * Real.sqrt h) := by gcongr
          _ = 2 * u_d * Real.sqrt h := by ring
      have hPwt_le : polyWeight P ≤ B ^ (2 * u_w * Real.sqrt h) := by
        calc polyWeight P ≤ (2 : ℝ) ^ (u_w * Real.sqrt (3 * h' : ℕ)) := hPwt
          _ ≤ (2 : ℝ) ^ (2 * u_w * Real.sqrt h) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
          _ ≤ B ^ (2 * u_w * Real.sqrt h) :=
              Real.rpow_le_rpow (by norm_num) hB2 (by positivity)
      have hpow_le : max (1 : ℝ) (6 * (h' : ℝ)) ^ P.natDegree ≤
          B ^ (10 * u_d * Real.sqrt h) := by
        calc max (1 : ℝ) (6 * (h' : ℝ)) ^ P.natDegree
            ≤ (B ^ 5) ^ P.natDegree := pow_le_pow_left₀ (by positivity) h6h'_le _
          _ = B ^ (5 * P.natDegree) := by rw [← pow_mul]
          _ = B ^ ((5 * P.natDegree : ℕ) : ℝ) := (Real.rpow_natCast B _).symm
          _ ≤ B ^ (10 * u_d * Real.sqrt h) :=
              Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      have hB3_le : B ^ (3 : ℕ) ≤ B ^ (4 * Real.sqrt h) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      calc mvPolyWeight p
          ≤ ((h' : ℝ) * 2) * polyWeight P * max 1 (6 * (h' : ℝ)) ^ P.natDegree := by
            simpa [hh'_eq] using hpwt
        _ ≤ B ^ (3 : ℕ) * B ^ (2 * u_w * Real.sqrt h) * B ^ (10 * u_d * Real.sqrt h) := by
            have h1 := mul_le_mul h2h'_le hPwt_le (polyWeight_nonneg P) (by positivity)
            exact mul_le_mul h1 hpow_le (by positivity) (by positivity)
        _ ≤ B ^ (4 * Real.sqrt h) * B ^ (2 * u_w * Real.sqrt h) *
              B ^ (10 * u_d * Real.sqrt h) := by
            gcongr
        _ = B ^ (4 * Real.sqrt h + 2 * u_w * Real.sqrt h + 10 * u_d * Real.sqrt h) := by
            rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        _ = B ^ (c_w * Real.sqrt h) := by congr 1; simp only [c_w]; ring
    have hwt_n : mvPolyWeight p ≤ (max (n : ℝ) 2) ^ (c_w * Real.sqrt h) :=
      hwt_base (max (n : ℝ) 2) (le_max_right _ _)
        ((by exact_mod_cast hh'_le_2n : (h' : ℝ) ≤ 2 * (n : ℝ)).trans
          (by linarith [le_max_left (n : ℝ) 2]))
    have hwt_h : mvPolyWeight p ≤ (max (h : ℝ) 2) ^ (c_w * Real.sqrt h) :=
      hwt_base (max (h : ℝ) 2) (le_max_right _ _)
        ((by exact_mod_cast hh'_le_h : (h' : ℝ) ≤ (h : ℝ)).trans
          (by linarith [le_max_left (h : ℝ) 2, le_max_right (h : ℝ) 2]))
    refine ⟨p, hpdeg_r, hwt_n, hwt_h, ?_, ?_, ?_⟩
    · rw [epsApproxOn_iff]
      intro x hx
      rw [← L.evalReal_dedup x]
      exact (epsApproxOn_iff.mp hpapp) x hx
    · intro x hx0
      exact hpzero x (by simpa [L', L.evalInt_dedup] using hx0)
    · intro hpos
      refine hpzero (fun _ => false) ?_
      rw [L.evalInt_dedup, L.evalInt_eq_zero_iff]
      intro r hr
      exact Literal.eval_of_negated_false (hpos r hr) (fun _ => false)

/-- Shared-constant integer PTF for modified decision lists of length at most `h`
(Corollary , lines 194–196, and inner approximator for Appendix A):
there exist universal constants `c_d, c_w > 0` such that for every `h : ℕ` there exists a single
positive integer `C` (independent of `n` and `L`) with `C ≤ (max h 2)^(c_w √h)`, and for every
`n : ℕ` and every modified decision list `L` of length `≤ h` on `{0, 1}^n`, an integer polynomial
`p` of degree `≤ c_d √h` and weight `≤ (max h 2)^(c_w √h)` satisfying
$|p(x) - C \cdot L(x)| \le C / 100$ for all $x$ and $p(x) = 0$ whenever $L(x) = 0$. -/
theorem ptf_modifiedDecisionList_sharedC :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ h : ℕ, ∃ C : ℕ, 0 < C ∧ (C : ℝ) ≤ (max (h : ℝ) 2) ^ (c_w * Real.sqrt h) ∧
        ∀ (n : ℕ) (L : ModifiedDecisionList n), L.length ≤ h →
          ∃ p : MvPolynomial (Fin n) ℤ,
            (p.totalDegree : ℝ) ≤ c_d * Real.sqrt h ∧
            ((mvPolyWeight p : ℤ) : ℝ) ≤ (max (h : ℝ) 2) ^ (c_w * Real.sqrt h) ∧
            (∀ x, |((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) - (C : ℝ) * L.evalReal x| ≤
              (C : ℝ) / 100) ∧
            (∀ x, L.evalInt x = 0 → MvPolynomial.eval (bitPoint x) p = 0) ∧
            (∀ x, L.evalInt x ≠ 0 →
              0 < L.evalReal x * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) := by
  obtain ⟨u_d, u_w, u_c, hu_d, hu_w, hu_c, hU⟩ :=
    exists_univariate_approximator 2 (show (0 : ℝ) < (1 / 100) / 2 by norm_num)
  set c_d : ℝ := 2 * u_d + 1
  set c_w : ℝ := 2 * u_w + 10 * u_d + 6 * u_c + 4
  refine ⟨c_d, c_w, by positivity, by positivity, fun h => ?_⟩
  by_cases hh0 : h = 0
  · subst hh0
    refine ⟨1, one_pos, by simp, fun n L hlen => ?_⟩
    have hnil : L.rules = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (L.length_eq_rules_length ▸ hlen))
    refine ⟨0, by simp, by simp, fun x => ?_, fun _ _ => by simp, fun x hx => ?_⟩
    · have hev : evalRules L.rules x = none := by simp [hnil]
      rw [ModifiedDecisionList.evalReal_of_evalRules_none hev]
      simp
    · have hev : evalRules L.rules x = none := by simp [hnil]
      exact absurd (ModifiedDecisionList.evalInt_of_evalRules_none hev) hx
  · have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt h := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hh1
    have hsqrt3 : Real.sqrt (3 * h : ℕ) ≤ 2 * Real.sqrt h := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg h]
    obtain ⟨P, C, hCpos, hPdeg, hPwt, hP01, hP2N, hPC, hC_le⟩ := hU (3 * h)
    set B : ℝ := max (h : ℝ) 2
    have hB2 : 2 ≤ B := le_max_right _ _
    have hB1 : 1 ≤ B := by linarith
    have hBpos : 0 < B := by linarith
    have h3h_le : max ((3 * h : ℕ) : ℝ) 2 ≤ B ^ 3 := by
      have h3h : ((3 * h : ℕ) : ℝ) ≤ 3 * B := by
        push_cast; linarith [le_max_left (h : ℝ) 2]
      have h3B : 3 * B ≤ B ^ 3 := by
        have h4 : (4 : ℝ) ≤ B ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
        have : B ^ 3 = B ^ 2 * B := by ring
        nlinarith
      exact max_le (h3h.trans h3B) (by nlinarith)
    have hC_B : (C : ℝ) ≤ B ^ (6 * u_c * Real.sqrt h) := by
      calc (C : ℝ) ≤ (max ((3 * h : ℕ) : ℝ) 2) ^ (u_c * Real.sqrt (3 * h : ℕ)) := hC_le
        _ ≤ (B ^ 3) ^ (u_c * Real.sqrt (3 * h : ℕ)) :=
            Real.rpow_le_rpow (by positivity) h3h_le (by positivity)
        _ = B ^ ((3 : ℝ) * (u_c * Real.sqrt (3 * h : ℕ))) := by
            rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hBpos.le]; push_cast; rfl
        _ ≤ B ^ (6 * u_c * Real.sqrt h) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by nlinarith)
    have hC_cw : (C : ℝ) ≤ B ^ (c_w * Real.sqrt h) :=
      hC_B.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by simp only [c_w]; nlinarith))
    refine ⟨C, hCpos, hC_cw, fun n L hlen => ?_⟩
    have hlen' : L.rules.length ≤ h := L.length_eq_rules_length ▸ hlen
    obtain ⟨pR, hpRdeg, hpRwt, hpRapp, hpRzero, ⟨q, hq⟩⟩ :=
      approx_modifiedDecisionList_core (show (0 : ℝ) < 1 / 100 by norm_num)
        hP01 hP2N hPC L Set.univ (fun _ => True) (fun _ _ _ _ _ => trivial) (fun x _ i _ => by
          have hle : (Finset.univ.filter fun j : Fin L.rules.length =>
              j < i ∧ (L.rules[j]).lit.eval x = true).card ≤ L.rules.length := by
            simpa [Fintype.card_fin] using Finset.card_filter_le
              (Finset.univ : Finset (Fin L.rules.length))
              (fun j => j < i ∧ (L.rules[j]).lit.eval x = true)
          omega)
    have hq_deg : q.totalDegree ≤ pR.totalDegree := by
      have hsupp : q.support ⊆ pR.support := by
        intro m hm
        have hm' : (MvPolynomial.map (Int.castRingHom ℝ) q).coeff m ≠ 0 := by
          rw [MvPolynomial.coeff_map, Int.coe_castRingHom, Int.cast_ne_zero]
          exact MvPolynomial.mem_support_iff.mp hm
        rw [← hq, MvPolynomial.coeff_C_mul] at hm'
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm')
      exact Finset.sup_mono hsupp
    have hq_eval (x : BitString n) :
        ((MvPolynomial.eval (bitPoint x) q : ℤ) : ℝ) =
          (C : ℝ) * MvPolynomial.eval (bitPoint x) pR := by
      have h1 := congrArg (MvPolynomial.eval (bitPoint x)) hq
      rw [eval_map_intCast_bitPoint q x, map_mul, MvPolynomial.eval_C] at h1
      exact h1.symm
    have hq_wt : ((mvPolyWeight q : ℤ) : ℝ) = (C : ℝ) * mvPolyWeight pR := by
      rw [← mvPolyWeight_map_intCast, ← hq, mvPolyWeight_C_mul, abs_of_pos (by positivity)]
    have hq_wt_le : ((mvPolyWeight q : ℤ) : ℝ) ≤ B ^ (c_w * Real.sqrt h) := by
      have h6h_le : max (1 : ℝ) (6 * (L.rules.length : ℝ)) ≤ B ^ 5 := by
        have hL_le : (L.rules.length : ℝ) ≤ B :=
          (by exact_mod_cast hlen' : (L.rules.length : ℝ) ≤ h).trans (le_max_left _ _)
        have h16 : (16 : ℝ) ≤ B ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ B ^ 4 := pow_le_pow_left₀ (by norm_num) hB2 4
        have : B ^ 5 = B ^ 4 * B := by ring
        exact max_le (one_le_pow₀ hB1) (by nlinarith)
      have h2L_le : (L.rules.length : ℝ) * 2 ≤ B ^ 3 := by
        have hL_le : (L.rules.length : ℝ) ≤ B :=
          (by exact_mod_cast hlen' : (L.rules.length : ℝ) ≤ h).trans (le_max_left _ _)
        have h4 : (4 : ℝ) ≤ B ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB2 2
        have : B ^ 3 = B ^ 2 * B := by ring
        nlinarith
      have hPdeg_le : (P.natDegree : ℝ) ≤ 2 * u_d * Real.sqrt h := by
        calc (P.natDegree : ℝ) ≤ u_d * Real.sqrt (3 * h : ℕ) := hPdeg
          _ ≤ u_d * (2 * Real.sqrt h) := by gcongr
          _ = 2 * u_d * Real.sqrt h := by ring
      have hPwt_le : polyWeight P ≤ B ^ (2 * u_w * Real.sqrt h) := by
        calc polyWeight P ≤ (2 : ℝ) ^ (u_w * Real.sqrt (3 * h : ℕ)) := hPwt
          _ ≤ (2 : ℝ) ^ (2 * u_w * Real.sqrt h) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
          _ ≤ B ^ (2 * u_w * Real.sqrt h) :=
              Real.rpow_le_rpow (by norm_num) hB2 (by positivity)
      have hpow_le : max (1 : ℝ) (6 * (L.rules.length : ℝ)) ^ P.natDegree ≤
          B ^ (10 * u_d * Real.sqrt h) := by
        calc max (1 : ℝ) (6 * (L.rules.length : ℝ)) ^ P.natDegree
            ≤ (B ^ 5) ^ P.natDegree := pow_le_pow_left₀ (by positivity) h6h_le _
          _ = B ^ (5 * P.natDegree) := by rw [← pow_mul]
          _ = B ^ ((5 * P.natDegree : ℕ) : ℝ) := (Real.rpow_natCast B _).symm
          _ ≤ B ^ (10 * u_d * Real.sqrt h) :=
              Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      have hB3_le : B ^ (3 : ℕ) ≤ B ^ (4 * Real.sqrt h) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
      have hpRwt_B : mvPolyWeight pR ≤ B ^ ((2 * u_w + 10 * u_d + 4) * Real.sqrt h) := by
        calc mvPolyWeight pR
            ≤ ((L.rules.length : ℝ) * 2) * polyWeight P *
                max 1 (6 * (L.rules.length : ℝ)) ^ P.natDegree := hpRwt
          _ ≤ B ^ (3 : ℕ) * B ^ (2 * u_w * Real.sqrt h) * B ^ (10 * u_d * Real.sqrt h) := by
              have h1 := mul_le_mul h2L_le hPwt_le (polyWeight_nonneg P) (by positivity)
              exact mul_le_mul h1 hpow_le (by positivity) (by positivity)
          _ ≤ B ^ (4 * Real.sqrt h) * B ^ (2 * u_w * Real.sqrt h) *
                B ^ (10 * u_d * Real.sqrt h) := by gcongr
          _ = B ^ (4 * Real.sqrt h + 2 * u_w * Real.sqrt h + 10 * u_d * Real.sqrt h) := by
              rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          _ = B ^ ((2 * u_w + 10 * u_d + 4) * Real.sqrt h) := by congr 1; ring
      rw [hq_wt]
      calc (C : ℝ) * mvPolyWeight pR
          ≤ B ^ (6 * u_c * Real.sqrt h) * B ^ ((2 * u_w + 10 * u_d + 4) * Real.sqrt h) :=
            mul_le_mul hC_B hpRwt_B (mvPolyWeight_nonneg pR) (by positivity)
        _ = B ^ (6 * u_c * Real.sqrt h + (2 * u_w + 10 * u_d + 4) * Real.sqrt h) :=
            (Real.rpow_add hBpos _ _).symm
        _ = B ^ (c_w * Real.sqrt h) := by congr 1; simp only [c_w]; ring
    refine ⟨q, ?_, hq_wt_le, ?_, ?_, ?_⟩
    · have h1 : (q.totalDegree : ℝ) ≤ (P.natDegree : ℝ) + 1 := by
        exact_mod_cast hq_deg.trans hpRdeg
      have h2 : (P.natDegree : ℝ) ≤ 2 * u_d * Real.sqrt h := by
        calc (P.natDegree : ℝ) ≤ u_d * Real.sqrt (3 * h : ℕ) := hPdeg
          _ ≤ u_d * (2 * Real.sqrt h) := by gcongr
          _ = 2 * u_d * Real.sqrt h := by ring
      simp only [c_d]; nlinarith
    · intro x
      rw [hq_eval x]
      have happ := (epsApproxOn_iff.mp hpRapp) x (Set.mem_univ x)
      rw [abs_sub_comm] at happ
      have hmul : |(C : ℝ) * MvPolynomial.eval (bitPoint x) pR - (C : ℝ) * L.evalReal x| =
          (C : ℝ) * |MvPolynomial.eval (bitPoint x) pR - L.evalReal x| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      rw [hmul]
      have := mul_le_mul_of_nonneg_left happ (by positivity : (0 : ℝ) ≤ C)
      linarith
    · intro x hx0
      have h1 := hq_eval x
      rw [hpRzero x hx0, mul_zero] at h1
      exact_mod_cast h1
    · intro x hxne
      have hC_r : (0 : ℝ) < C := by positivity
      have habs1 : |L.evalReal x| = 1 := L.abs_evalReal_eq_one hxne
      have hsq : L.evalReal x * L.evalReal x = 1 := by
        nlinarith [sq_abs (L.evalReal x)]
      have happ := (epsApproxOn_iff.mp hpRapp) x (Set.mem_univ x)
      rw [hq_eval x]
      have hdiff : |L.evalReal x * ((C : ℝ) * MvPolynomial.eval (bitPoint x) pR) - (C : ℝ)| ≤
          (C : ℝ) / 100 := by
        have heq : L.evalReal x * ((C : ℝ) * MvPolynomial.eval (bitPoint x) pR) - (C : ℝ) =
            -(C : ℝ) * L.evalReal x * (L.evalReal x - MvPolynomial.eval (bitPoint x) pR) := by
          have : L.evalReal x * L.evalReal x = 1 := hsq
          calc L.evalReal x * ((C : ℝ) * MvPolynomial.eval (bitPoint x) pR) - (C : ℝ)
              = (C : ℝ) * L.evalReal x * MvPolynomial.eval (bitPoint x) pR -
                  (C : ℝ) * (L.evalReal x * L.evalReal x) := by rw [this]; ring
            _ = -(C : ℝ) * L.evalReal x * (L.evalReal x - MvPolynomial.eval (bitPoint x) pR) := by
                  ring
        rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos hC_r, habs1, mul_one]
        linarith [mul_le_mul_of_nonneg_left happ hC_r.le]
      linarith [(abs_le.mp hdiff).1]

/-- **Corollary  (Section 3, lines 194–196)** (with the sharp vanishing repair):
every modified decision list of length `h` on `{0, 1}^n` is computed by an integer PTF of degree
$O(\sqrt{h})$ and weight $h^{O(\sqrt{h})}$, vanishing wherever $L(x) = 0$. -/
theorem ptf_modifiedDecisionList :
    ∃ c_d c_w : ℝ, 0 < c_d ∧ 0 < c_w ∧
      ∀ (n h : ℕ) (L : ModifiedDecisionList n), L.length = h →
        ∃ p : MvPolynomial (Fin n) ℤ,
          (p.totalDegree : ℝ) ≤ c_d * Real.sqrt h ∧
          ((mvPolyWeight p : ℤ) : ℝ) ≤ (max (h : ℝ) 2) ^ (c_w * Real.sqrt h) ∧
          (∀ x, L.evalInt x = 0 → MvPolynomial.eval (bitPoint x) p = 0) ∧
          (∀ x, L.evalInt x ≠ 0 →
            0 < L.evalReal x * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) := by
  obtain ⟨c_d, c_w, hcd, hcw, hM⟩ := ptf_modifiedDecisionList_sharedC
  refine ⟨c_d, c_w, hcd, hcw, fun n h L hlen => ?_⟩
  obtain ⟨C, -, -, hL⟩ := hM h
  obtain ⟨p, hdeg, hwt, -, hzero, hsign⟩ := hL n L hlen.le
  exact ⟨p, hdeg, hwt, hzero, hsign⟩

end Papers.arxiv_2207_09371
