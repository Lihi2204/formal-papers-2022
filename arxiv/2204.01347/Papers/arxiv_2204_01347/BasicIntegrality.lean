module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Integrality and
   some evaluations of odd multiple harmonic sums", arXiv:2204.01347v1,
   https://arxiv.org/abs/2204.01347v1. Original paper copyright (c) 2022 Zhonghua Li, Zhenlu Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01347.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Integrality Results for `arXiv:2204.01347v1`

Foundational non-integrality theorems, comparison inequalities, and $p$-adic valuation lemmas
for Zhonghua Li and Zhenlu Wang, *Integrality and some evaluations of odd multiple harmonic sums*
(`arXiv:2204.01347v1`, Section 2).

## Main results

- `Papers.arxiv_2204_01347.theorem_star_integrality`: Theorem 1.1
  ($\overline{H}_n^\star(s_1, \dots, s_r) \notin \mathbb{Z}$ for $n \ge 2$).
- `Papers.arxiv_2204_01347.lemma_order_of_s_t`: Lemma 2.2
  ($\mathbf{s} \ge \mathbf{t} \implies \overline{H}_n(\mathbf{s}) \le \overline{H}_n(\mathbf{t})$),
  together with comparison, factorial-bound, tail-split, and logarithmic upper-bound corollaries.
- `Papers.arxiv_2204_01347.lemma_large_depth`: Lemma 2.3
  (non-integrality when $e(\tfrac{1}{2}\log(2n - 1) + 1) \le r \le n$).
- `Papers.arxiv_2204_01347.padicValRat_oddMHS_of_odd_prime` and
  `Papers.arxiv_2204_01347.not_isInt_of_odd_prime`: sharp odd-prime repair of the $p$-adic
  valuation proof of Lemma 2.4.
- `Papers.arxiv_2204_01347.lemma_p_condition_proof_counterexample` and
  `Papers.arxiv_2204_01347.lemma_p_condition_proof_nonneg_val_counterexample`: concrete
  counterexamples to the literal $v_p = -\mathrm{wt}(\mathbf{s})$ proof claim of Lemma 2.4.
- `Papers.arxiv_2204_01347.lemma_upper_bound_s1`: Lemma 2.8 (for fixed $s_2, \dots, s_r$,
  non-integrality holds for all sufficiently large $s_1$).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_01347

open Finset BigOperators

/-! ### 1. Private $p$-adic Valuation and Order-Embedding Helpers -/

/-- A rational number with strictly negative $p$-adic valuation is not an integer. -/
private lemma not_isInt_of_padicValRat_neg {p : ℕ} {q : ℚ} (hq : padicValRat p q < 0) :
    ¬ ∃ m : ℤ, (m : ℚ) = q := by
  rintro ⟨m, rfl⟩
  rw [padicValRat.of_int] at hq
  exact not_lt_of_ge (Nat.cast_nonneg (padicValInt p m)) hq

/-- Multiplicativity of `padicValRat` over finite products of nonzero rationals. -/
private lemma padicValRat_prod {ι : Type*} (s : Finset ι) (p : ℕ)
    [Fact p.Prime] (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hft : ∀ i ∈ t, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [padicValRat.mul (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.mpr hft),
      ih hft]

/-- Valuation of `1 / (2m + 1)^s` at a prime `p`. -/
private lemma padicValRat_inv_odd_pow {p : ℕ} [Fact p.Prime] (m s : ℕ) :
    padicValRat p ((1 : ℚ) / ((2 * m + 1 : ℚ) ^ s)) =
      -((s * multiplicity p (2 * m + 1) : ℕ) : ℤ) := by
  have hpow : (2 * m + 1 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by positivity)
  rw [padicValRat.div one_ne_zero hpow, padicValRat.one, zero_sub, padicValRat.pow]
  have hcast : (2 * m + 1 : ℚ) = ((2 * m + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, padicValRat.of_nat]
  push_cast
  ring

/-- If `¬ p ∣ n` and `n ≠ 0`, then `multiplicity p n = 0`. -/
private lemma multiplicity_eq_zero_of_not_dvd {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (hndvd : ¬ p ∣ n) : multiplicity p n = 0 := by
  by_contra hne
  exact hndvd ((dvd_iff_multiplicity_ne_zero hn).mpr hne)

/-- Lower bound on `padicValRat` of a nonempty sum of positive rationals. -/
private lemma padicValRat_sum_ge_of_pos {ι : Type*} (S : Finset ι) (p : ℕ)
    [Fact p.Prime] (f : ι → ℚ) (hpos : ∀ i ∈ S, 0 < f i) (c : ℤ)
    (hc : ∀ i ∈ S, c ≤ padicValRat p (f i)) (hS : S.Nonempty) :
    c ≤ padicValRat p (∑ i ∈ S, f i) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hc a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [Finset.sum_cons]
    have hfa := hpos a (Finset.mem_cons_self a t)
    have hft := Finset.sum_pos (fun i hi ↦ hpos i (Finset.mem_cons_of_mem hi)) ht
    exact le_trans
      (le_min (hc a (Finset.mem_cons_self a t))
        (ih (fun i hi ↦ hpos i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ hc i (Finset.mem_cons_of_mem hi))))
      (padicValRat.min_le_padicValRat_add (ne_of_gt (add_pos hfa hft)))

/-- If one positive summand has strictly smallest $p$-adic valuation, the sum has that
valuation. -/
private lemma padicValRat_sum_eq_unique_min {ι : Type*} (S : Finset ι) (p : ℕ)
    [Fact p.Prime] (f : ι → ℚ) (hpos : ∀ i ∈ S, 0 < f i) (i₀ : ι) (hi₀ : i₀ ∈ S)
    (hlt : ∀ i ∈ S, i ≠ i₀ → padicValRat p (f i₀) < padicValRat p (f i)) :
    padicValRat p (∑ i ∈ S, f i) = padicValRat p (f i₀) := by
  classical
  rw [← Finset.add_sum_erase S f hi₀]
  by_cases he : (S.erase i₀).Nonempty
  · have hrest_pos := Finset.sum_pos (fun i hi ↦ hpos i (Finset.mem_of_mem_erase hi)) he
    have hge : padicValRat p (f i₀) + 1 ≤ padicValRat p (∑ i ∈ S.erase i₀, f i) :=
      padicValRat_sum_ge_of_pos (S.erase i₀) p f
        (fun i hi ↦ hpos i (Finset.mem_of_mem_erase hi)) _
        (fun i hi ↦ Int.add_one_le_iff.mpr
          (hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))) he
    exact padicValRat.add_eq_of_lt (ne_of_gt (add_pos (hpos i₀ hi₀) hrest_pos))
      (ne_of_gt (hpos i₀ hi₀)) (ne_of_gt hrest_pos) (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, add_zero]

/-- Any strictly monotone endomorphism of `Fin r` is the identity. -/
private lemma strictMono_fin_eq_id {r : ℕ} {f : Fin r → Fin r} (hf : StrictMono f) :
    f = id := by
  let e : Equiv.Perm (Fin r) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
  have hsymm : StrictMono e.symm := fun a b hab ↦ by
    by_contra hle
    have hfe : e (e.symm b) ≤ e (e.symm a) := hf.monotone (not_lt.mp hle)
    simp only [Equiv.apply_symm_apply] at hfe
    exact not_lt_of_ge hfe hab
  ext j
  exact le_antisymm (by simpa [e] using hsymm.id_le (e j)) (hf.id_le j)

/-- Valuation of a product term `∏ j, 1 / (2 * k j + 1)^(s j)`. -/
private lemma padicValRat_odd_prod {r n p : ℕ} [Fact p.Prime] (k : Fin r → Fin n)
    (s : Fin r → ℕ) :
    padicValRat p (∏ j : Fin r, (1 : ℚ) / ((2 * (k j : ℕ) + 1 : ℚ) ^ (s j))) =
      -((∑ j : Fin r, s j * multiplicity p (2 * (k j : ℕ) + 1) : ℕ) : ℤ) := by
  rw [padicValRat_prod Finset.univ p _ (fun j _ ↦ by positivity)]
  simp_rw [padicValRat_inv_odd_pow]
  rw [Finset.sum_neg_distrib, Nat.cast_sum]

/-- For `1 ≤ r` and `∀ j, 1 ≤ s j`, the weight is at least `1`. -/
private lemma one_le_weight {r : ℕ} (hr : 1 ≤ r) {s : Fin r → ℕ} (hs : ∀ j, 1 ≤ s j) :
    1 ≤ weight s := by
  rw [weight_def]
  exact le_trans (hs ⟨0, hr⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

/-! ### 2. Theorem 1.1: Non-Integrality of Odd Multiple Harmonic Star Sums -/

/-- For `1 ≤ r ≤ n` with `2 ≤ n` and positive exponents `s₁, ..., sᵣ`, the odd multiple
harmonic star sum $\overline{H}_n^\star(s_1, \dots, s_r)$ is never an integer. -/
theorem theorem_star_integrality {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hn : 2 ≤ n)
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMsHS n s := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_trans hr hrn))
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let k₀ : Fin n := ⟨(p - 1) / 2, by omega⟩
  have hk₀_val : 2 * (k₀ : ℕ) + 1 = p := by
    change 2 * ((p - 1) / 2) + 1 = p
    omega
  have hmult : ∀ k : Fin n, multiplicity p (2 * (k : ℕ) + 1) = if k = k₀ then 1 else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      rw [hk₀_val, Nat.Prime.multiplicity_self]
    · have hne : 2 * (k : ℕ) + 1 ≠ p := fun h ↦ hk (Fin.ext (by omega))
      have hndvd : ¬ p ∣ 2 * (k : ℕ) + 1 := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · have : 2 * (k : ℕ) + 1 < 2 * n := by omega
          nlinarith
      exact multiplicity_eq_zero_of_not_dvd (by omega) hndvd
  let κ₀ : {k : Fin r → Fin n // Monotone k} := ⟨fun _ ↦ k₀, fun _ _ _ ↦ le_rfl⟩
  let term : {k : Fin r → Fin n // Monotone k} → ℚ :=
    fun κ ↦ ∏ j : Fin r, (1 : ℚ) / ((2 * (κ.1 j : ℕ) + 1 : ℚ) ^ (s j))
  have hval_κ₀ : padicValRat p (term κ₀) = -(weight s : ℤ) := by
    rw [padicValRat_odd_prod]
    have hnat : ∑ j : Fin r, s j * multiplicity p (2 * (κ₀.1 j : ℕ) + 1) = weight s := by
      rw [weight_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [κ₀, hmult]
    rw [hnat]
  have hval_oddMsHS : padicValRat p (oddMsHS n s) = -(weight s : ℤ) := by
    rw [oddMsHS_def, ← hval_κ₀]
    refine padicValRat_sum_eq_unique_min Finset.univ p term
      (fun κ _ ↦ Finset.prod_pos fun _ _ ↦ by positivity) κ₀ (Finset.mem_univ _) (fun κ _ hne ↦ ?_)
    rw [hval_κ₀, padicValRat_odd_prod]
    have hex : ∃ j : Fin r, κ.1 j ≠ k₀ := by
      by_contra hall
      push Not at hall
      exact hne (Subtype.ext (funext hall))
    obtain ⟨j₀, hj₀⟩ := hex
    have hlt_nat : ∑ j : Fin r, s j * multiplicity p (2 * (κ.1 j : ℕ) + 1) < weight s := by
      rw [weight_def]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
      · rw [hmult]
        split_ifs <;> simp
      · rw [hmult, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₀), mul_zero]
        exact hs j₀
    omega
  have hwt := one_le_weight hr hs
  exact not_isInt_of_padicValRat_neg (by omega : padicValRat p (oddMsHS n s) < 0)

/-! ### 3. Lemma 2.2, Factorial Bounds, Tail Split, and Logarithmic Bound -/

/-- Monotonicity under the tuple order: if `s ≥ t` under `TupleGE`, then
$\overline{H}_n(\mathbf{s}) \le \overline{H}_n(\mathbf{t})$. -/
theorem lemma_order_of_s_t {r n : ℕ} {s t : Fin r → ℕ} (h : TupleGE s t) :
    oddMHS n s ≤ oddMHS n t := by
  obtain ⟨hwt, l, hl, hle, hge⟩ := (tupleGE_iff s t).mp h
  rw [oddMHS_def, oddMHS_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let a : Fin r → ℚ := fun j ↦ (2 * (k.1 j : ℕ) + 1 : ℚ)
  have ha_ge_one : ∀ j : Fin r, (1 : ℚ) ≤ a j := fun j ↦ by
    change (1 : ℚ) ≤ 2 * (k.1 j : ℕ) + 1
    linarith [Nat.cast_nonneg (α := ℚ) (k.1 j : ℕ)]
  have ha_pos : ∀ j : Fin r, 0 < a j := fun j ↦ lt_of_lt_of_le zero_lt_one (ha_ge_one j)
  have ha_mono : Monotone a := fun i j hij ↦ by
    change (2 * (k.1 i : ℕ) + 1 : ℚ) ≤ (2 * (k.1 j : ℕ) + 1 : ℚ)
    have hkj : ((k.1 i : ℕ) : ℚ) ≤ ((k.1 j : ℕ) : ℚ) := Nat.cast_le.mpr (k.2.monotone hij)
    linarith
  let S₁ : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < l
  let S₂ : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ l ≤ (j : ℕ)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  let jl : Fin r := ⟨l, hl⟩
  have hexp_le : ∑ j ∈ S₁, (t j - s j) ≤ ∑ j ∈ S₂, (s j - t j) := by
    have h1 : ∑ j ∈ S₁, (t j - s j) + ∑ j ∈ S₁, s j = ∑ j ∈ S₁, t j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hle j ?_)
      simpa [S₁] using hj
    have h2 : ∑ j ∈ S₂, (s j - t j) + ∑ j ∈ S₂, t j = ∑ j ∈ S₂, s j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hge j ?_)
      simpa [S₂] using hj
    have ht_split : weight t = ∑ j ∈ S₁, t j + ∑ j ∈ S₂, t j := by
      rw [weight_def, ← hunion, Finset.sum_union hdisj]
    have hs_split : weight s = ∑ j ∈ S₁, s j + ∑ j ∈ S₂, s j := by
      rw [weight_def, ← hunion, Finset.sum_union hdisj]
    omega
  have hprod_cmp :
      ∏ j ∈ S₁, (a j) ^ (t j - s j) ≤ ∏ j ∈ S₂, (a j) ^ (s j - t j) := by
    calc
      ∏ j ∈ S₁, (a j) ^ (t j - s j)
          ≤ ∏ j ∈ S₁, (a jl) ^ (t j - s j) :=
            Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ by
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact pow_le_pow_left₀ (le_of_lt (ha_pos j))
                (ha_mono (Fin.le_def.mpr (le_of_lt hj))) _)
      _ = (a jl) ^ (∑ j ∈ S₁, (t j - s j)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ (a jl) ^ (∑ j ∈ S₂, (s j - t j)) := pow_le_pow_right₀ (ha_ge_one jl) hexp_le
      _ = ∏ j ∈ S₂, (a jl) ^ (s j - t j) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ j ∈ S₂, (a j) ^ (s j - t j) :=
            Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ by
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact pow_le_pow_left₀ (le_of_lt (ha_pos jl)) (ha_mono (Fin.le_def.mpr hj)) _)
  have hden_le : ∏ j : Fin r, (a j) ^ (t j) ≤ ∏ j : Fin r, (a j) ^ (s j) := by
    have hstep := mul_le_mul_of_nonneg_right hprod_cmp
      (show 0 ≤ (∏ j ∈ S₁, (a j) ^ (s j)) * (∏ j ∈ S₂, (a j) ^ (t j)) by positivity)
    have hlhs :
        (∏ j ∈ S₁, (a j) ^ (t j - s j)) *
            ((∏ j ∈ S₁, (a j) ^ (s j)) * (∏ j ∈ S₂, (a j) ^ (t j))) =
          ∏ j : Fin r, (a j) ^ (t j) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      have hS₁ : ∏ j ∈ S₁, (a j) ^ (t j - s j) * (a j) ^ (s j) = ∏ j ∈ S₁, (a j) ^ (t j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [← pow_add, Nat.sub_add_cancel (hle j (by simpa [S₁] using hj))]
      rw [hS₁, ← Finset.prod_union hdisj, hunion]
    have hrhs :
        (∏ j ∈ S₂, (a j) ^ (s j - t j)) *
            ((∏ j ∈ S₁, (a j) ^ (s j)) * (∏ j ∈ S₂, (a j) ^ (t j))) =
          ∏ j : Fin r, (a j) ^ (s j) := by
      have hcomm :
          (∏ j ∈ S₂, (a j) ^ (s j - t j)) *
              ((∏ j ∈ S₁, (a j) ^ (s j)) * (∏ j ∈ S₂, (a j) ^ (t j))) =
            (∏ j ∈ S₁, (a j) ^ (s j)) *
              ((∏ j ∈ S₂, (a j) ^ (s j - t j)) * (∏ j ∈ S₂, (a j) ^ (t j))) := by ring
      rw [hcomm, ← Finset.prod_mul_distrib]
      have hS₂ : ∏ j ∈ S₂, (a j) ^ (s j - t j) * (a j) ^ (t j) = ∏ j ∈ S₂, (a j) ^ (s j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [← pow_add, Nat.sub_add_cancel (hge j (by simpa [S₂] using hj))]
      rw [hS₂, ← Finset.prod_union hdisj, hunion]
    linarith
  have hinv : (∏ j : Fin r, (a j) ^ (s j))⁻¹ ≤ (∏ j : Fin r, (a j) ^ (t j))⁻¹ :=
    inv_anti₀ (Finset.prod_pos fun j _ ↦ pow_pos (ha_pos j) _) hden_le
  simpa [a, one_div, Finset.prod_inv_distrib] using hinv

/-- For any positive exponent tuple `s`, `oddMHS n s ≤ oddMHS n (fun _ ↦ 1)`. -/
theorem oddMHS_le_ones {r n : ℕ} {s : Fin r → ℕ} (hs : ∀ j, 1 ≤ s j) :
    oddMHS n s ≤ oddMHS n (fun _ : Fin r ↦ 1) := by
  rw [oddMHS_def, oddMHS_def]
  refine Finset.sum_le_sum fun k _ ↦
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j _ ↦ ?_)
  have hbase : (1 : ℚ) ≤ 2 * (k.1 j : ℕ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℚ) (k.1 j : ℕ)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase (hs j))

/-- General factorial upper bound for strictly monotone products of nonnegative terms. -/
private lemma sum_strictMono_prod_le_pow_div_factorial {r m : ℕ} (f : Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ k : {k : Fin r → Fin m // StrictMono k}, ∏ j : Fin r, f (k.1 j) ≤
      (∑ i : Fin m, f i) ^ r / (r.factorial : ℚ) := by
  let Φ : Equiv.Perm (Fin r) × {k : Fin r → Fin m // StrictMono k} → (Fin r → Fin m) :=
    fun p ↦ p.2.1 ∘ p.1
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨σ₁, k₁⟩ ⟨σ₂, k₂⟩ hEq
    have hcomp : ∀ j : Fin r, k₁.1 (σ₁ j) = k₂.1 (σ₂ j) := congr_fun hEq
    let τ : Equiv.Perm (Fin r) := σ₁.symm.trans σ₂
    have hτ_eq : ∀ j : Fin r, k₁.1 j = k₂.1 (τ j) := fun j ↦ by
      simpa [τ] using hcomp (σ₁.symm j)
    have hτ_mono : StrictMono τ := fun a b hab ↦
      k₂.2.lt_iff_lt.mp (by rw [← hτ_eq a, ← hτ_eq b]; exact k₁.2 hab)
    have hτ_id : (τ : Fin r → Fin r) = id := strictMono_fin_eq_id hτ_mono
    have hσ : σ₁ = σ₂ := Equiv.ext fun j ↦ by
      simpa [τ] using (congr_fun hτ_id (σ₁ j)).symm
    subst hσ
    have hk : k₁ = k₂ := Subtype.ext (funext fun j ↦ by simpa [hτ_id] using hτ_eq j)
    subst hk
    rfl
  have hpow : (∑ i : Fin m, f i) ^ r = ∑ g : Fin r → Fin m, ∏ j : Fin r, f (g j) := by
    simpa [Finset.prod_const] using Fintype.prod_sum (fun (_ : Fin r) (i : Fin m) ↦ f i)
  have hprod_sum :
      (r.factorial : ℚ) *
          ∑ k : {k : Fin r → Fin m // StrictMono k}, ∏ j : Fin r, f (k.1 j) =
        ∑ p : Equiv.Perm (Fin r) × {k : Fin r → Fin m // StrictMono k},
          ∏ j : Fin r, f (Φ p j) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ σ : Equiv.Perm (Fin r),
        ∑ k : {k : Fin r → Fin m // StrictMono k}, ∏ j : Fin r, f (Φ (σ, k) j) =
          ∑ k : {k : Fin r → Fin m // StrictMono k}, ∏ j : Fin r, f (k.1 j) := fun σ ↦
      Finset.sum_congr rfl fun k _ ↦ Equiv.prod_comp σ (fun j ↦ f (k.1 j))
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hmul_le :
      (r.factorial : ℚ) *
          ∑ k : {k : Fin r → Fin m // StrictMono k}, ∏ j : Fin r, f (k.1 j) ≤
        (∑ i : Fin m, f i) ^ r := by
    rw [hpow, hprod_sum]
    calc
      ∑ p : Equiv.Perm (Fin r) × {k : Fin r → Fin m // StrictMono k}, ∏ j : Fin r, f (Φ p j)
          = ∑ g ∈ Finset.univ.image Φ, ∏ j : Fin r, f (g j) :=
            (Finset.sum_image (f := fun g ↦ ∏ j : Fin r, f (g j))
              (fun a _ b _ hab ↦ hΦ_inj hab)).symm
      _ ≤ ∑ g : Fin r → Fin m, ∏ j : Fin r, f (g j) :=
            Finset.sum_le_univ_sum_of_nonneg fun g ↦ Finset.prod_nonneg fun j _ ↦ hf (g j)
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr (by linarith)

/-- Factorial upper bound: $\overline{H}_n(\{1\}^r) \le \overline{H}_n(1)^r / r!$. -/
theorem oddMHS_ones_le_pow_div_factorial (r n : ℕ) :
    oddMHS n (fun _ : Fin r ↦ 1) ≤ (oddMHS n ![1]) ^ r / (r.factorial : ℚ) := by
  rw [oddMHS_def, oddMHS_singleton]
  have hsum : ∑ i : Fin n, (1 : ℚ) / (2 * (i : ℕ) + 1 : ℚ) =
      ∑ k ∈ Finset.range n, (1 : ℚ) / ((2 * k + 1 : ℚ) ^ 1) := by
    simp only [pow_one]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℚ) / (2 * k + 1 : ℚ)) n
  rw [← hsum]
  simpa only [pow_one] using
    sum_strictMono_prod_le_pow_div_factorial (r := r)
      (fun i : Fin n ↦ (1 : ℚ) / (2 * (i : ℕ) + 1 : ℚ)) (fun i ↦ by positivity)

/-- Logarithmic upper bound for `2 ≤ n`: $\overline{H}_n(1) < \tfrac{1}{2}\log(2n - 1) + 1$. -/
theorem oddMHS_one_lt_half_log {n : ℕ} (hn : 2 ≤ n) :
    (oddMHS n ![1] : ℝ) < (1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1 := by
  rw [oddMHS_singleton]
  push_cast
  simp only [pow_one]
  have hsplit :
      ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 1) =
        1 + ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    norm_num
  rw [hsplit]
  have hstep : ∀ k ∈ Finset.Ico 1 n,
      (1 : ℝ) / (2 * (k : ℝ) + 1) <
        (1 / 2 : ℝ) * (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hpos2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
    have hrat_ne : (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1) ≠ 1 := fun heq ↦ by
      have := (div_eq_one_iff_eq (ne_of_gt hpos2)).mp heq
      linarith
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos1 hpos2) hrat_ne
    rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
    have halg : (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1) - 1 =
        -2 * ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by
      field_simp; ring
    rw [halg] at hlog
    linarith
  have hne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hstep
  have htelescope :
      ∑ k ∈ Finset.Ico 1 n,
          (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) =
        Real.log (2 * (n : ℝ) - 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift :
        ∑ m ∈ Finset.range (n - 1),
            (Real.log (2 * ((1 + m : ℕ) : ℝ) + 1) - Real.log (2 * ((1 + m : ℕ) : ℝ) - 1)) =
          ∑ m ∈ Finset.range (n - 1),
            (Real.log (2 * ((m + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (m : ℝ) + 1)) :=
      Finset.sum_congr rfl fun m _ ↦ by push_cast; ring_nf
    rw [hshift, Finset.sum_range_sub (fun m : ℕ ↦ Real.log (2 * (m : ℝ) + 1)) (n - 1)]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [hn1]
    have h0 : (2 * ((0 : ℕ) : ℝ) + 1 : ℝ) = 1 := by norm_num
    rw [h0, Real.log_one, sub_zero]
    congr 1; ring
  rw [← Finset.mul_sum, htelescope] at hsum_lt
  linarith

/-- Splitting off the `k = 0` term gives an upper bound in terms of the tail sum
`S = ∑ k ∈ Ico 1 n, 1 / (2k + 1)`. -/
theorem oddMHS_ones_le_tail_split {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    let S : ℚ := ∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (2 * k + 1 : ℚ)
    oddMHS n (fun _ : Fin r ↦ 1) ≤
      S ^ (r - 1) / ((r - 1).factorial : ℚ) + S ^ r / (r.factorial : ℚ) := by
  intro S
  rw [oddMHS_def]
  let f : Fin (n - 1) → ℚ := fun i ↦ (1 : ℚ) / (2 * ((i : ℕ) + 1 : ℚ) + 1)
  have hf_nonneg : ∀ i : Fin (n - 1), 0 ≤ f i := fun i ↦ by dsimp [f]; positivity
  have hS_eq : S = ∑ i : Fin (n - 1), f i := by
    change ∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (2 * k + 1 : ℚ) = ∑ i : Fin (n - 1), f i
    rw [Finset.sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ (1 : ℚ) / (2 * ((m : ℚ) + 1) + 1)) (n - 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring_nf
  let z0 : Fin r := ⟨0, hr⟩
  let A := Finset.univ.filter fun k : {k : Fin r → Fin n // StrictMono k} ↦ (k.1 z0 : ℕ) = 0
  let B := Finset.univ.filter fun k : {k : Fin r → Fin n // StrictMono k} ↦ ¬ (k.1 z0 : ℕ) = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : {k : Fin r → Fin n // StrictMono k} ↦ (k.1 z0 : ℕ) = 0)]
  have hA :
      ∑ k ∈ A, ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1) ≤
        S ^ (r - 1) / ((r - 1).factorial : ℚ) := by
    let gA : {k : {k : Fin r → Fin n // StrictMono k} // k ∈ A} →
        {k' : Fin (r - 1) → Fin (n - 1) // StrictMono k'} := fun k ↦
      ⟨fun j ↦ ⟨(k.1.1 ⟨j.1 + 1, by omega⟩ : ℕ) - 1, by
          have h1 : (k.1.1 z0 : ℕ) < (k.1.1 ⟨j.1 + 1, by omega⟩ : ℕ) :=
            k.1.2 (Fin.lt_def.mpr (by dsimp [z0]; omega))
          have h2 := (k.1.1 ⟨j.1 + 1, by omega⟩).2
          omega⟩,
       fun a b hab ↦ Fin.lt_def.mpr (by
         dsimp only
         have h1 : (k.1.1 z0 : ℕ) < (k.1.1 ⟨a.1 + 1, by omega⟩ : ℕ) :=
           k.1.2 (Fin.lt_def.mpr (by dsimp [z0]; omega))
         have h2 : (k.1.1 ⟨a.1 + 1, by omega⟩ : ℕ) < (k.1.1 ⟨b.1 + 1, by omega⟩ : ℕ) :=
           k.1.2 (Fin.lt_def.mpr (by dsimp; omega))
         omega)⟩
    have hgA_inj : Function.Injective gA := by
      intro k₁ k₂ heq
      apply Subtype.ext; apply Subtype.ext; funext j
      have h0₁ : (k₁.1.1 z0 : ℕ) = 0 := (Finset.mem_filter.mp k₁.2).2
      have h0₂ : (k₂.1.1 z0 : ℕ) = 0 := (Finset.mem_filter.mp k₂.2).2
      by_cases hj : j.1 = 0
      · have hjeq : j = z0 := Fin.ext hj
        exact Fin.ext (by rw [hjeq, h0₁, h0₂])
      · let j' : Fin (r - 1) := ⟨j.1 - 1, by omega⟩
        have hval := congr_arg
          (fun x : {k' : Fin (r - 1) → Fin (n - 1) // StrictMono k'} ↦ (x.1 j' : ℕ)) heq
        have hj_eq : (⟨j'.1 + 1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp [j']; omega)
        have h1 : 1 ≤ (k₁.1.1 j : ℕ) := by
          have := k₁.1.2 (Fin.lt_def.mpr (by dsimp [z0]; omega : z0.1 < j.1))
          omega
        have h2 : 1 ≤ (k₂.1.1 j : ℕ) := by
          have := k₂.1.2 (Fin.lt_def.mpr (by dsimp [z0]; omega : z0.1 < j.1))
          omega
        dsimp only [gA] at hval
        rw [hj_eq] at hval
        exact Fin.ext (by omega)
    have hA_eq :
        ∑ k ∈ A, ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1) =
          ∑ k : {k // k ∈ A}, ∏ j : Fin (r - 1), f ((gA k).1 j) := by
      rw [← Finset.sum_attach A]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h0 : (k.1.1 z0 : ℕ) = 0 := (Finset.mem_filter.mp k.2).2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
      have hhead : (1 : ℚ) / ((2 * (k.1.1 z0 : ℕ) + 1 : ℚ) ^ 1) = 1 := by rw [h0]; norm_num
      rw [hhead, one_mul]
      refine Finset.prod_bij
        (fun j (hj : j ∈ Finset.univ.erase z0) ↦
          (⟨j.1 - 1, by
            have : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
            omega⟩ : Fin (r - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ by
          have ha' : a.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase ha) (Fin.ext h)
          have hb' : b.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hb) (Fin.ext h)
          have hval : a.1 - 1 = b.1 - 1 := congr_arg Fin.val hab
          exact Fin.ext (by omega))
        (fun b _ ↦ ⟨⟨b.1 + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ by
            have hval := congr_arg Fin.val h; dsimp [z0] at hval; omega, Finset.mem_univ _⟩,
          Fin.ext (by simp)⟩)
        (fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
          have hkpos : 1 ≤ (k.1.1 j : ℕ) := by
            have := k.1.2 (Fin.lt_def.mpr (by dsimp [z0]; omega : z0.1 < j.1))
            omega
          have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
          dsimp only [f, gA]
          rw [pow_one, hidx]
          have hsub : (((k.1.1 j : ℕ) - 1 : ℕ) : ℚ) + 1 = ((k.1.1 j : ℕ) : ℚ) := by
            exact_mod_cast Nat.sub_add_cancel hkpos
          rw [hsub])
    calc
      ∑ k ∈ A, ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1)
          = ∑ k : {k // k ∈ A}, ∏ j : Fin (r - 1), f ((gA k).1 j) := hA_eq
      _ = ∑ k' ∈ Finset.univ.image gA, ∏ j : Fin (r - 1), f (k'.1 j) :=
            (Finset.sum_image (f := fun k' : {k' : Fin (r - 1) → Fin (n - 1) // StrictMono k'} ↦
              ∏ j : Fin (r - 1), f (k'.1 j)) (fun a _ b _ hab ↦ hgA_inj hab)).symm
      _ ≤ ∑ k' : {k' : Fin (r - 1) → Fin (n - 1) // StrictMono k'},
            ∏ j : Fin (r - 1), f (k'.1 j) :=
            Finset.sum_le_univ_sum_of_nonneg fun k' ↦ Finset.prod_nonneg fun j _ ↦ hf_nonneg _
      _ ≤ S ^ (r - 1) / ((r - 1).factorial : ℚ) := by
            rw [hS_eq]; exact sum_strictMono_prod_le_pow_div_factorial f hf_nonneg
  have hB :
      ∑ k ∈ B, ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1) ≤
        S ^ r / (r.factorial : ℚ) := by
    let gB : {k : {k : Fin r → Fin n // StrictMono k} // k ∈ B} →
        {k' : Fin r → Fin (n - 1) // StrictMono k'} := fun k ↦
      ⟨fun j ↦ ⟨(k.1.1 j : ℕ) - 1, by
          have h0 : (k.1.1 z0 : ℕ) ≠ 0 := (Finset.mem_filter.mp k.2).2
          have hj_ge : (k.1.1 z0 : ℕ) ≤ (k.1.1 j : ℕ) :=
            k.1.2.monotone (Fin.le_def.mpr (by dsimp [z0]; omega))
          have := (k.1.1 j).2
          omega⟩,
       fun a b hab ↦ Fin.lt_def.mpr (by
         dsimp only
         have h0 : (k.1.1 z0 : ℕ) ≠ 0 := (Finset.mem_filter.mp k.2).2
         have ha_ge : (k.1.1 z0 : ℕ) ≤ (k.1.1 a : ℕ) :=
           k.1.2.monotone (Fin.le_def.mpr (by dsimp [z0]; omega))
         have hlt : (k.1.1 a : ℕ) < (k.1.1 b : ℕ) := k.1.2 hab
         omega)⟩
    have hgB_inj : Function.Injective gB := by
      intro k₁ k₂ heq
      apply Subtype.ext; apply Subtype.ext; funext j
      have h0₁ : (k₁.1.1 z0 : ℕ) ≠ 0 := (Finset.mem_filter.mp k₁.2).2
      have h0₂ : (k₂.1.1 z0 : ℕ) ≠ 0 := (Finset.mem_filter.mp k₂.2).2
      have hj₁ : 1 ≤ (k₁.1.1 j : ℕ) := by
        have := k₁.1.2.monotone (Fin.le_def.mpr (by dsimp [z0]; omega : z0.1 ≤ j.1))
        omega
      have hj₂ : 1 ≤ (k₂.1.1 j : ℕ) := by
        have := k₂.1.2.monotone (Fin.le_def.mpr (by dsimp [z0]; omega : z0.1 ≤ j.1))
        omega
      have hval := congr_arg
        (fun x : {k' : Fin r → Fin (n - 1) // StrictMono k'} ↦ (x.1 j : ℕ)) heq
      dsimp only [gB] at hval
      exact Fin.ext (by omega)
    have hB_eq :
        ∑ k ∈ B, ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1) =
          ∑ k : {k // k ∈ B}, ∏ j : Fin r, f ((gB k).1 j) := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      have h0 : (k.1.1 z0 : ℕ) ≠ 0 := (Finset.mem_filter.mp k.2).2
      have hj : 1 ≤ (k.1.1 j : ℕ) := by
        have := k.1.2.monotone (Fin.le_def.mpr (by dsimp [z0]; omega : z0.1 ≤ j.1))
        omega
      dsimp only [f, gB]
      rw [pow_one]
      have hsub : (((k.1.1 j : ℕ) - 1 : ℕ) : ℚ) + 1 = ((k.1.1 j : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel hj
      rw [hsub]
    calc
      ∑ k ∈ B, ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1)
          = ∑ k : {k // k ∈ B}, ∏ j : Fin r, f ((gB k).1 j) := hB_eq
      _ = ∑ k' ∈ Finset.univ.image gB, ∏ j : Fin r, f (k'.1 j) :=
            (Finset.sum_image (f := fun k' : {k' : Fin r → Fin (n - 1) // StrictMono k'} ↦
              ∏ j : Fin r, f (k'.1 j)) (fun a _ b _ hab ↦ hgB_inj hab)).symm
      _ ≤ ∑ k' : {k' : Fin r → Fin (n - 1) // StrictMono k'},
            ∏ j : Fin r, f (k'.1 j) :=
            Finset.sum_le_univ_sum_of_nonneg fun k' ↦ Finset.prod_nonneg fun j _ ↦ hf_nonneg _
      _ ≤ S ^ r / (r.factorial : ℚ) := by
            rw [hS_eq]; exact sum_strictMono_prod_le_pow_div_factorial f hf_nonneg
  exact add_le_add hA hB

/-- If `2 ≤ r`, all exponents are at least `1`, and some exponent after the first is at least `2`,
then $\overline{H}_n(\mathbf{s}) \le \tfrac{1}{3} \overline{H}_n(\{1\}^r)$. -/
theorem oddMHS_le_third_of_tail_ge_two {r n : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs : ∀ j, 1 ≤ s j) (hge : ∃ j : Fin r, 1 ≤ (j : ℕ) ∧ 2 ≤ s j) :
    oddMHS n s ≤ (1 / 3 : ℚ) * oddMHS n (fun _ : Fin r ↦ 1) := by
  obtain ⟨j₀, hj₀, hs₀⟩ := hge
  rw [oddMHS_def, oddMHS_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hk_ge : 1 ≤ (k.1 j₀ : ℕ) := by
    have hlt := k.2 (Fin.lt_def.mpr (by dsimp; omega : (⟨0, by omega⟩ : Fin r).1 < j₀.1))
    omega
  have hbase3 : (3 : ℚ) ≤ 2 * (k.1 j₀ : ℕ) + 1 := by
    have hk_ge' : (1 : ℚ) ≤ ((k.1 j₀ : ℕ) : ℚ) := Nat.one_le_cast.mpr hk_ge
    linarith
  have hj₀_le :
      (1 : ℚ) / ((2 * (k.1 j₀ : ℕ) + 1 : ℚ) ^ (s j₀)) ≤
        (1 / 3 : ℚ) * ((1 : ℚ) / ((2 * (k.1 j₀ : ℕ) + 1 : ℚ) ^ 1)) := by
    have h1 : (1 : ℚ) / ((2 * (k.1 j₀ : ℕ) + 1 : ℚ) ^ (s j₀)) ≤
        (1 : ℚ) / ((2 * (k.1 j₀ : ℕ) + 1 : ℚ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hs₀)
    have hinv : (1 : ℚ) / (2 * (k.1 j₀ : ℕ) + 1 : ℚ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hbase3
    have h2 : (1 : ℚ) / ((2 * (k.1 j₀ : ℕ) + 1 : ℚ) ^ 2) ≤
        (1 / 3 : ℚ) * ((1 : ℚ) / ((2 * (k.1 j₀ : ℕ) + 1 : ℚ) ^ 1)) := by
      rw [pow_two, pow_one, ← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    exact le_trans h1 h2
  have hrest_le :
      ∏ j ∈ Finset.univ.erase j₀, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j)) ≤
        ∏ j ∈ Finset.univ.erase j₀, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j _ ↦ by
      have hbase : (1 : ℚ) ≤ 2 * (k.1 j : ℕ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℚ) (k.1 j : ℕ)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase (hs j)))
  rw [← mul_assoc]
  exact mul_le_mul hj₀_le hrest_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

/-! ### 4. Lemma 2.3: Large Depth Non-Integrality -/

/-- Large-depth non-integrality: if $e(\tfrac{1}{2}\log(2n - 1) + 1) \le r \le n$, then
$\overline{H}_n(s_1, \dots, s_r)$ is not an integer. -/
theorem lemma_large_depth {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hbound : Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1) ≤ (r : ℝ))
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  have hn1 : 1 ≤ n := le_trans hr hrn
  have h2n_ge_1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    linarith
  let L : ℝ := (1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1
  have hbound' : Real.exp 1 * L ≤ (r : ℝ) := hbound
  have hL_ge_1 : 1 ≤ L := by
    dsimp [L]; linarith [Real.log_nonneg h2n_ge_1]
  have hexp_gt_2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hr_gt_2 : (2 : ℝ) < (r : ℝ) := by
    have h1 : Real.exp 1 * 1 ≤ Real.exp 1 * L :=
      mul_le_mul_of_nonneg_left hL_ge_1 (le_of_lt (Real.exp_pos 1))
    linarith
  have hn2 : 2 ≤ n := by
    have : 2 < r := by exact_mod_cast hr_gt_2
    omega
  have hpos : 0 < oddMHS n s := oddMHS_pos hrn s
  have hlt1 : (oddMHS n s : ℝ) < 1 := by
    have h1 : (oddMHS n s : ℝ) ≤ (oddMHS n ![1] : ℝ) ^ r / (r.factorial : ℝ) := by
      exact_mod_cast le_trans (oddMHS_le_ones hs) (oddMHS_ones_le_pow_div_factorial r n)
    have h_one_nonneg : 0 ≤ (oddMHS n ![1] : ℝ) := by
      exact_mod_cast le_of_lt (oddMHS_pos hn1 ![1])
    have hpow_lt : (oddMHS n ![1] : ℝ) ^ r < L ^ r :=
      pow_lt_pow_left₀ (oddMHS_one_lt_half_log hn2) h_one_nonneg (by omega)
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have h2 : (oddMHS n ![1] : ℝ) ^ r / (r.factorial : ℝ) < L ^ r / (r.factorial : ℝ) :=
      div_lt_div_of_pos_right hpow_lt hfac_pos
    have hL_le : L ≤ (r : ℝ) / Real.exp 1 :=
      (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith [mul_comm L (Real.exp 1)])
    have h3 : L ^ r / (r.factorial : ℝ) ≤ 1 := by
      calc
        L ^ r / (r.factorial : ℝ)
            ≤ ((r : ℝ) / Real.exp 1) ^ r / (r.factorial : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hL_le r)
                (le_of_lt hfac_pos)
        _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) / Real.exp (r : ℝ) := by
              rw [div_pow, ← Real.exp_nat_mul, mul_one]; ring
        _ ≤ Real.exp (r : ℝ) / Real.exp (r : ℝ) :=
              div_le_div_of_nonneg_right
                (Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r)
                (le_of_lt (Real.exp_pos (r : ℝ)))
        _ = 1 := div_self (ne_of_gt (Real.exp_pos (r : ℝ)))
    linarith
  exact not_isInt_of_pos_lt_one hpos (by exact_mod_cast hlt1)

/-! ### 5. Sharp Odd-Prime Repair of Lemma 2.4 and Counterexamples -/

/-- Sharp odd-prime $p$-adic valuation formula: when an odd prime `p > 2r - 1` satisfies
`(2r - 1) p ≤ 2n - 1 < (2r + 1) p`, there is a unique strictly increasing `r`-tuple of odd
multiples of `p` in `{1, 3, ..., 2n - 1}`, giving
$v_p(\overline{H}_n(\mathbf{s})) = -\mathrm{wt}(\mathbf{s})$. -/
theorem padicValRat_oddMHS_of_odd_prime {r n p : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hp : p.Prime) (hp_odd : p ≠ 2) (hpr : 2 * r - 1 < p)
    (hlo : (2 * r - 1) * p ≤ 2 * n - 1) (hhi : 2 * n - 1 < (2 * r + 1) * p)
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    padicValRat p (oddMHS n s) = -(weight s : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_odd)
  have h2n_lt_p2 : 2 * n - 1 < p ^ 2 := by
    have h1 : (2 * r + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    rw [sq]; omega
  have hmult_eq : ∀ k : Fin n,
      multiplicity p (2 * (k : ℕ) + 1) = if p ∣ 2 * (k : ℕ) + 1 then 1 else 0 := by
    intro k
    split_ifs with hdvd
    · have h1 := one_le_multiplicity_of_dvd (by omega) hdvd
      have h2 : multiplicity p (2 * (k : ℕ) + 1) ≤ 1 := by
        by_contra hgt
        have hd2 : p ^ 2 ∣ 2 * (k : ℕ) + 1 := (multiplicity_dvd_iff_le (by omega)).mpr (by omega)
        have hle := Nat.le_of_dvd (by omega) hd2
        omega
      omega
    · exact multiplicity_eq_zero_of_not_dvd (by omega) hdvd
  let k₀ : Fin r → Fin n := fun j ↦
    ⟨((2 * (j : ℕ) + 1) * p - 1) / 2, by
      have hmul : (2 * (j : ℕ) + 1) * p ≤ (2 * r - 1) * p :=
        Nat.mul_le_mul_right p (by omega)
      have hpos_p : 1 ≤ (2 * (j : ℕ) + 1) * p := by nlinarith [hp.two_le]
      omega⟩
  have hk₀_val : ∀ j : Fin r, 2 * (k₀ j : ℕ) + 1 = (2 * (j : ℕ) + 1) * p := fun j ↦ by
    have hodd_prod : ((2 * (j : ℕ) + 1) * p) % 2 = 1 := by
      rw [Nat.mul_mod, hp_mod]; omega
    change 2 * (((2 * (j : ℕ) + 1) * p - 1) / 2) + 1 = (2 * (j : ℕ) + 1) * p
    omega
  have hk₀_mono : StrictMono k₀ := fun a b hab ↦ Fin.lt_def.mpr (by
    have hlt : 2 * (k₀ a : ℕ) + 1 < 2 * (k₀ b : ℕ) + 1 := by
      rw [hk₀_val a, hk₀_val b]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
    omega)
  let κ₀ : {k : Fin r → Fin n // StrictMono k} := ⟨k₀, hk₀_mono⟩
  have hdvd_iff_mem : ∀ k : Fin n, p ∣ 2 * (k : ℕ) + 1 ↔ ∃ j : Fin r, k = k₀ j := by
    intro k
    constructor
    · rintro ⟨m, hm⟩
      have hm_odd : m % 2 = 1 := by
        have h1 : (2 * (k : ℕ) + 1) % 2 = 1 := by omega
        rw [hm, Nat.mul_mod, hp_mod] at h1
        omega
      have hm_lt : m < 2 * r + 1 := by
        by_contra hge
        have : (2 * r + 1) * p ≤ p * m := by nlinarith
        omega
      let j : Fin r := ⟨(m - 1) / 2, by omega⟩
      refine ⟨j, Fin.ext ?_⟩
      have hm_eq : 2 * (j : ℕ) + 1 = m := by change 2 * ((m - 1) / 2) + 1 = m; omega
      have hkj : 2 * (k : ℕ) + 1 = 2 * (k₀ j : ℕ) + 1 := by
        rw [hm, hk₀_val j, hm_eq, mul_comm]
      omega
    · rintro ⟨j, rfl⟩
      rw [hk₀_val j]
      exact dvd_mul_left p _
  let term : {k : Fin r → Fin n // StrictMono k} → ℚ :=
    fun κ ↦ ∏ j : Fin r, (1 : ℚ) / ((2 * (κ.1 j : ℕ) + 1 : ℚ) ^ (s j))
  have hval_κ₀ : padicValRat p (term κ₀) = -(weight s : ℤ) := by
    rw [padicValRat_odd_prod]
    have hnat : ∑ j : Fin r, s j * multiplicity p (2 * (κ₀.1 j : ℕ) + 1) = weight s := by
      rw [weight_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdvd : p ∣ 2 * (κ₀.1 j : ℕ) + 1 := (hdvd_iff_mem (κ₀.1 j)).mpr ⟨j, rfl⟩
      rw [hmult_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), mul_one]
    rw [hnat]
  rw [oddMHS_def, ← hval_κ₀]
  refine padicValRat_sum_eq_unique_min Finset.univ p term
    (fun κ _ ↦ Finset.prod_pos fun _ _ ↦ by positivity) κ₀ (Finset.mem_univ _) (fun κ _ hne ↦ ?_)
  rw [hval_κ₀, padicValRat_odd_prod]
  have hex : ∃ j : Fin r, ¬ p ∣ 2 * (κ.1 j : ℕ) + 1 := by
    by_contra hall
    push Not at hall
    choose φ hφ using fun j ↦ (hdvd_iff_mem (κ.1 j)).mp (hall j)
    have hφ_mono : StrictMono φ := fun a b hab ↦
      hk₀_mono.lt_iff_lt.mp (by rw [← hφ a, ← hφ b]; exact κ.2 hab)
    have hφ_id := strictMono_fin_eq_id hφ_mono
    exact hne (Subtype.ext (funext fun j ↦ by simpa [hφ_id] using hφ j))
  obtain ⟨j₀, hj₀⟩ := hex
  have hlt_nat : ∑ j : Fin r, s j * multiplicity p (2 * (κ.1 j : ℕ) + 1) < weight s := by
    rw [weight_def]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
    · rw [hmult_eq]; split_ifs <;> simp
    · rw [hmult_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₀), mul_zero]
      exact hs j₀
  omega

/-- Non-integrality corollary of `padicValRat_oddMHS_of_odd_prime`. -/
theorem not_isInt_of_odd_prime {r n p : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hp : p.Prime) (hp_odd : p ≠ 2) (hpr : 2 * r - 1 < p)
    (hlo : (2 * r - 1) * p ≤ 2 * n - 1) (hhi : 2 * n - 1 < (2 * r + 1) * p)
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  have hval := padicValRat_oddMHS_of_odd_prime hr hrn hp hp_odd hpr hlo hhi s hs
  have hwt := one_le_weight hr hs
  exact not_isInt_of_padicValRat_neg (by omega : padicValRat p (oddMHS n s) < 0)

/-- Depth-two `oddMHS` as an explicit double sum over `0 ≤ i < j < n`. -/
private lemma oddMHS_pair (n s₁ s₂ : ℕ) :
    oddMHS n ![s₁, s₂] =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n,
        ((1 : ℚ) / ((2 * i + 1 : ℚ) ^ s₁)) * ((1 : ℚ) / ((2 * j + 1 : ℚ) ^ s₂)) := by
  rw [oddMHS_def]
  let S := (Finset.range n).sigma fun i ↦ Finset.Ico (i + 1) n
  have hsigma :
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n,
          ((1 : ℚ) / ((2 * i + 1 : ℚ) ^ s₁)) * ((1 : ℚ) / ((2 * j + 1 : ℚ) ^ s₂)) =
        ∑ p ∈ S,
          ((1 : ℚ) / ((2 * p.1 + 1 : ℚ) ^ s₁)) * ((1 : ℚ) / ((2 * p.2 + 1 : ℚ) ^ s₂)) := by
    rw [Finset.sum_sigma]
  rw [hsigma]
  refine Finset.sum_bij (fun k _ ↦ ⟨(k.1 0 : ℕ), (k.1 1 : ℕ)⟩)
    (fun k _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (k.1 0).2,
      Finset.mem_Ico.mpr ⟨k.2 (show (0 : Fin 2) < 1 by decide), (k.1 1).2⟩⟩)
    (fun a _ b _ hab ↦ by
      have h1 : (a.1 0 : ℕ) = (b.1 0 : ℕ) := congr_arg Sigma.fst hab
      have h2 : (a.1 1 : ℕ) = (b.1 1 : ℕ) := congr_arg Sigma.snd hab
      apply Subtype.ext; funext j; fin_cases j
      · exact Fin.ext h1
      · exact Fin.ext h2)
    (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
      let f : Fin 2 → Fin n := ![⟨p.1, Finset.mem_range.mp h1⟩, ⟨p.2, (Finset.mem_Ico.mp h2).2⟩]
      have hf : StrictMono f := fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact absurd hab (lt_irrefl _)
        · simpa [f, Fin.lt_def] using (Finset.mem_Ico.mp h2).1
        · exact absurd hab (by decide)
        · exact absurd hab (lt_irrefl _)
      exact ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one])

/-- Counterexample (`r = 2, n = 6, p = 5, s = (1, 1)`) showing that the prime-interval condition
`2n / (r + 1) ≤ p < 2n / r` with `p > r + 1` does not imply
$v_p(\overline{H}_n(\mathbf{s})) = -\mathrm{wt}(\mathbf{s})$. -/
theorem lemma_p_condition_proof_counterexample :
    let r : ℕ := 2; let n : ℕ := 6; let p : ℕ := 5; let s : Fin 2 → ℕ := ![1, 1]
    1 ≤ r ∧ r ≤ n ∧ p.Prime ∧ r + 1 < p ∧
      (2 * (n : ℚ)) / (r + 1 : ℚ) ≤ (p : ℚ) ∧ (p : ℚ) < (2 * (n : ℚ)) / (r : ℚ) ∧
      (∀ j, 1 ≤ s j) ∧
      padicValRat p (oddMHS n s) = -1 ∧
      padicValRat p (oddMHS n s) ≠ -(weight s : ℤ) := by
  dsimp only
  have hprime : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨hprime⟩
  have hodd : oddMHS 6 ![1, 1] = 12139 / 10395 := by
    rw [oddMHS_pair]
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top]
  have hval : padicValRat 5 (oddMHS 6 ![1, 1]) = -1 := by
    rw [hodd, padicValRat.div (by norm_num) (by norm_num)]
    have hnum : padicValRat 5 ((12139 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by omega) (by omega)]
      rfl
    have hden : padicValRat 5 ((10395 : ℕ) : ℚ) = 1 := by
      rw [padicValRat.of_nat]
      have h1 := one_le_multiplicity_of_dvd (p := 5) (n := 10395) (by omega) ⟨2079, by norm_num⟩
      have h2 : multiplicity 5 10395 ≤ 1 := by
        by_contra hgt
        have hd : 5 ^ 2 ∣ 10395 :=
          (multiplicity_dvd_iff_le (p := 5) (a := 10395) (by omega)).mpr (by omega)
        omega
      have : multiplicity 5 10395 = 1 := by omega
      simp [this]
    norm_num at hnum hden
    rw [hnum, hden]
    norm_num
  have hwt : weight (![1, 1] : Fin 2 → ℕ) = 2 := by
    rw [weight_def, Fin.sum_univ_two]; norm_num
  refine ⟨by omega, by omega, hprime, by omega, by norm_num, by norm_num, ?_, hval, ?_⟩
  · intro j; fin_cases j <;> simp
  · rw [hval, hwt]; norm_num

/-- Counterexample (`r = 2, n = 15, p = 11, s = (1, 1)`) showing that under the prime-interval
condition `2n / (r + 1) ≤ p < 2n / r` with `p > r + 1`, the $p$-adic valuation
$v_p(\overline{H}_n(\mathbf{s}))$ can even be nonnegative. -/
theorem lemma_p_condition_proof_nonneg_val_counterexample :
    let r : ℕ := 2; let n : ℕ := 15; let p : ℕ := 11; let s : Fin 2 → ℕ := ![1, 1]
    1 ≤ r ∧ r ≤ n ∧ p.Prime ∧ r + 1 < p ∧
      (2 * (n : ℚ)) / (r + 1 : ℚ) ≤ (p : ℚ) ∧ (p : ℚ) < (2 * (n : ℚ)) / (r : ℚ) ∧
      (∀ j, 1 ≤ s j) ∧
      0 ≤ padicValRat p (oddMHS n s) := by
  dsimp only
  have hprime : Nat.Prime 11 := by norm_num
  have : Fact (Nat.Prime 11) := ⟨hprime⟩
  let S := (Finset.range 15).sigma fun i ↦ Finset.Ico (i + 1) 15
  let T := S.filter fun q ↦ q.1 ≠ 5 ∧ q.2 ≠ 5
  have hdecomp :
      oddMHS 15 ![1, 1] =
        (1 / 11 : ℚ) * (∑ k ∈ (Finset.range 15).erase 5, (1 : ℚ) / (2 * k + 1 : ℚ)) +
          ∑ p ∈ T, ((1 : ℚ) / (2 * p.1 + 1 : ℚ)) * ((1 : ℚ) / (2 * p.2 + 1 : ℚ)) := by
    rw [oddMHS_pair]
    simp only [pow_one]
    have hS :
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.Ico (i + 1) 15,
            ((1 : ℚ) / (2 * i + 1 : ℚ)) * ((1 : ℚ) / (2 * j + 1 : ℚ)) =
          ∑ p ∈ S, ((1 : ℚ) / (2 * p.1 + 1 : ℚ)) * ((1 : ℚ) / (2 * p.2 + 1 : ℚ)) := by
      rw [Finset.sum_sigma]
    rw [hS, ← Finset.sum_filter_add_sum_filter_not S (fun q ↦ q.1 = 5 ∨ q.2 = 5)]
    have hnot : S.filter (fun q ↦ ¬ (q.1 = 5 ∨ q.2 = 5)) = T := by
      ext q; simp [T, not_or]
    rw [hnot]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ if p.1 = 5 then p.2 else p.1)
      (fun p hp ↦ by
        obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hpS
        have h1' := Finset.mem_range.mp h1
        have h2' := Finset.mem_Ico.mp h2
        split_ifs with h
        · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr h2'.2⟩
        · exact Finset.mem_erase.mpr ⟨h, Finset.mem_range.mpr h1'⟩)
      (fun a ha b hb hab ↦ by
        obtain ⟨haS, ha5⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbS, hb5⟩ := Finset.mem_filter.mp hb
        have ha_lt := (Finset.mem_Ico.mp (Finset.mem_sigma.mp haS).2).1
        have hb_lt := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hbS).2).1
        split_ifs at hab with h1 h2 h2
        · exact Sigma.ext (by omega) (heq_of_eq hab)
        · omega
        · omega
        · exact Sigma.ext hab (heq_of_eq (by omega)))
      (fun k hk ↦ by
        obtain ⟨hk5, hk15⟩ := Finset.mem_erase.mp hk
        have hklt := Finset.mem_range.mp hk15
        by_cases hlt : 5 < k
        · exact ⟨⟨5, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_Ico.mpr ⟨by dsimp; omega, hklt⟩⟩,
            Or.inl rfl⟩, by simp⟩
        · exact ⟨⟨k, 5⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr hklt, Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩,
            Or.inr rfl⟩, by simp [hk5]⟩)
      (fun p hp ↦ by
        obtain ⟨_, h5⟩ := Finset.mem_filter.mp hp
        split_ifs with h
        · rw [h]; norm_num
        · have hp2 : p.2 = 5 := by omega
          rw [hp2]; norm_num [mul_comm])
  have hpart1_eval :
      (1 / 11 : ℚ) * (∑ k ∈ (Finset.range 15).erase 5, (1 : ℚ) / (2 * k + 1 : ℚ)) =
        2700785722 / 13233463425 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))]
    norm_num [Finset.sum_range_succ]
  have hval1 :
      0 ≤ padicValRat 11
        ((1 / 11 : ℚ) * (∑ k ∈ (Finset.range 15).erase 5, (1 : ℚ) / (2 * k + 1 : ℚ))) := by
    rw [hpart1_eval, padicValRat.div (by norm_num) (by norm_num)]
    have hnum_ge : 0 ≤ padicValRat 11 ((2700785722 : ℕ) : ℚ) := zero_le_padicValRat_of_nat _
    have hden_eq : padicValRat 11 ((13233463425 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by omega) (by omega)]; rfl
    norm_num at hnum_ge hden_eq
    linarith
  have hT_ne : T.Nonempty :=
    ⟨⟨0, 1⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by decide), Finset.mem_Ico.mpr ⟨by decide, by decide⟩⟩,
      by decide, by decide⟩⟩
  have hval2 :
      0 ≤ padicValRat 11 (∑ p ∈ T,
        ((1 : ℚ) / (2 * p.1 + 1 : ℚ)) * ((1 : ℚ) / (2 * p.2 + 1 : ℚ))) := by
    refine padicValRat_sum_ge_of_pos T 11 _ (fun q _ ↦ by positivity) 0 (fun q hq ↦ ?_) hT_ne
    obtain ⟨hqS, hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hqS
    have h1lt : q.1 < 15 := Finset.mem_range.mp h1
    have h2lt : q.2 < 15 := (Finset.mem_Ico.mp h2).2
    rw [padicValRat.mul (by positivity) (by positivity)]
    have hv : ∀ m : ℕ, m < 15 → m ≠ 5 → padicValRat 11 ((1 : ℚ) / (2 * m + 1 : ℚ)) = 0 := by
      intro m hm15 hm5
      have hndvd : ¬ 11 ∣ 2 * m + 1 := by omega
      have h1' := padicValRat_inv_odd_pow (p := 11) m 1
      rw [multiplicity_eq_zero_of_not_dvd (by omega) hndvd] at h1'
      simpa [pow_one] using h1'
    rw [hv q.1 h1lt hq1, hv q.2 h2lt hq2]
    norm_num
  have hval : 0 ≤ padicValRat 11 (oddMHS 15 ![1, 1]) := by
    rw [hdecomp]
    have hpos1 :
        0 < (1 / 11 : ℚ) * (∑ k ∈ (Finset.range 15).erase 5, (1 : ℚ) / (2 * k + 1 : ℚ)) := by
      rw [hpart1_eval]; norm_num
    have hpos2 :
        0 < ∑ p ∈ T, ((1 : ℚ) / (2 * p.1 + 1 : ℚ)) * ((1 : ℚ) / (2 * p.2 + 1 : ℚ)) :=
      Finset.sum_pos (fun q _ ↦ by positivity) hT_ne
    exact le_trans (le_min hval1 hval2)
      (padicValRat.min_le_padicValRat_add (ne_of_gt (add_pos hpos1 hpos2)))
  refine ⟨by omega, by omega, hprime, by omega, by norm_num, by norm_num, ?_, hval⟩
  intro j; fin_cases j <;> simp

/-! ### 6. Lemma 2.8: Upper Bound on the First Exponent $s_1$ -/

/-- For `1 ≤ r'` with `r' + 1 ≤ n` and fixed positive tail exponents `s_tail : Fin r' → ℕ`, there
exists `N : ℤ` such that $\overline{H}_n(s_1, s_2, \dots, s_r)$ is not an integer for every
`s₁ ≥ 1` with `N < s₁`. -/
theorem lemma_upper_bound_s1 {r' n : ℕ} (hr : 1 ≤ r') (hrn : r' + 1 ≤ n)
    (s_tail : Fin r' → ℕ) (hst : ∀ j, 1 ≤ s_tail j) :
    ∃ N : ℤ, ∀ s₁ : ℕ, 1 ≤ s₁ → N < (s₁ : ℤ) →
      ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n (Fin.cons s₁ s_tail) := by
  by_cases hEq : r' + 1 = n
  · refine ⟨0, fun s₁ _ _ ↦ ?_⟩
    let s : Fin (r' + 1) → ℕ := Fin.cons s₁ s_tail
    have hpos : 0 < oddMHS n s := oddMHS_pos hrn s
    have hlt1 : oddMHS n s < 1 := by
      let k₀ : {k : Fin (r' + 1) → Fin n // StrictMono k} :=
        ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b hab ↦ hab⟩
      have huniq : ∀ k : {k : Fin (r' + 1) → Fin n // StrictMono k}, k = k₀ := fun k ↦ by
        let f : Fin (r' + 1) → Fin (r' + 1) := fun j ↦ ⟨(k.1 j : ℕ), by omega⟩
        have hfid : f = id := strictMono_fin_eq_id (fun a b hab ↦ k.2 hab)
        refine Subtype.ext (funext fun j ↦ Fin.ext ?_)
        have h : (f j : ℕ) = (id j : ℕ) := congr_arg Fin.val (congr_fun hfid j)
        exact h
      rw [oddMHS_def, Finset.sum_eq_single k₀
        (fun k _ hk ↦ absurd (huniq k) hk) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      let j₁ : Fin (r' + 1) := ⟨1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      have hrest_le :
          ∏ j ∈ Finset.univ.erase j₁, (1 : ℚ) / ((2 * (k₀.1 j : ℕ) + 1 : ℚ) ^ (s j)) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ by positivity) (fun j _ ↦ by
          have hden : (1 : ℚ) ≤ (2 * (k₀.1 j : ℕ) + 1 : ℚ) ^ (s j) :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℚ) (k₀.1 j : ℕ)])
          exact div_le_one_of_le₀ hden (by positivity))
      have hj₁_le : (1 : ℚ) / ((2 * (k₀.1 j₁ : ℕ) + 1 : ℚ) ^ (s j₁)) ≤ 1 / 3 := by
        have hval : (2 * (k₀.1 j₁ : ℕ) + 1 : ℚ) = 3 := by
          change (2 * ((1 : ℕ) : ℚ) + 1 : ℚ) = 3; norm_num
        have hexp : 1 ≤ s j₁ := by
          have hj₁_eq : j₁ = Fin.succ (⟨0, hr⟩ : Fin r') := Fin.ext rfl
          have hs_eq : s j₁ = s_tail ⟨0, hr⟩ := by
            dsimp only [s]; rw [hj₁_eq, Fin.cons_succ]
          rw [hs_eq]
          exact hst ⟨0, hr⟩
        rw [hval]
        exact one_div_le_one_div_of_le (by norm_num)
          (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hexp)
      calc
        (1 : ℚ) / ((2 * (k₀.1 j₁ : ℕ) + 1 : ℚ) ^ (s j₁)) *
            ∏ j ∈ Finset.univ.erase j₁, (1 : ℚ) / ((2 * (k₀.1 j : ℕ) + 1 : ℚ) ^ (s j))
            ≤ (1 / 3 : ℚ) * 1 :=
              mul_le_mul hj₁_le hrest_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by norm_num)
        _ < 1 := by norm_num
    exact not_isInt_of_pos_lt_one hpos hlt1
  · let m : ℕ := n - r'
    have hm2 : 2 ≤ m := by omega
    let tailFin (k₁ : ℕ) : Finset {kt : Fin r' → Fin n // StrictMono kt} :=
      Finset.univ.filter fun kt ↦ ∀ j : Fin r', k₁ < (kt.1 j : ℕ)
    let c : ℕ → ℚ := fun k₁ ↦
      ∑ kt ∈ tailFin k₁, ∏ j : Fin r', (1 : ℚ) / ((2 * (kt.1 j : ℕ) + 1 : ℚ) ^ (s_tail j))
    have hc_pos : ∀ k₁ ∈ Finset.range m, 0 < c k₁ := fun k₁ hk₁ ↦ by
      have hk₁' : k₁ < m := Finset.mem_range.mp hk₁
      let kt₀ : {kt : Fin r' → Fin n // StrictMono kt} :=
        ⟨fun j ↦ ⟨k₁ + 1 + j.1, by omega⟩, fun a b hab ↦ Fin.lt_def.mpr (by dsimp; omega)⟩
      have hmem : kt₀ ∈ tailFin k₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by dsimp [kt₀]; omega⟩
      exact Finset.sum_pos' (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        ⟨kt₀, hmem, Finset.prod_pos fun _ _ ↦ by positivity⟩
    have hdecomp : ∀ s₁ : ℕ,
        oddMHS n (Fin.cons s₁ s_tail) =
          ∑ k₁ ∈ Finset.range m, c k₁ / ((2 * k₁ + 1 : ℚ) ^ s₁) := by
      intro s₁
      rw [oddMHS_def]
      let S := (Finset.range m).sigma tailFin
      have hfactor :
          ∑ k₁ ∈ Finset.range m, c k₁ / ((2 * k₁ + 1 : ℚ) ^ s₁) =
            ∑ p ∈ S, ((1 : ℚ) / ((2 * p.1 + 1 : ℚ) ^ s₁)) *
              ∏ j : Fin r', (1 : ℚ) / ((2 * (p.2.1 j : ℕ) + 1 : ℚ) ^ (s_tail j)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        dsimp [c]
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kt _ ↦ ?_
        ring
      rw [hfactor]
      refine Finset.sum_bij
        (fun k _ ↦ ⟨(k.1 0 : ℕ), ⟨fun j ↦ k.1 j.succ,
          fun a b hab ↦ k.2 (Fin.succ_lt_succ_iff.mpr hab)⟩⟩)
        (fun k _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by
          dsimp only
          have hstep : ∀ j : Fin (r' + 1), (k.1 0 : ℕ) + j.1 ≤ (k.1 j : ℕ) := fun j ↦ by
            induction j using Fin.induction with
            | zero => simp
            | succ i ih =>
              have hlt' : (k.1 i.castSucc : ℕ) < (k.1 i.succ : ℕ) :=
                k.2 Fin.castSucc_lt_succ
              simp only [Fin.val_castSucc, Fin.val_succ] at hlt' ih ⊢
              omega
          have hlast := hstep ⟨r', by omega⟩
          have hlt_n := (k.1 ⟨r', by omega⟩).2
          dsimp at hlast
          omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ k.2 (Fin.succ_pos j)⟩⟩)
        (fun a _ b _ hab ↦ by
          have h0 : (a.1 0 : ℕ) = (b.1 0 : ℕ) := congr_arg Sigma.fst hab
          have htail : (fun j : Fin r' ↦ a.1 j.succ) = (fun j : Fin r' ↦ b.1 j.succ) :=
            congr_arg (fun p : (Σ _ : ℕ, {kt : Fin r' → Fin n // StrictMono kt}) ↦ p.2.1) hab
          apply Subtype.ext; funext j
          induction j using Fin.cases with
          | zero => exact Fin.ext h0
          | succ i => exact congr_fun htail i)
        (fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
          have hp1' : p.1 < m := Finset.mem_range.mp hp1
          have hp2' : ∀ j : Fin r', p.1 < (p.2.1 j : ℕ) := (Finset.mem_filter.mp hp2).2
          let f : Fin (r' + 1) → Fin n := Fin.cons ⟨p.1, by omega⟩ p.2.1
          have hf : StrictMono f := fun a b hab ↦ by
            induction a using Fin.cases with
            | zero =>
              induction b using Fin.cases with
              | zero => exact absurd hab (lt_irrefl _)
              | succ j => simpa [f, Fin.lt_def] using hp2' j
            | succ i =>
              induction b using Fin.cases with
              | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
              | succ j => simpa [f] using p.2.2 (Fin.succ_lt_succ_iff.mp hab)
          refine ⟨⟨f, hf⟩, Finset.mem_univ _, Sigma.ext rfl (heq_of_eq ?_)⟩
          apply Subtype.ext; funext j; simp [f])
        (fun k _ ↦ by rw [Fin.prod_univ_succ]; simp)
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    let k₀ : ℕ := (p - 1) / 2
    have hk₀_val : 2 * k₀ + 1 = p := by dsimp [k₀]; omega
    have hk₀_mem : k₀ ∈ Finset.range m := Finset.mem_range.mpr (by dsimp [k₀]; omega)
    have hrest_ne : ((Finset.range m).erase k₀).Nonempty := by
      have hcard_erase : 1 ≤ ((Finset.range m).erase k₀).card := by
        rw [Finset.card_erase_of_mem hk₀_mem, Finset.card_range]; omega
      exact Finset.card_pos.mp hcard_erase
    let v₀ : ℤ := padicValRat p (c k₀)
    let vmin : ℤ := ((Finset.range m).erase k₀).inf' hrest_ne (fun k₁ ↦ padicValRat p (c k₁))
    refine ⟨max v₀ (v₀ - vmin), fun s₁ _ hN ↦ ?_⟩
    have hs₁_gt_v₀ : v₀ < (s₁ : ℤ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hs₁_gt_diff : v₀ - vmin < (s₁ : ℤ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hval_k₀ : padicValRat p (c k₀ / ((2 * k₀ + 1 : ℚ) ^ s₁)) = v₀ - (s₁ : ℤ) := by
      rw [padicValRat.div (ne_of_gt (hc_pos k₀ hk₀_mem)) (by positivity), padicValRat.pow]
      have hcast : (2 * k₀ + 1 : ℚ) = ((p : ℕ) : ℚ) := by
        simpa using congr_arg (Nat.cast (R := ℚ)) hk₀_val
      rw [hcast, padicValRat.self hp.one_lt, mul_one]
    have hval_other : ∀ k₁ ∈ Finset.range m, k₁ ≠ k₀ →
        padicValRat p (c k₁ / ((2 * k₁ + 1 : ℚ) ^ s₁)) = padicValRat p (c k₁) := by
      intro k₁ hk₁ hne
      have hk₁' : k₁ < m := Finset.mem_range.mp hk₁
      have hndvd : ¬ p ∣ 2 * k₁ + 1 := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · nlinarith
      rw [padicValRat.div (ne_of_gt (hc_pos k₁ hk₁)) (by positivity), padicValRat.pow]
      have hcast : (2 * k₁ + 1 : ℚ) = ((2 * k₁ + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by omega) hndvd]
      simp
    have hval_sum : padicValRat p (oddMHS n (Fin.cons s₁ s_tail)) = v₀ - (s₁ : ℤ) := by
      rw [hdecomp s₁, ← hval_k₀]
      refine padicValRat_sum_eq_unique_min (Finset.range m) p
        (fun k₁ ↦ c k₁ / ((2 * k₁ + 1 : ℚ) ^ s₁))
        (fun k₁ hk₁ ↦ div_pos (hc_pos k₁ hk₁) (by positivity)) k₀ hk₀_mem
        (fun k₁ hk₁ hne ↦ ?_)
      rw [hval_k₀, hval_other k₁ hk₁ hne]
      have hle_min := Finset.inf'_le (fun j ↦ padicValRat p (c j))
        (Finset.mem_erase.mpr ⟨hne, hk₁⟩)
      linarith
    exact not_isInt_of_padicValRat_neg
      (by linarith : padicValRat p (oddMHS n (Fin.cons s₁ s_tail)) < 0)

end Papers.arxiv_2204_01347
