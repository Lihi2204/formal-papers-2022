module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v1), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.FixedPointFunctions
public import Papers.arxiv_2205_02124.TreeRecurrences

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Galton–Watson Tree Fixed-Point Characterizations, Bounds, and Zero-Draw Criteria

Connects the finite-horizon and limit tree probabilities from `TreeRecurrences` to the recursive
combinators and fixed-point maps in `FixedPointFunctions`, proving `thm:main_1_normal`, the
Holroyd–Martin $k = 1$ equivalence, `thm:main_1_misere`, `main:bounds_on_nl_{k}_ml_{k}`,
subcritical/critical zero-draw criteria, and intended-domain non-vacuity witnesses under standard
Lean axioms.

## Main declarations

- **Closed-form combinators & fixed-point theorems**: `jumpFClassVec`, `probC_eq_jumpNormalComb`,
  `probD_eq_jumpMisereComb`, `nlIn_add_two`, `nwIn_succ`, `mlIn_add_two`, `mwIn_succ`,
  `nl_eq_jumpNormalMap`, `nl_isLeast_fixedPt`, `nw_eq_one_sub_jumpF`, `isGreatest_one_sub_nl_one`,
  `isLeast_nw_one`, `ml_eq_jumpMisereMap`, `ml_isLeast_fixedPt`, `mw_eq_one_sub_jumpF_add`,
  `tendsto_probC`.
- **Bounds, zero-draw criteria & non-vacuity**: `measureReal_zero_lt_nl`, `nl_le_jumpFixedPt`,
  `ml_le_jumpMisereFixedPt`, `nd_pos_iff_nl_lt_jumpFixedPt`, `md_pos_iff_ml_lt_jumpMisereFixedPt`,
  `nd_eq_zero_of_offspringMean_le_one`, `md_eq_zero_of_offspringMean_le_one`,
  `hasFiniteOffspringMean_poissonMeasure`, `offspringMean_poissonMeasure`,
  `nd_poisson_eq_zero_of_le_one`, `treeProbabilities_nonvacuous_poisson`,
  `treeProbabilities_nonvacuous_binary`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v1`):
  `\S 1.4` (L226–285), Lemma `\ref{lem:main_thm_1_3}` (L428–433), `\S 2`–`\S 4`,
  Appendix A (L1218–1298).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 3. Closed-form class-probability combinators and finite-horizon maps -/
section ClosedFormCombinators

/-- Helper vector $(F_{j-i-1}(x), F_{j-i}(x), F_{k-i+1}(x), \dots, F_k(x)) \in \mathbb{R}^{i+2}$
representing the arguments of `jumpNormalComb` and `jumpMisereComb` for vertex classes
$\mathcal{C}_{i,j,n}$ and $\mathcal{D}_{i,j,n}$. -/
def jumpFClassVec (μ : Measure ℕ) (k i j : ℕ) (x : ℝ) : Fin (i + 2) → ℝ :=
  Fin.cases (jumpF μ (j - i - 1) x)
    (Fin.cases (jumpF μ (j - i) x) (fun m : Fin i ↦ jumpF μ (k - i + 1 + m) x))
/-- Definitional unfolding of `jumpFClassVec`. -/
theorem jumpFClassVec_def (μ : Measure ℕ) (k i j : ℕ) (x : ℝ) :
    jumpFClassVec μ k i j x = Fin.cases (jumpF μ (j - i - 1) x)
      (Fin.cases (jumpF μ (j - i) x) (fun m : Fin i ↦ jumpF μ (k - i + 1 + m) x)) := rfl
@[simp, grind =] theorem jumpFClassVec_zero (μ : Measure ℕ) (k i j : ℕ) (x : ℝ) :
    jumpFClassVec μ k i j x 0 = jumpF μ (j - i - 1) x := rfl
@[simp, grind =] theorem jumpFClassVec_one (μ : Measure ℕ) (k i j : ℕ) (x : ℝ) :
    jumpFClassVec μ k i j x 1 = jumpF μ (j - i) x := by rw [← Fin.succ_zero_eq_one]; rfl
@[simp, grind =] theorem jumpFClassVec_succ_succ (μ : Measure ℕ) (k i j : ℕ) (x : ℝ)
    (m : Fin i) : jumpFClassVec μ k i j x m.succ.succ = jumpF μ (k - i + 1 + m) x := rfl

@[simp, grind =] theorem jumpFClassVec_comp_succAbove_one (μ : Measure ℕ) (k i j : ℕ)
    (x : ℝ) : jumpFClassVec μ k i j x ∘ Fin.succAbove 1 = jumpFVec μ k i (j - i - 1) x := by
  ext m; refine Fin.cases ?_ (fun m' : Fin i ↦ ?_) m
  · simp [Function.comp_apply, Fin.succAbove_of_castSucc_lt (1 : Fin (i + 2)) 0 (by simp)]
  · simp [Function.comp_apply, Fin.succAbove_of_le_castSucc (1 : Fin (i + 2)) m'.succ
      (by change (1 : ℕ) ≤ m'.val + 1; omega)]

@[grind =] theorem jumpFClassVec_comp_succAbove_zero (μ : Measure ℕ) (k i j : ℕ)
    (x : ℝ) : jumpFClassVec μ k i j x ∘ Fin.succAbove 0 = jumpFVec μ k i (j - i) x := by
  ext m; rw [Function.comp_apply, Fin.succAbove_zero]
  refine Fin.cases ?_ (fun m' : Fin i ↦ ?_) m <;> simp [Fin.succ_zero_eq_one]
private lemma sum_Icc_sub_eq (f : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    ∑ l ∈ Finset.Icc m k, (f (l - 1) - f l) = f (m - 1) - f k := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k _ ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
private lemma one_sub_sum_Icc_zero_eq (μ : Measure ℕ) {k : ℕ} (hk2 : 1 < k) (p : ℕ → ℝ) (x : ℝ)
    (hp : ∀ j, 1 ≤ j → j ≤ k → p j = jumpF μ (j - 1) x - jumpF μ j x) :
    1 - x - ∑ j ∈ Finset.Icc 1 (k - 1), p j = jumpF μ (k - 1) x - x := by
  rw [show ∑ j ∈ Finset.Icc 1 (k - 1), p j = 1 - jumpF μ (k - 1) x by
    rw [Finset.sum_congr rfl fun j hj ↦ hp j (Finset.mem_Icc.mp hj).1
        ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le k 1)),
      sum_Icc_sub_eq (jumpF μ · x) (by omega), Nat.sub_self, jumpF_zero]]; ring
private lemma prob_zero_eq_aux (μ : Measure ℕ) (p : ℕ → ℝ) (x : ℝ) (k j : ℕ) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hp1 : p 1 = 1 - TauCeti.Probability.pgf id μ (1 - x))
    (hp_succ : ∀ l, 2 ≤ l → l ≤ k → p l =
      TauCeti.Probability.pgf id μ (1 - x - ∑ t ∈ Finset.Icc 1 (l - 2), p t) -
        TauCeti.Probability.pgf id μ (1 - x - ∑ t ∈ Finset.Icc 1 (l - 1), p t)) :
    p j = jumpF μ (j - 1) x - jumpF μ j x := by
  induction j using Nat.strong_induction_on with | _ j ih =>
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [hp1]; simp
    · have hsum : ∀ b, b ≤ j - 1 → ∑ t ∈ Finset.Icc 1 b, p t = 1 - jumpF μ b x := fun b _ ↦ by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · rw [Finset.sum_congr rfl fun t ht ↦ ih t (by have := (Finset.mem_Icc.mp ht).2; omega)
              (Finset.mem_Icc.mp ht).1 ((Finset.mem_Icc.mp ht).2.trans (by omega)),
            sum_Icc_sub_eq (jumpF μ · x) hb, Nat.sub_self, jumpF_zero]
      rw [hp_succ j hj2 hjk, hsum (j - 2) (by omega), hsum (j - 1) le_rfl,
        show 1 - x - (1 - jumpF μ (j - 2) x) = jumpF μ (j - 2) x - x by ring,
        show 1 - x - (1 - jumpF μ (j - 1) x) = jumpF μ (j - 1) x - x by ring,
        ← jumpF_succ, ← jumpF_succ, show j - 2 + 1 = j - 1 by omega, show j - 1 + 1 = j by omega]
private lemma prob_comb_bundle (μ : Measure ℕ) (p : ℕ → ℕ → ℝ) (x α : ℝ)
    (comb : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ) {k i : ℕ} (hk : 1 ≤ k) (hi : i < k)
    (hcomb1 : ∀ v, comb 1 v = v 0 - v 1)
    (hcomb_vec : ∀ j i', 1 ≤ j → j < k → comb (j + 1) (jumpFVec μ k (j + 1) i' x) =
      TauCeti.Probability.pgf id μ (α + comb j (jumpFVec μ k j i' x)) -
        TauCeti.Probability.pgf id μ (α + comb j (jumpFVec μ k j (k - j) x)))
    (hcomb_cls : ∀ i' j, i' + 1 < j → j ≤ k →
      comb (i' + 2) (jumpFClassVec μ k (i' + 1) j x) =
        TauCeti.Probability.pgf id μ
            (α + comb (i' + 1) (jumpFVec μ k (i' + 1) (j - (i' + 1) - 1) x)) -
          TauCeti.Probability.pgf id μ
            (α + comb (i' + 1) (jumpFVec μ k (i' + 1) (j - (i' + 1)) x)))
    (hp0 : ∀ j, 1 ≤ j → j ≤ k → p 0 j = jumpF μ (j - 1) x - jumpF μ j x)
    (hp_succ : ∀ i' j, 1 ≤ i' → i' < j → j ≤ k → p i' j =
      TauCeti.Probability.pgf id μ (α + ∑ l ∈ Finset.Icc (j - 1) k, p (i' - 1) l) -
        TauCeti.Probability.pgf id μ (α + ∑ l ∈ Finset.Icc j k, p (i' - 1) l)) :
    (∀ j, i < j → j ≤ k → p i j = comb (i + 1) (jumpFClassVec μ k i j x)) ∧
      (∀ m, i < m → m ≤ k → ∑ l ∈ Finset.Icc m k, p i l =
        comb (i + 1) (jumpFVec μ k (i + 1) (m - (i + 1)) x)) := by
  induction i with
  | zero =>
    refine ⟨fun j hij hjk ↦ ?_, fun m hm hmk ↦ ?_⟩
    · rw [hp0 j hij hjk, hcomb1, jumpFClassVec_zero, jumpFClassVec_one, Nat.sub_zero]
    · rw [Finset.sum_congr rfl fun l hl ↦ hp0 l (hm.trans_le (Finset.mem_Icc.mp hl).1)
          (Finset.mem_Icc.mp hl).2,
        sum_Icc_sub_eq (jumpF μ · x) hmk, hcomb1, jumpFVec_zero, jumpFVec_one_apply μ hk]
  | succ i ih =>
    obtain ⟨_, ih_tail⟩ := ih (Nat.lt_of_succ_lt hi)
    refine ⟨fun j hij hjk ↦ by
      rw [hp_succ (i + 1) j (Nat.succ_pos i) hij hjk, Nat.succ_sub_one,
        ih_tail (j - 1) (by omega) (by omega), ih_tail j (by omega) hjk,
        hcomb_cls i j hij hjk, show j - 1 - (i + 1) = j - (i + 1) - 1 by omega], fun m hm hmk ↦ ?_⟩
    let f : ℕ → ℝ := fun r ↦ TauCeti.Probability.pgf id μ (α + ∑ t ∈ Finset.Icc r k, p i t)
    rw [Finset.sum_congr rfl fun l hl ↦ by
        simpa [f] using hp_succ (i + 1) l (Nat.succ_pos i)
          (hm.trans_le (Finset.mem_Icc.mp hl).1) (Finset.mem_Icc.mp hl).2,
      sum_Icc_sub_eq f hmk]; dsimp only [f]
    rw [ih_tail (m - 1) (by omega) (by omega), ih_tail k (by omega) le_rfl,
      hcomb_vec (i + 1) (m - (i + 2)) (Nat.succ_pos i) hi,
      show m - 1 - (i + 1) = m - (i + 2) by omega]
private lemma step_two_le_fixedPt {a : ℕ → ℝ} {T : ℝ → ℝ} {c b : ℝ} (ha0 : a 0 ≤ c)
    (ha1 : a 1 ≤ c) (ha_nn : ∀ n, 0 ≤ a n) (hstep : ∀ n, a (n + 2) = T (a n))
    (hmono : MonotoneOn T (Set.Icc 0 b)) (hfix : T c = c) (hc_pos : 0 ≤ c) (hcb : c ≤ b)
    (n : ℕ) : a n ≤ c := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    match n with
    | 0 => exact ha0 | 1 => exact ha1
    | m + 2 =>
      rw [hstep m, ← hfix]
      exact hmono ⟨ha_nn m, (ih m (by omega)).trans hcb⟩ ⟨hc_pos, hcb⟩ (ih m (by omega))
section CombRecursion
variable (μ : Measure ℕ) [IsProbabilityMeasure μ]
private lemma probC_zero_eq (k j n : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    probC μ k 0 j n = jumpF μ (j - 1) (nlIn μ k n) - jumpF μ j (nlIn μ k n) :=
  prob_zero_eq_aux μ (probC μ k 0 · n) (nlIn μ k n) k j hj1 hjk (probC_zero_one_eq μ k n)
    fun _ hl hlk ↦ probC_zero_succ_eq μ hl hlk n
private lemma probD_zero_eq (k j n : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    probD μ k 0 j n = jumpF μ (j - 1) (mlIn μ k n) - jumpF μ j (mlIn μ k n) :=
  prob_zero_eq_aux μ (probD μ k 0 · n) (mlIn μ k n) k j hj1 hjk (probD_zero_one_eq μ k n)
    fun _ hl hlk ↦ probD_zero_succ_eq μ hl hlk n
private lemma probC_bundle {k i n : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    (∀ j, i < j → j ≤ k → probC μ k i j n =
        jumpNormalComb μ (i + 1) (jumpFClassVec μ k i j (nlIn μ k n))) ∧
      (∀ m, i < m → m ≤ k → ∑ l ∈ Finset.Icc m k, probC μ k i l n =
        jumpNormalComb μ (i + 1) (jumpFVec μ k (i + 1) (m - (i + 1)) (nlIn μ k n))) := by
  simpa only [zero_add] using prob_comb_bundle μ (fun a b ↦ probC μ k a b n) (nlIn μ k n) 0
    (jumpNormalComb μ) hk hi (fun _ ↦ jumpNormalComb_one μ _)
    (fun j i' hj hjk ↦ by
      simpa only [zero_add] using jumpNormalComb_jumpFVec_succ μ hj hjk i' (nlIn μ k n))
    (fun _ _ _ _ ↦ by
      rw [jumpNormalComb_succ_succ, jumpFClassVec_comp_succAbove_one,
        jumpFClassVec_comp_succAbove_zero]; simp)
    (fun j hj1 hjk ↦ probC_zero_eq μ k j n hj1 hjk)
    (fun i' j hi' hij hjk ↦ by simpa only [zero_add] using probC_succ_eq μ hi' hij hjk n)
private lemma probD_bundle {k i n : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    (∀ j, i < j → j ≤ k → probD μ k i j n =
        jumpMisereComb μ (i + 1) (jumpFClassVec μ k i j (mlIn μ k n))) ∧
      (∀ m, i < m → m ≤ k → ∑ l ∈ Finset.Icc m k, probD μ k i l n =
        jumpMisereComb μ (i + 1) (jumpFVec μ k (i + 1) (m - (i + 1)) (mlIn μ k n))) :=
  prob_comb_bundle μ (fun a b ↦ probD μ k a b n) (mlIn μ k n) (μ.real {0}) (jumpMisereComb μ)
    hk hi (fun _ ↦ jumpMisereComb_one μ _)
    (fun _ i' hj hjk ↦ jumpMisereComb_jumpFVec_succ μ hj hjk i' (mlIn μ k n))
    (fun _ _ _ _ ↦ by rw [jumpMisereComb_succ_succ, jumpFClassVec_comp_succAbove_one,
      jumpFClassVec_comp_succAbove_zero])
    (fun j hj1 hjk ↦ probD_zero_eq μ k j n hj1 hjk)
    (fun i' j hi' hij hjk ↦ probD_succ_eq μ hi' hij hjk n)
/-- Tail-sum identity for $\sum_{\ell=j}^k p_{i,\ell,n}$. -/
theorem sum_Icc_probC_eq_jumpNormalComb {k i j : ℕ} (hk : 1 ≤ k) (hi : i < k)
    (hj1 : i + 1 ≤ j) (hjk : j ≤ k) (n : ℕ) :
    ∑ l ∈ Finset.Icc j k, probC μ k i l n =
      jumpNormalComb μ (i + 1) (jumpFVec μ k (i + 1) (j - i - 1) (nlIn μ k n)) := by
  simpa only [show j - (i + 1) = j - i - 1 by omega] using (probC_bundle μ hk hi).2 j hj1 hjk
/-- Closed-form expression for $p_{i,j,n}$ for $0 \le i < j \le k$. -/
theorem probC_eq_jumpNormalComb {k i j : ℕ} (hij : i < j) (hjk : j ≤ k) (n : ℕ) :
    probC μ k i j n = jumpNormalComb μ (i + 1) (jumpFClassVec μ k i j (nlIn μ k n)) :=
  (probC_bundle μ (by omega) (hij.trans_le hjk)).1 j hij hjk
/-- Tail-sum identity for $\sum_{\ell=j}^k q_{i,\ell,n}$. -/
theorem sum_Icc_probD_eq_jumpMisereComb {k i j : ℕ} (hk : 1 ≤ k) (hi : i < k)
    (hj1 : i + 1 ≤ j) (hjk : j ≤ k) (n : ℕ) :
    ∑ l ∈ Finset.Icc j k, probD μ k i l n =
      jumpMisereComb μ (i + 1) (jumpFVec μ k (i + 1) (j - i - 1) (mlIn μ k n)) := by
  simpa only [show j - (i + 1) = j - i - 1 by omega] using (probD_bundle μ hk hi).2 j hj1 hjk
/-- Closed-form expression for $q_{i,j,n}$ for $0 \le i < j \le k$. -/
theorem probD_eq_jumpMisereComb {k i j : ℕ} (hij : i < j) (hjk : j ≤ k) (n : ℕ) :
    probD μ k i j n = jumpMisereComb μ (i + 1) (jumpFClassVec μ k i j (mlIn μ k n)) :=
  (probD_bundle μ (by omega) (hij.trans_le hjk)).1 j hij hjk
/-- Two-step finite-horizon normal-loss operator iteration $\nl_k^{(n+2)} = H_k(\nl_k^{(n)})$. -/
theorem nlIn_add_two {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    nlIn μ k (n + 2) = jumpNormalMap μ k (nlIn μ k n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htail := sum_Icc_probC_eq_jumpNormalComb μ hk (by omega : m < m + 1) le_rfl le_rfl n
  simp only [Finset.Icc_self, Finset.sum_singleton] at htail
  rw [show m + 1 - m - 1 = 0 by omega] at htail
  rw [nlIn_succ_succ_eq_pgf_probC μ hk n, Nat.add_sub_cancel, htail, jumpNormalMap_eq_jumpFVec]
/-- One-step finite-horizon normal-win formula $\nw_k^{(n+1)} = 1 - F_k(\nl_k^{(n)})$. -/
theorem nwIn_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    nwIn μ k (n + 1) = 1 - jumpF μ k (nlIn μ k n) := by
  rw [nwIn_succ_eq μ hk n]; rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [jumpF_succ, jumpF_zero]
  · rw [one_sub_sum_Icc_zero_eq μ hk2 _ _ (fun j hj hjk ↦ probC_zero_eq μ k j n hj hjk),
      ← jumpF_succ, Nat.sub_add_cancel hk]
/-- Two-step finite-horizon mis\`{e}re-loss iteration $\ml_k^{(n+2)} = J_k(\ml_k^{(n)})$. -/
theorem mlIn_add_two {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    mlIn μ k (n + 2) = jumpMisereMap μ k (mlIn μ k n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htail := sum_Icc_probD_eq_jumpMisereComb μ hk (by omega : m < m + 1) le_rfl le_rfl n
  simp only [Finset.Icc_self, Finset.sum_singleton] at htail
  rw [show m + 1 - m - 1 = 0 by omega] at htail
  rw [mlIn_succ_succ_eq_pgf_probD μ hk n, Nat.add_sub_cancel, htail, jumpMisereMap_eq_jumpFVec]
/-- One-step finite-horizon mis\`{e}re-win formula $\mw_k^{(n+1)} = 1 - F_k(\ml_k^{(n)}) + p_0$.
-/
theorem mwIn_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    mwIn μ k (n + 1) = 1 - jumpF μ k (mlIn μ k n) + μ.real {0} := by
  rw [mwIn_succ_eq μ hk n]; rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [jumpF_succ, jumpF_zero]; ring
  · rw [one_sub_sum_Icc_zero_eq μ hk2 _ _ (fun j hj hjk ↦ probD_zero_eq μ k j n hj hjk),
      ← jumpF_succ, Nat.sub_add_cancel hk]; ring
end CombRecursion

section FiniteHorizonBounds
variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt
/-- Finite-horizon normal-loss bound $\nl_k^{(n)} \le c_k$ for all $k \ge 1, n \in \mathbb{N}$. -/
theorem nlIn_le_jumpFixedPt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : nlIn μ k n ≤ jumpFixedPt μ k :=
  step_two_le_fixedPt (by simp [(jumpFixedPt_pos μ hμ0 hμ0_lt k).le])
    (by rw [nlIn_one μ hk]; exact (measureReal_zero_lt_jumpFixedPt μ hμ0 hμ0_lt k).le)
    (fun _ ↦ by rw [nlIn_def]; exact measureReal_nonneg) (nlIn_add_two μ hk)
    (jumpNormalMap_monotoneOn μ hμ0 hμ0_lt hk) (jumpNormalMap_jumpFixedPt_eq μ hμ0 hμ0_lt hk)
    (jumpFixedPt_pos μ hμ0 hμ0_lt k).le (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le k 1)) n
/-- Finite-horizon mis\`{e}re-loss bound $\ml_k^{(n)} \le \hat{c}_k$ for $k \ge 1$. -/
theorem mlIn_le_jumpMisereFixedPt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    mlIn μ k n ≤ jumpMisereFixedPt μ k :=
  step_two_le_fixedPt (by simp [(jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).le])
    (by simp [(jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).le])
    (fun _ ↦ by rw [mlIn_def]; exact measureReal_nonneg) (mlIn_add_two μ hk)
    (jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk) (jumpMisereMap_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk)
    (jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).le (jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk).le n
end FiniteHorizonBounds
end ClosedFormCombinators
/-! ### 4. Main fixed-point theorems, $k=1$ Holroyd–Martin bridge, and $2$-GFSTA equations -/
section MainFixedPointTheorems
private lemma nlIn_two_mul {μ : Measure ℕ} [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) : nlIn μ k (2 * m) = (jumpNormalMap μ k)^[m] 0 := by
  induction m with | zero => simp | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, nlIn_add_two μ hk, ih, Function.iterate_succ_apply']
private lemma mlIn_two_mul {μ : Measure ℕ} [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) : mlIn μ k (2 * m) = (jumpMisereMap μ k)^[m] 0 := by
  induction m with | zero => simp | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, mlIn_add_two μ hk, ih, Function.iterate_succ_apply']
private lemma fixedPt_of_step_two_tendsto {T : ℝ → ℝ} {a : ℕ → ℝ} {l b : ℝ}
    (hcont : ContinuousOn T (Set.Icc 0 b)) (hl : l ∈ Set.Icc 0 b) (ha : ∀ n, a n ∈ Set.Icc 0 b)
    (htend : Tendsto a atTop (𝓝 l)) (hstep : ∀ n, a (n + 2) = T (a n)) : T l = l := by
  have ht1 : Tendsto (fun n ↦ T (a n)) atTop (𝓝 l) := by
    simpa only [← hstep] using (tendsto_add_atTop_iff_nat 2).mpr htend
  exact tendsto_nhds_unique ((hcont l hl).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall ha))) ht1
private lemma isLeast_fixedPt_of_iterate {T : ℝ → ℝ} {a : ℕ → ℝ} {l b : ℝ}
    (hmono : MonotoneOn T (Set.Icc 0 b)) (hl_mem : l ∈ Set.Ioc 0 b) (hl_fix : T l = l)
    (ha_two : ∀ m, a (2 * m) = T^[m] 0) (ha_mem : ∀ m, a (2 * m) ∈ Set.Icc 0 b)
    (htend : Tendsto a atTop (𝓝 l)) : IsLeast {x ∈ Set.Ioc 0 b | T x = x} l := by
  refine ⟨⟨hl_mem, hl_fix⟩, fun x hx ↦ ?_⟩
  have hle : ∀ m : ℕ, a (2 * m) ≤ x := fun m ↦ by
    rw [ha_two m]; induction m with | zero => exact hx.1.1.le | succ m ih =>
      rw [Function.iterate_succ_apply', ← hx.2]
      exact hmono (ha_two m ▸ ha_mem m) ⟨hx.1.1.le, hx.1.2⟩ ih
  exact le_of_tendsto (htend.comp (tendsto_atTop_atTop_of_monotone
    (fun _ _ h ↦ by omega) fun k ↦ ⟨k, by omega⟩)) (Eventually.of_forall hle)
private lemma tendsto_sub_jumpF (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0})
    (hμ0_lt : μ.real {0} < 1) {k : ℕ} {a : ℕ → ℝ} {l : ℝ}
    (ha : ∀ n, a n ∈ Set.Icc 0 (jumpFixedPt μ (k - 1)))
    (hl : l ∈ Set.Icc 0 (jumpFixedPt μ (k - 1))) (ht : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n ↦ 1 - jumpF μ k (a n)) atTop (𝓝 (1 - jumpF μ k l)) :=
  tendsto_const_nhds.sub (((jumpF_continuousOn μ hμ0 hμ0_lt k) _ hl).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall ha)))
/-- Holroyd–Martin fixed-point equivalence via $x = 1 - y$. -/
theorem one_sub_fixedPt_holroydMartin_iff (μ : Measure ℕ) (y : ℝ) :
    1 - TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ (1 - y)) = 1 - y ↔
      jumpNormalMap μ 1 y = y := by
  rw [jumpNormalMap_one_eq]; constructor <;> intro h <;> linarith
/-- Holroyd–Martin fixed-point equivalence via $x = 1 - F_1(y)$ for $y \in [0, 1]$. -/
theorem one_sub_jumpF_fixedPt_holroydMartin_iff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0_lt : μ.real {0} < 1) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 - TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ (1 - jumpF μ 1 y)) =
        1 - jumpF μ 1 y ↔ jumpNormalMap μ 1 y = y := by
  rw [jumpNormalMap_one_eq, jumpF_succ, jumpF_zero]
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  have h1 := pgf_mapsTo_Icc μ hy'
  have h2 := pgf_mapsTo_Icc μ ⟨sub_nonneg.mpr h1.2, sub_le_self 1 h1.1⟩
  have hG : 1 - TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ (1 - y)) ∈
      Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h2.2, sub_le_self 1 h2.1⟩
  constructor <;> intro h
  · have heq : TauCeti.Probability.pgf id μ
        (1 - TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ (1 - y))) =
        TauCeti.Probability.pgf id μ (1 - y) := by linarith
    linarith [(pgf_strictMonoOn μ hμ0_lt).injOn hG hy' heq]
  · rw [h]
section NormalAndMisereFixedPt
variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt
/-- Upper bound $\nl_k \le c_k$ for all $k \ge 1$. -/
theorem nl_le_jumpFixedPt {k : ℕ} (hk : 1 ≤ k) : nl μ k ≤ jumpFixedPt μ k :=
  le_of_tendsto (tendsto_nlIn μ k) (Eventually.of_forall (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt hk))
/-- Upper bound $\ml_k \le \hat{c}_k$ for all $k \ge 1$. -/
theorem ml_le_jumpMisereFixedPt {k : ℕ} (hk : 1 ≤ k) : ml μ k ≤ jumpMisereFixedPt μ k :=
  le_of_tendsto (tendsto_mlIn μ k)
    (Eventually.of_forall (mlIn_le_jumpMisereFixedPt μ hμ0 hμ0_lt hk))
private lemma nlIn_mem_Icc {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    nlIn μ k n ∈ Set.Icc 0 (jumpFixedPt μ (k - 1)) :=
  ⟨by rw [nlIn_def]; exact measureReal_nonneg, (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt hk n).trans
    (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le k 1))⟩
private lemma nl_mem_Icc {k : ℕ} (hk : 1 ≤ k) :
    nl μ k ∈ Set.Icc 0 (jumpFixedPt μ (k - 1)) :=
  ⟨by rw [nl_def]; exact measureReal_nonneg, (nl_le_jumpFixedPt μ hμ0 hμ0_lt hk).trans
    (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le k 1))⟩
private lemma mlIn_mem_Icc {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    mlIn μ k n ∈ Set.Icc 0 (jumpFixedPt μ (k - 1)) :=
  ⟨by rw [mlIn_def]; exact measureReal_nonneg,
    (mlIn_le_jumpMisereFixedPt μ hμ0 hμ0_lt hk n).trans (jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk).le⟩
private lemma ml_mem_Icc {k : ℕ} (hk : 1 ≤ k) :
    ml μ k ∈ Set.Icc 0 (jumpFixedPt μ (k - 1)) :=
  ⟨by rw [ml_def]; exact measureReal_nonneg,
    (ml_le_jumpMisereFixedPt μ hμ0 hμ0_lt hk).trans (jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk).le⟩
/-- Fixed-point equation $H_k(\nl_k) = \nl_k$ for $k \ge 1$. -/
theorem nl_eq_jumpNormalMap {k : ℕ} (hk : 1 ≤ k) : jumpNormalMap μ k (nl μ k) = nl μ k :=
  fixedPt_of_step_two_tendsto (continuousOn_jumpNormalMap μ hμ0 hμ0_lt hk)
    (nl_mem_Icc μ hμ0 hμ0_lt hk) (nlIn_mem_Icc μ hμ0 hμ0_lt hk)
    (tendsto_nlIn μ k) (nlIn_add_two μ hk)
/-- Minimum positive fixed-point characterization of $\nl_k$ for $H_k$ on $(0, c_{k-1}]$. -/
theorem nl_isLeast_fixedPt {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {x ∈ Set.Ioc (0 : ℝ) (jumpFixedPt μ (k - 1)) | jumpNormalMap μ k x = x} (nl μ k) :=
  isLeast_fixedPt_of_iterate (jumpNormalMap_monotoneOn μ hμ0 hμ0_lt hk)
    ⟨lt_of_lt_of_le (by rwa [nlIn_one μ hk]) (nlIn_le_nl μ k 1), (nl_mem_Icc μ hμ0 hμ0_lt hk).2⟩
    (nl_eq_jumpNormalMap μ hμ0 hμ0_lt hk) (nlIn_two_mul hk)
    (fun _ ↦ nlIn_mem_Icc μ hμ0 hμ0_lt hk _) (tendsto_nlIn μ k)
/-- Survival-difference formula $\nw_k = 1 - F_k(\nl_k)$ for $k \ge 1$. -/
theorem nw_eq_one_sub_jumpF {k : ℕ} (hk : 1 ≤ k) : nw μ k = 1 - jumpF μ k (nl μ k) := by
  have ht1 : Tendsto (fun n ↦ nwIn μ k (n + 1)) atTop (𝓝 (nw μ k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_nwIn μ k)
  simp_rw [nwIn_succ μ hk] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_sub_jumpF μ hμ0 hμ0_lt
    (nlIn_mem_Icc μ hμ0 hμ0_lt hk) (nl_mem_Icc μ hμ0 hμ0_lt hk) (tendsto_nlIn μ k))
/-- For $k = 1$, $1 - \nl_1$ is the greatest fixed point in $[0, 1]$ of $R(x)$. -/
theorem isGreatest_one_sub_nl_one :
    IsGreatest {x ∈ Set.Icc (0 : ℝ) 1 |
        1 - TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ x) = x}
      (1 - nl μ 1) := by
  have hnl_mem := (nl_isLeast_fixedPt μ hμ0 hμ0_lt le_rfl).1
  have hnl_01 : 1 - nl μ 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [jumpFixedPt_zero] at hnl_mem
    exact ⟨sub_nonneg.mpr hnl_mem.1.2, sub_le_self 1 hnl_mem.1.1.le⟩
  refine ⟨⟨hnl_01, (one_sub_fixedPt_holroydMartin_iff μ _).mpr hnl_mem.2⟩, fun x hx ↦ ?_⟩
  have hy_mem : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1.2, sub_le_self 1 hx.1.1⟩
  have hy_fix : jumpNormalMap μ 1 (1 - x) = 1 - x :=
    (one_sub_fixedPt_holroydMartin_iff μ (1 - x)).mp (by simpa using hx.2)
  have hy_pos : 0 < 1 - x := by
    by_contra h0; have : 1 - x = 0 := le_antisymm (not_lt.mp h0) hy_mem.1
    rw [this, jumpNormalMap_zero_arg] at hy_fix; linarith
  linarith [(nl_isLeast_fixedPt μ hμ0 hμ0_lt le_rfl).2 ⟨⟨hy_pos, by simpa using hy_mem.2⟩, hy_fix⟩]
/-- For $k = 1$, $\nw_1$ is the least fixed point in $[0, 1]$ of $R(x)$. -/
theorem isLeast_nw_one :
    IsLeast {x ∈ Set.Icc (0 : ℝ) 1 |
        1 - TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ x) = x}
      (nw μ 1) := by
  have hnl_mem := (nl_isLeast_fixedPt μ hμ0 hμ0_lt le_rfl).1; rw [jumpFixedPt_zero] at hnl_mem
  have hnw_eq : nw μ 1 = 1 - jumpF μ 1 (nl μ 1) := nw_eq_one_sub_jumpF μ hμ0 hμ0_lt le_rfl
  refine ⟨⟨⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩,
      hnw_eq ▸ (one_sub_jumpF_fixedPt_holroydMartin_iff μ
        hμ0_lt ⟨hnl_mem.1.1.le, hnl_mem.1.2⟩).mpr hnl_mem.2⟩, fun x hx ↦ ?_⟩
  let y := TauCeti.Probability.pgf id μ x
  have hy_pos : 0 < y := lt_of_lt_of_le hμ0 (by
    simpa [TauCeti.Probability.pgf_zero] using pgf_monotoneOn μ ⟨le_rfl, zero_le_one⟩ hx.1 hx.1.1)
  have hy_le : y ≤ jumpFixedPt μ 0 := by rw [jumpFixedPt_zero]; exact (pgf_mapsTo_Icc μ hx.1).2
  have hnl_le := (nl_isLeast_fixedPt μ hμ0 hμ0_lt le_rfl).2
    ⟨⟨hy_pos, hy_le⟩, by rw [jumpNormalMap_one_eq]; dsimp [y]; rw [hx.2]⟩
  have hanti := jumpF_antitoneOn μ hμ0 hμ0_lt 1 ⟨hnl_mem.1.1.le, hnl_mem.1.2⟩ ⟨hy_pos.le, hy_le⟩
    hnl_le
  simp_rw [jumpF_succ, jumpF_zero] at hanti hnw_eq
  have hx_eq : x = 1 - TauCeti.Probability.pgf id μ (1 - y) := by dsimp [y]; linarith [hx.2]
  linarith
/-- Fixed-point equation $J_k(\ml_k) = \ml_k$ for $k \ge 1$. -/
theorem ml_eq_jumpMisereMap {k : ℕ} (hk : 1 ≤ k) : jumpMisereMap μ k (ml μ k) = ml μ k :=
  fixedPt_of_step_two_tendsto (continuousOn_jumpMisereMap μ hμ0 hμ0_lt hk)
    (ml_mem_Icc μ hμ0 hμ0_lt hk) (mlIn_mem_Icc μ hμ0 hμ0_lt hk)
    (tendsto_mlIn μ k) (mlIn_add_two μ hk)
/-- Positivity $0 < \ml_k$ for $k \ge 1$ when $0 < \mu(\{0\}) < 1$. -/
theorem ml_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ml μ k := by
  have h2 : mlIn μ k 2 = jumpMisereMap μ k 0 := by simpa using mlIn_add_two μ hk 0
  exact (jumpMisereMap_zero_pos μ hμ0 hμ0_lt k).trans_le (h2 ▸ mlIn_le_ml μ k 2)
/-- Minimum positive fixed-point characterization of $\ml_k$ for $J_k$ on $(0, c_{k-1}]$. -/
theorem ml_isLeast_fixedPt {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {x ∈ Set.Ioc (0 : ℝ) (jumpFixedPt μ (k - 1)) | jumpMisereMap μ k x = x} (ml μ k) :=
  isLeast_fixedPt_of_iterate (jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk)
    ⟨ml_pos μ hμ0 hμ0_lt hk, (ml_mem_Icc μ hμ0 hμ0_lt hk).2⟩
    (ml_eq_jumpMisereMap μ hμ0 hμ0_lt hk) (mlIn_two_mul hk)
    (fun _ ↦ mlIn_mem_Icc μ hμ0 hμ0_lt hk _) (tendsto_mlIn μ k)
/-- Survival-difference formula $\mw_k = 1 - F_k(\ml_k) + \mu(\{0\})$ for $k \ge 1$. -/
theorem mw_eq_one_sub_jumpF_add {k : ℕ} (hk : 1 ≤ k) :
    mw μ k = 1 - jumpF μ k (ml μ k) + μ.real {0} := by
  have ht1 : Tendsto (fun n ↦ mwIn μ k (n + 1)) atTop (𝓝 (mw μ k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_mwIn μ k)
  simp_rw [mwIn_succ μ hk] at ht1
  exact tendsto_nhds_unique ht1 ((tendsto_sub_jumpF μ hμ0 hμ0_lt
    (mlIn_mem_Icc μ hμ0 hμ0_lt hk) (ml_mem_Icc μ hμ0 hμ0_lt hk)
    (tendsto_mlIn μ k)).add tendsto_const_nhds)
end NormalAndMisereFixedPt
/-- Convergence $p_{i,j,n} \to g_{i+1}(F_{j-i-1}(\nl_k), \dots, F_k(\nl_k))$ for $i < j \le k$. -/
theorem tendsto_probC (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0})
    (hμ0_lt : μ.real {0} < 1) {k i j : ℕ} (hij : i < j) (hjk : j ≤ k) :
    Tendsto (probC μ k i j) atTop
      (𝓝 (jumpNormalComb μ (i + 1) (jumpFClassVec μ k i j (nl μ k)))) := by
  have hcont_F : ∀ m ≤ k, ContinuousOn (jumpF μ m) (Set.Icc 0 (jumpFixedPt μ (k - 1))) :=
    fun m hm ↦ (jumpF_continuousOn μ hμ0 hμ0_lt m).mono
      (Icc_subset_Icc_right (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le_sub_right hm 1)))
  have hcomb : ContinuousOn (fun x ↦ jumpNormalComb μ (i + 1) (jumpFClassVec μ k i j x))
      (Set.Icc 0 (jumpFixedPt μ (k - 1))) := by
    cases i with
    | zero =>
      change ContinuousOn (fun x ↦ jumpF μ (j - 1) x - jumpF μ j x) _
      exact (hcont_F (j - 1) (by omega)).sub (hcont_F j hjk)
    | succ i' =>
      have hk : 1 ≤ k := by omega
      have hj1 : 1 ≤ i' + 1 := Nat.succ_pos i'
      have hjk' : i' + 1 ≤ k := by omega
      simp_rw [jumpNormalComb_succ_succ, jumpFClassVec_comp_succAbove_one,
        jumpFClassVec_comp_succAbove_zero]
      exact ((pgf_continuousOn μ).comp (continuousOn_jumpNormalComb_jumpFVec μ hμ0 hμ0_lt hk
          hj1 hjk' (by omega)) fun _ hx ↦ jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk
          hj1 hjk' (by omega) hx).sub ((pgf_continuousOn μ).comp
        (continuousOn_jumpNormalComb_jumpFVec μ hμ0 hμ0_lt hk hj1 hjk' (by omega))
        fun _ hx ↦ jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hj1 hjk' (by omega) hx)
  rw [show probC μ k i j = fun n ↦ jumpNormalComb μ (i + 1) (jumpFClassVec μ k i j (nlIn μ k n))
    from funext fun n ↦ probC_eq_jumpNormalComb μ hij hjk n]
  exact (hcomb _ (nl_mem_Icc μ hμ0 hμ0_lt (by omega))).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_nlIn μ k)
      (Eventually.of_forall (nlIn_mem_Icc μ hμ0 hμ0_lt (by omega))))
end MainFixedPointTheorems
/-! ### 5. Bounds on $\nl_k, \ml_k$ and draw-positivity equivalences -/
section BoundsAndDrawPositivity
private lemma jumpF_succ_lt {μ : Measure ℕ} [IsProbabilityMeasure μ] (hμ0_lt : μ.real {0} < 1)
    (hμ0 : 0 < μ.real {0}) (i : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 0 (jumpFixedPt μ i)) :
    jumpF μ (i + 1) x < jumpF μ i x := by
  induction i with
  | zero =>
    rw [jumpFixedPt_zero] at hx; rw [jumpF_succ, jumpF_zero]
    exact (pgf_strictMonoOn μ hμ0_lt ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨zero_le_one, le_rfl⟩ (by linarith [hx.1])).trans_eq (by simp)
  | succ i ih =>
    have hx' : x ∈ Set.Ioc 0 (jumpFixedPt μ i) :=
      ⟨hx.1, hx.2.trans (jumpFixedPt_lt_pred μ hμ0 hμ0_lt i).le⟩
    rw [jumpF_succ, jumpF_succ]
    exact pgf_strictMonoOn μ hμ0_lt (jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt (i + 1) ⟨hx.1.le, hx.2⟩)
      (jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx'.1.le, hx'.2⟩) (sub_lt_sub_right (ih hx') x)
private lemma jumpF_strictAnti_in_index {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {i₁ i₂ : ℕ} (hii : i₁ < i₂) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (jumpFixedPt μ (i₂ - 1))) : jumpF μ i₂ x < jumpF μ i₁ x := by
  induction i₂ with | zero => omega | succ i₂ ih =>
    simp only [Nat.add_sub_cancel] at hx
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hii) with rfl | hlt
    · exact jumpF_succ_lt hμ0_lt hμ0 i₁ hx
    · exact (jumpF_succ_lt hμ0_lt hμ0 i₂ hx).trans
        (ih hlt ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i₂ 1))⟩)
private lemma jumpNormalComb_jumpFVec_strict_bundle {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) {x : ℝ} (hx : x ∈ Set.Ioc 0 (jumpFixedPt μ (k - 1))) :
    (∀ i₁ i₂, i₁ < i₂ → i₂ ≤ k - j →
        jumpNormalComb μ j (jumpFVec μ k j i₂ x) < jumpNormalComb μ j (jumpFVec μ k j i₁ x)) ∧
      (∀ i, i ≤ k - j → 0 < jumpNormalComb μ j (jumpFVec μ k j i x)) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    refine ⟨fun i₁ i₂ hi₁₂ hi₂ ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [jumpNormalComb_one, jumpFVec_zero, jumpFVec_one_apply μ hk]
      exact sub_lt_sub_right (jumpF_strictAnti_in_index hμ0 hμ0_lt hi₁₂
        ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega))⟩) _
    · simp only [jumpNormalComb_one, jumpFVec_zero, jumpFVec_one_apply μ hk]
      exact sub_pos.mpr (jumpF_strictAnti_in_index hμ0 hμ0_lt (by omega : i < k) hx)
  | succ j hj1 ih =>
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk; obtain ⟨ih_santi, _⟩ := ih hjk_lt.le
    have hmem : ∀ i ≤ k - j, jumpNormalComb μ j (jumpFVec μ k j i x) ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi ↦ jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hj1 hjk_lt.le hi ⟨hx.1.le, hx.2⟩
    refine ⟨fun i₁ i₂ hi₁₂ hi₂ ↦ ?_, fun i hi ↦ ?_⟩
    · rw [jumpNormalComb_jumpFVec_succ μ hj1 hjk_lt, jumpNormalComb_jumpFVec_succ μ hj1 hjk_lt]
      exact sub_lt_sub_right (pgf_strictMonoOn μ hμ0_lt (hmem i₂ (by omega)) (hmem i₁ (by omega))
        (ih_santi i₁ i₂ hi₁₂ (by omega))) _
    · rw [jumpNormalComb_jumpFVec_succ μ hj1 hjk_lt]
      exact sub_pos.mpr (pgf_strictMonoOn μ hμ0_lt (hmem (k - j) le_rfl) (hmem i (by omega))
        (ih_santi i (k - j) (by omega) le_rfl))
section MainBounds
variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt
/-- Strict lower bound $\mu(\{0\}) < \nl_k$ for $k \ge 1$ when $0 < \mu(\{0\}) < 1$. -/
theorem measureReal_zero_lt_nl {k : ℕ} (hk : 1 ≤ k) : μ.real {0} < nl μ k := by
  have ha_mem : μ.real {0} ∈ Set.Ioc 0 (jumpFixedPt μ (k - 1)) :=
    ⟨hμ0, (measureReal_zero_lt_jumpFixedPt μ hμ0 hμ0_lt (k - 1)).le⟩
  have hH_gt : μ.real {0} < jumpNormalMap μ k (μ.real {0}) := by
    nth_rw 1 [← TauCeti.Probability.pgf_zero μ]; rw [jumpNormalMap_eq_jumpFVec]
    exact pgf_strictMonoOn μ hμ0_lt ⟨le_rfl, zero_le_one⟩
      (jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hk le_rfl (Nat.zero_le _)
        ⟨ha_mem.1.le, ha_mem.2⟩)
      ((jumpNormalComb_jumpFVec_strict_bundle hμ0 hμ0_lt hk hk le_rfl ha_mem).2 0 (Nat.zero_le _))
  exact hH_gt.trans_le ((by rw [show (3 : ℕ) = 1 + 2 by rfl, nlIn_add_two μ hk 1,
    nlIn_one μ hk] : nlIn μ k 3 = _) ▸ nlIn_le_nl μ k 3)
/-- Equivalence $0 < \nd_k \leftrightarrow \nl_k < c_k$ for $k \ge 1$. -/
theorem nd_pos_iff_nl_lt_jumpFixedPt {k : ℕ} (hk : 1 ≤ k) :
    0 < nd μ k ↔ nl μ k < jumpFixedPt μ k := by
  have hnd : nd μ k = jumpF μ k (nl μ k) - nl μ k := by
    linarith [nl_add_nw_add_nd μ k, nw_eq_one_sub_jumpF μ hμ0 hμ0_lt hk]
  have hnl_le := nl_le_jumpFixedPt μ hμ0 hμ0_lt hk
  have hpred := jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le k 1)
  rw [hnd]; refine ⟨fun hpos ↦ lt_of_le_of_ne hnl_le fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · rw [heq, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k, sub_self] at hpos; linarith
  · have hltF := jumpF_strictAntiOn μ hμ0 hμ0_lt hk ⟨by rw [nl_def]; exact measureReal_nonneg,
      hnl_le.trans hpred⟩ ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt k).le, hpred⟩ hlt
    rw [jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k] at hltF; linarith
/-- Equivalence $0 < \md_k \leftrightarrow \ml_k < \hat{c}_k$ for $k \ge 1$. -/
theorem md_pos_iff_ml_lt_jumpMisereFixedPt {k : ℕ} (hk : 1 ≤ k) :
    0 < md μ k ↔ ml μ k < jumpMisereFixedPt μ k := by
  have hmd : md μ k = jumpF μ k (ml μ k) - (jumpMisereMap μ k (ml μ k) + μ.real {0}) := by
    have heq := ml_eq_jumpMisereMap μ hμ0 hμ0_lt hk
    linarith [ml_add_mw_add_md μ k, mw_eq_one_sub_jumpF_add μ hμ0 hμ0_lt hk]
  have hml_le := ml_le_jumpMisereFixedPt μ hμ0 hμ0_lt hk
  rw [hmd]; refine ⟨fun hpos ↦ lt_of_le_of_ne hml_le fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · rw [heq, jumpF_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk, sub_self] at hpos; linarith
  · exact sub_pos.mpr (jumpF_gt_jumpMisereMap_of_lt μ hμ0 hμ0_lt hk
      ⟨by rw [ml_def]; exact measureReal_nonneg, hlt⟩)
end MainBounds
end BoundsAndDrawPositivity
/-! ### 6. Criticality, subcriticality, and Poisson zero-draw theorems -/
section SubcriticalAndCritical
private lemma hasInfiniteUlamHarrisRay_of_exists_descendant_step {ω : List ℕ → ℕ} {k : ℕ}
    {S : Set (List ℕ)} (h0 : [] ∈ S)
    (hstep : ∀ u ∈ S, ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ S) :
    HasInfiniteUlamHarrisRay ω := by
  have hlen : ∀ n : ℕ, ∃ u ∈ S, u ∈ ulamHarrisAliveSet ω ∧ n ≤ u.length := fun n ↦ by
    induction n with
    | zero => exact ⟨[], h0, nil_mem_ulamHarrisAliveSet ω, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨u, huS, hua, hun⟩ := ih; obtain ⟨v, hv, hvS⟩ := hstep u huS
      obtain ⟨s, hs_ne, _, rfl, _⟩ := mem_jumpDescendantsFinset.mp hv
      have hs_pos : 0 < s.length := List.length_pos_iff.mpr hs_ne
      refine ⟨u ++ s, hvS, ulamHarrisAlive_of_mem_jumpDescendantsFinset hua hv,
        by rw [List.length_append]; omega⟩
  refine (hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet ω).mpr fun hfin ↦ ?_
  obtain ⟨u, _, hua, hu_len⟩ := hlen (hfin.toFinset.sup List.length + 1)
  have hle : u.length ≤ hfin.toFinset.sup List.length :=
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hua)
  omega
/-- Any configuration in which the root is a $k$-jump normal draw admits an infinite alive ray. -/
theorem hasInfiniteUlamHarrisRay_of_mem_normalDraw {ω : List ℕ → ℕ} {k : ℕ}
    (h : [] ∈ normalDraw ω k) : HasInfiniteUlamHarrisRay ω := by
  refine hasInfiniteUlamHarrisRay_of_exists_descendant_step (k := k) h fun u hu ↦ ?_
  have hnl : ¬ ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ normalWin ω k := by
    rw [← normalLose_iff]; exact hu.2
  push Not at hnl; obtain ⟨v, hv, hnw⟩ := hnl
  exact ⟨v, hv, hnw, fun hl ↦ hu.1 ((normalWin_iff ω k u).mpr ⟨v, hv, hl⟩)⟩
/-- Any configuration whose root is a $k$-jump mis\`{e}re draw admits an infinite alive ray. -/
theorem hasInfiniteUlamHarrisRay_of_mem_misereDraw {ω : List ℕ → ℕ} {k : ℕ}
    (h : [] ∈ misereDraw ω k) : HasInfiniteUlamHarrisRay ω := by
  refine hasInfiniteUlamHarrisRay_of_exists_descendant_step (k := k) h fun u hu ↦ ?_
  have hnw : ¬ (jumpDescendantsFinset ω k u = ∅ ∨
      ∃ v ∈ jumpDescendantsFinset ω k u, v ∈ misereLose ω k) := by
    rw [← misereWin_iff]; exact hu.1
  have hnl : ¬ ((jumpDescendantsFinset ω k u).Nonempty ∧
      ∀ v ∈ jumpDescendantsFinset ω k u, v ∈ misereWin ω k) := by
    rw [← misereLose_iff]; exact hu.2
  push Not at hnw hnl; obtain ⟨v, hv, hnv⟩ := hnl hnw.1; exact ⟨v, hv, hnv, hnw.2 v hv⟩
private lemma gwSurvivalProb_eq_zero_of_offspringMean_le_one (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hμ0 : 0 < μ.real {0}) (hm : offspringMean μ ≤ 1) :
    gwSurvivalProb μ = 0 := by
  have h1_lt : μ.real {1} < 1 := by
    have hsum : μ.real {0} + μ.real {1} ≤ 1 := by
      rw [← measureReal_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1)
        (measure_ne_top _ _) (measure_ne_top _ _)]
      exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    linarith
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact @gwSurvivalProb_eq_zero_of_isSubcriticalOffspring μ ⟨inferInstance, hlt⟩
  · exact @gwSurvivalProb_eq_zero_of_isCriticalOffspring μ ⟨inferInstance, heq⟩ h1_lt
private lemma eq_zero_of_subset_ray (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hμ0 : 0 < μ.real {0}) (hm : offspringMean μ ≤ 1) {S : Set (List ℕ → ℕ)}
    (hsub : ∀ ω ∈ S, HasInfiniteUlamHarrisRay ω) : (gwTreeMeasure μ).real S = 0 := by
  have hle : (gwTreeMeasure μ).real S ≤ gwSurvivalProb μ := by
    rw [← gwTreeMeasure_real_hasInfiniteUlamHarrisRay μ]
    exact measureReal_mono hsub (measure_ne_top _ _)
  rw [gwSurvivalProb_eq_zero_of_offspringMean_le_one μ hμ0 hm] at hle
  exact le_antisymm hle measureReal_nonneg
/-- When the offspring distribution has finite mean $\le 1$ and $\mu(\{0\}) > 0$, $\nd_k = 0$. -/
theorem nd_eq_zero_of_offspringMean_le_one (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hμ0 : 0 < μ.real {0}) (hm : offspringMean μ ≤ 1) (k : ℕ) : nd μ k = 0 :=
  eq_zero_of_subset_ray μ hμ0 hm fun _ h ↦ hasInfiniteUlamHarrisRay_of_mem_normalDraw h
/-- When the offspring distribution has finite mean $\le 1$ and $\mu(\{0\}) > 0$, $\md_k = 0$. -/
theorem md_eq_zero_of_offspringMean_le_one (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hμ0 : 0 < μ.real {0}) (hm : offspringMean μ ≤ 1) (k : ℕ) : md μ k = 0 :=
  eq_zero_of_subset_ray μ hμ0 hm fun _ h ↦ hasInfiniteUlamHarrisRay_of_mem_misereDraw h
/-- Every Poisson distribution on $\mathbb{N}$ has finite offspring mean. -/
theorem hasFiniteOffspringMean_poissonMeasure (r : ℝ≥0) :
    HasFiniteOffspringMean (poissonMeasure r) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    simpa only [Real.rpow_one] using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      r (p := 1) (by norm_num)
/-- The offspring mean of `poissonMeasure r` is $r$. -/
@[simp, grind =] theorem offspringMean_poissonMeasure (r : ℝ≥0) :
    offspringMean (poissonMeasure r) = r := by
  rw [offspringMean_def, TauCeti.Probability.integral_natCast_poissonMeasure r]
private lemma poisson_le_one_hyp {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    HasFiniteOffspringMean (poissonMeasure lam.toNNReal) ∧
      0 < (poissonMeasure lam.toNNReal).real {0} ∧
      offspringMean (poissonMeasure lam.toNNReal) ≤ 1 :=
  ⟨hasFiniteOffspringMean_poissonMeasure lam.toNNReal,
    by rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]; exact Real.exp_pos _,
    by rw [offspringMean_poissonMeasure, Real.coe_toNNReal lam h0.le]; exact h1⟩
/-- Normal zero-draw theorem for $\mathrm{Poisson}(\lambda)$ with $0 < \lambda \le 1$. -/
theorem nd_poisson_eq_zero_of_le_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (k : ℕ) :
    nd (poissonMeasure lam.toNNReal) k = 0 := by
  obtain ⟨_, hμ0, hm⟩ := poisson_le_one_hyp h0 h1
  exact nd_eq_zero_of_offspringMean_le_one (poissonMeasure lam.toNNReal) hμ0 hm k
/-- Mis\`{e}re zero-draw theorem for $\mathrm{Poisson}(\lambda)$, $0 < \lambda \le 1$. -/
theorem md_poisson_eq_zero_of_le_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (k : ℕ) :
    md (poissonMeasure lam.toNNReal) k = 0 := by
  obtain ⟨_, hμ0, hm⟩ := poisson_le_one_hyp h0 h1
  exact md_eq_zero_of_offspringMean_le_one (poissonMeasure lam.toNNReal) hμ0 hm k
end SubcriticalAndCritical
/-! ### 7. Joint intended-domain non-vacuity witnesses -/
section NonVacuityWitnesses
private lemma treeProbabilities_witness_bundle (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) (hm : offspringMean μ ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) :
    nl μ k + nw μ k + nd μ k = 1 ∧ ml μ k + mw μ k + md μ k = 1 ∧
      jumpNormalMap μ k (nl μ k) = nl μ k ∧ μ.real {0} < nl μ k ∧ nl μ k ≤ jumpFixedPt μ k ∧
      jumpMisereMap μ k (ml μ k) = ml μ k ∧ 0 < ml μ k ∧ ml μ k ≤ jumpMisereFixedPt μ k ∧
      nd μ k = 0 ∧ md μ k = 0 :=
  ⟨nl_add_nw_add_nd μ k, ml_add_mw_add_md μ k, nl_eq_jumpNormalMap μ hμ0 hμ0_lt hk,
    measureReal_zero_lt_nl μ hμ0 hμ0_lt hk, nl_le_jumpFixedPt μ hμ0 hμ0_lt hk,
    ml_eq_jumpMisereMap μ hμ0 hμ0_lt hk, ml_pos μ hμ0 hμ0_lt hk,
    ml_le_jumpMisereFixedPt μ hμ0 hμ0_lt hk,
    nd_eq_zero_of_offspringMean_le_one μ hμ0 hm k,
    md_eq_zero_of_offspringMean_le_one μ hμ0 hm k⟩
/-- Joint intended-domain non-vacuity witness on subcritical $\mathrm{Poisson}(1/2)$. -/
theorem treeProbabilities_nonvacuous_poisson (k : ℕ) (hk : 1 ≤ k) :
    let μ := poissonMeasure (1 / 2 : ℝ≥0)
    IsProbabilityMeasure μ ∧ HasFiniteOffspringMean μ ∧ 0 < μ.real {0} ∧ μ.real {0} < 1 ∧
      offspringMean μ = 1 / 2 ∧ nl μ k + nw μ k + nd μ k = 1 ∧ ml μ k + mw μ k + md μ k = 1 ∧
      jumpNormalMap μ k (nl μ k) = nl μ k ∧ μ.real {0} < nl μ k ∧ nl μ k ≤ jumpFixedPt μ k ∧
      jumpMisereMap μ k (ml μ k) = ml μ k ∧ 0 < ml μ k ∧ ml μ k ≤ jumpMisereFixedPt μ k ∧
      nd μ k = 0 ∧ md μ k = 0 := by
  set μ := poissonMeasure (1 / 2 : ℝ≥0)
  have h0_eq : μ.real {0} = Real.exp (-(1 / 2 : ℝ)) := by
    rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]; norm_num
  have hμ0 : 0 < μ.real {0} := h0_eq ▸ Real.exp_pos _
  have hμ0_lt : μ.real {0} < 1 := h0_eq ▸ Real.exp_lt_one_iff.mpr (by norm_num)
  have hm_eq : offspringMean μ = 1 / 2 := by rw [offspringMean_poissonMeasure]; norm_num
  exact ⟨inferInstance, hasFiniteOffspringMean_poissonMeasure _, hμ0, hμ0_lt, hm_eq,
    @treeProbabilities_witness_bundle μ (hasFiniteOffspringMean_poissonMeasure _) hμ0 hμ0_lt
      (by linarith) k hk⟩
/-- Joint intended-domain non-vacuity witness on critical $\frac{1}{2}\delta_0+\frac{1}{2}\delta_2$.
-/
theorem treeProbabilities_nonvacuous_binary (k : ℕ) (hk : 1 ≤ k) :
    let μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
    IsProbabilityMeasure μ ∧ HasFiniteOffspringMean μ ∧ μ.real {0} = 1 / 2 ∧ μ.real {1} = 0 ∧
      offspringMean μ = 1 ∧ nl μ k + nw μ k + nd μ k = 1 ∧ ml μ k + mw μ k + md μ k = 1 ∧
      jumpNormalMap μ k (nl μ k) = nl μ k ∧ μ.real {0} < nl μ k ∧ nl μ k ≤ jumpFixedPt μ k ∧
      jumpMisereMap μ k (ml μ k) = ml μ k ∧ 0 < ml μ k ∧ ml μ k ≤ jumpMisereFixedPt μ k ∧
      nd μ k = 0 ∧ md μ k = 0 := by
  set μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
  have hfin : HasFiniteOffspringMean μ :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h0_eq : μ.real {0} = 1 / 2 := by rw [measureReal_def, binaryOffspringMeasure_apply]; norm_num
  have h1_eq : μ.real {1} = 0 := by rw [measureReal_def, binaryOffspringMeasure_apply]; norm_num
  have hm_eq : offspringMean μ = 1 := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]; norm_num
  exact ⟨hfin.toIsProbabilityMeasure, hfin, h0_eq, h1_eq, hm_eq,
    @treeProbabilities_witness_bundle μ hfin (by linarith) (by linarith) hm_eq.le k hk⟩
end NonVacuityWitnesses
end Papers.arxiv_2205_02124
