module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.PoissonFixedPoints

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Combinator Derivatives and Asymptotic Positivity of Normal Draw Probability

Formalizes the inductive partial-derivative decomposition of the normal combinator $g_{k,\lambda}$
(`lem:draw_probab_limit_lemma_1`), the divergence $H'_{k,\lambda}(c_{k,\lambda}) \to \infty$
as $\lambda \to \infty$, and Theorem `main:normal_draw_probab_limit_Poisson`
(`nd_poisson_eventually_pos`, `tendsto_pow_mul_nl_poisson_zero`,
`normal_draw_probab_limit_poisson`) under standard Lean axioms.

## Main declarations

- **Derivative of $g_{k,\lambda}$**: `jumpSubVec`, `jumpNormalPoissonAlpha`,
  `jumpNormalPoissonCoeff`, `abs_jumpNormalPoissonAlpha_le`, `deriv_jumpNormalComb_poisson`.
- **Slope divergence & main theorem**: `deriv_jumpNormalMap_nl_le_one`,
  `tendsto_deriv_jumpNormalMap_cPoisson`, `nd_poisson_eventually_pos`,
  `tendsto_pow_mul_nl_poisson_zero`, `normal_draw_probab_limit_poisson`,
  `poissonAsymptotics_nonvacuous`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
  Theorem `\ref{main:normal_draw_probab_limit_Poisson}` (L286–288),
  `\S 5.4` (L715–775), Lemma `\ref{lem:draw_probab_limit_lemma_1}` (L716–730),
  Appendix B (L1300–1329).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 4. Derivative formula for $g_{k,\lambda}$ and Theorem `normal_draw_probab_limit_poisson` -/
section NormalDrawLimit

/-- Subvector $(v_i, v_{k-j+1}, \dots, v_k) \in \mathbb{R}^{j+1}$ extracted from
$v : \mathrm{Fin}(k + 1) \to \mathbb{R}$ for $j \le k$ and $i \le k$. -/
def jumpSubVec {k : ℕ} (v : Fin (k + 1) → ℝ) (j i : ℕ) : Fin (j + 1) → ℝ :=
  Fin.cases (v ⟨min i k, Nat.lt_succ_of_le (min_le_right i k)⟩)
    (fun m : Fin j ↦ v ⟨min (k - j + 1 + m) k, Nat.lt_succ_of_le (min_le_right _ k)⟩)
/-- Definitional unfolding of `jumpSubVec`. -/
theorem jumpSubVec_def {k : ℕ} (v : Fin (k + 1) → ℝ) (j i : ℕ) :
    jumpSubVec v j i =
      Fin.cases (v ⟨min i k, Nat.lt_succ_of_le (min_le_right i k)⟩)
        (fun m : Fin j ↦ v ⟨min (k - j + 1 + m) k, Nat.lt_succ_of_le (min_le_right _ k)⟩) := rfl
@[simp, grind =] theorem jumpSubVec_zero {k : ℕ} (v : Fin (k + 1) → ℝ) (j i : ℕ) :
    jumpSubVec v j i 0 = v ⟨min i k, Nat.lt_succ_of_le (min_le_right i k)⟩ := rfl
@[simp, grind =] theorem jumpSubVec_succ {k : ℕ} (v : Fin (k + 1) → ℝ) (j i : ℕ) (m : Fin j) :
    jumpSubVec v j i m.succ =
      v ⟨min (k - j + 1 + m) k, Nat.lt_succ_of_le (min_le_right _ k)⟩ := rfl
@[simp] theorem jumpSubVec_self_zero {k : ℕ} (v : Fin (k + 1) → ℝ) :
    jumpSubVec v k 0 = v := by
  ext m; refine Fin.cases (by simp) (fun m' : Fin k ↦ ?_) m
  simp only [jumpSubVec_succ, Nat.sub_self, zero_add]
  congr 1; ext; simp [min_eq_left (by omega : 1 + m'.val ≤ k)]; omega
private lemma jumpSubVec_comp_succAbove_one {n : ℕ} (v : Fin (n + 2) → ℝ) {j i : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hi : i ≤ n - j) :
    jumpSubVec (v ∘ Fin.succAbove 1) j i = jumpSubVec v j (if i = 0 then 0 else i + 1) := by
  ext m; refine Fin.cases ?_ (fun m' : Fin j ↦ ?_) m
  · simp only [jumpSubVec_zero, Function.comp_apply]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [Fin.succAbove_of_castSucc_lt (1 : Fin (n + 2)) 0 (by simp)]
    · rw [ite_eq_right hi0]
      have hlt : (1 : Fin (n + 2)) ≤ ⟨min i n, by omega⟩ := by change 1 ≤ min i n; omega
      have hsucc : Fin.succAbove (1 : Fin (n + 2)) ⟨min i n, by omega⟩ =
          ⟨min (i + 1) (n + 1), by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_castSucc_iff] using hlt)]
        ext; simp [min_eq_left (by omega : i ≤ n), min_eq_left (by omega : i + 1 ≤ n + 1)]
      rw [hsucc]
  · simp only [jumpSubVec_succ, Function.comp_apply]
    have hsucc : Fin.succAbove (1 : Fin (n + 2)) ⟨min (n - j + 1 + m') n, by omega⟩ =
        ⟨min (n + 1 - j + 1 + m') (n + 1), by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change 1 ≤ min (n - j + 1 + m'.val) n; omega)]
      ext; simp [min_eq_left (by omega : n - j + 1 + m'.val ≤ n),
        min_eq_left (by omega : n + 1 - j + 1 + m'.val ≤ n + 1)]; omega
    rw [hsucc]
private lemma jumpSubVec_comp_succAbove_zero {n : ℕ} (v : Fin (n + 2) → ℝ) {j i : ℕ}
    (hjn : j ≤ n) (hi : i ≤ n - j) :
    jumpSubVec (v ∘ Fin.succAbove 0) j i = jumpSubVec v j (i + 1) := by
  ext m; refine Fin.cases ?_ (fun m' : Fin j ↦ ?_) m
  · simp only [jumpSubVec_zero, Function.comp_apply, Fin.succAbove_zero]
    congr 1; ext; simp [min_eq_left (by omega : i ≤ n), min_eq_left (by omega : i + 1 ≤ n + 1)]
  · simp only [jumpSubVec_succ, Function.comp_apply, Fin.succAbove_zero]
    congr 1; ext; simp [min_eq_left (by omega : n - j + 1 + m'.val ≤ n),
      min_eq_left (by omega : n + 1 - j + 1 + m'.val ≤ n + 1)]; omega
/-- Identification of `jumpSubVec` applied to `(F_0(x), ..., F_k(x))` with `jumpFVec`. -/
theorem jumpSubVec_jumpF {μ : Measure ℕ} {k j i : ℕ} (hjk : j ≤ k) (hik : i ≤ k) (x : ℝ) :
    jumpSubVec (fun m : Fin (k + 1) ↦ jumpF μ m x) j i = jumpFVec μ k j i x := by
  ext m; refine Fin.cases ?_ (fun m' : Fin j ↦ ?_) m
  · simp [min_eq_left hik]
  · simp [min_eq_left (by omega : k - j + 1 + m'.val ≤ k)]
/-- Auxiliary coefficients $\alpha_{k,i,\lambda}$ appearing in the derivative expansion of
$g_{k,\lambda}(r_0(x), \dots, r_k(x))$. -/
def jumpNormalPoissonAlpha (lam : ℝ) : (k : ℕ) → ℕ → (Fin (k + 1) → ℝ) → ℝ
  | 0, _, _ => 0 | 1, _, _ => 0
  | n + 2, i, v =>
      if i = 1 then -1
      else if 2 ≤ i ∧ i ≤ n + 1 then
        let μ := poissonMeasure lam.toNNReal
        TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1)) *
            jumpNormalPoissonAlpha lam (n + 1) (i - 1) (v ∘ Fin.succAbove 1) -
          TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0)) *
            jumpNormalPoissonAlpha lam (n + 1) (i - 1) (v ∘ Fin.succAbove 0)
      else 0
/-- Definitional unfolding of `jumpNormalPoissonAlpha`. -/
theorem jumpNormalPoissonAlpha_def (lam : ℝ) (k i : ℕ) (v : Fin (k + 1) → ℝ) :
    jumpNormalPoissonAlpha lam k i v = match k, v with
      | 0, _ => 0 | 1, _ => 0
      | n + 2, w =>
          if i = 1 then -1
          else if 2 ≤ i ∧ i ≤ n + 1 then
            let μ := poissonMeasure lam.toNNReal
            TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (w ∘ Fin.succAbove 1)) *
                jumpNormalPoissonAlpha lam (n + 1) (i - 1) (w ∘ Fin.succAbove 1) -
              TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (w ∘ Fin.succAbove 0)) *
                jumpNormalPoissonAlpha lam (n + 1) (i - 1) (w ∘ Fin.succAbove 0)
          else 0 := by cases k with | zero => rfl | succ k' => cases k' <;> rfl
@[simp, grind =] theorem jumpNormalPoissonAlpha_one_eval (lam : ℝ) (n : ℕ)
    (v : Fin (n + 3) → ℝ) : jumpNormalPoissonAlpha lam (n + 2) 1 v = -1 := by
  simp [jumpNormalPoissonAlpha]
private lemma jumpNormalPoissonAlpha_succ_succ (lam : ℝ) (n i : ℕ) (v : Fin (n + 3) → ℝ) :
    jumpNormalPoissonAlpha lam (n + 2) i v =
      if i = 1 then -1
      else if 2 ≤ i ∧ i ≤ n + 1 then
        let μ := poissonMeasure lam.toNNReal
        TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1)) *
            jumpNormalPoissonAlpha lam (n + 1) (i - 1) (v ∘ Fin.succAbove 1) -
          TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0)) *
            jumpNormalPoissonAlpha lam (n + 1) (i - 1) (v ∘ Fin.succAbove 0)
      else 0 := rfl
/-- Uniform bound $|\alpha_{k,i,\lambda}(v)| \le 2^{i-1}$ whenever all subvectors
$(v_i, v_{k-j+1}, \dots, v_k)$ lie in the admissible domain $\mathcal{D}_j$. -/
theorem abs_jumpNormalPoissonAlpha_le (lam : ℝ) :
    ∀ (k : ℕ) {i : ℕ}, 1 ≤ i → i ≤ k - 1 → ∀ (v : Fin (k + 1) → ℝ),
      (∀ j i', 2 ≤ j → j ≤ k → i' ≤ k - j →
        memJumpNormalDomain (poissonMeasure lam.toNNReal) j (jumpSubVec v j i')) →
      |jumpNormalPoissonAlpha lam k i v| ≤ (2 : ℝ) ^ (i - 1) := by
  intro k; induction k with
  | zero => intro i hi1 hik; omega
  | succ k ih =>
    intro i hi1 hik v hv; rcases k with _ | n; · omega
    rcases eq_or_lt_of_le hi1 with rfl | hi2; · simp
    have hdom : memJumpNormalDomain (poissonMeasure lam.toNNReal) (n + 2) v := by
      simpa using hv (n + 2) 0 (by omega) le_rfl (Nat.zero_le _)
    rw [memJumpNormalDomain_succ_succ] at hdom
    have hG1 : |TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
        (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 1))| ≤ 1 :=
      abs_pgf_le_one _ (abs_le.mpr ⟨by linarith [hdom.1.1], hdom.1.2⟩)
    have hG0 : |TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
        (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 0))| ≤ 1 :=
      abs_pgf_le_one _ (abs_le.mpr ⟨by linarith [hdom.2.1], hdom.2.2⟩)
    have ha1 := ih (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ n + 1 - 1)
      (v ∘ Fin.succAbove 1) fun j i' hj2 hjn hi' ↦ by
        rw [jumpSubVec_comp_succAbove_one v (by omega) hjn hi']
        refine hv j (if i' = 0 then 0 else i' + 1) hj2 (by omega) ?_; split_ifs <;> omega
    have ha0 := ih (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ n + 1 - 1)
      (v ∘ Fin.succAbove 0) fun j i' hj2 hjn hi' ↦ by
        rw [jumpSubVec_comp_succAbove_zero v hjn hi']
        exact hv j (i' + 1) hj2 (by omega) (by omega)
    rw [jumpNormalPoissonAlpha_succ_succ]; split_ifs with h1 h2
    · omega
    · have hbound : |TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
            (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 1)) *
            jumpNormalPoissonAlpha lam (n + 1) (i - 1) (v ∘ Fin.succAbove 1) -
          TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
            (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 0)) *
            jumpNormalPoissonAlpha lam (n + 1) (i - 1) (v ∘ Fin.succAbove 0)| ≤
          (2 : ℝ) ^ (i - 1 - 1) + (2 : ℝ) ^ (i - 1 - 1) := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
        exact add_le_add ((mul_le_mul hG1 ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
          ((mul_le_mul hG0 ha0 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      calc _ ≤ (2 : ℝ) ^ (i - 1 - 1) + (2 : ℝ) ^ (i - 1 - 1) := hbound
        _ = 2 * (2 : ℝ) ^ (i - 1 - 1) := (two_mul _).symm
        _ = (2 : ℝ) ^ (i - 1 - 1 + 1) := (pow_succ' _ _).symm
        _ = (2 : ℝ) ^ (i - 1) := by congr 1; omega
    · exfalso; exact h2 ⟨hi2, by omega⟩
/-- Coefficients $f_{k,i,\lambda}$ appearing in the derivative identity for
$g_{k,\lambda}(r_0(x), \dots, r_k(x))$. -/
def jumpNormalPoissonCoeff (lam : ℝ) (k i : ℕ) (v : Fin (k + 1) → ℝ) : ℝ :=
  let μ := poissonMeasure lam.toNNReal
  if i = 0 then
    ∏ t ∈ Finset.Icc 1 (k - 1), TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t 0))
  else
    (∏ t ∈ Finset.Icc 1 (k - i),
      TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t i))) *
      jumpNormalPoissonAlpha lam k i v
/-- Definitional unfolding of `jumpNormalPoissonCoeff`. -/
theorem jumpNormalPoissonCoeff_def (lam : ℝ) (k i : ℕ) (v : Fin (k + 1) → ℝ) :
    jumpNormalPoissonCoeff lam k i v =
      let μ := poissonMeasure lam.toNNReal
      if i = 0 then
        ∏ t ∈ Finset.Icc 1 (k - 1),
          TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t 0))
      else
        (∏ t ∈ Finset.Icc 1 (k - i),
          TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t i))) *
          jumpNormalPoissonAlpha lam k i v := rfl
@[simp, grind =] theorem jumpNormalPoissonCoeff_zero (lam : ℝ) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    jumpNormalPoissonCoeff lam k 0 v =
      ∏ t ∈ Finset.Icc 1 (k - 1),
        TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
          (jumpNormalComb (poissonMeasure lam.toNNReal) t (jumpSubVec v t 0)) := by
  simp [jumpNormalPoissonCoeff_def]
theorem jumpNormalPoissonCoeff_pos_index (lam : ℝ) (k : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (v : Fin (k + 1) → ℝ) :
    jumpNormalPoissonCoeff lam k i v =
      (∏ t ∈ Finset.Icc 1 (k - i),
        TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
          (jumpNormalComb (poissonMeasure lam.toNNReal) t (jumpSubVec v t i))) *
        jumpNormalPoissonAlpha lam k i v := by
  simp [jumpNormalPoissonCoeff_def, show i ≠ 0 from by omega]
private lemma hasDerivAt_pgf_poisson (lam y : ℝ) (hlam : 0 ≤ lam) :
    HasDerivAt (TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal))
      (lam * TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal) y) y := by
  have hfun : TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal) =
      fun z ↦ Real.exp (lam * (z - 1)) := by
    ext z; rw [TauCeti.Probability.pgf_poissonMeasure, Real.coe_toNNReal lam hlam]
  rw [hfun]; simpa [mul_comm] using ((((hasDerivAt_id y).sub_const 1).const_mul lam).exp)
private lemma jumpNormalPoissonCoeff_succ_zero (lam : ℝ) (n : ℕ) (v : Fin (n + 3) → ℝ) :
    TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
          (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 1)) *
        jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 1) =
      jumpNormalPoissonCoeff lam (n + 2) 0 v := by
  let μ := poissonMeasure lam.toNNReal
  rw [jumpNormalPoissonCoeff_zero, jumpNormalPoissonCoeff_zero, Nat.add_sub_cancel,
    show n + 2 - 1 = n + 1 from rfl]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  have hsub : jumpSubVec v (n + 1) 0 = v ∘ Fin.succAbove 1 := by
    ext m; refine Fin.cases ?_ (fun m' : Fin (n + 1) ↦ ?_) m
    · simp [Fin.succAbove_of_castSucc_lt (1 : Fin (n + 3)) 0 (by simp)]
    · simp only [jumpSubVec_succ, Function.comp_apply, Fin.succAbove_of_le_castSucc
        (1 : Fin (n + 3)) m'.succ (by change (1 : ℕ) ≤ m'.val + 1; omega)]
      congr 1; ext; simp; omega
  rw [hsub]; congr 1; refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htm := Finset.mem_Icc.mp ht
  rw [jumpSubVec_comp_succAbove_one v htm.1 (by omega) (Nat.zero_le _)]; simp
private lemma jumpNormalPoissonCoeff_succ_one (lam : ℝ) (n : ℕ) (v : Fin (n + 3) → ℝ) :
    -(TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
          (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 0)) *
        jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 0)) =
      jumpNormalPoissonCoeff lam (n + 2) 1 v := by
  let μ := poissonMeasure lam.toNNReal
  rw [jumpNormalPoissonCoeff_zero, jumpNormalPoissonCoeff_pos_index lam (n + 2) le_rfl,
    Nat.add_sub_cancel, jumpNormalPoissonAlpha_one_eval, mul_neg_one]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [show n + 2 - 1 = n + 1 from rfl, hIcc, Finset.prod_insert (by simp)]
  have hsub : jumpSubVec v (n + 1) 1 = v ∘ Fin.succAbove 0 := by
    ext m; refine Fin.cases (by simp [Fin.succAbove_zero]) (fun m' : Fin (n + 1) ↦ ?_) m
    simp only [jumpSubVec_succ, Function.comp_apply, Fin.succAbove_zero]
    congr 1; ext; simp; omega
  rw [hsub]; congr 2; refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htm := Finset.mem_Icc.mp ht
  rw [jumpSubVec_comp_succAbove_zero v (by omega) (Nat.zero_le _), zero_add]
private lemma jumpNormalPoissonCoeff_succ_mid (lam : ℝ) (n : ℕ) (v : Fin (n + 3) → ℝ)
    (r' : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n,
        (TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
              (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 1)) *
            jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 1) -
          TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
              (jumpNormalComb (poissonMeasure lam.toNNReal) (n + 1) (v ∘ Fin.succAbove 0)) *
            jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 0)) *
          (r' (i + 1) - r' (n + 2)) =
      ∑ j ∈ Finset.Icc 2 (n + 1),
        jumpNormalPoissonCoeff lam (n + 2) j v * (r' j - r' (n + 2)) := by
  let μ := poissonMeasure lam.toNNReal
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun i hi ↦ ?_
  have him := Finset.mem_Icc.mp hi
  rw [jumpNormalPoissonCoeff_pos_index lam (n + 1) him.1,
    jumpNormalPoissonCoeff_pos_index lam (n + 1) him.1,
    jumpNormalPoissonCoeff_pos_index lam (n + 2) (by omega : 1 ≤ i + 1)]
  have hprodL : ∏ t ∈ Finset.Icc 1 (n + 1 - i),
        TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec (v ∘ Fin.succAbove 1) t i)) =
      ∏ t ∈ Finset.Icc 1 (n + 2 - (i + 1)),
        TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t (i + 1))) := by
    rw [show n + 2 - (i + 1) = n + 1 - i from by omega]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have htm := Finset.mem_Icc.mp ht
    rw [jumpSubVec_comp_succAbove_one v htm.1 (by omega) (by omega),
      ite_eq_right (by omega : i ≠ 0)]
  have hprodR : ∏ t ∈ Finset.Icc 1 (n + 1 - i),
        TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec (v ∘ Fin.succAbove 0) t i)) =
      ∏ t ∈ Finset.Icc 1 (n + 2 - (i + 1)),
        TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t (i + 1))) := by
    rw [show n + 2 - (i + 1) = n + 1 - i from by omega]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have htm := Finset.mem_Icc.mp ht
    rw [jumpSubVec_comp_succAbove_zero v (by omega) (by omega)]
  rw [hprodL, hprodR, jumpNormalPoissonAlpha_succ_succ]; split_ifs with h1 h2
  · omega
  · simp only [Nat.add_sub_cancel]; ring
  · exfalso; exact h2 ⟨by omega, by omega⟩
/-- Derivative identity (`HasDerivAt`) for $t \mapsto g_{k,\lambda}(r_0(t), \dots, r_k(t))$ when
$k \ge 1$ and $\lambda \ge 0$. -/
theorem hasDerivAt_jumpNormalComb_poisson :
    ∀ (k : ℕ), 1 ≤ k → ∀ {lam : ℝ}, 0 ≤ lam →
      ∀ (r : ℕ → ℝ → ℝ) (r' : ℕ → ℝ) (x : ℝ),
        (∀ m ≤ k, HasDerivAt (r m) (r' m) x) →
        HasDerivAt
          (fun t ↦ jumpNormalComb (poissonMeasure lam.toNNReal) k (fun m : Fin (k + 1) ↦ r m t))
          (lam ^ (k - 1) * ∑ i ∈ Finset.range k,
            jumpNormalPoissonCoeff lam k i (fun m : Fin (k + 1) ↦ r m x) * (r' i - r' k))
          x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro lam _ r r' x hr
    have hfun : (fun t ↦ jumpNormalComb (poissonMeasure lam.toNNReal) 1
        (fun m : Fin 2 ↦ r m t)) = fun t ↦ r 0 t - r 1 t := by ext t; simp [jumpNormalComb_one]
    rw [hfun, Nat.sub_self, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton,
      jumpNormalPoissonCoeff_zero, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.prod_empty, one_mul]
    exact (hr 0 (by omega)).sub (hr 1 le_rfl)
  | succ k hk1 ih =>
    intro lam hlam r r' x hr; let μ := poissonMeasure lam.toNNReal
    let rL : ℕ → ℝ → ℝ := fun m t ↦ if m = 0 then r 0 t else r (m + 1) t
    let rL' : ℕ → ℝ := fun m ↦ if m = 0 then r' 0 else r' (m + 1)
    let rR : ℕ → ℝ → ℝ := fun m t ↦ r (m + 1) t; let rR' : ℕ → ℝ := fun m ↦ r' (m + 1)
    have ihL := ih hlam rL rL' x fun m hm ↦ by
      cases m with | zero => exact hr 0 (by omega) | succ m' => exact hr (m' + 2) (by omega)
    have ihR := ih hlam rR rR' x fun m hm ↦ hr (m + 1) (by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    let v : Fin (n + 3) → ℝ := fun m ↦ r m x
    have hvL_fun : ∀ t, (fun m : Fin (n + 3) ↦ r m t) ∘ Fin.succAbove 1 =
        fun m : Fin (n + 2) ↦ rL m t := fun t ↦ by
      ext m; refine Fin.cases ?_ (fun m' : Fin (n + 1) ↦ ?_) m
      · simp [rL, Fin.succAbove_of_castSucc_lt (1 : Fin (n + 3)) 0 (by simp)]
      · simp [rL, Fin.succAbove_of_le_castSucc (1 : Fin (n + 3)) m'.succ
          (by change (1 : ℕ) ≤ m'.val + 1; omega)]
    have hvR_fun : ∀ t, (fun m : Fin (n + 3) ↦ r m t) ∘ Fin.succAbove 0 =
        fun m : Fin (n + 2) ↦ rR m t := fun t ↦ by ext m; simp [rR, Fin.succAbove_zero]
    have hfun : (fun t ↦ jumpNormalComb μ (n + 2) (fun m : Fin (n + 3) ↦ r m t)) =
        fun t ↦ TauCeti.Probability.pgf id μ
            (jumpNormalComb μ (n + 1) (fun m : Fin (n + 2) ↦ rL m t)) -
          TauCeti.Probability.pgf id μ
            (jumpNormalComb μ (n + 1) (fun m : Fin (n + 2) ↦ rR m t)) := by
      ext t; rw [jumpNormalComb_succ_succ, hvL_fun t, hvR_fun t]
    rw [hfun]
    refine (((hasDerivAt_pgf_poisson lam _ hlam).comp x ihL).sub
      ((hasDerivAt_pgf_poisson lam _ hlam).comp x ihR)).congr_deriv ?_
    set gL := TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1))
    set gR := TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0))
    have hL_eq : TauCeti.Probability.pgf id μ
        (jumpNormalComb μ (n + 1) (fun m : Fin (n + 2) ↦ rL m x)) = gL := by
      simp [gL, ← hvL_fun x, v]
    have hR_eq : TauCeti.Probability.pgf id μ
        (jumpNormalComb μ (n + 1) (fun m : Fin (n + 2) ↦ rR m x)) = gR := by
      simp [gR, ← hvR_fun x, v]
    have hsplitL : ∑ i ∈ Finset.range (n + 1),
          jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 1) * (rL' i - rL' (n + 1)) =
        jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 1) * (r' 0 - r' (n + 2)) +
          ∑ i ∈ Finset.Icc 1 n, jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 1) *
            (r' (i + 1) - r' (n + 2)) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp only [rL', ite_eq_left rfl, ite_eq_right (by omega : n + 1 ≠ 0),
        show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from rfl]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)]
    have hsplitR : ∑ i ∈ Finset.range (n + 1),
          jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 0) * (rR' i - rR' (n + 1)) =
        jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 0) * (r' 1 - r' (n + 2)) +
          ∑ i ∈ Finset.Icc 1 n, jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 0) *
            (r' (i + 1) - r' (n + 2)) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp only [rR', zero_add, show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from rfl]
    have hsplit_target : ∑ i ∈ Finset.range (n + 2),
          jumpNormalPoissonCoeff lam (n + 2) i v * (r' i - r' (n + 2)) =
        jumpNormalPoissonCoeff lam (n + 2) 0 v * (r' 0 - r' (n + 2)) +
          jumpNormalPoissonCoeff lam (n + 2) 1 v * (r' 1 - r' (n + 2)) +
          ∑ i ∈ Finset.Icc 2 (n + 1),
            jumpNormalPoissonCoeff lam (n + 2) i v * (r' i - r' (n + 2)) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 2),
        show Finset.Ico 2 (n + 2) = Finset.Icc 2 (n + 1) from rfl]; ring
    simp only [Nat.add_sub_cancel]
    rw [hL_eq, hR_eq, ← hvL_fun x, ← hvR_fun x, hsplitL, hsplitR, hsplit_target]
    calc lam * gL * (lam ^ n * _) - lam * gR * (lam ^ n * _)
        = lam ^ (n + 1) * (gL * jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 1) *
              (r' 0 - r' (n + 2)) -
            gR * jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 0) *
              (r' 1 - r' (n + 2)) +
            ∑ i ∈ Finset.Icc 1 n,
              (gL * jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 1) -
                gR * jumpNormalPoissonCoeff lam (n + 1) i (v ∘ Fin.succAbove 0)) *
                (r' (i + 1) - r' (n + 2))) := by
          simp only [mul_add, mul_sub, Finset.mul_sum, pow_succ']
          rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = lam ^ (n + 1) * _ := by
          rw [jumpNormalPoissonCoeff_succ_zero, sub_eq_add_neg,
            ← neg_mul (gR * jumpNormalPoissonCoeff lam (n + 1) 0 (v ∘ Fin.succAbove 0)),
            jumpNormalPoissonCoeff_succ_one, jumpNormalPoissonCoeff_succ_mid]
/-- Derivative formula for $t \mapsto g_{k,\lambda}(r_0(t), \dots, r_k(t))$ when $k \ge 1$ and
$\lambda \ge 0$. -/
theorem deriv_jumpNormalComb_poisson {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (r : ℕ → ℝ → ℝ) {x : ℝ} (hr : ∀ m ≤ k, DifferentiableAt ℝ (r m) x) :
    deriv (fun t ↦ jumpNormalComb (poissonMeasure lam.toNNReal) k
        (fun m : Fin (k + 1) ↦ r m t)) x =
      lam ^ (k - 1) * ∑ i ∈ Finset.range k,
        jumpNormalPoissonCoeff lam k i (fun m : Fin (k + 1) ↦ r m x) *
          (deriv (r i) x - deriv (r k) x) :=
  (hasDerivAt_jumpNormalComb_poisson k hk hlam r (fun m ↦ deriv (r m) x) x
    fun m hm ↦ (hr m hm).hasDerivAt).deriv
/-- General slope upper bound $H_k'(\nl_k) \le 1$ at the least positive fixed point $\nl_k$
for any offspring distribution $\mu$ with $0 < \mu(\{0\}) < 1$ and $k \ge 1$. -/
theorem deriv_jumpNormalMap_nl_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k) :
    deriv (jumpNormalMap μ k) (nl μ k) ≤ 1 := by
  have hnl_pos : 0 < nl μ k := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt hk)
  have hnl_le := nl_le_jumpFixedPt μ hμ0 hμ0_lt hk
  have hck_lt := jumpFixedPt_strictAnti μ hμ0 hμ0_lt (by omega : k - 1 < k)
  have hcont : ContinuousOn (jumpNormalMap μ k) (Icc 0 (nl μ k)) :=
    (continuousOn_jumpNormalMap μ hμ0 hμ0_lt hk).mono
      (Icc_subset_Icc_right (hnl_le.trans hck_lt.le))
  have h0 : 0 < jumpNormalMap μ k 0 := by rw [jumpNormalMap_zero_arg]; exact hμ0
  have hmin : ∀ y ∈ Ioo 0 (nl μ k), jumpNormalMap μ k y ≠ y := by
    intro y hy heq
    have hy_mem : y ∈ Ioc 0 (jumpFixedPt μ (k - 1)) :=
      ⟨hy.1, hy.2.le.trans (hnl_le.trans hck_lt.le)⟩
    linarith [(nl_isLeast_fixedPt μ hμ0 hμ0_lt hk).2 ⟨hy_mem, heq⟩, hy.2]
  have hdiff : DifferentiableAt ℝ (jumpNormalMap μ k) (nl μ k) :=
    (differentiableOn_jumpNormalMap μ hμ0 hμ0_lt hk).differentiableAt
      (mem_of_superset (Ioo_mem_nhds hnl_pos (hnl_le.trans_lt hck_lt)) Ioo_subset_Ioc_self)
  exact deriv_le_one_of_min_fixedPt hcont hnl_pos h0 (nl_eq_jumpNormalMap μ hμ0 hμ0_lt hk) hmin
    hdiff
private lemma coeff_at_cPoisson_zero {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    jumpNormalPoissonCoeff lam k 0
        (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) =
      ∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam) := by
  rw [jumpNormalPoissonCoeff_zero]; refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htm := Finset.mem_Icc.mp ht
  have hsub : jumpSubVec (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) t 0 =
      jumpFVec (poissonMeasure lam.toNNReal) k t 0 (cPoisson k lam) := by
    simpa [extPoissonF_eq_jumpF hlam.le] using
      jumpSubVec_jumpF (μ := poissonMeasure lam.toNNReal) (by omega : t ≤ k) (Nat.zero_le k)
        (cPoisson k lam)
  rw [hsub, cPoisson_def,
    jumpNormalComb_jumpFVec_jumpFixedPt _ (poissonMeasure_real_singleton_zero_pos lam)
      (poissonMeasure_real_singleton_zero_lt_one hlam) hk htm.1 (by omega) 0
      (Nat.zero_le _), ← jumpF_succ, show t + 0 - 1 + 1 = t from by omega, ← cPoisson_def,
    ← extPoissonF_eq_jumpF hlam.le]
private lemma abs_coeff_at_cPoisson_le {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    {lam : ℝ} (hlam : 0 < lam) :
    |jumpNormalPoissonCoeff lam k i
        (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam))| ≤
      (2 : ℝ) ^ (i - 1) * cPoisson k lam := by
  let μ := poissonMeasure lam.toNNReal
  let v : Fin (k + 1) → ℝ := fun m ↦ extPoissonF lam m (cPoisson k lam)
  have hv_eq : v = fun m : Fin (k + 1) ↦ jumpF μ m (cPoisson k lam) := by
    ext m; exact extPoissonF_eq_jumpF hlam.le m (cPoisson k lam)
  have hμ0 := poissonMeasure_real_singleton_zero_pos lam
  have hμ0_lt := poissonMeasure_real_singleton_zero_lt_one hlam
  have hc_mem : cPoisson k lam ∈ Icc 0 (jumpFixedPt μ (k - 1)) := ⟨(cPoisson_pos hlam k).le, by
    change cPoisson k lam ≤ cPoisson (k - 1) lam; exact (cPoisson_lt_sub hlam hk).le⟩
  have halpha : |jumpNormalPoissonAlpha lam k i v| ≤ (2 : ℝ) ^ (i - 1) := by
    refine abs_jumpNormalPoissonAlpha_le lam k hi1 hik v fun j i' hj2 hjk hi' ↦ ?_
    rw [hv_eq, jumpSubVec_jumpF hjk (by omega : i' ≤ k)]
    exact jumpFVec_mem_jumpNormalDomain μ hμ0 hμ0_lt hk (by omega) hjk hi' hc_mem
  have hprod_eval : ∀ t ∈ Finset.Icc 1 (k - i),
      TauCeti.Probability.pgf id μ (jumpNormalComb μ t (jumpSubVec v t i)) =
        extPoissonF lam (t + i) (cPoisson k lam) := fun t ht ↦ by
    have htm := Finset.mem_Icc.mp ht
    rw [hv_eq, jumpSubVec_jumpF (by omega : t ≤ k) (by omega : i ≤ k), cPoisson_def,
      jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt hk htm.1 (by omega) i
        (by omega), ← jumpF_succ, show t + i - 1 + 1 = t + i from by omega, ← cPoisson_def,
      ← extPoissonF_eq_jumpF hlam.le]
  rw [jumpNormalPoissonCoeff_pos_index lam k hi1, Finset.prod_congr rfl hprod_eval]
  have hIcc : Finset.Icc 1 (k - i) = insert (k - i) (Finset.Icc 1 (k - i - 1)) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert (by simp; omega), show k - i + i = k from by omega,
    extPoissonF_cPoisson_eq hlam k, abs_mul, abs_mul, abs_of_pos (cPoisson_pos hlam k),
    abs_of_nonneg (Finset.prod_nonneg fun t _ ↦
      (extPoissonF_pos lam (t + i) (cPoisson k lam)).le)]
  have hprod_le : ∏ t ∈ Finset.Icc 1 (k - i - 1),
      extPoissonF lam (t + i) (cPoisson k lam) ≤ 1 :=
    Finset.prod_le_one₀ (fun t _ ↦ (extPoissonF_pos lam (t + i) (cPoisson k lam)).le)
      fun t _ ↦ extPoissonF_le_one hlam.le (t + i) (cPoisson_pos hlam k).le
  calc cPoisson k lam *
        (∏ t ∈ Finset.Icc 1 (k - i - 1), extPoissonF lam (t + i) (cPoisson k lam)) *
        |jumpNormalPoissonAlpha lam k i v|
      ≤ cPoisson k lam * 1 * (2 : ℝ) ^ (i - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (cPoisson_pos hlam k).le) halpha
          (abs_nonneg _) (mul_nonneg (cPoisson_pos hlam k).le zero_le_one)
    _ = (2 : ℝ) ^ (i - 1) * cPoisson k lam := by ring
private lemma abs_deriv_extPoissonF_le {lam : ℝ} (hlam : 1 ≤ lam) {i : ℕ} (hi : 1 ≤ i)
    {x : ℝ} (hx : 0 ≤ x) :
    |deriv (extPoissonF lam i) x| ≤ (i : ℝ) * lam ^ i * extPoissonF lam i x := by
  rw [deriv_extPoissonF_eq lam hi x]
  have hpos := extPoissonF_pos lam i x
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 (i - 1),
      lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg (by linarith) _)
      (Finset.prod_nonneg fun j _ ↦ (extPoissonF_pos lam j x).le)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < lam),
    abs_of_pos (by linarith), abs_of_pos hpos]
  have hterm_le : ∀ t ∈ Finset.Icc 1 (i - 1),
      lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x ≤ lam ^ (i - 1) := by
    intro t ht; have htm := Finset.mem_Icc.mp ht
    have hprod_le : ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ (extPoissonF_pos lam j x).le)
        fun j _ ↦ extPoissonF_le_one (by linarith) j hx
    have hpow_le : lam ^ (i - t) ≤ lam ^ (i - 1) := pow_le_pow_right₀ hlam (by omega)
    nlinarith [pow_nonneg (by linarith : 0 ≤ lam) (i - t)]
  have hsum_le : ∑ t ∈ Finset.Icc 1 (i - 1),
        lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x + 1 ≤
      (i : ℝ) * lam ^ (i - 1) := by
    have hle1 := (Finset.sum_le_sum hterm_le).trans_eq (by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show i - 1 + 1 - 1 = i - 1 from by omega])
    have h1_le : (1 : ℝ) ≤ lam ^ (i - 1) := one_le_pow₀ hlam
    have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by rw [Nat.cast_sub hi, Nat.cast_one]; ring
    linarith [show ((i - 1 : ℕ) : ℝ) * lam ^ (i - 1) + lam ^ (i - 1) = (i : ℝ) * lam ^ (i - 1)
      from by rw [← hcast]; ring]
  calc lam * (∑ t ∈ Finset.Icc 1 (i - 1),
          lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x + 1) *
        extPoissonF lam i x
      ≤ lam * ((i : ℝ) * lam ^ (i - 1)) * extPoissonF lam i x := by gcongr
    _ = (i : ℝ) * (lam * lam ^ (i - 1)) * extPoissonF lam i x := by ring
    _ = (i : ℝ) * lam ^ i * extPoissonF lam i x := by rw [← pow_succ', Nat.sub_add_cancel hi]
private lemma deriv_jumpNormalMap_cPoisson_eq {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    deriv (jumpNormalMap (poissonMeasure lam.toNNReal) k) (cPoisson k lam) =
      lam ^ k * cPoisson k lam * ∑ i ∈ Finset.range k,
        jumpNormalPoissonCoeff lam k i
            (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) *
          (deriv (extPoissonF lam i) (cPoisson k lam) -
            deriv (extPoissonF lam k) (cPoisson k lam)) := by
  let μ := poissonMeasure lam.toNNReal; let c := cPoisson k lam
  have hfun : jumpNormalMap μ k = fun t ↦ TauCeti.Probability.pgf id μ
      (jumpNormalComb μ k (fun m : Fin (k + 1) ↦ extPoissonF lam m t)) := by
    ext t; rw [jumpNormalMap_def]; congr 2; ext m; exact (extPoissonF_eq_jumpF hlam.le m t).symm
  have hg := hasDerivAt_jumpNormalComb_poisson k hk hlam.le (extPoissonF lam)
    (fun m ↦ deriv (extPoissonF lam m) c) c
    fun m _ ↦ (differentiable_extPoissonF_arg lam m c).hasDerivAt
  have hG := hasDerivAt_pgf_poisson lam
    (jumpNormalComb μ k (fun m : Fin (k + 1) ↦ extPoissonF lam m c)) hlam.le
  have hHc : TauCeti.Probability.pgf id μ
      (jumpNormalComb μ k (fun m : Fin (k + 1) ↦ extPoissonF lam m c)) = c := by
    have hfix := jumpNormalMap_jumpFixedPt_eq μ (poissonMeasure_real_singleton_zero_pos lam)
      (poissonMeasure_real_singleton_zero_lt_one hlam) hk
    rw [← cPoisson_def] at hfix; exact (congrFun hfun.symm c).trans hfix
  have hcomp := (hG.comp c hg).deriv; dsimp only [Function.comp_def] at hcomp
  have hk_pow : lam ^ k = lam * lam ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hfun, hcomp, hHc, hk_pow]; ring
private lemma mainTerm_cPoisson_lb {k : ℕ} (hk2 : 2 ≤ k) {lam : ℝ} (hlam : 1 ≤ lam) :
    (∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam)) ^ 2 ≤
      lam ^ k * cPoisson k lam *
        (jumpNormalPoissonCoeff lam k 0
            (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) *
          (deriv (extPoissonF lam 0) (cPoisson k lam) -
            deriv (extPoissonF lam k) (cPoisson k lam))) /
        (lam ^ (2 * k) * cPoisson k lam ^ 2) := by
  have hk : 1 ≤ k := by omega
  have hlam_pos : 0 < lam := by linarith
  have hc := cPoisson_pos hlam_pos k
  have hd0 : deriv (extPoissonF lam 0) (cPoisson k lam) = 0 := by
    change deriv (fun _ : ℝ ↦ (1 : ℝ)) _ = 0; simp
  rw [coeff_at_cPoisson_zero hk hlam_pos, hd0, zero_sub,
    deriv_extPoissonF_eq lam hk (cPoisson k lam), extPoissonF_cPoisson_eq hlam_pos k]
  have hIcc : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum_ge : lam ^ (k - 1) *
        (∏ j ∈ Finset.Icc 1 (k - 1), extPoissonF lam j (cPoisson k lam)) ≤
      ∑ t ∈ Finset.Icc 1 (k - 1),
        lam ^ (k - t) * ∏ j ∈ Finset.Icc t (k - 1), extPoissonF lam j (cPoisson k lam) + 1 := by
    nth_rw 2 [hIcc]; rw [Finset.sum_insert (by simp)]
    have hnn : 0 ≤ ∑ t ∈ Finset.Icc 2 (k - 1),
        lam ^ (k - t) * ∏ j ∈ Finset.Icc t (k - 1), extPoissonF lam j (cPoisson k lam) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hlam_pos.le _)
        (Finset.prod_nonneg fun j _ ↦ (extPoissonF_pos lam j _).le)
    linarith
  have hk_pow : lam ^ k = lam * lam ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hF_lb : lam ^ k * cPoisson k lam *
        (∏ j ∈ Finset.Icc 1 (k - 1), extPoissonF lam j (cPoisson k lam)) ≤
      -(-lam * (∑ t ∈ Finset.Icc 1 (k - 1),
          lam ^ (k - t) * ∏ j ∈ Finset.Icc t (k - 1),
            extPoissonF lam j (cPoisson k lam) + 1) * cPoisson k lam) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hlam_pos.le hc.le)
    rw [hk_pow]; linarith
  have hprod_nn : 0 ≤ ∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam) :=
    Finset.prod_nonneg fun t _ ↦ (extPoissonF_pos lam t _).le
  rw [le_div_iff₀ (by positivity)]
  calc (∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam)) ^ 2 *
        (lam ^ (2 * k) * cPoisson k lam ^ 2)
      = lam ^ k * cPoisson k lam *
          ((∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam)) *
            (lam ^ k * cPoisson k lam *
              ∏ j ∈ Finset.Icc 1 (k - 1), extPoissonF lam j (cPoisson k lam))) := by
        rw [two_mul, pow_add]; ring
    _ ≤ _ := by gcongr
private lemma errSum_cPoisson_ub {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 1 ≤ lam) :
    |∑ i ∈ Finset.Icc 1 (k - 1),
        jumpNormalPoissonCoeff lam k i
            (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) *
          (deriv (extPoissonF lam i) (cPoisson k lam) -
            deriv (extPoissonF lam k) (cPoisson k lam))| *
      (lam ^ k * cPoisson k lam) / (lam ^ (2 * k) * cPoisson k lam ^ 2) ≤
      ((∑ i ∈ Finset.Icc 1 (k - 1), (2 : ℝ) ^ (i - 1)) * (k : ℝ)) *
        (lam⁻¹ + cPoisson k lam) := by
  have hlam_pos : 0 < lam := by linarith
  have hc := cPoisson_pos hlam_pos k
  have hsum_ub : |∑ i ∈ Finset.Icc 1 (k - 1),
        jumpNormalPoissonCoeff lam k i
            (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) *
          (deriv (extPoissonF lam i) (cPoisson k lam) -
            deriv (extPoissonF lam k) (cPoisson k lam))| ≤
      ((∑ i ∈ Finset.Icc 1 (k - 1), (2 : ℝ) ^ (i - 1)) * (k : ℝ)) * cPoisson k lam *
        (lam ^ (k - 1) + lam ^ k * cPoisson k lam) := by
    calc _ ≤ ∑ i ∈ Finset.Icc 1 (k - 1),
            |jumpNormalPoissonCoeff lam k i
                (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam))| *
              (|deriv (extPoissonF lam i) (cPoisson k lam)| +
                |deriv (extPoissonF lam k) (cPoisson k lam)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ ∑ i ∈ Finset.Icc 1 (k - 1), ((2 : ℝ) ^ (i - 1) * cPoisson k lam) *
              ((k : ℝ) * lam ^ (k - 1) + (k : ℝ) * lam ^ k * cPoisson k lam) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_; have him := Finset.mem_Icc.mp hi
          have hc_i := abs_coeff_at_cPoisson_le hk him.1 him.2 hlam_pos
          have hdi : |deriv (extPoissonF lam i) (cPoisson k lam)| ≤ (k : ℝ) * lam ^ (k - 1) := by
            have h1 := abs_deriv_extPoissonF_le hlam him.1 hc.le
            have hF1 := extPoissonF_le_one hlam_pos.le i hc.le
            have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : i ≤ k)
            have hpow_le : lam ^ i ≤ lam ^ (k - 1) := pow_le_pow_right₀ hlam him.2
            exact h1.trans (mul_le_of_le_one_right (by positivity) hF1 |>.trans (by gcongr))
          have hdk : |deriv (extPoissonF lam k) (cPoisson k lam)| ≤
              (k : ℝ) * lam ^ k * cPoisson k lam := by
            simpa [extPoissonF_cPoisson_eq hlam_pos k] using abs_deriv_extPoissonF_le hlam hk hc.le
          exact mul_le_mul hc_i (add_le_add hdi hdk) (by positivity)
            (mul_nonneg (by positivity) hc.le)
      _ = _ := by simp only [Finset.sum_mul]; ring_nf
  have hstep := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsum_ub (by positivity : 0 ≤ lam ^ k * cPoisson k lam))
    (by positivity : 0 ≤ lam ^ (2 * k) * cPoisson k lam ^ 2)
  have hk_pow : lam ^ k = lam * lam ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  refine hstep.trans_eq ?_; rw [two_mul, pow_add, sq (cPoisson k lam)]
  field_simp [hlam_pos.ne', hc.ne']; rw [hk_pow]; field_simp [hlam_pos.ne']
/-- Divergence of the slope $\lim_{\lambda \to \infty} H'_{k,\lambda}(c_{k,\lambda}) = \infty$
for every $k \ge 1$. -/
theorem tendsto_deriv_jumpNormalMap_cPoisson {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun lam ↦ deriv (jumpNormalMap (poissonMeasure lam.toNNReal) k) (cPoisson k lam))
      atTop atTop := by
  have hratio_lb : ∀ᶠ lam : ℝ in atTop,
      (1 / 2 : ℝ) ≤ deriv (jumpNormalMap (poissonMeasure lam.toNNReal) k) (cPoisson k lam) /
        (lam ^ (2 * k) * cPoisson k lam ^ 2) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have h1 := deriv_jumpNormalMap_cPoisson_eq le_rfl hlam
      rw [Finset.range_one, Finset.sum_singleton, coeff_at_cPoisson_zero le_rfl hlam,
        Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, one_mul,
        show deriv (extPoissonF lam 0) (cPoisson 1 lam) = 0 from by
          change deriv (fun _ : ℝ ↦ (1 : ℝ)) _ = 0; simp,
        zero_sub, deriv_extPoissonF_eq lam le_rfl (cPoisson 1 lam), Nat.sub_self,
        Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_add, mul_one,
        extPoissonF_cPoisson_eq hlam 1] at h1
      have hc := cPoisson_pos hlam 1; rw [h1]
      have heq : lam ^ 1 * cPoisson 1 lam * -(-lam * cPoisson 1 lam) /
          (lam ^ (2 * 1) * cPoisson 1 lam ^ 2) = 1 := by field_simp [hlam.ne', hc.ne']
      linarith
    · let C : ℝ := (∑ i ∈ Finset.Icc 1 (k - 1), (2 : ℝ) ^ (i - 1)) * (k : ℝ)
      have hprod_tend : Tendsto (fun lam : ℝ ↦
          (∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam)) ^ 2)
          atTop (𝓝 1) := by
        simpa using (tendsto_finsetProd (Finset.Icc 1 (k - 1)) fun t ht ↦
          tendsto_extPoissonF_cPoisson hk (by have := (Finset.mem_Icc.mp ht).2; omega)).pow 2
      have hlb_tend : Tendsto (fun lam : ℝ ↦
          (∏ t ∈ Finset.Icc 1 (k - 1), extPoissonF lam t (cPoisson k lam)) ^ 2 -
            C * (lam⁻¹ + cPoisson k lam)) atTop (𝓝 1) := by
        simpa using hprod_tend.sub
          ((tendsto_inv_atTop_zero.add (tendsto_cPoisson_zero hk)).const_mul C)
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        hlb_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with lam hlam hlb
      have hlam_pos : 0 < lam := by linarith
      have hc := cPoisson_pos hlam_pos k
      rw [deriv_jumpNormalMap_cPoisson_eq hk hlam_pos, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot hk,
        show Finset.Ico 1 k = Finset.Icc 1 (k - 1) from by ext t; simp; omega, mul_add, add_div]
      have hmain := mainTerm_cPoisson_lb hk2 hlam
      have herr := errSum_cPoisson_ub hk hlam
      set E := ∑ i ∈ Finset.Icc 1 (k - 1),
          jumpNormalPoissonCoeff lam k i
              (fun m : Fin (k + 1) ↦ extPoissonF lam m (cPoisson k lam)) *
            (deriv (extPoissonF lam i) (cPoisson k lam) -
              deriv (extPoissonF lam k) (cPoisson k lam))
      have hmul : -(|E| * (lam ^ k * cPoisson k lam)) ≤ lam ^ k * cPoisson k lam * E := by
        nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs E)
          (by positivity : 0 ≤ lam ^ k * cPoisson k lam)]
      have hdiv := div_le_div_of_nonneg_right hmul
        (by positivity : 0 ≤ lam ^ (2 * k) * cPoisson k lam ^ 2)
      rw [neg_div] at hdiv; linarith
  have hsq_atTop :
      Tendsto (fun lam : ℝ ↦ (1 / 2 : ℝ) * (lam ^ (2 * k) * cPoisson k lam ^ 2)) atTop atTop := by
    have hpow2 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_pow_mul_cPoisson_atTop hk)
    simpa [mul_pow, ← pow_mul, mul_comm 2 k] using
      hpow2.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono' atTop ?_ hsq_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ), hratio_lb] with lam hlam hrat
  have hc := cPoisson_pos hlam k
  have hmul := mul_le_mul_of_nonneg_right hrat
    (by positivity : 0 ≤ lam ^ (2 * k) * cPoisson k lam ^ 2)
  rwa [div_mul_cancel₀ _ (by positivity)] at hmul
/-- Eventually $\nd_{k,\lambda} > 0$ for large $\lambda$ and every $k \ge 1$. -/
theorem nd_poisson_eventually_pos (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ lam : ℝ in atTop, 0 < nd (poissonMeasure lam.toNNReal) k := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_deriv_jumpNormalMap_cPoisson hk).eventually (eventually_gt_atTop 1)]
    with lam hlam hgt
  have hμ0 := poissonMeasure_real_singleton_zero_pos lam
  have hμ0_lt := poissonMeasure_real_singleton_zero_lt_one hlam
  have hnl_le1 := deriv_jumpNormalMap_nl_le_one (poissonMeasure lam.toNNReal) hμ0 hμ0_lt hk
  have hnl_le := nl_le_jumpFixedPt (poissonMeasure lam.toNNReal) hμ0 hμ0_lt hk
  have hne : nl (poissonMeasure lam.toNNReal) k ≠ cPoisson k lam := by
    intro heq; rw [heq] at hnl_le1; linarith
  exact (nd_pos_iff_nl_lt_jumpFixedPt (poissonMeasure lam.toNNReal) hμ0 hμ0_lt hk).mpr
    (lt_of_le_of_ne hnl_le hne)
/-- Decay $\lim_{\lambda \to \infty} \lambda^{k-1} \nl_{k,\lambda} = 0$ for every $k \ge 1$. -/
theorem tendsto_pow_mul_nl_poisson_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun lam : ℝ ↦ lam ^ (k - 1) * nl (poissonMeasure lam.toNNReal) k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_cPoisson_zero hk (by omega : k - 1 < k)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (pow_nonneg hlam.le _) (by rw [nl_def]; exact measureReal_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_le_mul_of_nonneg_left
      (nl_le_jumpFixedPt _ (poissonMeasure_real_singleton_zero_pos lam)
        (poissonMeasure_real_singleton_zero_lt_one hlam) hk) (pow_nonneg hlam.le _)
/-- Combined Poisson asymptotic phase-transition theorem: for any $k \ge 1$,
$\nd_{k,\lambda} > 0$ for sufficiently large $\lambda$, and
$\lim_{\lambda \to \infty} \lambda^{k-1} \nl_{k,\lambda} = 0$. -/
theorem normal_draw_probab_limit_poisson (k : ℕ) (hk : 1 ≤ k) :
    (∀ᶠ lam : ℝ in atTop, 0 < nd (poissonMeasure lam.toNNReal) k) ∧
      Tendsto (fun lam : ℝ ↦ lam ^ (k - 1) * nl (poissonMeasure lam.toNNReal) k) atTop (𝓝 0) :=
  ⟨nd_poisson_eventually_pos k hk, tendsto_pow_mul_nl_poisson_zero k hk⟩
/-- Joint intended-domain non-vacuity sanity check instantiating $k = 1$ and $k = 2$ on
$\mathrm{Poisson}(\lambda)$. -/
theorem poissonAsymptotics_nonvacuous :
    (0 < cPoisson 1 1 ∧ cPoisson 1 1 < 1 ∧ extPoissonF 1 1 (cPoisson 1 1) = cPoisson 1 1 ∧
      deriv (cPoisson 1) 1 < 0 ∧
      0 < cPoisson 2 1 ∧ cPoisson 2 1 < cPoisson 1 1 ∧
      extPoissonF 1 2 (cPoisson 2 1) = cPoisson 2 1 ∧ deriv (cPoisson 2) 1 < 0) ∧
      ((∀ᶠ lam : ℝ in atTop, 0 < nd (poissonMeasure lam.toNNReal) 1) ∧
        Tendsto (fun lam : ℝ ↦ lam ^ 0 * nl (poissonMeasure lam.toNNReal) 1) atTop (𝓝 0)) ∧
      ((∀ᶠ lam : ℝ in atTop, 0 < nd (poissonMeasure lam.toNNReal) 2) ∧
        Tendsto (fun lam : ℝ ↦ lam ^ 1 * nl (poissonMeasure lam.toNNReal) 2) atTop (𝓝 0)) :=
  ⟨⟨cPoisson_pos one_pos 1, cPoisson_lt_one one_pos le_rfl, extPoissonF_cPoisson_eq one_pos 1,
      deriv_cPoisson_neg le_rfl one_pos, cPoisson_pos one_pos 2, cPoisson_lt_pred one_pos 1,
      extPoissonF_cPoisson_eq one_pos 2, deriv_cPoisson_neg (by omega) one_pos⟩,
    normal_draw_probab_limit_poisson 1 le_rfl,
    normal_draw_probab_limit_poisson 2 (by omega)⟩

end NormalDrawLimit

end Papers.arxiv_2205_02124
