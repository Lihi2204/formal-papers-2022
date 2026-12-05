module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Charpenay, Maël le Treust, Aline
   Roumy, "Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information",
   arXiv:2211.03649 (v1), https://arxiv.org/abs/2211.03649. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2211_03649.PairwiseShared

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Formalization Notes Counterexamples for Lemma 3 Proof (`eq:proofA38`–`eq:proofA39`)

Formal counterexample on genuine source carriers `(errPXY, errF, errG)` satisfying all standing
assumptions of Charpenay–le Treust–Roumy (`arXiv:2211.03649v1`)—full-support marginals
(`errPXY_fst_fullSupport`, `errPXY_snd_fullSupport`) and `PairwiseSharedSI`
(`err_pairwiseSharedSI`)—refuting intermediate steps `eq:proofA38` and `eq:proofA39` in Section 6
(Proof of Theorem 4.6 / `th:mainA`, Proof of Lemma 3 / `lemma:proofA3`, lines 887–894 of
`main.tex`).

Specifically, at blocklength $n = 2$ and empirical type `errQ2` ($Q_2 = (1/2, 1/2)$), the
auxiliary graphs are $G^f_0 = \mathrm{pathGraph}\,4$ with marginal $(2/5, 1/10, 1/10, 2/5)$ and
$G^f_1 = \bot$ with uniform marginal on $\mathrm{Fin}\,4$. We prove:
- `eq_proofA38_counterexample`: $H_\chi(G^{Q_2}_{[2]}) = \log_2 5 - \frac{7}{5} >
  \frac{1}{2} H_\chi(P_4^{\vee 2}) + \frac{1}{2} H_\chi(\bot^{\vee 2})$, directly refuting
  `eq:proofA38`.
- `eq_proofA39_counterexample`: $\epsilon_2 > 0$ and $\frac{1}{2} H_\chi(P_4^{\vee 2}) <
  H_\kappa(P_4) + 2 \epsilon_2$, refuting the equality `eq:proofA39`.
- `proofA3_repaired_uniform_bound`: specialization of the repaired uniform $n$-type bound
  `exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le` to `(errPXY, errF, errG)`.

## Main declarations

- `Papers.arxiv_2211_03649.errPXY`, `Papers.arxiv_2211_03649.errF`,
  `Papers.arxiv_2211_03649.errG`, `Papers.arxiv_2211_03649.errW`,
  `Papers.arxiv_2211_03649.errQ2`.
- `Papers.arxiv_2211_03649.errPXY_fst_fullSupport`,
  `Papers.arxiv_2211_03649.errPXY_snd_fullSupport`,
  `Papers.arxiv_2211_03649.err_pairwiseSharedSI`,
  `Papers.arxiv_2211_03649.typePMF_err_two`.
- `Papers.arxiv_2211_03649.chromaticEntropy_pathGraph4_errW`,
  `Papers.arxiv_2211_03649.chromaticEntropy_typeFiber_err_two`,
  `Papers.arxiv_2211_03649.chromaticEntropy_pathGraph4_orPow_two_le`,
  `Papers.arxiv_2211_03649.kornerEntropy_pathGraph4_errW_le`,
  `Papers.arxiv_2211_03649.two_mul_kornerEntropy_lt_chromaticEntropy_pathGraph4_orPow_two`.
- `Papers.arxiv_2211_03649.eq_proofA38_counterexample`,
  `Papers.arxiv_2211_03649.eq_proofA39_counterexample`,
  `Papers.arxiv_2211_03649.proofA3_repaired_uniform_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.03649v1`), Section 6,
Proof of Lemma 3, lines 887–894
(`\label{eq:proofA38}`–`\label{eq:proofA39b}`).

## Formalization Notes

Refutes `eq:proofA38` and `eq:proofA39` in `arXiv:2211.03649v1` on a genuine intended-domain
model; `eq:proofA39b` is consequently left unproved by that chain while Lemma 3 (`lemma:proofA3`)
is repaired via `exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function InformationTheory SimpleGraph

namespace Papers.arxiv_2211_03649

/-! ### 1. Counterexample Source Model and Standing Assumptions -/

section ErrataModel

private lemma pmf_eq_of_toReal {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top a), h a, ENNReal.ofReal_toReal (q.apply_ne_top a)]

private lemma toReal_map_apply {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a : α, if f a = b then (p a).toReal else 0 := by
  classical
  have hsum : p.map f b = ∑ a : α, if b = f a then p a else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : b = f a
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hsum, ENNReal.toReal_sum fun a _ ↦ by
    by_cases h : b = f a
    · rw [ite_eq_left h]; exact p.apply_ne_top a
    · rw [ite_eq_right h]; exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]

/-- Integer probability weights (in units of $1/40$) for the counterexample joint distribution
`errPXY` on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$. -/
def errWeight (xy : Fin 4 × Fin 4) : ℕ :=
  match xy.1.val, xy.2.val with
  | 0, 0 => 1 | 0, 2 => 7 | 0, 3 => 5
  | 1, 0 => 1 | 1, 1 => 1 | 1, 3 => 5
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 5
  | 3, 1 => 1 | 3, 2 => 7 | 3, 3 => 5
  | _, _ => 0

/-- Definitional unfolding of `errWeight`. -/
lemma errWeight_def (xy : Fin 4 × Fin 4) :
    errWeight xy = (match xy.1.val, xy.2.val with
      | 0, 0 => 1 | 0, 2 => 7 | 0, 3 => 5
      | 1, 0 => 1 | 1, 1 => 1 | 1, 3 => 5
      | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 5
      | 3, 1 => 1 | 3, 2 => 7 | 3, 3 => 5
      | _, _ => 0) := rfl

/-- Counterexample joint source distribution $P_{X, Y}$ on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$
(weights in multiples of $1/40$). -/
def errPXY : PMF (Fin 4 × Fin 4) :=
  PMF.ofFintype (fun xy ↦ (errWeight xy : ℝ≥0∞) / 40) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum : ∑ xy : Fin 4 × Fin 4, errWeight xy = 40 := by decide
    norm_cast
    rw [hsum]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional unfolding of `errPXY`. -/
lemma errPXY_def :
    (errPXY : Fin 4 × Fin 4 → ℝ≥0∞) = fun xy ↦ (errWeight xy : ℝ≥0∞) / 40 := rfl

/-- Pointwise evaluation of `errPXY`. -/
@[simp, grind =] lemma errPXY_apply (xy : Fin 4 × Fin 4) :
    errPXY xy = (errWeight xy : ℝ≥0∞) / 40 := rfl

private lemma errPXY_ne_zero_iff (xy : Fin 4 × Fin 4) : errPXY xy ≠ 0 ↔ errWeight xy ≠ 0 := by
  rw [errPXY_apply, ne_eq, ENNReal.div_eq_zero_iff]
  simp

/-- Counterexample target function $f : \mathrm{Fin}\,4 \times \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$.
-/
def errF (xy : Fin 4 × Fin 4) : Fin 2 :=
  match xy.1.val, xy.2.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 3, 1 => 1
  | _, _ => 0

/-- Definitional unfolding of `errF`. -/
lemma errF_def (xy : Fin 4 × Fin 4) :
    errF xy = (match xy.1.val, xy.2.val with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 3, 1 => 1
      | _, _ => 0) := rfl

/-- Counterexample encoder side-information map $g : \mathrm{Fin}\,4 \to \mathrm{Bool}$ sending
$\{0, 1, 2\} \mapsto \mathrm{false}$ and $3 \mapsto \mathrm{true}$. -/
def errG (y : Fin 4) : Bool := decide (y = 3)

/-- Definitional unfolding of `errG`. -/
lemma errG_def (y : Fin 4) : errG y = decide (y = 3) := rfl

/-- Integer weights $(4, 1, 1, 4)$ (out of $10$) for the conditional vertex distribution `errW` of
$P_4$. -/
def errWWeight (x : Fin 4) : ℕ :=
  match x with | 0 => 4 | 1 => 1 | 2 => 1 | 3 => 4

/-- Definitional unfolding of `errWWeight`. -/
lemma errWWeight_def (x : Fin 4) :
    errWWeight x = (match x with | 0 => 4 | 1 => 1 | 2 => 1 | 3 => 4) := rfl

/-- Vertex probability distribution $(2/5, 1/10, 1/10, 2/5)$ on $\mathrm{Fin}\,4$. -/
def errW : PMF (Fin 4) :=
  PMF.ofFintype (fun x ↦ (errWWeight x : ℝ≥0∞) / 10) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum : ∑ x : Fin 4, errWWeight x = 10 := by decide
    norm_cast
    rw [hsum]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional unfolding of `errW`. -/
lemma errW_def : (errW : Fin 4 → ℝ≥0∞) = fun x ↦ (errWWeight x : ℝ≥0∞) / 10 := rfl

/-- Pointwise evaluation of `errW`. -/
@[simp, grind =] lemma errW_apply (x : Fin 4) : errW x = (errWWeight x : ℝ≥0∞) / 10 := rfl

private lemma errW_toReal (x : Fin 4) :
    (errW x).toReal = (errWWeight x : ℝ) / 10 := by
  rw [errW_apply, ENNReal.toReal_div]
  norm_num

/-- Balanced empirical type $Q_2 = (1/2, 1/2)$ on $\mathrm{Bool}$ at blocklength $n = 2$. -/
def errQ2 : EmpType Bool 2 where
  count _ := 1
  sum_eq := by decide

@[simp] lemma errQ2_count (b : Bool) : errQ2.count b = 1 := rfl

private lemma errPXY_map_apply_toReal {α : Type*} [DecidableEq α] (φ : Fin 4 × Fin 4 → α)
    (a : α) :
    (errPXY.map φ a).toReal =
      ((∑ xy : Fin 4 × Fin 4, if φ xy = a then errWeight xy else 0 : ℕ) : ℝ) / 40 := by
  rw [toReal_map_apply, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  by_cases h : φ xy = a
  · rw [ite_eq_left h, ite_eq_left h, errPXY_apply, ENNReal.toReal_div]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, zero_div]

private lemma errPXY_map_apply_ne_zero {α : Type*} (φ : Fin 4 × Fin 4 → α) (a : α)
    (h : 0 < (errPXY.map φ a).toReal) : errPXY.map φ a ≠ 0 := fun h0 ↦ by
  simp [h0] at h

/-- Marginal $P_X$ of `errPXY` has full support on $\mathrm{Fin}\,4$. -/
theorem errPXY_fst_fullSupport (x : Fin 4) : errPXY.map Prod.fst x ≠ 0 := by
  refine errPXY_map_apply_ne_zero Prod.fst x ?_
  rw [errPXY_map_apply_toReal]
  have hwt : (∑ xy : Fin 4 × Fin 4, if xy.1 = x then errWeight xy else 0) =
      match x with | 0 => 13 | 1 => 7 | 2 => 7 | 3 => 13 := by
    revert x; decide
  rw [hwt]
  fin_cases x <;> norm_num

/-- Marginal $P_Y$ of `errPXY` has full support on $\mathrm{Fin}\,4$. -/
theorem errPXY_snd_fullSupport (y : Fin 4) : errPXY.map Prod.snd y ≠ 0 := by
  refine errPXY_map_apply_ne_zero Prod.snd y ?_
  rw [errPXY_map_apply_toReal]
  have hwt : (∑ xy : Fin 4 × Fin 4, if xy.2 = y then errWeight xy else 0) =
      match y with | 0 => 3 | 1 => 3 | 2 => 14 | 3 => 20 := by
    revert y; decide
  rw [hwt]
  fin_cases y <;> norm_num

/-- `(errPXY, errG)` satisfies `PairwiseSharedSI`. -/
theorem err_pairwiseSharedSI : PairwiseSharedSI errPXY errG := by
  have hdec : ∀ (z : Bool) (x x' : Fin 4),
      ∃ y : Fin 4, errG y = z ∧ errWeight (x, y) ≠ 0 ∧ errWeight (x', y) ≠ 0 := by
    decide
  intro z x x'
  obtain ⟨y, hy, hx, hx'⟩ := hdec z x x'
  exact ⟨y, hy, (errPXY_ne_zero_iff (x, y)).mpr hx, (errPXY_ne_zero_iff (x', y)).mpr hx'⟩

/-- Uniform marginal $P_{g(Y)} = (1/2, 1/2)$ for `(errPXY, errG)`. -/
theorem errPXY_map_g_snd (z : Bool) : errPXY.map (errG ∘ Prod.snd) z = 1 / 2 := by
  have hreal : (errPXY.map (errG ∘ Prod.snd) z).toReal = (1 / 2 : ℝ) := by
    rw [errPXY_map_apply_toReal]
    have hwt : (∑ xy : Fin 4 × Fin 4, if (errG ∘ Prod.snd) xy = z then errWeight xy else 0) =
        20 := by
      revert z; decide
    rw [hwt]
    norm_num
  rw [← ENNReal.ofReal_toReal ((errPXY.map (errG ∘ Prod.snd)).apply_ne_top z), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Auxiliary graph $G^f_{\mathrm{false}}$ equals the $4$-vertex path graph
`SimpleGraph.pathGraph 4`. -/
theorem auxGraph_err_false :
    auxGraph errPXY errF errG false = SimpleGraph.pathGraph 4 := by
  ext x x'
  simp only [auxGraph_adj, errPXY_ne_zero_iff, SimpleGraph.pathGraph_adj]
  revert x x'
  decide

/-- Auxiliary graph $G^f_{\mathrm{true}}$ is the edgeless graph `⊥` on $\mathrm{Fin}\,4$. -/
theorem auxGraph_err_true : auxGraph errPXY errF errG true = ⊥ := by
  ext x x'
  simp only [auxGraph_adj, errPXY_ne_zero_iff, SimpleGraph.bot_adj]
  revert x x'
  decide

private lemma inputMarginal_err_apply_toReal (x : Fin 4) (z : Bool) :
    (inputMarginal errPXY errG (x, z)).toReal =
      ((∑ xy : Fin 4 × Fin 4,
        if (xy.1, errG xy.2) = (x, z) then errWeight xy else 0 : ℕ) : ℝ) / 40 := by
  rw [inputMarginal_def]
  exact errPXY_map_apply_toReal (fun xy ↦ (xy.1, errG xy.2)) (x, z)

/-- Conditional vertex distribution $P_{X \mid g(Y) = \mathrm{false}}$ equals `errW`. -/
theorem auxGraphPMF_err_false : auxGraphPMF errPXY errG false = errW := by
  have hz : errPXY.map (errG ∘ Prod.snd) false ≠ 0 := by
    rw [errPXY_map_g_snd]
    simp
  have hwt : ∀ x : Fin 4,
      (∑ xy : Fin 4 × Fin 4, if (xy.1, errG xy.2) = (x, false) then errWeight xy else 0) =
        2 * errWWeight x := by
    decide
  refine pmf_eq_of_toReal fun x ↦ ?_
  rw [auxGraphPMF_apply_of_ne_zero errPXY errG hz x, ENNReal.toReal_mul,
    inputMarginal_err_apply_toReal, hwt x, errPXY_map_g_snd, errW_toReal,
    ENNReal.toReal_inv, ENNReal.toReal_div]
  push_cast
  norm_num
  ring

/-- Conditional vertex distribution $P_{X \mid g(Y) = \mathrm{true}}$ is uniform on
$\mathrm{Fin}\,4$. -/
theorem auxGraphPMF_err_true : auxGraphPMF errPXY errG true = PMF.uniformFintype (Fin 4) := by
  have hz : errPXY.map (errG ∘ Prod.snd) true ≠ 0 := by
    rw [errPXY_map_g_snd]
    simp
  have hwt : ∀ x : Fin 4,
      (∑ xy : Fin 4 × Fin 4, if (xy.1, errG xy.2) = (x, true) then errWeight xy else 0) = 5 := by
    decide
  refine pmf_eq_of_toReal fun x ↦ ?_
  rw [auxGraphPMF_apply_of_ne_zero errPXY errG hz x, ENNReal.toReal_mul,
    inputMarginal_err_apply_toReal, hwt x, errPXY_map_g_snd, PMF.uniformFintype_apply,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_div]
  norm_num

/-- Empirical type `errQ2` occurs with positive probability $1/2$ under `(errPXY, errG)` at
$n = 2$. -/
theorem typePMF_err_two : typePMF errPXY errG 2 errQ2 = 1 / 2 := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun z ↦ (z 0, z 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun z ↦ by ext i; fin_cases i <;> rfl }
  have hpi : ∀ z : Fin 2 → Bool,
      ((PMF.pi fun _ : Fin 2 ↦ errPXY.map (errG ∘ Prod.snd)) z).toReal = 1 / 4 := fun z ↦ by
    rw [PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, errPXY_map_g_snd,
      errPXY_map_g_snd, ENNReal.toReal_div]
    norm_num
  have hff : empTypeOf (e (false, false)) ≠ errQ2 := fun h ↦
    absurd (congrArg (fun k ↦ k.count true) h) (by decide)
  have hft : empTypeOf (e (false, true)) = errQ2 := by ext b; cases b <;> decide
  have htf : empTypeOf (e (true, false)) = errQ2 := by ext b; cases b <;> decide
  have htt : empTypeOf (e (true, true)) ≠ errQ2 := fun h ↦
    absurd (congrArg (fun k ↦ k.count true) h) (by decide)
  have hreal : (typePMF errPXY errG 2 errQ2).toReal = 1 / 2 := by
    rw [typePMF_def, toReal_map_apply, ← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [ite_eq_right htt, ite_eq_left htf, ite_eq_left hft, ite_eq_right hff, hpi, hpi]
    norm_num
  rw [← ENNReal.ofReal_toReal ((typePMF errPXY errG 2).apply_ne_top errQ2), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end ErrataModel

/-! ### 2. Concavity Tools, Logarithmic Bounds, and Exact Entropies for $P_4$ -/

section ChromaticAndKornerBounds

private lemma negMulLog_ge_mul_neg_log {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM : 0 < M) :
    x * (-Real.log M) ≤ Real.negMulLog x := by
  have ha : 0 ≤ x / M := div_nonneg hx0 hM.le
  have hb : 0 ≤ 1 - x / M := sub_nonneg.mpr ((div_le_one hM).mpr hxM)
  have hab : x / M + (1 - x / M) = 1 := by ring
  have hconc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hM.le) (Set.mem_Ici.mpr le_rfl)
    ha hb hab
  have harg : (x / M) • M + (1 - x / M) • (0 : ℝ) = x := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    exact div_mul_cancel₀ x hM.ne'
  rw [harg, smul_eq_mul, smul_eq_mul, Real.negMulLog_zero, mul_zero, add_zero,
    Real.negMulLog_def] at hconc
  refine le_trans (le_of_eq ?_) hconc
  field_simp [hM.ne']

private lemma min_negMulLog_le_of_mem_Icc {a b x : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (Real.negMulLog a) (Real.negMulLog b) ≤ Real.negMulLog x := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · rw [le_antisymm hxb hax]
    exact min_le_left _ _
  · have hba : 0 < b - a := sub_pos.mpr hab
    let t := (b - x) / (b - a)
    let u := (x - a) / (b - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hba.le
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hax) hba.le
    have htu : t + u = 1 := by dsimp [t, u]; field_simp [hba.ne']; ring
    have harg : t • a + u • b = x := by
      rw [smul_eq_mul, smul_eq_mul]; dsimp [t, u]; field_simp [hba.ne']; ring
    have hconc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr ha0)
      (Set.mem_Ici.mpr (ha0.trans hab.le)) ht hu htu
    rw [harg, smul_eq_mul, smul_eq_mul] at hconc
    have hm1 : t * min (Real.negMulLog a) (Real.negMulLog b) ≤ t * Real.negMulLog a :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ht
    have hm2 : u * min (Real.negMulLog a) (Real.negMulLog b) ≤ u * Real.negMulLog b :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hu
    calc min (Real.negMulLog a) (Real.negMulLog b)
        = (t + u) * min (Real.negMulLog a) (Real.negMulLog b) := by rw [htu, one_mul]
      _ = t * min (Real.negMulLog a) (Real.negMulLog b) +
            u * min (Real.negMulLog a) (Real.negMulLog b) := add_mul _ _ _
      _ ≤ t * Real.negMulLog a + u * Real.negMulLog b := add_le_add hm1 hm2
      _ ≤ Real.negMulLog x := hconc

private lemma min_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private lemma negMulLog_eq_neg_mul_logb (x : ℝ) :
    Real.negMulLog x / Real.log 2 = -x * Real.logb 2 x := by
  rw [Real.negMulLog_def, Real.logb]
  ring

private lemma logb_two_gt_of_pow {p q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (hpow : (2 : ℝ) ^ p < a ^ q) : p / q < Real.logb 2 a := by
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos ha] at hlog
  exact (div_lt_iff₀' hq).mpr hlog

private lemma logb_two_lt_of_pow {p q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (hpow : a ^ q < (2 : ℝ) ^ p) : Real.logb 2 a < p / q := by
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos ha] at hlog
  exact (lt_div_iff₀' hq).mpr hlog

private lemma logb_two_three_gt : (84 / 53 : ℝ) < Real.logb 2 3 :=
  logb_two_gt_of_pow (by norm_num) (by norm_num) (by norm_num)

private lemma logb_two_three_lt : Real.logb 2 3 < (65 / 41 : ℝ) :=
  logb_two_lt_of_pow (by norm_num) (by norm_num) (by norm_num)

private lemma logb_two_five_gt : (65 / 28 : ℝ) < Real.logb 2 5 :=
  logb_two_gt_of_pow (by norm_num) (by norm_num) (by norm_num)

private lemma logb_two_five_lt : Real.logb 2 5 < (137 / 59 : ℝ) :=
  logb_two_lt_of_pow (by norm_num) (by norm_num) (by norm_num)

private def indepBox (i : Fin 3) : Finset (Fin 4) :=
  match i with
  | 0 => {0, 3}
  | 1 => {0, 2}
  | 2 => {1, 3}

private lemma pathGraph4_indep_exists_box {T : Finset (Fin 4)}
    (hT : (SimpleGraph.pathGraph 4).IsIndepSet (T : Set (Fin 4))) :
    ∃ i : Fin 3, T ⊆ indepBox i := by
  by_cases h1 : (1 : Fin 4) ∈ T <;> by_cases h2 : (2 : Fin 4) ∈ T
  · exfalso
    exact hT h1 h2 (by decide) (by rw [SimpleGraph.pathGraph_adj]; decide)
  · refine ⟨2, fun x hx ↦ ?_⟩
    have h0 : (0 : Fin 4) ∉ T := fun h0 ↦
      hT h0 h1 (by decide) (by rw [SimpleGraph.pathGraph_adj]; decide)
    fin_cases x <;> simp_all [indepBox]
  · refine ⟨1, fun x hx ↦ ?_⟩
    have h3 : (3 : Fin 4) ∉ T := fun h3 ↦
      hT h2 h3 (by decide) (by rw [SimpleGraph.pathGraph_adj]; decide)
    fin_cases x <;> simp_all [indepBox]
  · refine ⟨0, fun x hx ↦ ?_⟩
    fin_cases x <;> simp_all [indepBox]

private lemma chromaticEntropy_orProd_bot {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (p : PMF V) (q : PMF W) :
    chromaticEntropy (G.orProd (⊥ : SimpleGraph W)) (p.prod q) = chromaticEntropy G p := by
  classical
  refine le_antisymm ?_ ?_
  · have hle := chromaticEntropy_orProd_le G (⊥ : SimpleGraph W) p q
    rwa [chromaticEntropy_bot, add_zero] at hle
  · obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy (G.orProd (⊥ : SimpleGraph W)) (p.prod q)
    rw [← hc]
    let c_w (w : W) : G.Coloring (V × W) :=
      SimpleGraph.Coloring.mk (fun v ↦ c (v, w)) fun {u v} huv ↦
        c.valid ((G.orProd_bot_adj).mpr huv)
    have hmap : (p.prod q).map c = q.bind fun w ↦ p.map (c_w w) := by
      ext k
      rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcw : c_w w v = c (v, w) := rfl
      rw [hcw]
      by_cases hk : k = c (v, w) <;> simp [hk, PMF.prod_apply, mul_comm]
    have hconc := sum_mul_pmfEntropyBase_le_mix 2 q (fun w ↦ p.map (c_w w))
    have hleft : chromaticEntropy G p = ∑ w : W, (q w).toReal * chromaticEntropy G p := by
      rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    have hle_sum : ∑ w : W, (q w).toReal * chromaticEntropy G p ≤
        ∑ w : W, (q w).toReal * pmfEntropyBase 2 (p.map (c_w w)) :=
      Finset.sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_left (chromaticEntropy_le p (c_w w)) ENNReal.toReal_nonneg
    calc chromaticEntropy G p
        = ∑ w : W, (q w).toReal * chromaticEntropy G p := hleft
      _ ≤ ∑ w : W, (q w).toReal * pmfEntropyBase 2 (p.map (c_w w)) := hle_sum
      _ ≤ pmfEntropyBase 2 (q.bind fun w ↦ p.map (c_w w)) := hconc
      _ = pmfEntropyBase 2 ((p.prod q).map c) := by rw [hmap]

/-- Exact chromatic entropy $H_\chi(P_4, \mathrm{errW}) = \log_2 5 - \frac{7}{5}$. -/
theorem chromaticEntropy_pathGraph4_errW :
    chromaticEntropy (SimpleGraph.pathGraph 4) errW = Real.logb 2 5 - 7 / 5 := by
  classical
  let col3Fun : Fin 4 → Fin 3 := fun x ↦ match x with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0
  let col3 : (SimpleGraph.pathGraph 4).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk col3Fun fun {u v} huv heq ↦ by
      rw [SimpleGraph.pathGraph_adj] at huv
      revert u v huv heq; decide
  have hcol3_val : ∀ x : Fin 4, col3 x = col3Fun x := fun _ ↦ rfl
  have hcol3_ent : pmfEntropyBase 2 (errW.map col3) = Real.logb 2 5 - 7 / 5 := by
    have hmap : ∀ k : Fin 3, (errW.map col3 k).toReal =
        match k with | 0 => 4 / 5 | 1 => 1 / 10 | 2 => 1 / 10 := fun k ↦ by
      rw [toReal_map_apply, Fin.sum_univ_four]
      simp_rw [hcol3_val, errW_toReal, errWWeight_def]
      fin_cases k <;> norm_num [col3Fun]
    rw [pmfEntropyBase_def, Nat.cast_ofNat, Finset.sum_div]
    simp_rw [negMulLog_eq_neg_mul_logb, Fin.sum_univ_three, hmap]
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have h45 : Real.logb 2 (4 / 5 : ℝ) = 2 - Real.logb 2 5 := by
      rw [Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.logb_pow, hlog2]; norm_num
    have h110 : Real.logb 2 (1 / 10 : ℝ) = -(1 + Real.logb 2 5) := by
      rw [one_div, Real.logb_inv, show (10 : ℝ) = 2 * 5 by norm_num,
        Real.logb_mul (by norm_num) (by norm_num), hlog2]
    rw [h45, h110]
    ring
  refine le_antisymm (hcol3_ent ▸ chromaticEntropy_le errW col3) ?_
  obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy (SimpleGraph.pathGraph 4) errW
  rw [← hc]
  by_cases h03 : c 0 = c 3
  · let g : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => c 0 | 1 => c 1 | 2 => c 2
    have h01 : c 0 ≠ c 1 := c.valid (by rw [SimpleGraph.pathGraph_adj]; decide)
    have h12 : c 1 ≠ c 2 := c.valid (by rw [SimpleGraph.pathGraph_adj]; decide)
    have h23 : c 2 ≠ c 3 := c.valid (by rw [SimpleGraph.pathGraph_adj]; decide)
    have h02 : c 0 ≠ c 2 := h03 ▸ h23.symm
    have hinj : Function.Injective g := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [g] at hij
      · rfl
      · exact absurd hij h01
      · exact absurd hij h02
      · exact absurd hij.symm h01
      · rfl
      · exact absurd hij h12
      · exact absurd hij.symm h02
      · exact absurd hij.symm h12
      · rfl
    have hcomp : (c : Fin 4 → Fin 4) = g ∘ col3 := by
      funext x
      rw [Function.comp_apply, hcol3_val]
      fin_cases x <;> simp [g, col3Fun, h03]
    rw [show errW.map c = (errW.map col3).map g by rw [hcomp, ← PMF.map_comp],
      pmfEntropyBase_map_of_injective 2 (errW.map col3) hinj, hcol3_ent]
  · have hclass_le : ∀ k : Fin 4, (errW.map c k).toReal ≤ 1 / 2 := fun k ↦ by
      let S : Finset (Fin 4) := Finset.univ.filter fun x ↦ c x = k
      have hS_indep : (SimpleGraph.pathGraph 4).IsIndepSet (S : Set (Fin 4)) := by
        intro x hx y hy _ hadj
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact c.valid hadj (hx.trans hy.symm)
      have hq : (errW.map c k).toReal = ∑ x ∈ S, (errW x).toReal := by
        rw [toReal_map_apply, Finset.sum_filter]
      obtain ⟨i, hi⟩ := pathGraph4_indep_exists_box hS_indep
      fin_cases i
      · have hnot : ¬ ((0 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun ⟨h0, h3⟩ ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h3
          exact h03 (h0.trans h3.symm)
        have hsum_le : ∑ x ∈ S, (errW x).toReal ≤ 2 / 5 := by
          by_cases h0 : (0 : Fin 4) ∈ S
          · have hS0 : S ⊆ {0} := fun x hx ↦ by
              rcases (by simpa [indepBox] using hi hx) with rfl | rfl
              · simp
              · exact absurd hx (fun h3 ↦ hnot ⟨h0, h3⟩)
            calc ∑ x ∈ S, (errW x).toReal ≤ ∑ x ∈ ({0} : Finset (Fin 4)), (errW x).toReal :=
                  Finset.sum_le_sum_of_subset_of_nonneg hS0 fun _ _ _ ↦ ENNReal.toReal_nonneg
              _ = 2 / 5 := by rw [Finset.sum_singleton, errW_toReal, errWWeight_def]; norm_num
          · have hS3 : S ⊆ {3} := fun x hx ↦ by
              rcases (by simpa [indepBox] using hi hx) with rfl | rfl
              · exact absurd hx h0
              · simp
            calc ∑ x ∈ S, (errW x).toReal ≤ ∑ x ∈ ({3} : Finset (Fin 4)), (errW x).toReal :=
                  Finset.sum_le_sum_of_subset_of_nonneg hS3 fun _ _ _ ↦ ENNReal.toReal_nonneg
              _ = 2 / 5 := by rw [Finset.sum_singleton, errW_toReal, errWWeight_def]; norm_num
        rw [hq]; linarith
      · calc (errW.map c k).toReal = ∑ x ∈ S, (errW x).toReal := hq
          _ ≤ ∑ x ∈ indepBox 1, (errW x).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hi fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = 1 / 2 := by
              simp only [indepBox]
              rw [Finset.sum_pair (by decide), errW_toReal, errW_toReal, errWWeight_def,
                errWWeight_def]; norm_num
      · calc (errW.map c k).toReal = ∑ x ∈ S, (errW x).toReal := hq
          _ ≤ ∑ x ∈ indepBox 2, (errW x).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hi fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = 1 / 2 := by
              simp only [indepBox]
              rw [Finset.sum_pair (by decide), errW_toReal, errW_toReal, errWWeight_def,
                errWWeight_def]; norm_num
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hent_ge1 : 1 ≤ pmfEntropyBase 2 (errW.map c) := by
      have hsum_ge : Real.log 2 ≤ ∑ k : Fin 4, Real.negMulLog ((errW.map c k).toReal) := by
        have h1 : (∑ k : Fin 4, (errW.map c k).toReal * (-Real.log (1 / 2 : ℝ))) = Real.log 2 := by
          rw [← Finset.sum_mul, (errW.map c).sum_toReal_eq_one, one_mul, one_div, Real.log_inv,
            neg_neg]
        exact h1 ▸ Finset.sum_le_sum fun k _ ↦
          negMulLog_ge_mul_neg_log ENNReal.toReal_nonneg (hclass_le k) (by norm_num)
      rw [pmfEntropyBase_def, Nat.cast_ofNat]
      exact (le_div_iff₀ hlog2).mpr (by linarith)
    have h5lt := logb_two_five_lt
    linarith

/-- Chromatic entropy of the type-$Q_2$ component $G^{Q_2}_{[2]}$ equals
$\log_2 5 - \frac{7}{5}$. -/
theorem chromaticEntropy_typeFiber_err_two :
    chromaticEntropy
      (SimpleGraph.piOrProd fun a : Bool ↦ (auxGraph errPXY errF errG a).orPow (errQ2.count a))
      (PMF.pi fun a : Bool ↦ PMF.pi fun _ : Fin (errQ2.count a) ↦ auxGraphPMF errPXY errG a) =
      Real.logb 2 5 - 7 / 5 := by
  let idx (b : Bool) : Fin (errQ2.count b) := ⟨0, by rw [errQ2_count]; decide⟩
  have hsub (b : Bool) : ∀ i : Fin (errQ2.count b), i = idx b := fun ⟨i, hi⟩ ↦ by
    have hc : errQ2.count b = 1 := errQ2_count b
    exact Fin.ext (by dsimp [idx]; omega)
  let _ (b : Bool) : Unique (Fin (errQ2.count b)) := ⟨⟨idx b⟩, hsub b⟩
  let iso :
      (SimpleGraph.piOrProd fun a : Bool ↦
        (auxGraph errPXY errF errG a).orPow (errQ2.count a)) ≃g
      (auxGraph errPXY errF errG false).orProd (auxGraph errPXY errF errG true) :=
    { toFun := fun u ↦ (u false (idx false), u true (idx true))
      invFun := fun p b _ ↦ match b with | false => p.1 | true => p.2
      left_inv := fun u ↦ by
        ext b i
        rw [hsub b i]
        cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, SimpleGraph.orProd_adj, SimpleGraph.piOrProd_adj,
          SimpleGraph.orPow_adj, Bool.exists_bool]
        constructor
        · rintro (h0 | h1)
          · exact Or.inl ⟨idx false, h0⟩
          · exact Or.inr ⟨idx true, h1⟩
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · exact Or.inl (hsub false i ▸ hi)
          · exact Or.inr (hsub true i ▸ hi) }
  have hiso : (SimpleGraph.piOrProd fun a : Bool ↦
      (auxGraph errPXY errF errG a).orPow (errQ2.count a)).IsProbIso
      (PMF.pi fun a : Bool ↦ PMF.pi fun _ : Fin (errQ2.count a) ↦ auxGraphPMF errPXY errG a)
      ((auxGraph errPXY errF errG false).orProd (auxGraph errPXY errF errG true))
      ((auxGraphPMF errPXY errG false).prod (auxGraphPMF errPXY errG true)) := by
    refine ⟨iso, fun u ↦ ?_⟩
    change ((auxGraphPMF errPXY errG false).prod (auxGraphPMF errPXY errG true))
        (u false (idx false), u true (idx true)) =
      (PMF.pi fun a : Bool ↦ PMF.pi fun _ : Fin (errQ2.count a) ↦ auxGraphPMF errPXY errG a) u
    rw [PMF.prod_apply, PMF.pi_apply, Fintype.prod_bool, PMF.pi_apply, PMF.pi_apply,
      Fintype.prod_unique, Fintype.prod_unique, mul_comm]
    rfl
  rw [chromaticEntropy_eq_of_isProbIso hiso, auxGraph_err_false, auxGraph_err_true,
    auxGraphPMF_err_false, auxGraphPMF_err_true, chromaticEntropy_orProd_bot,
    chromaticEntropy_pathGraph4_errW]

private def pairWeight (v : Fin 2 → Fin 4) : ℕ := errWWeight (v 0) * errWWeight (v 1)

private lemma p2_apply_toReal (v : Fin 2 → Fin 4) :
    ((PMF.pi fun _ : Fin 2 ↦ errW) v).toReal = (pairWeight v : ℝ) / 100 := by
  rw [PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, errW_toReal, errW_toReal, pairWeight]
  push_cast
  ring

/-- Explicit $5$-coloring upper bound on $H_\chi(P_4^{\vee 2}, \mathrm{errW}^{\otimes 2})$. -/
theorem chromaticEntropy_pathGraph4_orPow_two_le :
    chromaticEntropy ((SimpleGraph.pathGraph 4).orPow 2) (PMF.pi fun _ : Fin 2 ↦ errW) ≤
      2 * Real.logb 2 5 - 46 / 25 - (18 / 25) * Real.logb 2 3 := by
  classical
  let col5Fun : (Fin 2 → Fin 4) → Fin 5 := fun v ↦
    match (v 0).val, (v 1).val with
    | 0, 0 => 0 | 0, 3 => 0 | 3, 0 => 0 | 3, 3 => 0
    | 1, 1 => 1 | 1, 3 => 1 | 3, 1 => 1
    | 1, 0 => 2 | 1, 2 => 2 | 3, 2 => 2
    | 0, 1 => 3 | 2, 1 => 3 | 2, 3 => 3
    | _, _ => 4
  have hvalid : ∀ u v : Fin 2 → Fin 4,
      ((SimpleGraph.pathGraph 4).orPow 2).Adj u v → col5Fun u ≠ col5Fun v := by
    let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
      ⟨fun u ↦ (u 0, u 1), fun p i ↦ if i = 0 then p.1 else p.2,
        fun u ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hdec : ∀ (u₁ u₂ v₁ v₂ : Fin 4),
        ((u₁.val + 1 = u₂.val ∨ u₂.val + 1 = u₁.val) ∨
          (v₁.val + 1 = v₂.val ∨ v₂.val + 1 = v₁.val)) →
        col5Fun (e.symm (u₁, v₁)) ≠ col5Fun (e.symm (u₂, v₂)) := by
      intro u₁ u₂ v₁ v₂
      fin_cases u₁ <;> (revert u₂ v₁ v₂; decide)
    intro u v huv
    rw [SimpleGraph.orPow_adj, Fin.exists_fin_two, SimpleGraph.pathGraph_adj,
      SimpleGraph.pathGraph_adj] at huv
    have hne := hdec (u 0) (v 0) (u 1) (v 1) huv
    have hu_eq : e.symm (u 0, u 1) = u := e.symm_apply_apply u
    have hv_eq : e.symm (v 0, v 1) = v := e.symm_apply_apply v
    rw [hu_eq, hv_eq] at hne
    exact hne
  let col5 : ((SimpleGraph.pathGraph 4).orPow 2).Coloring (Fin 5) :=
    SimpleGraph.Coloring.mk col5Fun (fun h ↦ hvalid _ _ h)
  have hcol5_val : ∀ v, col5 v = col5Fun v := fun _ ↦ rfl
  let p₂ := PMF.pi fun _ : Fin 2 ↦ errW
  have hmap : ∀ k : Fin 5, (p₂.map col5 k).toReal =
      match k with | 0 => 16 / 25 | 1 => 9 / 100 | 2 => 9 / 100 | 3 => 9 / 100 | 4 => 9 / 100 :=
    fun k ↦ by
      rw [toReal_map_apply]
      have hp₂_real : ∀ v, (p₂ v).toReal = (pairWeight v : ℝ) / 100 := p2_apply_toReal
      simp_rw [hp₂_real, hcol5_val]
      have hnum : (∑ v : Fin 2 → Fin 4,
          if col5Fun v = k then (pairWeight v : ℝ) / 100 else 0) =
          ((∑ v : Fin 2 → Fin 4,
            if col5Fun v = k then pairWeight v else 0 : ℕ) : ℝ) / 100 := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ ↦ by by_cases h : col5Fun v = k <;> simp [h]
      have hwt : ∀ k : Fin 5,
          (∑ v : Fin 2 → Fin 4, if col5Fun v = k then pairWeight v else 0) =
            match k with | 0 => 64 | 1 => 9 | 2 => 9 | 3 => 9 | 4 => 9 := by
        decide
      rw [hnum, hwt k]
      fin_cases k <;> norm_num
  have hle := chromaticEntropy_le p₂ col5
  have hent : pmfEntropyBase 2 (p₂.map col5) =
      2 * Real.logb 2 5 - 46 / 25 - (18 / 25) * Real.logb 2 3 := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, Finset.sum_div]
    simp_rw [negMulLog_eq_neg_mul_logb, Fin.sum_univ_five, hmap]
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have h1625 : Real.logb 2 (16 / 25 : ℝ) = 4 - 2 * Real.logb 2 5 := by
      rw [Real.logb_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.logb_pow, Real.logb_pow, hlog2]
      norm_num
    have h9100 : Real.logb 2 (9 / 100 : ℝ) = 2 * Real.logb 2 3 - (2 + 2 * Real.logb 2 5) := by
      rw [Real.logb_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        show (100 : ℝ) = (2 ^ 2) * (5 ^ 2) by norm_num, Real.logb_mul (by positivity)
        (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2]
      ring
    rw [h1625, h9100]
    ring
  exact hent ▸ hle

private noncomputable def twoPointPMF {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (p q : ℝ≥0) (hpq : p + q = 1) : PMF α :=
  PMF.ofFintype (fun s ↦ if s = a then (p : ℝ≥0∞) else if s = b then (q : ℝ≥0∞) else 0) (by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hb, ite_eq_right hab.symm, ite_eq_left rfl]
    have hzero : (∑ s ∈ (Finset.univ.erase a).erase b,
        if s = a then (p : ℝ≥0∞) else if s = b then (q : ℝ≥0∞) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsb : s ≠ b := (Finset.mem_erase.mp hs).1
      have hsa : s ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      rw [ite_eq_right hsa, ite_eq_right hsb]
    rw [hzero, add_zero, ← ENNReal.coe_add, hpq, ENNReal.coe_one])

private lemma twoPointPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (p q : ℝ≥0) (hpq : p + q = 1) (s : α) :
    twoPointPMF a b hab p q hpq s =
      if s = a then (p : ℝ≥0∞) else if s = b then (q : ℝ≥0∞) else 0 := rfl

private lemma twoPointPMF_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (p q : ℝ≥0) (hpq : p + q = 1) (s : α) :
    (twoPointPMF a b hab p q hpq s).toReal =
      if s = a then (p : ℝ) else if s = b then (q : ℝ) else 0 := by
  rw [twoPointPMF_apply]
  by_cases hsa : s = a
  · rw [ite_eq_left hsa, ite_eq_left hsa, ENNReal.coe_toReal]
  · by_cases hsb : s = b
    · rw [ite_eq_right hsa, ite_eq_left hsb, ite_eq_right hsa, ite_eq_left hsb, ENNReal.coe_toReal]
    · rw [ite_eq_right hsa, ite_eq_right hsb, ite_eq_right hsa, ite_eq_right hsb,
        ENNReal.toReal_zero]

private lemma entropy_twoPoint_threeQuarter_oneQuarter {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {a b : α} (hab : a ≠ b)
    (hp : ∀ s : α, (p s).toReal = if s = a then 3 / 4 else if s = b then 1 / 4 else 0) :
    pmfShannonEntropyReal p / Real.log 2 = 2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
  rw [pmfShannonEntropyReal_def, Finset.sum_div]
  simp_rw [negMulLog_eq_neg_mul_logb, hp]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb_mem, ite_eq_right hab.symm, ite_eq_left rfl]
  have hzero : (∑ s ∈ (Finset.univ.erase a).erase b,
      -(if s = a then (3 / 4 : ℝ) else if s = b then 1 / 4 else 0) *
        Real.logb 2 (if s = a then (3 / 4 : ℝ) else if s = b then 1 / 4 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsb : s ≠ b := (Finset.mem_erase.mp hs).1
    have hsa : s ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    rw [ite_eq_right hsa, ite_eq_right hsb, neg_zero, zero_mul]
  rw [hzero, add_zero]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h34 : Real.logb 2 (3 / 4 : ℝ) = Real.logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, hlog2]; norm_num
  have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [one_div, Real.logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2]; norm_num
  rw [h34, h14]
  ring

/-- Explicit covering-channel upper bound $H_\kappa(P_4, \mathrm{errW}) \le \log_2 5 - \frac{8}{5}$.
-/
theorem kornerEntropy_pathGraph4_errW_le :
    kornerEntropy (SimpleGraph.pathGraph 4) errW ≤ Real.logb 2 5 - 8 / 5 := by
  let s03 : SimpleGraph.IndepFinset (SimpleGraph.pathGraph 4) :=
    { val := {0, 3}
      isIndep := by
        intro x hx y hy hne hadj
        rw [SimpleGraph.pathGraph_adj] at hadj; revert x y hx hy hne hadj; decide }
  let s02 : SimpleGraph.IndepFinset (SimpleGraph.pathGraph 4) :=
    { val := {0, 2}
      isIndep := by
        intro x hx y hy hne hadj
        rw [SimpleGraph.pathGraph_adj] at hadj; revert x y hx hy hne hadj; decide }
  let s13 : SimpleGraph.IndepFinset (SimpleGraph.pathGraph 4) :=
    { val := {1, 3}
      isIndep := by
        intro x hx y hy hne hadj
        rw [SimpleGraph.pathGraph_adj] at hadj; revert x y hx hy hne hadj; decide }
  have h03_02 : s03 ≠ s02 := fun h ↦ by
    have : (3 : Fin 4) ∈ s02.val := h ▸ (by simp [s03] : (3 : Fin 4) ∈ s03.val)
    revert this; decide
  have h03_13 : s03 ≠ s13 := fun h ↦ by
    have : (0 : Fin 4) ∈ s13.val := h ▸ (by simp [s03] : (0 : Fin 4) ∈ s03.val)
    revert this; decide
  have h02_13 : s02 ≠ s13 := fun h ↦ by
    have : (0 : Fin 4) ∈ s13.val := h ▸ (by simp [s02] : (0 : Fin 4) ∈ s02.val)
    revert this; decide
  have h34 : (3 / 4 : ℝ≥0) + 1 / 4 = 1 := by norm_num
  let k0 : PMF (SimpleGraph.IndepFinset (SimpleGraph.pathGraph 4)) :=
    twoPointPMF s03 s02 h03_02 (3 / 4) (1 / 4) h34
  let k3 : PMF (SimpleGraph.IndepFinset (SimpleGraph.pathGraph 4)) :=
    twoPointPMF s03 s13 h03_13 (3 / 4) (1 / 4) h34
  let K : DiscreteChannel (Fin 4) (SimpleGraph.IndepFinset (SimpleGraph.pathGraph 4)) := fun x ↦
    match x with | 0 => k0 | 1 => PMF.pure s13 | 2 => PMF.pure s02 | 3 => k3
  have hK : IsCoveringChannel (SimpleGraph.pathGraph 4) K := by
    intro x s hs
    fin_cases x
    · change k0 s ≠ 0 at hs; rw [twoPointPMF_apply] at hs
      by_cases h1 : s = s03
      · subst h1; simp [s03]
      · by_cases h2 : s = s02
        · subst h2; simp [s02]
        · exact absurd (by rw [ite_eq_right h1, ite_eq_right h2]) hs
    · have hs' : s = s13 := by simpa [K] using hs
      subst hs'; simp [s13]
    · have hs' : s = s02 := by simpa [K] using hs
      subst hs'; simp [s02]
    · change k3 s ≠ 0 at hs; rw [twoPointPMF_apply] at hs
      by_cases h1 : s = s03
      · subst h1; simp [s03]
      · by_cases h2 : s = s13
        · subst h2; simp [s13]
        · exact absurd (by rw [ite_eq_right h1, ite_eq_right h2]) hs
  have hle := kornerEntropy_le errW hK
  have hk0_toReal : ∀ s, (k0 s).toReal =
      if s = s03 then (3 / 4 : ℝ) else if s = s02 then 1 / 4 else 0 := fun s ↦ by
    rw [twoPointPMF_toReal]; norm_num
  have hk3_toReal : ∀ s, (k3 s).toReal =
      if s = s03 then (3 / 4 : ℝ) else if s = s13 then 1 / 4 else 0 := fun s ↦ by
    rw [twoPointPMF_toReal]; norm_num
  have hK0 : K 0 = k0 := rfl
  have hK1 : K 1 = PMF.pure s13 := rfl
  have hK2 : K 2 = PMF.pure s02 := rfl
  have hK3 : K 3 = k3 := rfl
  have hout_toReal : ∀ s, (channelOutputPMF errW K s).toReal =
      if s = s03 then (3 / 5 : ℝ) else if s = s02 then 1 / 5 else if s = s13 then 1 / 5 else 0 :=
    fun s ↦ by
      rw [toReal_channelOutputPMF_apply, Fin.sum_univ_four]
      simp_rw [errW_toReal, errWWeight_def]
      rw [hK0, hK1, hK2, hK3, hk0_toReal, hk3_toReal, PMF.pure_apply, PMF.pure_apply]
      by_cases h1 : s = s03
      · subst h1
        simp only [h03_13, h03_02, ↓reduceIte]
        norm_num
      · by_cases h2 : s = s02
        · subst h2
          simp only [h1, h02_13, ↓reduceIte]
          norm_num
        · by_cases h3 : s = s13
          · subst h3
            simp only [h1, h2, ↓reduceIte]
            norm_num
          · simp only [h1, h2, h3, ↓reduceIte]
            norm_num
  have hout_ent : pmfShannonEntropyReal (channelOutputPMF errW K) / Real.log 2 =
      Real.logb 2 5 - (3 / 5 : ℝ) * Real.logb 2 3 := by
    rw [pmfShannonEntropyReal_def, Finset.sum_div]
    simp_rw [negMulLog_eq_neg_mul_logb, hout_toReal]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s03), ite_eq_left rfl]
    have hs02_mem : s02 ∈ Finset.univ.erase s03 := Finset.mem_erase.mpr ⟨h03_02.symm, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hs02_mem, ite_eq_right h03_02.symm, ite_eq_left rfl]
    have hs13_mem : s13 ∈ (Finset.univ.erase s03).erase s02 :=
      Finset.mem_erase.mpr ⟨h02_13.symm, Finset.mem_erase.mpr ⟨h03_13.symm, mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hs13_mem, ite_eq_right h03_13.symm, ite_eq_right h02_13.symm,
      ite_eq_left rfl]
    have hzero : (∑ s ∈ ((Finset.univ.erase s03).erase s02).erase s13,
        -(if s = s03 then (3 / 5 : ℝ) else if s = s02 then 1 / 5 else if s = s13 then 1 / 5 else 0)
          * Real.logb 2 (if s = s03 then (3 / 5 : ℝ)
            else if s = s02 then 1 / 5 else if s = s13 then 1 / 5 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have h3 : s ≠ s13 := (Finset.mem_erase.mp hs).1
      have h2 : s ≠ s02 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have h1 : s ≠ s03 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, neg_zero, zero_mul]
    rw [hzero, add_zero]
    have h35 : Real.logb 2 (3 / 5 : ℝ) = Real.logb 2 3 - Real.logb 2 5 :=
      Real.logb_div (by norm_num) (by norm_num)
    have h15 : Real.logb 2 (1 / 5 : ℝ) = -Real.logb 2 5 := by rw [one_div, Real.logb_inv]
    rw [h35, h15]; ring
  have hk0_ent : pmfShannonEntropyReal (K 0) / Real.log 2 = 2 - (3 / 4 : ℝ) * Real.logb 2 3 :=
    hK0 ▸ entropy_twoPoint_threeQuarter_oneQuarter k0 h03_02 hk0_toReal
  have hk3_ent : pmfShannonEntropyReal (K 3) / Real.log 2 = 2 - (3 / 4 : ℝ) * Real.logb 2 3 :=
    hK3 ▸ entropy_twoPoint_threeQuarter_oneQuarter k3 h03_13 hk3_toReal
  have hmi : channelMutualInfo errW K = Real.logb 2 5 - 8 / 5 := by
    rw [channelMutualInfo_def, sub_div, hout_ent, Finset.sum_div, Fin.sum_univ_four]
    simp_rw [mul_div_assoc, errW_toReal, errWWeight_def]
    have hk1 : pmfShannonEntropyReal (K 1) = 0 := by rw [hK1, pmfShannonEntropyReal_pure]
    have hk2 : pmfShannonEntropyReal (K 2) = 0 := by rw [hK2, pmfShannonEntropyReal_pure]
    rw [hk0_ent, hk3_ent, hk1, hk2]; norm_num; ring
  exact hmi ▸ hle

end ChromaticAndKornerBounds

/-! ### 3. Strict Lower Bound on $H_\chi(P_4^{\vee 2}, \mathrm{errW}^{\otimes 2})$ -/

section OrPowLowerBound

private lemma boxWeight_le_40 : ∀ i j : Fin 3, ¬ (i = 0 ∧ j = 0) →
    (∑ v : Fin 2 → Fin 4,
      if v 0 ∈ indepBox i ∧ v 1 ∈ indepBox j then pairWeight v else 0) ≤ 40 := by
  decide

private lemma boxWeight_diff_pts03_le_9 : ∀ i j : Fin 3,
    (∑ v : Fin 2 → Fin 4, if v 0 ∈ indepBox i ∧ v 1 ∈ indepBox j ∧
      ¬ (v 0 ∈ indepBox 0 ∧ v 1 ∈ indepBox 0) then pairWeight v else 0) ≤ 9 := by
  decide

private lemma boxWeight_diff_three_le_25 : ∀ (p₀ : Fin 2 → Fin 4) (i j : Fin 3),
    (∑ v : Fin 2 → Fin 4, if v 0 ∈ indepBox i ∧ v 1 ∈ indepBox j ∧
      (¬ (v 0 ∈ indepBox 0 ∧ v 1 ∈ indepBox 0) ∨ v = p₀) then pairWeight v else 0) ≤ 25 := by
  decide

private lemma color_class_boxes {α : Type*} (c : ((SimpleGraph.pathGraph 4).orPow 2).Coloring α)
    (k : α) :
    ∃ i j : Fin 3, ∀ v : Fin 2 → Fin 4, c v = k → v 0 ∈ indepBox i ∧ v 1 ∈ indepBox j := by
  classical
  let S : Finset (Fin 2 → Fin 4) := Finset.univ.filter fun v ↦ c v = k
  have h0 : (SimpleGraph.pathGraph 4).IsIndepSet ((S.image (· 0) : Finset (Fin 4)) : Set (Fin 4)) :=
    by
      intro x hx y hy _ hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      exact c.valid (SimpleGraph.orPow_adj.mpr ⟨0, hadj⟩) (hu.trans hv.symm)
  have h1 : (SimpleGraph.pathGraph 4).IsIndepSet ((S.image (· 1) : Finset (Fin 4)) : Set (Fin 4)) :=
    by
      intro x hx y hy _ hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      exact c.valid (SimpleGraph.orPow_adj.mpr ⟨1, hadj⟩) (hu.trans hv.symm)
  obtain ⟨i, hi⟩ := pathGraph4_indep_exists_box h0
  obtain ⟨j, hj⟩ := pathGraph4_indep_exists_box h1
  refine ⟨i, j, fun v hv ↦ ⟨hi (Finset.mem_image_of_mem _ ?_), hj (Finset.mem_image_of_mem _ ?_)⟩⟩
  · simp [S, hv]
  · simp [S, hv]

private lemma sum_class_le_bound {P : (Fin 2 → Fin 4) → Prop} [DecidablePred P]
    {Q : (Fin 2 → Fin 4) → Prop} [DecidablePred Q] {N : ℕ}
    (hPQ : ∀ v, P v → Q v)
    (hsum : (∑ v : Fin 2 → Fin 4, if Q v then pairWeight v else 0) ≤ N) :
    (∑ v : Fin 2 → Fin 4, if P v then ((PMF.pi fun _ : Fin 2 ↦ errW) v).toReal else 0) ≤
      (N : ℝ) / 100 := by
  have h1 : (∑ v : Fin 2 → Fin 4, if P v then ((PMF.pi fun _ : Fin 2 ↦ errW) v).toReal else 0) ≤
      ∑ v : Fin 2 → Fin 4, if Q v then ((PMF.pi fun _ : Fin 2 ↦ errW) v).toReal else 0 := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : P v
    · rw [ite_eq_left hv, ite_eq_left (hPQ v hv)]
    · rw [ite_eq_right hv]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have h2 : (∑ v : Fin 2 → Fin 4, if Q v then ((PMF.pi fun _ : Fin 2 ↦ errW) v).toReal else 0) =
      ((∑ v : Fin 2 → Fin 4, if Q v then pairWeight v else 0 : ℕ) : ℝ) / 100 := by
    simp_rw [p2_apply_toReal]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : Q v <;> simp [hv]
  have hcast : ((∑ v : Fin 2 → Fin 4, if Q v then pairWeight v else 0 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast hsum
  linarith

/-- Strict lower bound
$2 (\log_2 5 - \frac{8}{5}) < H_\chi(P_4^{\vee 2}, \mathrm{errW}^{\otimes 2})$. -/
theorem two_mul_kornerEntropy_lt_chromaticEntropy_pathGraph4_orPow_two :
    2 * (Real.logb 2 5 - 8 / 5) <
      chromaticEntropy ((SimpleGraph.pathGraph 4).orPow 2) (PMF.pi fun _ : Fin 2 ↦ errW) := by
  classical
  let p₂ := PMF.pi fun _ : Fin 2 ↦ errW
  obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy ((SimpleGraph.pathGraph 4).orPow 2) p₂
  rw [← hc, pmfEntropyBase_def, Nat.cast_ofNat]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let q : (Fin 2 → Fin 4) → ℝ := fun k ↦ (p₂.map c k).toReal
  change 2 * (Real.logb 2 5 - 8 / 5) <
    (∑ k : Fin 2 → Fin 4, Real.negMulLog (q k)) / Real.log 2
  have hq_nn : ∀ k, 0 ≤ q k := fun _ ↦ ENNReal.toReal_nonneg
  have hq_sum : ∑ k : Fin 2 → Fin 4, q k = 1 := (p₂.map c).sum_toReal_eq_one
  have hq_eq : ∀ k, q k = ∑ v : Fin 2 → Fin 4, if c v = k then (p₂ v).toReal else 0 := fun k ↦
    toReal_map_apply p₂ c k
  let pts03 : Finset (Fin 2 → Fin 4) :=
    Finset.univ.filter fun v ↦ v 0 ∈ indepBox 0 ∧ v 1 ∈ indepBox 0
  have hpts03_card : pts03.card = 4 := by decide
  have hpts03_wt : ∀ v ∈ pts03, (p₂ v).toReal = 4 / 25 := fun v hv ↦ by
    change ((PMF.pi fun _ : Fin 2 ↦ errW) v).toReal = 4 / 25
    rw [p2_apply_toReal]
    have hpw : ∀ v ∈ pts03, pairWeight v = 16 := by decide
    rw [hpw v hv]
    norm_num
  have h3gt := logb_two_three_gt
  have h3lt := logb_two_three_lt
  have h5gt := logb_two_five_gt
  have h5lt := logb_two_five_lt
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  by_cases hbig25 : ∃ k₀ : Fin 2 → Fin 4, 2 / 5 < q k₀
  · obtain ⟨k₀, hk₀⟩ := hbig25
    obtain ⟨i₀, j₀, hbox₀⟩ := color_class_boxes c k₀
    have hi₀j₀ : i₀ = 0 ∧ j₀ = 0 := by
      by_contra hnot
      have hle : q k₀ ≤ 2 / 5 := by
        rw [hq_eq k₀]
        exact (sum_class_le_bound (hbox₀ ·) (boxWeight_le_40 i₀ j₀ hnot)).trans_eq (by norm_num)
      linarith
    rcases hi₀j₀ with ⟨rfl, rfl⟩
    let S₀ : Finset (Fin 2 → Fin 4) := Finset.univ.filter fun v ↦ c v = k₀
    have hS₀_sub : S₀ ⊆ pts03 := fun v hv ↦ by
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [pts03, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbox₀ v hv
    have hqk₀_card : q k₀ = (S₀.card : ℝ) * (4 / 25) := by
      rw [hq_eq k₀, ← Finset.sum_filter]
      change ∑ v ∈ S₀, (p₂ v).toReal = _
      rw [Finset.sum_congr rfl fun v hv ↦ hpts03_wt v (hS₀_sub hv), Finset.sum_const, nsmul_eq_mul]
    have hcard_gt2 : 2 < S₀.card := by
      have : (2 / 5 : ℝ) < (S₀.card : ℝ) * (4 / 25) := hqk₀_card ▸ hk₀
      have : (2 : ℝ) < S₀.card := by linarith
      exact_mod_cast this
    have hcard_le4 : S₀.card ≤ 4 := (Finset.card_le_card hS₀_sub).trans_eq hpts03_card
    have hcard_cases : S₀.card = 3 ∨ S₀.card = 4 := by omega
    rcases hcard_cases with hcard3 | hcard4
    · have hS₀_diff : (pts03 \ S₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hS₀_sub, hpts03_card, hcard3]
      obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hS₀_diff
      have hother_le : ∀ k ≠ k₀, q k ≤ 1 / 4 := fun k hk ↦ by
        obtain ⟨i, j, hbox⟩ := color_class_boxes c k
        rw [hq_eq k]
        refine (sum_class_le_bound (fun v hv ↦ ?_) (boxWeight_diff_three_le_25 p₀ i j)).trans_eq
          (by norm_num)
        refine ⟨(hbox v hv).1, (hbox v hv).2, ?_⟩
        by_cases hpts : v ∈ pts03
        · right
          by_contra hne
          have hvS₀ : v ∈ S₀ := by
            by_contra hnot
            exact hne (Finset.mem_singleton.mp (hp₀_eq ▸ Finset.mem_sdiff.mpr ⟨hpts, hnot⟩))
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hvS₀
          exact hk (hv.symm.trans hvS₀)
        · left
          simpa [pts03] using hpts
      have hqk₀_val : q k₀ = 12 / 25 := by rw [hqk₀_card, hcard3]; norm_num
      have hrest_sum : ∑ k ∈ Finset.univ.erase k₀, q k = 13 / 25 := by
        have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ k₀)
        rw [hq_sum, hqk₀_val] at hsplit; linarith
      have hrest_ge : ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k) ≥
          (13 / 25 : ℝ) * (-Real.log (1 / 4 : ℝ)) := by
        calc ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k)
            ≥ ∑ k ∈ Finset.univ.erase k₀, q k * (-Real.log (1 / 4 : ℝ)) :=
              Finset.sum_le_sum fun k hk ↦
                negMulLog_ge_mul_neg_log (hq_nn k) (hother_le k (Finset.ne_of_mem_erase hk))
                  (by norm_num)
          _ = (13 / 25 : ℝ) * (-Real.log (1 / 4 : ℝ)) := by rw [← Finset.sum_mul, hrest_sum]
      have hdiv_ge : (∑ k : Fin 2 → Fin 4, Real.negMulLog (q k)) / Real.log 2 ≥
          (24 / 25 : ℝ) * Real.logb 2 5 + 2 / 25 - (12 / 25 : ℝ) * Real.logb 2 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hsum_ge : Real.negMulLog (12 / 25 : ℝ) + (13 / 25 : ℝ) * (-Real.log (1 / 4 : ℝ)) ≤
            Real.negMulLog (q k₀) + ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k) := by
          rw [hqk₀_val]; linarith
        have hlhs : (Real.negMulLog (12 / 25 : ℝ) + (13 / 25 : ℝ) * (-Real.log (1 / 4 : ℝ))) /
              Real.log 2 =
            (24 / 25 : ℝ) * Real.logb 2 5 + 2 / 25 - (12 / 25 : ℝ) * Real.logb 2 3 := by
          rw [add_div, negMulLog_eq_neg_mul_logb, mul_div_assoc, show (-Real.log (1 / 4 : ℝ)) /
              Real.log 2 = -Real.logb 2 (1 / 4 : ℝ) by rw [Real.logb]; ring]
          have h1225 : Real.logb 2 (12 / 25 : ℝ) = 2 + Real.logb 2 3 - 2 * Real.logb 2 5 := by
            rw [Real.logb_div (by norm_num) (by norm_num), show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
              show (25 : ℝ) = 5 ^ 2 by norm_num, Real.logb_mul (by positivity) (by positivity),
              Real.logb_pow, Real.logb_pow, hlog2_1]; ring
          have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
            rw [one_div, Real.logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2_1]
            norm_num
          rw [h1225, h14]; ring
        exact hlhs ▸ div_le_div_of_nonneg_right hsum_ge hlog2.le
      linarith
    · have hS₀_eq : S₀ = pts03 := Finset.eq_of_subset_of_card_le hS₀_sub (by omega)
      have hother_le : ∀ k ≠ k₀, q k ≤ 9 / 100 := fun k hk ↦ by
        obtain ⟨i, j, hbox⟩ := color_class_boxes c k
        rw [hq_eq k]
        refine (sum_class_le_bound (fun v hv ↦ ?_) (boxWeight_diff_pts03_le_9 i j)).trans_eq
          (by norm_num)
        refine ⟨(hbox v hv).1, (hbox v hv).2, fun h ↦ ?_⟩
        have hv_pts : v ∈ S₀ := hS₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hv_pts
        exact hk (hv.symm.trans hv_pts)
      have hqk₀_val : q k₀ = 16 / 25 := by rw [hqk₀_card, hcard4]; norm_num
      have hrest_sum : ∑ k ∈ Finset.univ.erase k₀, q k = 9 / 25 := by
        have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ k₀)
        rw [hq_sum, hqk₀_val] at hsplit; linarith
      have hrest_ge : ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k) ≥
          (9 / 25 : ℝ) * (-Real.log (9 / 100 : ℝ)) := by
        calc ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k)
            ≥ ∑ k ∈ Finset.univ.erase k₀, q k * (-Real.log (9 / 100 : ℝ)) :=
              Finset.sum_le_sum fun k hk ↦
                negMulLog_ge_mul_neg_log (hq_nn k) (hother_le k (Finset.ne_of_mem_erase hk))
                  (by norm_num)
          _ = (9 / 25 : ℝ) * (-Real.log (9 / 100 : ℝ)) := by rw [← Finset.sum_mul, hrest_sum]
      have hdiv_ge : (∑ k : Fin 2 → Fin 4, Real.negMulLog (q k)) / Real.log 2 ≥
          2 * Real.logb 2 5 - 46 / 25 - (18 / 25 : ℝ) * Real.logb 2 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hsum_ge : Real.negMulLog (16 / 25 : ℝ) + (9 / 25 : ℝ) * (-Real.log (9 / 100 : ℝ)) ≤
            Real.negMulLog (q k₀) + ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k) := by
          rw [hqk₀_val]; linarith
        have hlhs : (Real.negMulLog (16 / 25 : ℝ) + (9 / 25 : ℝ) * (-Real.log (9 / 100 : ℝ))) /
              Real.log 2 =
            2 * Real.logb 2 5 - 46 / 25 - (18 / 25 : ℝ) * Real.logb 2 3 := by
          rw [add_div, negMulLog_eq_neg_mul_logb, mul_div_assoc, show (-Real.log (9 / 100 : ℝ)) /
              Real.log 2 = -Real.logb 2 (9 / 100 : ℝ) by rw [Real.logb]; ring]
          have h1625 : Real.logb 2 (16 / 25 : ℝ) = 4 - 2 * Real.logb 2 5 := by
            rw [Real.logb_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
              show (25 : ℝ) = 5 ^ 2 by norm_num, Real.logb_pow, Real.logb_pow, hlog2_1]; norm_num
          have h9100 : Real.logb 2 (9 / 100 : ℝ) =
              2 * Real.logb 2 3 - (2 + 2 * Real.logb 2 5) := by
            rw [Real.logb_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
              show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.logb_mul (by positivity)
              (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2_1]; ring
          rw [h1625, h9100]; ring
        exact hlhs ▸ div_le_div_of_nonneg_right hsum_ge hlog2.le
      linarith
  · push Not at hbig25
    let big : Finset (Fin 2 → Fin 4) := Finset.univ.filter fun k ↦ 1 / 3 < q k
    have hbig_card_le : big.card ≤ 2 := by
      by_contra hgt
      have hge3 : (3 : ℝ) ≤ big.card := by exact_mod_cast (by omega : 3 ≤ big.card)
      have hsum_gt : (big.card : ℝ) * (1 / 3) < ∑ k ∈ big, q k := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
          fun k hk ↦ (Finset.mem_filter.mp hk).2
      have hsub : ∑ k ∈ big, q k ≤ 1 := by
        rw [← hq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hq_nn k
      linarith
    have h13 : -Real.log (1 / 3 : ℝ) / Real.log 2 = Real.logb 2 3 := by
      rw [one_div, Real.log_inv, neg_neg, Real.logb]
    have hf13 : Real.negMulLog (1 / 3 : ℝ) / Real.log 2 = (1 / 3 : ℝ) * Real.logb 2 3 := by
      rw [negMulLog_eq_neg_mul_logb, one_div, Real.logb_inv]; ring
    have hf15 : Real.negMulLog (1 / 5 : ℝ) / Real.log 2 = (1 / 5 : ℝ) * Real.logb 2 5 := by
      rw [negMulLog_eq_neg_mul_logb, one_div, Real.logb_inv]; ring
    have hf25 : Real.negMulLog (2 / 5 : ℝ) / Real.log 2 = (2 / 5 : ℝ) * (Real.logb 2 5 - 1) := by
      rw [negMulLog_eq_neg_mul_logb, Real.logb_div (by norm_num) (by norm_num), hlog2_1]; ring
    interval_cases hcard : big.card
    · have hsmall : ∀ k, q k ≤ 1 / 3 := fun k ↦ by
        by_contra hgt
        push Not at hgt
        have hpos : 0 < big.card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨mem_univ k, hgt⟩⟩
        omega
      have hsum_ge : -Real.log (1 / 3 : ℝ) ≤ ∑ k : Fin 2 → Fin 4, Real.negMulLog (q k) := by
        calc -Real.log (1 / 3 : ℝ) = ∑ k : Fin 2 → Fin 4, q k * (-Real.log (1 / 3 : ℝ)) := by
              rw [← Finset.sum_mul, hq_sum, one_mul]
          _ ≤ ∑ k : Fin 2 → Fin 4, Real.negMulLog (q k) := Finset.sum_le_sum fun k _ ↦
              negMulLog_ge_mul_neg_log (hq_nn k) (hsmall k) (by norm_num)
      have hdiv_ge : Real.logb 2 3 ≤
          (∑ k : Fin 2 → Fin 4, Real.negMulLog (q k)) / Real.log 2 :=
        h13 ▸ div_le_div_of_nonneg_right hsum_ge hlog2.le
      linarith
    · obtain ⟨k₁, hk₁_eq⟩ := Finset.card_eq_one.mp hcard
      have hk₁_lo : 1 / 3 ≤ q k₁ :=
        (Finset.mem_filter.mp (hk₁_eq ▸ Finset.mem_singleton_self k₁)).2.le
      have hk₁_hi : q k₁ ≤ 2 / 5 := hbig25 k₁
      have hother_le : ∀ k ∈ Finset.univ.erase k₁, q k ≤ 1 / 3 := fun k hk ↦ by
        by_contra hgt
        push Not at hgt
        have hmem : k ∈ ({k₁} : Finset (Fin 2 → Fin 4)) :=
          hk₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
        exact Finset.ne_of_mem_erase hk (Finset.mem_singleton.mp hmem)
      have hrest_sum : 3 / 5 ≤ ∑ k ∈ Finset.univ.erase k₁, q k := by
        have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ k₁)
        linarith
      have hsum_ge : min (Real.negMulLog (1 / 3 : ℝ)) (Real.negMulLog (2 / 5 : ℝ)) +
            (3 / 5 : ℝ) * (-Real.log (1 / 3 : ℝ)) ≤
          ∑ k : Fin 2 → Fin 4, Real.negMulLog (q k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
        have hk₁_min := min_negMulLog_le_of_mem_Icc (by norm_num) hk₁_lo hk₁_hi
        have hrest_ge : (3 / 5 : ℝ) * (-Real.log (1 / 3 : ℝ)) ≤
            ∑ k ∈ Finset.univ.erase k₁, Real.negMulLog (q k) := by
          have hlog3_nn : 0 ≤ -Real.log (1 / 3 : ℝ) := by
            rw [one_div, Real.log_inv, neg_neg]; exact Real.log_nonneg (by norm_num)
          calc (3 / 5 : ℝ) * (-Real.log (1 / 3 : ℝ))
              ≤ (∑ k ∈ Finset.univ.erase k₁, q k) * (-Real.log (1 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hrest_sum hlog3_nn
            _ = ∑ k ∈ Finset.univ.erase k₁, q k * (-Real.log (1 / 3 : ℝ)) := Finset.sum_mul _ _ _
            _ ≤ ∑ k ∈ Finset.univ.erase k₁, Real.negMulLog (q k) :=
                Finset.sum_le_sum fun k hk ↦
                  negMulLog_ge_mul_neg_log (hq_nn k) (hother_le k hk) (by norm_num)
        linarith
      have hdiv_ge : min ((1 / 3 : ℝ) * Real.logb 2 3) ((2 / 5 : ℝ) * (Real.logb 2 5 - 1)) +
            (3 / 5 : ℝ) * Real.logb 2 3 ≤
          (∑ k : Fin 2 → Fin 4, Real.negMulLog (q k)) / Real.log 2 := by
        have hmin_div : (min (Real.negMulLog (1 / 3 : ℝ)) (Real.negMulLog (2 / 5 : ℝ)) +
              (3 / 5 : ℝ) * (-Real.log (1 / 3 : ℝ))) / Real.log 2 =
            min ((1 / 3 : ℝ) * Real.logb 2 3) ((2 / 5 : ℝ) * (Real.logb 2 5 - 1)) +
              (3 / 5 : ℝ) * Real.logb 2 3 := by
          rw [add_div, mul_div_assoc, h13, min_div_nonneg hlog2.le, hf13, hf25]
        exact hmin_div ▸ div_le_div_of_nonneg_right hsum_ge hlog2.le
      refine lt_of_lt_of_le ?_ hdiv_ge
      rw [← sub_lt_iff_lt_add, lt_min_iff]
      constructor <;> linarith
    · obtain ⟨k₁, k₂, hne, hbig_eq⟩ := Finset.card_eq_two.mp hcard
      have hk₁_mem : k₁ ∈ big := hbig_eq ▸ Finset.mem_insert_self k₁ {k₂}
      have hk₂_mem : k₂ ∈ big :=
        hbig_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂)
      have hk₁_lo : 1 / 3 ≤ q k₁ := (Finset.mem_filter.mp hk₁_mem).2.le
      have hk₂_lo : 1 / 3 ≤ q k₂ := (Finset.mem_filter.mp hk₂_mem).2.le
      have hk₁_hi : q k₁ ≤ 2 / 5 := hbig25 k₁
      have hk₂_hi : q k₂ ≤ 2 / 5 := hbig25 k₂
      let rem := Finset.univ \ big
      have hsum_split : q k₁ + q k₂ + ∑ k ∈ rem, q k = 1 := by
        have hpart := Finset.sum_sdiff (s₁ := big) (s₂ := Finset.univ) (Finset.subset_univ big)
          (f := q)
        rw [hq_sum, hbig_eq, Finset.sum_pair hne] at hpart
        dsimp [rem]; rw [hbig_eq]; linarith
      set Srem : ℝ := ∑ k ∈ rem, q k
      have hSrem_lo : 1 / 5 ≤ Srem := by dsimp [Srem]; linarith
      have hSrem_hi : Srem ≤ 1 / 3 := by dsimp [Srem]; linarith
      have hSrem_pos : 0 < Srem := by linarith
      have hrem_ge : Real.negMulLog Srem ≤ ∑ k ∈ rem, Real.negMulLog (q k) := by
        calc Real.negMulLog Srem = Srem * (-Real.log Srem) := by rw [Real.negMulLog_def]; ring
          _ = ∑ k ∈ rem, q k * (-Real.log Srem) := by rw [← Finset.sum_mul]
          _ ≤ ∑ k ∈ rem, Real.negMulLog (q k) := Finset.sum_le_sum fun k hk ↦
              negMulLog_ge_mul_neg_log (hq_nn k)
                (Finset.single_le_sum (fun j _ ↦ hq_nn j) hk) hSrem_pos
      have hsplit_ent : ∑ k : Fin 2 → Fin 4, Real.negMulLog (q k) =
          Real.negMulLog (q k₁) + Real.negMulLog (q k₂) + ∑ k ∈ rem, Real.negMulLog (q k) := by
        have hpart := Finset.sum_sdiff (s₁ := big) (s₂ := Finset.univ) (Finset.subset_univ big)
          (f := fun k ↦ Real.negMulLog (q k))
        rw [hbig_eq, Finset.sum_pair hne] at hpart
        dsimp [rem]; rw [hbig_eq]; linarith
      have hsum_ge : 2 * min (Real.negMulLog (1 / 3 : ℝ)) (Real.negMulLog (2 / 5 : ℝ)) +
            min (Real.negMulLog (1 / 5 : ℝ)) (Real.negMulLog (1 / 3 : ℝ)) ≤
          ∑ k : Fin 2 → Fin 4, Real.negMulLog (q k) := by
        have hk₁_min := min_negMulLog_le_of_mem_Icc (by norm_num) hk₁_lo hk₁_hi
        have hk₂_min := min_negMulLog_le_of_mem_Icc (by norm_num) hk₂_lo hk₂_hi
        have hS_min := min_negMulLog_le_of_mem_Icc (by norm_num) hSrem_lo hSrem_hi
        linarith
      have hdiv_ge : 2 * min ((1 / 3 : ℝ) * Real.logb 2 3) ((2 / 5 : ℝ) * (Real.logb 2 5 - 1)) +
            min ((1 / 5 : ℝ) * Real.logb 2 5) ((1 / 3 : ℝ) * Real.logb 2 3) ≤
          (∑ k : Fin 2 → Fin 4, Real.negMulLog (q k)) / Real.log 2 := by
        have hmin_div : (2 * min (Real.negMulLog (1 / 3 : ℝ)) (Real.negMulLog (2 / 5 : ℝ)) +
              min (Real.negMulLog (1 / 5 : ℝ)) (Real.negMulLog (1 / 3 : ℝ))) / Real.log 2 =
            2 * min ((1 / 3 : ℝ) * Real.logb 2 3) ((2 / 5 : ℝ) * (Real.logb 2 5 - 1)) +
              min ((1 / 5 : ℝ) * Real.logb 2 5) ((1 / 3 : ℝ) * Real.logb 2 3) := by
          rw [add_div, mul_div_assoc, min_div_nonneg hlog2.le, min_div_nonneg hlog2.le,
            hf13, hf25, hf15]
        exact hmin_div ▸ div_le_div_of_nonneg_right hsum_ge hlog2.le
      refine lt_of_lt_of_le ?_ hdiv_ge
      set m₁ := min ((1 / 3 : ℝ) * Real.logb 2 3) ((2 / 5 : ℝ) * (Real.logb 2 5 - 1))
      set m₂ := min ((1 / 5 : ℝ) * Real.logb 2 5) ((1 / 3 : ℝ) * Real.logb 2 3)
      have hm₁ : ∃ x, (x = (1 / 3 : ℝ) * Real.logb 2 3 ∨
          x = (2 / 5 : ℝ) * (Real.logb 2 5 - 1)) ∧ m₁ = x := by
        rcases min_cases ((1 / 3 : ℝ) * Real.logb 2 3) ((2 / 5 : ℝ) * (Real.logb 2 5 - 1)) with
          ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      have hm₂ : ∃ y, (y = (1 / 5 : ℝ) * Real.logb 2 5 ∨ y = (1 / 3 : ℝ) * Real.logb 2 3) ∧
          m₂ = y := by
        rcases min_cases ((1 / 5 : ℝ) * Real.logb 2 5) ((1 / 3 : ℝ) * Real.logb 2 3) with
          ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      rcases hm₁ with ⟨x, hx | hx, hmx⟩ <;> rcases hm₂ with ⟨y, hy | hy, hmy⟩ <;>
        rw [hmx, hmy, hx, hy] <;> linarith

end OrPowLowerBound

/-! ### 4. Counterexamples and Repaired Uniform Upper Bound -/

section ErrataDisproofs

/-- Strict reversal of the finite-blocklength inequality
$\sum_z Q_2(z) H_\chi((G^f_z)^{\vee 2}) < H_\chi(\bigvee_z (G^f_z)^{\vee 2 Q_2(z)})$ on the
source model `(errPXY, errF, errG)` at blocklength $n = 2$ and balanced empirical type `errQ2`
($Q_2 = (1/2, 1/2)$). -/
theorem eq_proofA38_counterexample :
    ∑ a : Bool, ((errQ2.count a : ℝ) / 2) *
        chromaticEntropy ((auxGraph errPXY errF errG a).orPow 2)
          (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG a) <
      chromaticEntropy
        (SimpleGraph.piOrProd fun a : Bool ↦ (auxGraph errPXY errF errG a).orPow (errQ2.count a))
        (PMF.pi fun a : Bool ↦ PMF.pi fun _ : Fin (errQ2.count a) ↦ auxGraphPMF errPXY errG a) :=
  by
    rw [chromaticEntropy_typeFiber_err_two, Fintype.sum_bool]
    have hbot : chromaticEntropy ((auxGraph errPXY errF errG true).orPow 2)
        (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG true) = 0 := by
      have h0 : (auxGraph errPXY errF errG true).orPow 2 = ⊥ := by
        rw [auxGraph_err_true]
        ext u v
        simp [SimpleGraph.orPow_adj]
      rw [h0, chromaticEntropy_bot]
    rw [hbot, mul_zero, zero_add, errQ2_count, Nat.cast_one]
    have hle := chromaticEntropy_pathGraph4_orPow_two_le
    rw [← auxGraph_err_false, ← auxGraphPMF_err_false] at hle
    have h3gt := logb_two_three_gt
    linarith

/-- Strict gap inequality on `(errPXY, errF, errG)` at $n = 2$ and `errQ2`: setting
$\epsilon_2 \doteq \max_{z \in \mathrm{Bool}} (\frac{1}{2} H_\chi((G^f_z)^{\vee 2}) -
H_\kappa(G^f_z))$, we have $\epsilon_2 > 0$ and $\sum_z Q_2(z) H_\chi((G^f_z)^{\vee 2}) <
2 \sum_z Q_2(z) H_\kappa(G^f_z) + 2 \epsilon_2$. -/
theorem eq_proofA39_counterexample :
    let gap : Bool → ℝ := fun z ↦
      (1 / 2 : ℝ) * chromaticEntropy ((auxGraph errPXY errF errG z).orPow 2)
        (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG z) -
        kornerEntropy (auxGraph errPXY errF errG z) (auxGraphPMF errPXY errG z)
    let eps2 : ℝ := max (gap false) (gap true)
    0 < eps2 ∧
      ∑ a : Bool, ((errQ2.count a : ℝ) / 2) *
          chromaticEntropy ((auxGraph errPXY errF errG a).orPow 2)
            (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG a) <
        (2 : ℝ) * (∑ a : Bool, ((errQ2.count a : ℝ) / 2) *
          kornerEntropy (auxGraph errPXY errF errG a) (auxGraphPMF errPXY errG a)) +
          (2 : ℝ) * eps2 := by
  intro gap eps2
  have hfalse_or : chromaticEntropy ((auxGraph errPXY errF errG false).orPow 2)
      (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG false) >
      2 * (Real.logb 2 5 - 8 / 5) := by
    rw [auxGraph_err_false, auxGraphPMF_err_false]
    exact two_mul_kornerEntropy_lt_chromaticEntropy_pathGraph4_orPow_two
  have hfalse_k : kornerEntropy (auxGraph errPXY errF errG false) (auxGraphPMF errPXY errG false) ≤
      Real.logb 2 5 - 8 / 5 := by
    rw [auxGraph_err_false, auxGraphPMF_err_false]
    exact kornerEntropy_pathGraph4_errW_le
  have htrue_or : chromaticEntropy ((auxGraph errPXY errF errG true).orPow 2)
      (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG true) = 0 := by
    have h0 : (auxGraph errPXY errF errG true).orPow 2 = ⊥ := by
      rw [auxGraph_err_true]
      ext u v
      simp [SimpleGraph.orPow_adj]
    rw [h0, chromaticEntropy_bot]
  have htrue_k : kornerEntropy (auxGraph errPXY errF errG true) (auxGraphPMF errPXY errG true) =
      0 := by
    rw [auxGraph_err_true, kornerEntropy_bot]
  have hgap_false : 0 < gap false := by
    dsimp [gap]
    linarith
  have hgap_true : gap true = 0 := by
    dsimp [gap]
    rw [htrue_or, htrue_k]
    ring
  have heps2_eq : eps2 = gap false := max_eq_left (hgap_true ▸ hgap_false.le)
  have heps2_pos : 0 < eps2 := heps2_eq ▸ hgap_false
  refine ⟨heps2_pos, ?_⟩
  rw [Fintype.sum_bool, Fintype.sum_bool, htrue_or, htrue_k, errQ2_count, Nat.cast_one,
    mul_zero, zero_add, heps2_eq]
  dsimp [gap]
  have hkh : (0 : ℝ) <
      (1 / 2 : ℝ) * chromaticEntropy ((auxGraph errPXY errF errG false).orPow 2)
        (PMF.pi fun _ : Fin 2 ↦ auxGraphPMF errPXY errG false) -
      kornerEntropy (auxGraph errPXY errF errG false) (auxGraphPMF errPXY errG false) := by
    linarith
  have hhk_nonneg : 0 ≤ kornerEntropy (auxGraph errPXY errF errG false)
      (auxGraphPMF errPXY errG false) := kornerEntropy_nonneg _ _
  linarith

/-- Uniform $n$-type chromatic-entropy upper bound instantiated on the model `(errPXY, errF,
errG)`: for any $\varepsilon > 0$, there exists $N \ge 1$ such that for all $n \ge N$ and every
empirical type $k$ of size $n$, $H_\chi(\bigvee_z (G^f_z)^{\vee k(z)}) \le \sum_z k(z)
H_\kappa(G^f_z) + n \varepsilon$. -/
theorem proofA3_repaired_uniform_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k : EmpType Bool n,
      chromaticEntropy
        (SimpleGraph.piOrProd fun a : Bool ↦ (auxGraph errPXY errF errG a).orPow (k.count a))
        (PMF.pi fun a : Bool ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF errPXY errG a) ≤
        (∑ a : Bool, (k.count a : ℝ) *
          kornerEntropy (auxGraph errPXY errF errG a) (auxGraphPMF errPXY errG a)) +
          (n : ℝ) * ε := by
  obtain ⟨N, hN, huni⟩ := exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le
    (fun a : Bool ↦ auxGraph errPXY errF errG a) (fun a : Bool ↦ auxGraphPMF errPXY errG a) hε
  exact ⟨N, hN, fun n hn k ↦ huni n hn k.count k.sum_eq⟩

end ErrataDisproofs

end Papers.arxiv_2211_03649

end
