module

public import Papers.arxiv_2206_09390.NestedEndpoints
public import Papers.arxiv_2206_09390.LowerBound

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Minimax Theorem, Corollary, and Errata Counterexamples

Combines the uniform risk bound of `NestedEndpoints` (`asymptoticRisk_nestedProcedure_le_all`) and
the state-budget bound of `NestedMachine` (`card_nestedState_le`) via state-space padding
(`embedProcedure`) to prove **Theorem 1** (`thm:good_det`: $R(S) = O(1/S)$) and **Corollary 1**
($R(S) = \Theta(1/S)$ using `minimaxRisk_ge_inv` from `LowerBound`), together with explicit
counterexamples for the two arithmetic/typographical errata in `arXiv:2206.09390v1`.

## Main declarations

* `Papers.arxiv_2206_09390.embedProcedure`: embeds an $S$-state estimation procedure into a larger
  state budget $S' \ge S$ while preserving `asymptoticRisk` pointwise on $[0, 1]$.
* `Papers.arxiv_2206_09390.minimaxRisk_le_const_div`: concrete bound $R(S) \le C / S$ for all
  sufficiently large $S$.
* `Papers.arxiv_2206_09390.isBigO_minimaxRisk`: **Theorem 1** (`thm:good_det`),
  $R(S) = O(1/S)$.
* `Papers.arxiv_2206_09390.isTheta_minimaxRisk`: **Corollary 1**, $R(S) = \Theta(1/S)$.
* `Papers.arxiv_2206_09390.lem_close_hyp_displayed_counterexample`: full literal disproof of the
  displayed error-probability bound in Lemma 6 (`lem:close_hyp`, line 560) at
  $K = 2^{30}, p = 2/K, q = 1/K, N = 2^{44}$.
* `Papers.arxiv_2206_09390.eq_Ssum_displayed_counterexample`: counterexample showing that
  $\sum_{k=1}^K N_k \le 6(K+2)^2 \log_2(2e/\varepsilon)$ (`eq:Ssum`, line 347 & 653) fails
  for $K = 14$, $\varepsilon = 4/9$ without the extra factor of $e$ in $\log_2(2e^2/\varepsilon)$.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 1 (Theorem 1 / `thm:good_det`, lines 130–134): `minimaxRisk_le_const_div`,
  `isBigO_minimaxRisk`.
* Section 1 (Corollary 1, lines 135–140): `isTheta_minimaxRisk`.
* Appendix A (`lem:close_hyp`, line 560) & Section 2 / Appendix B (`eq:Ssum`, lines 347 & 653):
  `lem_close_hyp_displayed_counterexample`, `eq_Ssum_displayed_counterexample`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset Asymptotics

namespace Papers.arxiv_2206_09390

/-! ### 1. State-Budget Padding (`embedProcedure`) -/

/-- Pad an $S$-state estimation procedure (`S ≤ S'`) to an `S'`-state estimation procedure by
routing unreachable states `S ≤ i` back to `proc.s_init` and keeping estimates identical on `Fin S`.
This preserves every finite-horizon and asymptotic risk value for `θ ∈ [0, 1]`. -/
@[expose] noncomputable def embedProcedure {S S' : ℕ} (hSS' : S ≤ S')
    (proc : EstimationProcedure S) : EstimationProcedure S' where
  s_init := Fin.castLE hSS' proc.s_init
  update i b :=
    if h : i.val < S then
      Fin.castLE hSS' (proc.update ⟨i.val, h⟩ b)
    else
      Fin.castLE hSS' proc.s_init
  est i :=
    if h : i.val < S then
      proc.est ⟨i.val, h⟩
    else
      proc.est proc.s_init
  est_mem i := by
    split_ifs
    · exact proc.est_mem _
    · exact proc.est_mem _

private lemma embedProcedure_transitionMatrix_castLE {S S' : ℕ} (hSS' : S ≤ S')
    (proc : EstimationProcedure S) (θ : ℝ) (i j : Fin S) :
    transitionMatrix (embedProcedure hSS' proc).update θ
      (Fin.castLE hSS' i) (Fin.castLE hSS' j) =
      transitionMatrix proc.update θ i j := by
  have hi : (Fin.castLE hSS' i).val < S := i.isLt
  have hcast : ∀ x : Bool,
      ((if h : (Fin.castLE hSS' i).val < S then
          Fin.castLE hSS' (proc.update ⟨(Fin.castLE hSS' i).val, h⟩ x)
        else Fin.castLE hSS' proc.s_init) = Fin.castLE hSS' j) ↔
        (proc.update i x = j) := by
    intro x
    simp only [hi, ↓reduceDIte]
    have hieq : (⟨(Fin.castLE hSS' i).val, hi⟩ : Fin S) = i := Fin.ext rfl
    rw [hieq]
    constructor
    · intro h; exact Fin.castLE_injective hSS' h
    · intro h; exact congrArg (Fin.castLE hSS') h
  simp only [transitionMatrix_apply, embedProcedure, hcast]

private lemma embedProcedure_transitionMatrix_eq_zero_of_not_lt {S S' : ℕ} (hSS' : S ≤ S')
    (proc : EstimationProcedure S) (θ : ℝ) (i : Fin S) (j : Fin S') (hj : ¬ j.val < S) :
    transitionMatrix (embedProcedure hSS' proc).update θ (Fin.castLE hSS' i) j = 0 := by
  have hi : (Fin.castLE hSS' i).val < S := i.isLt
  have hne : ∀ x : Bool,
      (if h : (Fin.castLE hSS' i).val < S then
        Fin.castLE hSS' (proc.update ⟨(Fin.castLE hSS' i).val, h⟩ x)
       else Fin.castLE hSS' proc.s_init) ≠ j := by
    intro x h
    simp only [hi, ↓reduceDIte] at h
    have hlt := congrArg Fin.val h
    simp only [Fin.val_castLE] at hlt
    exact hj (hlt ▸ (proc.update ⟨(Fin.castLE hSS' i).val, hi⟩ x).isLt)
  simp only [transitionMatrix_apply, embedProcedure, hne false, hne true, ↓reduceIte, add_zero]

private lemma embedProcedure_pow_transitionMatrix_castLE {S S' : ℕ} (hSS' : S ≤ S')
    (proc : EstimationProcedure S) (θ : ℝ) (n : ℕ) (i : Fin S) :
    (∀ j : Fin S,
      (transitionMatrix (embedProcedure hSS' proc).update θ ^ n)
        (Fin.castLE hSS' i) (Fin.castLE hSS' j) =
        (transitionMatrix proc.update θ ^ n) i j) ∧
    (∀ j : Fin S', ¬ j.val < S →
      (transitionMatrix (embedProcedure hSS' proc).update θ ^ n)
        (Fin.castLE hSS' i) j = 0) := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      have hij : Fin.castLE hSS' i = Fin.castLE hSS' j ↔ i = j :=
        (Fin.castLE_injective hSS').eq_iff
      simp [hij]
    · simp only [pow_zero, Matrix.one_apply]
      have hne : Fin.castLE hSS' i ≠ j := fun h ↦ hj (h ▸ i.isLt)
      simp [hne]
  | succ n ih =>
    let P := transitionMatrix proc.update θ
    let P' := transitionMatrix (embedProcedure hSS' proc).update θ
    have hsum_cast : ∀ (g : Fin S' → ℝ),
        (∑ y : Fin S', (if y.val < S then g y else 0)) =
          ∑ y : Fin S, g (Fin.castLE hSS' y) := by
      intro g
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (y : Fin S') hy ↦ ⟨y.val, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun y _ ↦ ⟨Fin.castLE hSS' y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩,
          Fin.ext rfl⟩)
        (fun y _ ↦ by congr 1)
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · change (P' ^ (n + 1)) (Fin.castLE hSS' i) (Fin.castLE hSS' j) = (P ^ (n + 1)) i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hcongr : ∑ y : Fin S', (P' ^ n) (Fin.castLE hSS' i) y * P' y (Fin.castLE hSS' j) =
          ∑ y : Fin S', if y.val < S then
            (P' ^ n) (Fin.castLE hSS' i) y * P' y (Fin.castLE hSS' j) else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy
        · rfl
        · rw [(ih i).2 y hy, zero_mul]
      rw [hcongr, hsum_cast]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [P, P']
      rw [(ih i).1 y, embedProcedure_transitionMatrix_castLE hSS' proc θ y j]
    · change (P' ^ (n + 1)) (Fin.castLE hSS' i) j = 0
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y.val < S
      · have hy_eq : y = Fin.castLE hSS' ⟨y.val, hy⟩ := Fin.ext rfl
        dsimp only [P']
        rw [hy_eq, embedProcedure_transitionMatrix_eq_zero_of_not_lt hSS' proc θ ⟨y.val, hy⟩ j hj,
          mul_zero]
      · rw [(ih i).2 y hy, zero_mul]

/-- Embedding an $S$-state estimation procedure into `Fin S'` (`S ≤ S'`) preserves `cesaroRiskAt`
at every horizon $n$ and parameter $\theta$. -/
lemma cesaroRiskAt_embedProcedure {S S' : ℕ} (hSS' : S ≤ S') (proc : EstimationProcedure S)
    (θ : ℝ) (n : ℕ) :
    cesaroRiskAt (embedProcedure hSS' proc) θ n = cesaroRiskAt proc θ n := by
  rw [cesaroRiskAt_def, cesaroRiskAt_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs_init : (embedProcedure hSS' proc).s_init = Fin.castLE hSS' proc.s_init := rfl
  rw [hs_init]
  have hzero : ∑ s : Fin S',
      ((transitionMatrix (embedProcedure hSS' proc).update θ ^ i)
        (Fin.castLE hSS' proc.s_init) s) *
        ((embedProcedure hSS' proc).est s - θ) ^ 2 =
      ∑ s : Fin S', if s.val < S then
        ((transitionMatrix (embedProcedure hSS' proc).update θ ^ i)
          (Fin.castLE hSS' proc.s_init) s) *
          ((embedProcedure hSS' proc).est s - θ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · rfl
    · rw [(embedProcedure_pow_transitionMatrix_castLE hSS' proc θ i proc.s_init).2 s hs, zero_mul]
  rw [hzero, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (s : Fin S') hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun s _ ↦ ⟨Fin.castLE hSS' s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩,
      Fin.ext rfl⟩)
    (fun s hs ↦ ?_)
  have hs' : s.val < S := (Finset.mem_filter.mp hs).2
  have hs_eq : Fin.castLE hSS' ⟨s.val, hs'⟩ = s := Fin.ext rfl
  have h1 := (embedProcedure_pow_transitionMatrix_castLE hSS' proc θ i proc.s_init).1 ⟨s.val, hs'⟩
  rw [hs_eq] at h1
  have hest : (embedProcedure hSS' proc).est s = proc.est ⟨s.val, hs'⟩ := by
    simp [embedProcedure, hs']
  rw [h1, hest]

/-- Embedding an $S$-state estimation procedure into `Fin S'` (`S ≤ S'`) preserves `asymptoticRisk`
pointwise for every $\theta \in \mathbb{R}$. -/
theorem asymptoticRisk_embedProcedure {S S' : ℕ} (hSS' : S ≤ S') (proc : EstimationProcedure S)
    (θ : ℝ) :
    asymptoticRisk (embedProcedure hSS' proc) θ = asymptoticRisk proc θ :=
  asymptoticRisk_congr (cesaroRiskAt_embedProcedure hSS' proc θ)

/-! ### 2. Theorem 1 (`thm:good_det`) and Corollary 1 -/

private lemma exp_one_le_256_div_81 : Real.exp 1 ≤ 256 / 81 := by
  have hq : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)] at hq
  calc Real.exp 1 = Real.exp (((4 : ℕ) : ℝ) * (1 / 4 : ℝ)) := by norm_num
    _ = (Real.exp (1 / 4 : ℝ)) ^ 4 := Real.exp_nat_mul (1 / 4) 4
    _ ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith) 4
    _ = 256 / 81 := by norm_num

private noncomputable def nestedLogFactor : ℝ :=
  Real.logb 2 (2 * Real.exp 2 / (1 / 100))

private lemma nestedLogFactor_pos : 0 < nestedLogFactor := by
  dsimp [nestedLogFactor]
  refine Real.logb_pos one_lt_two ?_
  have hexp : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  nlinarith

/-- Explicit constant upper bound for Theorem 1 (`thm:good_det`, line 394): guarantees an
explicit threshold $S_0$ (witnessed in the proof via $S > 150 \cdot \log_2(200 e^2)$) above which
$R(S) \le \frac{168 \cdot \log_2(200 e^2)}{S}$ (with $168 \cdot \log_2(200 e^2) < 2016$). -/
theorem minimaxRisk_le_const_div :
    ∃ S₀ : ℕ, ∀ S : ℕ, S₀ ≤ S →
      minimaxRisk S ≤ (168 * Real.logb 2 (2 * Real.exp 2 / (1 / 100))) / (S : ℝ) := by
  set α : ℝ := 6 * nestedLogFactor
  have hα_pos : 0 < α := by dsimp [α]; exact mul_pos (by norm_num) nestedLogFactor_pos
  obtain ⟨S₀, hS₀⟩ := exists_nat_gt (25 * α)
  refine ⟨max S₀ 1, fun S hS ↦ ?_⟩
  have hS_pos_nat : 0 < S := lt_of_lt_of_le (by omega) (le_max_right S₀ 1 |>.trans hS)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hS_gt : 25 * α < (S : ℝ) :=
    hS₀.trans_le (Nat.cast_le.mpr ((le_max_left S₀ 1).trans hS))
  let M : ℕ := Nat.floor (Real.sqrt ((S : ℝ) / α))
  have hdiv_gt : 25 < (S : ℝ) / α := (lt_div_iff₀ hα_pos).mpr hS_gt
  have hsqrt_gt : 5 < Real.sqrt ((S : ℝ) / α) := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hdiv_gt
  have hM_ge5 : 5 ≤ M := Nat.le_floor hsqrt_gt.le
  let K : ℕ := M - 2
  have hK3 : 3 ≤ K := by omega
  have hK2_eq : (K : ℝ) + 2 = (M : ℝ) := by
    dsimp [K]; rw [Nat.cast_sub (by omega : 2 ≤ M)]; push_cast; ring
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt ((S : ℝ) / α) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hMsq_le : ((M : ℝ)) ^ 2 ≤ (S : ℝ) / α := by
    calc ((M : ℝ)) ^ 2 ≤ (Real.sqrt ((S : ℝ) / α)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_sqrt 2
      _ = (S : ℝ) / α := Real.sq_sqrt (div_nonneg hS_pos.le hα_pos.le)
  let ε : ℝ := 1 / 100
  have hε₀ : 0 < ε := by norm_num
  have hε₁ : ε < 1 / 2 := by norm_num
  have hcard_le_S_real : (Fintype.card (NestedState K ε) : ℝ) ≤ (S : ℝ) := by
    calc (Fintype.card (NestedState K ε) : ℝ)
        ≤ 6 * ((K : ℝ) + 2) ^ 2 * Real.logb 2 (2 * Real.exp 2 / ε) :=
          card_nestedState_le hK3 hε₀ hε₁
      _ = α * ((M : ℝ)) ^ 2 := by dsimp [α, nestedLogFactor, ε]; rw [hK2_eq]; ring
      _ ≤ α * ((S : ℝ) / α) := mul_le_mul_of_nonneg_left hMsq_le hα_pos.le
      _ = (S : ℝ) := mul_div_cancel₀ _ hα_pos.ne'
  have hcard_le_S : Fintype.card (NestedState K ε) ≤ S := by exact_mod_cast hcard_le_S_real
  have hsqrt_lt_M1 : Real.sqrt ((S : ℝ) / α) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM1_le : (M : ℝ) + 1 ≤ (6 / 5 : ℝ) * (M : ℝ) := by
    have : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge5
    linarith
  have hS_le_Msq : (S : ℝ) ≤ (2 * α) * ((M : ℝ)) ^ 2 := by
    have h1 : Real.sqrt ((S : ℝ) / α) < (6 / 5 : ℝ) * (M : ℝ) := hsqrt_lt_M1.trans_le hM1_le
    have h2 : (S : ℝ) / α ≤ ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 := by
      have hsq : (Real.sqrt ((S : ℝ) / α)) ^ 2 ≤ ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
      rwa [Real.sq_sqrt (div_nonneg hS_pos.le hα_pos.le)] at hsq
    have h3 : (S : ℝ) ≤ α * ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 := by
      have h3' := (div_le_iff₀ hα_pos).mp h2
      linarith [h3', show ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 * α = α * ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 by ring]
    have h4 : α * ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 ≤ (2 * α) * ((M : ℝ)) ^ 2 := by
      have hnn : 0 ≤ α * ((M : ℝ)) ^ 2 := by positivity
      linarith [show α * ((6 / 5 : ℝ) * (M : ℝ)) ^ 2 = (36 / 25) * (α * ((M : ℝ)) ^ 2) by ring,
        show (2 * α) * ((M : ℝ)) ^ 2 = 2 * (α * ((M : ℝ)) ^ 2) by ring]
    exact h3.trans h4
  let proc' := embedProcedure hcard_le_S (nestedProcedure hK3 hε₀ hε₁)
  refine minimaxRisk_le_of_procedure proc' fun θ hθ ↦ ?_
  rw [asymptoticRisk_embedProcedure]
  have hrisk := asymptoticRisk_nestedProcedure_le_all hK3 hε₀ hε₁ hθ
  have hC14 : nestedRiskConst ε ≤ 14 := nestedRiskConst_hundredth_lt.le
  have hMpos : (0 : ℝ) < ((M : ℝ)) ^ 2 := by positivity
  calc asymptoticRisk (nestedProcedure hK3 hε₀ hε₁) θ
      ≤ nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := hrisk
    _ ≤ 14 / ((M : ℝ)) ^ 2 := by
        rw [hK2_eq]
        exact div_le_div_of_nonneg_right hC14 hMpos.le
    _ = (14 * (2 * α)) / ((2 * α) * ((M : ℝ)) ^ 2) := by
        field_simp [hα_pos.ne', hMpos.ne']
    _ ≤ (14 * (2 * α)) / (S : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hS_pos hS_le_Msq
    _ = (168 * Real.logb 2 (2 * Real.exp 2 / (1 / 100))) / (S : ℝ) := by
        dsimp [α, nestedLogFactor]; ring

/-- **Theorem 1** (`thm:good_det`, line 132): $R(S) = O(1/S)$. -/
theorem isBigO_minimaxRisk :
    Asymptotics.IsBigO Filter.atTop
      (fun S : ℕ ↦ minimaxRisk S) (fun S : ℕ ↦ (1 : ℝ) / (S : ℝ)) := by
  obtain ⟨S₀, hS₀⟩ := minimaxRisk_le_const_div
  let C : ℝ := 168 * Real.logb 2 (2 * Real.exp 2 / (1 / 100))
  have hC_pos : 0 < C := by
    dsimp [C]; exact mul_pos (by norm_num) nestedLogFactor_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, (eventually_ge_atTop (max S₀ 1)).mono fun S hS ↦ ?_⟩
  have hS1 : 1 ≤ S := (le_max_right S₀ 1).trans hS
  have : NeZero S := ⟨by omega⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_nonneg : 0 ≤ minimaxRisk S := by
    have hlb : 1 / (256 * (S : ℝ)) ≤ minimaxRisk S := minimaxRisk_ge_inv S
    exact le_trans (by positivity) hlb
  have hR_le : minimaxRisk S ≤ C / (S : ℝ) := hS₀ S ((le_max_left S₀ 1).trans hS)
  rw [Real.norm_of_nonneg hR_nonneg, Real.norm_of_nonneg (by positivity)]
  calc minimaxRisk S ≤ C / (S : ℝ) := hR_le
    _ = C * ((1 : ℝ) / (S : ℝ)) := by ring

/-- **Corollary 1** (lines 135–140): combining Theorem 1 ($R(S) = O(1/S)$) with the Leighton–Rivest
lower bound $R(S) \ge \frac{1}{256 S}$ (`minimaxRisk_ge_inv`), we conclude $R(S) = \Theta(1/S)$. -/
theorem isTheta_minimaxRisk :
    Asymptotics.IsTheta Filter.atTop
      (fun S : ℕ ↦ minimaxRisk S) (fun S : ℕ ↦ (1 : ℝ) / (S : ℝ)) := by
  refine ⟨isBigO_minimaxRisk, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨256, (eventually_ge_atTop 1).mono fun S hS ↦ ?_⟩
  have : NeZero S := ⟨by omega⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlb : 1 / (256 * (S : ℝ)) ≤ minimaxRisk S := minimaxRisk_ge_inv S
  have hR_nonneg : 0 ≤ minimaxRisk S := le_trans (by positivity) hlb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hR_nonneg]
  calc (1 : ℝ) / (S : ℝ) = 256 * (1 / (256 * (S : ℝ))) := by field_simp [hS_pos.ne']
    _ ≤ 256 * minimaxRisk S := mul_le_mul_of_nonneg_left hlb (by norm_num)

/-! ### 3. Counterexamples to Displayed Source Discrepancies -/

private lemma log_one_sub_bounds {t : ℝ} (_ht0 : 0 < t) (ht1 : t < 1) :
    t ≤ -Real.log (1 - t) ∧ -Real.log (1 - t) ≤ t / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1t], ?_⟩
  have h := Real.one_sub_inv_le_log_of_pos h1t
  have hid : 1 - (1 - t)⁻¹ = -(t / (1 - t)) := by field_simp [h1t.ne']; ring
  linarith [h, hid]

private lemma runsExit_lower_bound_of_ratio_le {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    (hs2 : s ≤ N - 2) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h1pN : p ^ (N - s) ≤ 1 / 4) (h1qs : (1 - q) ^ (s - 1) ≤ 1 / 4)
    (hL_lt : runsExitLeftProb N s p < 1 / 4) (hR_lt : runsExitRightProb N s q < 1 / 4) :
    (3 / 8) * ((1 - p) ^ (s - 2) / p ^ (N - s - 1)) ≤ runsExitLeftProb N s p ∧
      (3 / 8) * (q ^ (N - s - 1) / (1 - q) ^ (s - 2)) ≤ runsExitRightProb N s q := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set u : ℝ := (1 - p) ^ (s - 2) / p ^ (N - s - 1)
  set v : ℝ := q ^ (N - s - 1) / (1 - q) ^ (s - 2)
  have hu_pos : 0 < u := div_pos (pow_pos h1p _) (pow_pos hp0 _)
  have hv_pos : 0 < v := div_pos (pow_pos hq0 _) (pow_pos h1q _)
  have hL_eq : runsExitLeftProb N s p =
      (1 - p ^ (N - s)) / (1 + 1 / u - p ^ (N - s - 1)) := by
    rw [runsExitLeftProb_def]; dsimp [u]; rw [one_div_div]
  have hR_eq : runsExitRightProb N s q =
      (1 - (1 - q) ^ (s - 1)) / (1 + 1 / v - (1 - q) ^ (s - 2)) := by
    rw [runsExitRightProb_def]; dsimp [v]; rw [one_div_div]
  have hdenL_pos : 0 < 1 + 1 / u - p ^ (N - s - 1) := by
    have hpos := runsExitLeftProb_pos hN hs1 (by omega : s ≤ N - 1) hp0 hp1
    rw [hL_eq] at hpos
    have hnum : 0 < 1 - p ^ (N - s) := by linarith
    by_contra hle; push Not at hle
    exact absurd hpos (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hnum.le hle))
  have hdenR_pos : 0 < 1 + 1 / v - (1 - q) ^ (s - 2) := by
    have hpos := runsExitRightProb_pos hN hs1 (by omega : s ≤ N - 1) hq0 hq1
    rw [hR_eq] at hpos
    have hnum : 0 < 1 - (1 - q) ^ (s - 1) := by linarith
    by_contra hle; push Not at hle
    exact absurd hpos (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hnum.le hle))
  have hu_le : u ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h1u : 1 / u < 1 := (div_lt_one hu_pos).mpr hgt
    have hden2 : 1 + 1 / u - p ^ (N - s - 1) < 2 := by linarith [pow_pos hp0 (N - s - 1)]
    have hlow : (3 / 8 : ℝ) < runsExitLeftProb N s p := by
      rw [hL_eq, show (3 / 8 : ℝ) = (3 / 4) / 2 by norm_num]
      calc (3 / 4 : ℝ) / 2 < (3 / 4) / (1 + 1 / u - p ^ (N - s - 1)) :=
            div_lt_div_of_pos_left (by norm_num) hdenL_pos hden2
        _ ≤ (1 - p ^ (N - s)) / (1 + 1 / u - p ^ (N - s - 1)) :=
            div_le_div_of_nonneg_right (by linarith) hdenL_pos.le
    linarith
  have hv_le : v ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h1v : 1 / v < 1 := (div_lt_one hv_pos).mpr hgt
    have hden2 : 1 + 1 / v - (1 - q) ^ (s - 2) < 2 := by linarith [pow_pos h1q (s - 2)]
    have hlow : (3 / 8 : ℝ) < runsExitRightProb N s q := by
      rw [hR_eq, show (3 / 8 : ℝ) = (3 / 4) / 2 by norm_num]
      calc (3 / 4 : ℝ) / 2 < (3 / 4) / (1 + 1 / v - (1 - q) ^ (s - 2)) :=
            div_lt_div_of_pos_left (by norm_num) hdenR_pos hden2
        _ ≤ (1 - (1 - q) ^ (s - 1)) / (1 + 1 / v - (1 - q) ^ (s - 2)) :=
            div_le_div_of_nonneg_right (by linarith) hdenR_pos.le
    linarith
  refine ⟨?_, ?_⟩
  · have hden_le : 1 + 1 / u - p ^ (N - s - 1) ≤ 2 / u := by
      have h1u : (1 : ℝ) ≤ 1 / u := (one_le_div hu_pos).mpr hu_le
      have hp_nn : 0 ≤ p ^ (N - s - 1) := (pow_pos hp0 _).le
      linarith only [h1u, hp_nn, show 2 / u = 1 / u + 1 / u by ring]
    calc (3 / 8) * u = (3 / 4) / (2 / u) := by field_simp [hu_pos.ne']; ring
      _ ≤ (1 - p ^ (N - s)) / (1 + 1 / u - p ^ (N - s - 1)) :=
          div_le_div₀ (by linarith) (by linarith) hdenL_pos hden_le
      _ = runsExitLeftProb N s p := hL_eq.symm
  · have hden_le : 1 + 1 / v - (1 - q) ^ (s - 2) ≤ 2 / v := by
      have h1v : (1 : ℝ) ≤ 1 / v := (one_le_div hv_pos).mpr hv_le
      have hq_nn : 0 ≤ (1 - q) ^ (s - 2) := (pow_pos h1q _).le
      linarith only [h1v, hq_nn, show 2 / v = 1 / v + 1 / v by ring]
    calc (3 / 8) * v = (3 / 4) / (2 / v) := by field_simp [hv_pos.ne']; ring
      _ ≤ (1 - (1 - q) ^ (s - 1)) / (1 + 1 / v - (1 - q) ^ (s - 2)) :=
          div_le_div₀ (by linarith) (by linarith) hdenR_pos hden_le
      _ = runsExitRightProb N s q := hR_eq.symm

private lemma max_ratio_ge_errorExponent_rpow {N s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 2)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hqp : q < p) :
    (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ≤
      max ((1 - p) ^ (s - 2) / p ^ (N - s - 1)) (q ^ (N - s - 1) / (1 - q) ^ (s - 2)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : q < 1 := hqp.trans hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp1p_lt : p * (1 - p) < 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hq1q_lt : q * (1 - q) < 1 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hlog_p1p_neg : Real.log p + Real.log (1 - p) < 0 := by
    rw [← Real.log_mul hp0.ne' h1p.ne']; exact Real.log_neg (mul_pos hp0 h1p) hp1p_lt
  have hlog_q1q_neg : Real.log q + Real.log (1 - q) < 0 := by
    rw [← Real.log_mul hq0.ne' h1q.ne']; exact Real.log_neg (mul_pos hq0 h1q) hq1q_lt
  have hden_ne : Real.log p + Real.log (1 - p) + (Real.log q + Real.log (1 - q)) ≠ 0 :=
    (add_neg hlog_p1p_neg hlog_q1q_neg).ne
  have hα_id1 : runsStartRatio p q * Real.log (1 - p) -
      (1 - runsStartRatio p q) * Real.log p = -errorExponent p q := by
    rw [runsStartRatio_def, errorExponent_def, Real.log_mul hp0.ne' hq0.ne',
      Real.log_mul hp0.ne' h1p.ne', Real.log_mul hq0.ne' h1q.ne']
    field_simp [hden_ne]; ring
  have hα_id2 : (1 - runsStartRatio p q) * Real.log q -
      runsStartRatio p q * Real.log (1 - q) = -errorExponent p q := by
    rw [runsStartRatio_def, errorExponent_def, Real.log_mul hp0.ne' hq0.ne',
      Real.log_mul hp0.ne' h1p.ne', Real.log_mul hq0.ne' h1q.ne']
    field_simp [hden_ne]; ring
  set Δ : ℝ := ((s - 2 : ℕ) : ℝ) - runsStartRatio p q * ((N : ℝ) - 3)
  have hNs : ((N - s - 1 : ℕ) : ℝ) = (1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ := by
    dsimp [Δ]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub hs1,
      Nat.cast_ofNat]
    ring
  have hs2' : ((s - 2 : ℕ) : ℝ) = runsStartRatio p q * ((N : ℝ) - 3) + Δ := by
    dsimp [Δ]; ring
  have hexp_eq : (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) =
      Real.exp (-errorExponent p q * ((N : ℝ) - 3)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]
  rw [hexp_eq]
  rcases le_total Δ 0 with hΔ | hΔ
  · refine le_trans ?_ (le_max_left _ _)
    rw [← Real.exp_log (div_pos (pow_pos h1p _) (pow_pos hp0 _)), Real.exp_le_exp,
      Real.log_div (pow_ne_zero _ h1p.ne') (pow_ne_zero _ hp0.ne'),
      Real.log_pow, Real.log_pow, hs2', hNs]
    have hid : (runsStartRatio p q * ((N : ℝ) - 3) + Δ) * Real.log (1 - p) -
        ((1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ) * Real.log p =
        -errorExponent p q * ((N : ℝ) - 3) + Δ * (Real.log p + Real.log (1 - p)) := by
      rw [← hα_id1]; ring
    rw [hid]
    have : 0 ≤ Δ * (Real.log p + Real.log (1 - p)) :=
      mul_nonneg_of_nonpos_of_nonpos hΔ hlog_p1p_neg.le
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [← Real.exp_log (div_pos (pow_pos hq0 _) (pow_pos h1q _)), Real.exp_le_exp,
      Real.log_div (pow_ne_zero _ hq0.ne') (pow_ne_zero _ h1q.ne'),
      Real.log_pow, Real.log_pow, hs2', hNs]
    have hid : ((1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ) * Real.log q -
        (runsStartRatio p q * ((N : ℝ) - 3) + Δ) * Real.log (1 - q) =
        -errorExponent p q * ((N : ℝ) - 3) - Δ * (Real.log q + Real.log (1 - q)) := by
      rw [← hα_id2]; ring
    rw [hid]
    have : 0 ≤ -Δ * (Real.log q + Real.log (1 - q)) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hΔ) hlog_q1q_neg.le
    linarith

private lemma exists_strict_witness_of_lt_max {N s : ℕ} (_hN : 4 ≤ N) (_hs1 : 2 ≤ s)
    (_hs2 : s ≤ N - 1) {p q rhs : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hlt : rhs < max (runsExitLeftProb N s p) (runsExitRightProb N s q)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      (θ < q ∧ rhs < runsExitRightProb N s θ) ∨ (p < θ ∧ rhs < runsExitLeftProb N s θ) := by
  rcases lt_max_iff.mp hlt with hL | hR
  · let gL : ℝ → ℝ := fun θ ↦
      ((1 - θ) ^ (s - 2) * (1 - θ ^ (N - s))) /
        (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))
    have hp0 : 0 < p := hq0.trans hqp
    have hden_ne : p ^ (N - s - 1) + (1 - p) ^ (s - 2) -
        p ^ (N - s - 1) * (1 - p) ^ (s - 2) ≠ 0 := (runs_common_denom_pos N s hp0 hp1).ne'
    have hcont : ContinuousAt gL p := by
      dsimp [gL]; fun_prop (disch := exact hden_ne)
    have hgp : gL p = runsExitLeftProb N s p := (runsExitLeftProb_eq_rational N s hp0 hp1).symm
    have hnhds : ∀ᶠ θ in 𝓝 p, rhs < gL θ := hcont.eventually (lt_mem_nhds (hgp ▸ hL))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let θ : ℝ := p + min (δ / 2) ((1 - p) / 2)
    have hθ_gt : p < θ := by
      dsimp [θ]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hp1))]
    have hθ_lt : θ < 1 := by
      dsimp [θ]; linarith [min_le_right (δ / 2) ((1 - p) / 2), sub_pos.mpr hp1]
    have hθ_mem : θ ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hθ_gt)]
      dsimp [θ]; linarith [min_le_left (δ / 2) ((1 - p) / 2)]
    have hθ_eq : gL θ = runsExitLeftProb N s θ :=
      (runsExitLeftProb_eq_rational N s (hp0.trans hθ_gt) hθ_lt).symm
    exact ⟨θ, ⟨hp0.trans hθ_gt, hθ_lt⟩, Or.inr ⟨hθ_gt, hθ_eq ▸ hball hθ_mem⟩⟩
  · let gR : ℝ → ℝ := fun θ ↦
      (θ ^ (N - s - 1) * (1 - (1 - θ) ^ (s - 1))) /
        (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))
    have hq1 : q < 1 := hqp.trans hp1
    have hden_ne : q ^ (N - s - 1) + (1 - q) ^ (s - 2) -
        q ^ (N - s - 1) * (1 - q) ^ (s - 2) ≠ 0 := (runs_common_denom_pos N s hq0 hq1).ne'
    have hcont : ContinuousAt gR q := by
      dsimp [gR]; fun_prop (disch := exact hden_ne)
    have hgq : gR q = runsExitRightProb N s q := (runsExitRightProb_eq_rational N s hq0 hq1).symm
    have hnhds : ∀ᶠ θ in 𝓝 q, rhs < gR θ := hcont.eventually (lt_mem_nhds (hgq ▸ hR))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let θ : ℝ := q - min (δ / 2) (q / 2)
    have hθ_lt : θ < q := by dsimp [θ]; linarith [lt_min (half_pos hδ) (half_pos hq0)]
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith [min_le_right (δ / 2) (q / 2)]
    have hθ_mem : θ ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hθ_lt)]
      dsimp [θ]; linarith [min_le_left (δ / 2) (q / 2)]
    have hθ_eq : gR θ = runsExitRightProb N s θ :=
      (runsExitRightProb_eq_rational N s hθ_pos (hθ_lt.trans hq1)).symm
    exact ⟨θ, ⟨hθ_pos, hθ_lt.trans hq1⟩, Or.inl ⟨hθ_lt, hθ_eq ▸ hball hθ_mem⟩⟩

private lemma lem_close_hyp_r2_ub (K : ℕ) (hK_real : (K : ℝ) = (2 : ℝ) ^ 30) :
    let p : ℝ := 2 / (K : ℝ)
    let q : ℝ := 1 / (K : ℝ)
    errorExponent p q / Real.log 2 ≤ (7585 / 10000 : ℝ) / (K : ℝ) := by
  intro p q
  have hKpos : (0 : ℝ) < (K : ℝ) := by rw [hK_real]; positivity
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; rw [hK_real]; norm_num
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [hK_real]; norm_num
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hp_pow : p = (2 : ℝ) ^ (-29 : ℝ) := by dsimp [p]; rw [hK_real]; norm_num
  have hq_pow : q = (2 : ℝ) ^ (-30 : ℝ) := by dsimp [q]; rw [hK_real]; norm_num
  have hlog_p : Real.log p = -29 * Real.log 2 := by rw [hp_pow, Real.log_rpow zero_lt_two]
  have hlog_q : Real.log q = -30 * Real.log 2 := by rw [hq_pow, Real.log_rpow zero_lt_two]
  obtain ⟨hl1p_lo, hl1p_hi⟩ := log_one_sub_bounds hp0 hp1
  obtain ⟨hl1q_lo, _⟩ := log_one_sub_bounds hq0 hq1
  have hnum_eq : -(Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p)) =
      (30 * Real.log 2) * (-Real.log (1 - p)) - (29 * Real.log 2) * (-Real.log (1 - q)) := by
    rw [hlog_p, hlog_q]; ring
  have hK2_pos : 0 < (K : ℝ) - 2 := by rw [hK_real]; norm_num
  have hnum_ub : -(Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p)) ≤
      (Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2)) := by
    rw [hnum_eq]
    have h1 : (30 * Real.log 2) * (-Real.log (1 - p)) ≤ (30 * Real.log 2) * (p / (1 - p)) :=
      mul_le_mul_of_nonneg_left hl1p_hi (by positivity)
    have h2 : (29 * Real.log 2) * q ≤ (29 * Real.log 2) * (-Real.log (1 - q)) :=
      mul_le_mul_of_nonneg_left hl1q_lo (by positivity)
    have h3 : (30 * Real.log 2) * (p / (1 - p)) - (29 * Real.log 2) * q =
        (Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2)) := by
      dsimp [p, q]; field_simp [hKpos.ne', hK2_pos.ne']; ring
    linarith only [h1, h2, h3]
  have hden_eq : -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
      59 * Real.log 2 + (-Real.log (1 - p)) + (-Real.log (1 - q)) := by
    rw [Real.log_mul hp0.ne' h1p.ne', Real.log_mul hq0.ne' h1q.ne', hlog_p, hlog_q]; ring
  have hden_lb : 59 * Real.log 2 ≤ -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by
    have h1 : 0 ≤ -Real.log (1 - p) := by linarith only [hl1p_lo, hp0]
    have h2 : 0 ≤ -Real.log (1 - q) := by linarith only [hl1q_lo, hq0]
    rw [hden_eq]; linarith only [h1, h2]
  have hexp_eq : errorExponent p q =
      (-(Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p))) /
        (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) := by
    rw [errorExponent_def, ← neg_div_neg_eq]
  have hbound1 : errorExponent p q ≤
      ((Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2))) / (59 * Real.log 2) := by
    rw [hexp_eq]
    have hnum_hi_nn : 0 ≤ (Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2)) := by positivity
    have hden_pos : 0 < -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by
      linarith only [hden_lb, hlog2_pos]
    calc _ ≤ ((Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2))) /
          (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) :=
        div_le_div_of_nonneg_right hnum_ub hden_pos.le
      _ ≤ ((Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2))) / (59 * Real.log 2) :=
        div_le_div_of_nonneg_left hnum_hi_nn (by positivity) hden_lb
  have hdiv_log2 : ((Real.log 2 / (K : ℝ)) * (31 + 120 / ((K : ℝ) - 2))) /
      (59 * Real.log 2) / Real.log 2 =
      (31 + 120 / ((K : ℝ) - 2)) / (59 * Real.log 2) / (K : ℝ) := by
    field_simp [hlog2_pos.ne', hKpos.ne']
  have hrat : (31 + 120 / ((K : ℝ) - 2)) / (59 * Real.log 2) ≤ 7585 / 10000 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 31 + 120 / ((K : ℝ) - 2) ≤ 31 + 120 / (1000000000 : ℝ) := by
      have hK_ge : (1000000000 : ℝ) ≤ (K : ℝ) - 2 := by rw [hK_real]; norm_num
      gcongr
    have h2 : (31 + 120 / (1000000000 : ℝ)) ≤ (7585 / 10000 : ℝ) * (59 * (693 / 1000)) := by
      norm_num
    have h3 : (7585 / 10000 : ℝ) * (59 * (693 / 1000)) ≤
        (7585 / 10000 : ℝ) * (59 * Real.log 2) := by
      nlinarith only [hlog2_lo]
    linarith only [h1, h2, h3]
  exact (div_le_div_of_nonneg_right hbound1 hlog2_pos.le).trans
    (by rw [hdiv_log2]; exact div_le_div_of_nonneg_right hrat hKpos.le)

private lemma lem_close_hyp_rdisp_lb (K : ℕ) (hK_real : (K : ℝ) = (2 : ℝ) ^ 30) :
    let p : ℝ := 2 / (K : ℝ)
    let r_disp : ℝ :=
      ((1 - 1 / ((K : ℝ) * p)) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 p)) /
      ((1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
        2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p)))
    (7615 / 10000 : ℝ) / (K : ℝ) ≤ r_disp := by
  intro p r_disp
  set q : ℝ := 1 / (K : ℝ)
  have hKpos : (0 : ℝ) < (K : ℝ) := by rw [hK_real]; positivity
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; rw [hK_real]; norm_num
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [hK_real]; norm_num
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hq_sub : p - 1 / (K : ℝ) = q := by dsimp [p, q]; ring
  have h1q_eq : 1 - p + 1 / (K : ℝ) = 1 - q := by dsimp [p, q]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (694 / 1000 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hp_pow : p = (2 : ℝ) ^ (-29 : ℝ) := by dsimp [p]; rw [hK_real]; norm_num
  have hlogb_p : Real.logb 2 p = -29 := by
    rw [hp_pow, Real.logb_rpow zero_lt_two (by norm_num)]
  obtain ⟨hl1p_lo, hl1p_hi⟩ := log_one_sub_bounds hp0 hp1
  have hnum_lb : (1 / (2 * (K : ℝ) ^ 2)) * (87 + 2 * (1 - p) / Real.log 2) ≤
      (1 - 1 / ((K : ℝ) * p)) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 p) := by
    have hKp : (K : ℝ) * p = 2 := by dsimp [p]; field_simp [hKpos.ne']
    rw [hKp, binEntropy2_eq, hlogb_p]
    have hlogb_1p : p / Real.log 2 ≤ -Real.logb 2 (1 - p) := by
      rw [Real.logb, ← neg_div]; exact div_le_div_of_nonneg_right hl1p_lo hlog2_pos.le
    have h1 : (1 / (2 * (K : ℝ) ^ 2)) * (87 + 2 * (1 - p) / Real.log 2) =
        (1 - 1 / 2) * ((1 / (K : ℝ)) * (-p * (-29) + (1 - p) * (p / Real.log 2)) -
          (1 / (K : ℝ) ^ 2) * (-29)) := by
      dsimp [p]; field_simp [hKpos.ne', hlog2_pos.ne']; ring
    rw [h1]
    have hmul : (1 - p) * (p / Real.log 2) ≤ (1 - p) * (-Real.logb 2 (1 - p)) :=
      mul_le_mul_of_nonneg_left hlogb_1p h1p.le
    have hsum : -p * (-29) + (1 - p) * (p / Real.log 2) ≤
        -p * (-29) - (1 - p) * Real.logb 2 (1 - p) := by linarith only [hmul]
    have hk_mul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hKpos.le)
    linarith only [hk_mul]
  have hden_pos : 0 < (1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
      2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p)) := by
    have h12q : 0 < 1 - 2 * q := by dsimp [q]; rw [hK_real]; norm_num
    have hlogb_prod_neg : Real.logb 2 (p * (1 - p)) < 0 :=
      Real.logb_neg one_lt_two (mul_pos hp0 h1p) (by nlinarith only [sq_nonneg (p - 1 / 2)])
    rw [hq_sub, h1q_eq]
    have ha : 0 < (1 / (K : ℝ)) * (1 - 2 * q) := mul_pos (one_div_pos.mpr hKpos) h12q
    have hb : 0 ≤ -(2 * q * (1 - q) * Real.logb 2 (p * (1 - p))) := by
      nlinarith only [mul_pos hq0 h1q, hlogb_prod_neg]
    linarith only [ha, hb]
  have hden_ub : (1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
      2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p)) ≤
      (1 / (K : ℝ)) * (59 + 2 * (p / (1 - p)) / Real.log 2) := by
    rw [hq_sub, h1q_eq]
    have hlogb_prod : -Real.logb 2 (p * (1 - p)) ≤ 29 + (p / (1 - p)) / Real.log 2 := by
      rw [Real.logb_mul hp0.ne' h1p.ne', hlogb_p, Real.logb, neg_add, neg_neg, ← neg_div]
      have : -Real.log (1 - p) / Real.log 2 ≤ (p / (1 - p)) / Real.log 2 :=
        div_le_div_of_nonneg_right hl1p_hi hlog2_pos.le
      linarith only [this]
    have hq_prod_le : q * (1 - q) ≤ 1 / (K : ℝ) := by
      dsimp [q]; nlinarith only [hq0, h1q]
    have hterm1 : (1 / (K : ℝ)) * (1 - 2 * q) ≤ 1 / (K : ℝ) := by
      nlinarith only [one_div_pos.mpr hKpos, hq0]
    have hterm2 : 2 * q * (1 - q) * (-Real.logb 2 (p * (1 - p))) ≤
        2 * (1 / (K : ℝ)) * (29 + (p / (1 - p)) / Real.log 2) := by
      have hpos_r : 0 ≤ -Real.logb 2 (p * (1 - p)) := by
        have hlt : Real.logb 2 (p * (1 - p)) < 0 :=
          Real.logb_neg one_lt_two (mul_pos hp0 h1p) (by nlinarith only [sq_nonneg (p - 1 / 2)])
        linarith only [hlt]
      calc 2 * q * (1 - q) * (-Real.logb 2 (p * (1 - p)))
          = 2 * (q * (1 - q)) * (-Real.logb 2 (p * (1 - p))) := by ring
        _ ≤ 2 * (1 / (K : ℝ)) * (29 + (p / (1 - p)) / Real.log 2) :=
          mul_le_mul (by linarith only [hq_prod_le]) hlogb_prod hpos_r (by positivity)
    have h_eq : (1 / (K : ℝ)) * (1 - 2 * q) - 2 * q * (1 - q) * Real.logb 2 (p * (1 - p)) =
        (1 / (K : ℝ)) * (1 - 2 * q) + 2 * q * (1 - q) * (-Real.logb 2 (p * (1 - p))) := by ring
    have h_rhs : (1 / (K : ℝ)) * (59 + 2 * (p / (1 - p)) / Real.log 2) =
        1 / (K : ℝ) + 2 * (1 / (K : ℝ)) * (29 + (p / (1 - p)) / Real.log 2) := by ring
    rw [h_eq, h_rhs]; linarith only [hterm1, hterm2]
  have hnum_lo_pos : 0 ≤ (1 / (2 * (K : ℝ) ^ 2)) * (87 + 2 * (1 - p) / Real.log 2) := by
    positivity
  have hdiv_frac : (1 / (2 * (K : ℝ) ^ 2)) * (87 + 2 * (1 - p) / Real.log 2) /
      ((1 / (K : ℝ)) * (59 + 2 * (p / (1 - p)) / Real.log 2)) =
      ((1 / 2) * (87 + 2 * (1 - p) / Real.log 2) /
        (59 + 2 * (p / (1 - p)) / Real.log 2)) / (K : ℝ) := by
    field_simp [hKpos.ne']
  have hrat : (7615 / 10000 : ℝ) ≤
      (1 / 2) * (87 + 2 * (1 - p) / Real.log 2) / (59 + 2 * (p / (1 - p)) / Real.log 2) := by
    have hden_r_pos : 0 < 59 + 2 * (p / (1 - p)) / Real.log 2 := by positivity
    rw [le_div_iff₀ hden_r_pos]
    have hA : (1 / 2 : ℝ) * (87 + 2 * (1 - p) / (694 / 1000)) ≤
        (1 / 2) * (87 + 2 * (1 - p) / Real.log 2) := by gcongr
    have hB : 59 + 2 * (p / (1 - p)) / Real.log 2 ≤
        59 + 2 * (p / (1 - p)) / (693 / 1000) := by gcongr
    have hnum : (7615 / 10000 : ℝ) * (59 + 2 * (p / (1 - p)) / (693 / 1000)) ≤
        (1 / 2) * (87 + 2 * (1 - p) / (694 / 1000)) := by
      dsimp [p]; rw [hK_real]; norm_num
    nlinarith only [hA, hB, hnum]
  calc (7615 / 10000 : ℝ) / (K : ℝ)
      ≤ ((1 / 2) * (87 + 2 * (1 - p) / Real.log 2) /
          (59 + 2 * (p / (1 - p)) / Real.log 2)) / (K : ℝ) :=
        div_le_div_of_nonneg_right hrat hKpos.le
    _ = (1 / (2 * (K : ℝ) ^ 2)) * (87 + 2 * (1 - p) / Real.log 2) /
          ((1 / (K : ℝ)) * (59 + 2 * (p / (1 - p)) / Real.log 2)) := hdiv_frac.symm
    _ ≤ r_disp := by
        dsimp [r_disp]; exact div_le_div₀ (hnum_lo_pos.trans hnum_lb) hnum_lb hden_pos hden_ub

private lemma lem_close_hyp_counterexample_aux (K N : ℕ)
    (hK_real : (K : ℝ) = (2 : ℝ) ^ 30) (hN_real : (N : ℝ) = (2 : ℝ) ^ 44) :
    let p : ℝ := 2 / (K : ℝ)
    let q : ℝ := p - 1 / (K : ℝ)
    let s : ℕ := runsStartState N p q
    let rhs : ℝ :=
      (2 / pMin p q) * (2 : ℝ) ^
        (-(((1 - 1 / ((K : ℝ) * p)) *
            ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 p) *
            ((N : ℝ) - 3)) /
          ((1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
            2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) *
              Real.logb 2 (p * (1 - p)))))
    3 ≤ K ∧ 2 / (K : ℝ) ≤ p ∧ p ≤ 1 - 1 / (K : ℝ) ∧ q = p - 1 / (K : ℝ) ∧
      3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) ≤ N ∧
      4 ≤ N ∧ 2 ≤ s ∧ s ≤ N - 1 ∧
      rhs < max (runsExitLeftProb N s p) (runsExitRightProb N s q) ∧
      (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        (θ < q ∧ rhs < runsExitRightProb N s θ) ∨
        (p < θ ∧ rhs < runsExitLeftProb N s θ)) := by
  intro p q s rhs
  have hKpos : (0 : ℝ) < (K : ℝ) := by rw [hK_real]; positivity
  have hK3 : 3 ≤ K := by exact_mod_cast (by rw [hK_real]; norm_num : (3 : ℝ) ≤ (K : ℝ))
  have hN4 : 4 ≤ N := by exact_mod_cast (by rw [hN_real]; norm_num : (4 : ℝ) ≤ (N : ℝ))
  have hp_lo : 2 / (K : ℝ) ≤ p := le_rfl
  have hp_hi : p ≤ 1 - 1 / (K : ℝ) := by dsimp [p]; rw [hK_real]; norm_num
  have hp0 : 0 < p := by dsimp [p]; exact div_pos two_pos hKpos
  have hp1 : p < 1 := by dsimp [p]; rw [hK_real]; norm_num
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq_val : q = 1 / (K : ℝ) := by dsimp [q, p]; ring
  have hq0 : 0 < q := by rw [hq_val]; exact one_div_pos.mpr hKpos
  have hq1 : q < 1 := by rw [hq_val, hK_real]; norm_num
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqp : q < p := by rw [hq_val]; dsimp [p]; exact div_lt_div_of_pos_right one_lt_two hKpos
  have hpmin_lb : (1 / (2 : ℝ) ^ 31 : ℝ) ≤ pMin p q := by
    have h1 : (1 / (2 : ℝ) ^ 31 : ℝ) ≤ q * (1 - p) := by
      rw [hq_val]; dsimp [p]; rw [hK_real]; norm_num
    exact h1.trans (mul_one_sub_le_pMin hq0.le hqp.le hp1.le)
  have hpmin_pos : 0 < pMin p q := lt_of_lt_of_le (by positivity) hpmin_lb
  have hreqN : 3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) ≤ N := by
    have harg : 2 / pMin p q ≤ (2 : ℝ) ^ (32 : ℕ) := by
      rw [div_le_iff₀ hpmin_pos]; nlinarith only [hpmin_lb]
    have hlogb : Real.logb 2 (2 / pMin p q) ≤ 32 := by
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) harg
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    have hceil : Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) ≤ N - 3 := by
      rw [Nat.ceil_le, Nat.cast_sub (by omega)]
      have h1 : (K : ℝ) * 6 * Real.logb 2 (2 / pMin p q) ≤ (K : ℝ) * 6 * 32 := by gcongr
      have h2 : (K : ℝ) * 6 * 32 ≤ (N : ℝ) - 3 := by rw [hK_real, hN_real]; norm_num
      exact h1.trans h2
    omega
  have hminN : minStatesForEps (1 / 4) p K ≤ N := by
    have hp_sub : p - 1 / (K : ℝ) = q := rfl
    rw [minStatesForEps_def, hp_sub]
    have harg : 2 / ((1 / 4 : ℝ) * q * (1 - p)) ≤ (2 : ℝ) ^ (34 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 / (2 : ℝ) ^ 33 : ℝ) ≤ (1 / 4 : ℝ) * q * (1 - p) := by
        rw [hq_val]; dsimp [p]; rw [hK_real]; norm_num
      nlinarith only [h1]
    have hlogb : Real.logb 2 (2 / ((1 / 4 : ℝ) * q * (1 - p))) ≤ 34 := by
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) harg
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    have hceil :
        Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / ((1 / 4 : ℝ) * q * (1 - p)))) ≤ N - 3 := by
      rw [Nat.ceil_le, Nat.cast_sub (by omega)]
      have h1 : (K : ℝ) * 6 * Real.logb 2 (2 / ((1 / 4 : ℝ) * q * (1 - p))) ≤
          (K : ℝ) * 6 * 34 := by gcongr
      have h2 : (K : ℝ) * 6 * 34 ≤ (N : ℝ) - 3 := by rw [hK_real, hN_real]; norm_num
      exact h1.trans h2
    omega
  obtain ⟨⟨hs_lo, hs_hi⟩, _, _, hL_lt, hR_lt⟩ := runs_error_bound_of_N_ge hK3 hp_lo hp_hi rfl
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hminN
  have hs_def : s = 2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) := rfl
  rw [← hs_def] at hs_lo hs_hi hL_lt hR_lt
  rw [← runsExitLeftProb_def] at hL_lt
  rw [← runsExitRightProb_def] at hR_lt
  have hs1 : 2 ≤ s := by omega
  have hs2 : s ≤ N - 1 := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hp_pow : p = (2 : ℝ) ^ (-29 : ℝ) := by dsimp [p]; rw [hK_real]; norm_num
  have hq_pow : q = (2 : ℝ) ^ (-30 : ℝ) := by rw [hq_val, hK_real]; norm_num
  have hlog_p : Real.log p = -29 * Real.log 2 := by rw [hp_pow, Real.log_rpow zero_lt_two]
  have hlog_q : Real.log q = -30 * Real.log 2 := by rw [hq_pow, Real.log_rpow zero_lt_two]
  obtain ⟨_, hl1p_hi⟩ := log_one_sub_bounds hp0 hp1
  obtain ⟨_, hl1q_hi⟩ := log_one_sub_bounds hq0 hq1
  have h1pN : p ^ (N - s) ≤ 1 / 4 := by
    have hp_half : p ≤ 1 / 2 := by dsimp [p]; rw [hK_real]; norm_num
    calc p ^ (N - s) ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le (by omega)
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hp0.le hp_half 2
      _ = 1 / 4 := by norm_num
  have halpha_ge : 1 / 2 ≤ runsStartRatio p q := by
    have hnum_eq : -Real.log (p * q) = 59 * Real.log 2 := by
      rw [Real.log_mul hp0.ne' hq0.ne', hlog_p, hlog_q]; ring
    have hden_eq : -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
        59 * Real.log 2 + (-Real.log (1 - p)) + (-Real.log (1 - q)) := by
      rw [Real.log_mul hp0.ne' h1p.ne', Real.log_mul hq0.ne' h1q.ne', hlog_p, hlog_q]; ring
    have hden_pos : 0 < -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by
      have hp_nn : 0 ≤ -Real.log (1 - p) := by linarith only [(log_one_sub_bounds hp0 hp1).1, hp0]
      have hq_nn : 0 ≤ -Real.log (1 - q) := by linarith only [(log_one_sub_bounds hq0 hq1).1, hq0]
      rw [hden_eq]; linarith only [hlog2_pos, hp_nn, hq_nn]
    have hden_le : -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) ≤
        2 * (59 * Real.log 2) := by
      have hp_ub : p / (1 - p) ≤ 1 := by dsimp [p]; rw [hK_real]; norm_num
      have hq_ub : q / (1 - q) ≤ 1 := by rw [hq_val, hK_real]; norm_num
      have h1_le : 2 ≤ 59 * Real.log 2 := by linarith only [hlog2_lo]
      rw [hden_eq]; linarith only [hl1p_hi, hl1q_hi, hp_ub, hq_ub, h1_le]
    rw [runsStartRatio_def,
      show Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
        (-Real.log (p * q)) / (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) by
          rw [← neg_div_neg_eq],
      le_div_iff₀ hden_pos, hnum_eq]
    linarith only [hden_le]
  have hs_ge_2K : 2 * K ≤ s - 1 := by
    have hprod_ge : ((2 : ℝ) * K + 1 : ℝ) < runsStartRatio p q * ((N : ℝ) - 3) := by
      have hN3_nn : (0 : ℝ) ≤ (N : ℝ) - 3 := by rw [hN_real]; norm_num
      have h1 : ((N : ℝ) - 3) / 2 ≤ runsStartRatio p q * ((N : ℝ) - 3) := by
        calc ((N : ℝ) - 3) / 2 = (1 / 2) * ((N : ℝ) - 3) := by ring
          _ ≤ runsStartRatio p q * ((N : ℝ) - 3) := mul_le_mul_of_nonneg_right halpha_ge hN3_nn
      have h2 : ((2 : ℝ) * K + 1 : ℝ) < ((N : ℝ) - 3) / 2 := by
        rw [hK_real, hN_real]; norm_num
      linarith only [h1, h2]
    have hrnd : (2 * K : ℤ) ≤ round (runsStartRatio p q * ((N : ℝ) - 3)) := by
      rw [round_eq, Int.le_floor]; push_cast; linarith only [hprod_ge]
    have htoNat : 2 * K ≤ Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) := by omega
    rw [hs_def]; omega
  have h1qs : (1 - q) ^ (s - 1) ≤ 1 / 4 := by
    have hpow_le : (1 - q) ^ (s - 1) ≤ (1 - q) ^ (2 * K) :=
      pow_le_pow_of_le_one h1q.le (by linarith only [hq0]) hs_ge_2K
    have hexp_base : 1 - q ≤ Real.exp (-q) := by linarith only [Real.add_one_le_exp (-q)]
    have hexp_pow : (1 - q) ^ (2 * K) ≤ Real.exp (-2) := by
      calc (1 - q) ^ (2 * K) ≤ (Real.exp (-q)) ^ (2 * K) :=
            pow_le_pow_left₀ h1q.le hexp_base _
        _ = Real.exp (((2 * K : ℕ) : ℝ) * (-q)) := (Real.exp_nat_mul (-q) (2 * K)).symm
        _ = Real.exp (-2) := by congr 1; push_cast; rw [hq_val]; field_simp [hKpos.ne']
    have hexp2_le : Real.exp (-2) ≤ 1 / 4 := by
      have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
      calc Real.exp (-2) = Real.exp (((2 : ℕ) : ℝ) * (-1)) := by norm_num
        _ = (Real.exp (-1)) ^ 2 := Real.exp_nat_mul (-1) 2
        _ = ((Real.exp 1)⁻¹) ^ 2 := by rw [Real.exp_neg]
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
        _ = 1 / 4 := by norm_num
    exact hpow_le.trans (hexp_pow.trans hexp2_le)
  obtain ⟨hlowL, hlowR⟩ := runsExit_lower_bound_of_ratio_le hN4 hs1 hs_hi hp0 hp1 hq0 hq1
    h1pN h1qs hL_lt hR_lt
  have hmax_exit : (3 / 8) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ≤
      max (runsExitLeftProb N s p) (runsExitRightProb N s q) := by
    have hmr := max_ratio_ge_errorExponent_rpow hs1 hs_hi hp0 hp1 hq0 hqp
    have hmul := mul_le_mul_of_nonneg_left hmr (by norm_num : (0 : ℝ) ≤ 3 / 8)
    rw [mul_max_of_nonneg _ _ (by norm_num)] at hmul
    exact hmul.trans (max_le_max hlowL hlowR)
  have hr2_ub : errorExponent p q / Real.log 2 ≤ (7585 / 10000 : ℝ) / (K : ℝ) := by
    rw [hq_val]; exact lem_close_hyp_r2_ub K hK_real
  set r_disp : ℝ :=
    ((1 - 1 / ((K : ℝ) * p)) *
      ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 p)) /
    ((1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
      2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p)))
  have hrdisp_lb : (7615 / 10000 : ℝ) / (K : ℝ) ≤ r_disp := lem_close_hyp_rdisp_lb K hK_real
  have hrhs_lt :
      rhs < (3 / 8) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
    have hrhs_eq : rhs = (2 / pMin p q) * (2 : ℝ) ^ (-r_disp * ((N : ℝ) - 3)) := by
      dsimp [rhs, r_disp]; congr 2; ring
    have hgap : (49 : ℝ) ≤ (r_disp - errorExponent p q / Real.log 2) * ((N : ℝ) - 3) := by
      have hsub : (3 / 1000 : ℝ) / (K : ℝ) ≤ r_disp - errorExponent p q / Real.log 2 := by
        linarith only [hrdisp_lb, hr2_ub, show (7615 / 10000 : ℝ) / (K : ℝ) -
          (7585 / 10000) / (K : ℝ) = (3 / 1000) / (K : ℝ) by ring]
      have h1 : ((3 / 1000 : ℝ) / (K : ℝ)) * ((N : ℝ) - 3) ≤
          (r_disp - errorExponent p q / Real.log 2) * ((N : ℝ) - 3) :=
        mul_le_mul_of_nonneg_right hsub (by rw [hN_real]; norm_num)
      have h2 : (49 : ℝ) ≤ ((3 / 1000 : ℝ) / (K : ℝ)) * ((N : ℝ) - 3) := by
        rw [hK_real, hN_real]; norm_num
      exact h2.trans h1
    have hpow49 : (2 : ℝ) / pMin p q < (3 / 8) *
        (2 : ℝ) ^ ((r_disp - errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
      have h2_49 : (2 : ℝ) ^ (49 : ℝ) ≤
          (2 : ℝ) ^ ((r_disp - errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hgap
      have hnum : (2 : ℝ) / pMin p q < (3 / 8) * (2 : ℝ) ^ (49 : ℝ) := by
        have h1 : 2 / pMin p q ≤ 2 / (1 / (2 : ℝ) ^ 31) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpmin_lb
        have h2 : 2 / (1 / (2 : ℝ) ^ 31) < (3 / 8) * (2 : ℝ) ^ (49 : ℕ) := by norm_num
        rw [show (2 : ℝ) ^ (49 : ℝ) = (2 : ℝ) ^ (49 : ℕ) by norm_num]
        exact h1.trans_lt h2
      nlinarith only [hnum, h2_49]
    have hmul_pos : 0 < (2 : ℝ) ^ (-r_disp * ((N : ℝ) - 3)) := Real.rpow_pos_of_pos zero_lt_two _
    have hcomb : (2 : ℝ) ^ ((r_disp - errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) *
        (2 : ℝ) ^ (-r_disp * ((N : ℝ) - 3)) =
        (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [hrhs_eq]
    calc (2 / pMin p q) * (2 : ℝ) ^ (-r_disp * ((N : ℝ) - 3))
        < ((3 / 8) * (2 : ℝ) ^ ((r_disp - errorExponent p q / Real.log 2) * ((N : ℝ) - 3))) *
            (2 : ℝ) ^ (-r_disp * ((N : ℝ) - 3)) :=
          mul_lt_mul_of_pos_right hpow49 hmul_pos
      _ = (3 / 8) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
          rw [mul_assoc, hcomb]
  have hlt_max : rhs < max (runsExitLeftProb N s p) (runsExitRightProb N s q) :=
    hrhs_lt.trans_le hmax_exit
  refine ⟨hK3, hp_lo, hp_hi, rfl, hreqN, hN4, hs1, hs2, hlt_max, ?_⟩
  exact exists_strict_witness_of_lt_max hN4 hs1 hs2 hq0 hqp hp1 hlt_max

/-- Literal refutation of the displayed inequality in Lemma 6 (`lem:close_hyp`,
`estimation_colt.tex` line 560). Because line 560 prints $-\frac{1}{K^2}\log p$ instead of
$-\frac{1}{K^2}\log(1 - p)$ and omits $1/\ln 2$ on the unscaled linear denominator term
$\frac{1}{K}(1 - 2(p - \frac{1}{K}))$, at $K = 2^{30}$, $p = 2/K$, $q = 1/K$, $N = 2^{44}$
(which satisfy all standing hypotheses of Lemma 6), the displayed right-hand side is strictly
smaller than the actual $\mathrm{RUNS}(N, p, q)$ error probability
$\max\{p_1(p), p_0(q)\}$ and also strictly smaller than $p_0(\theta)$ or $p_1(\theta)$ at a
genuine parameter $\theta \in (0, 1)$ inside the open composite hypotheses. -/
theorem lem_close_hyp_displayed_counterexample :
    let K : ℕ := 2 ^ 30
    let p : ℝ := 2 / (K : ℝ)
    let q : ℝ := p - 1 / (K : ℝ)
    let N : ℕ := 2 ^ 44
    let s : ℕ := runsStartState N p q
    let rhs : ℝ :=
      (2 / pMin p q) * (2 : ℝ) ^
        (-(((1 - 1 / ((K : ℝ) * p)) *
            ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 p) *
            ((N : ℝ) - 3)) /
          ((1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
            2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) *
              Real.logb 2 (p * (1 - p)))))
    3 ≤ K ∧ 2 / (K : ℝ) ≤ p ∧ p ≤ 1 - 1 / (K : ℝ) ∧ q = p - 1 / (K : ℝ) ∧
      3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) ≤ N ∧
      4 ≤ N ∧ 2 ≤ s ∧ s ≤ N - 1 ∧
      rhs < max (runsExitLeftProb N s p) (runsExitRightProb N s q) ∧
      (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        (θ < q ∧ rhs < runsExitRightProb N s θ) ∨
        (p < θ ∧ rhs < runsExitLeftProb N s θ)) :=
  lem_close_hyp_counterexample_aux (2 ^ 30) (2 ^ 44) (by norm_num) (by norm_num)

/-- Counterexample to the displayed total state count bound in `eq:Ssum` (`estimation_colt.tex`
lines 347 & 653): the source omits a factor of $e$ inside the logarithm (writing
$6(K+2)^2 \log_2(2e/\varepsilon)$ instead of $6(K+2)^2 \log_2(2e^2/\varepsilon)$). At
$K = 14$ and $\varepsilon = 4/9 \in (0, 1/2)$, the actual sum $\sum_{k=1}^K N_k$ exceeds
$6(K+2)^2 \log_2(2e/\varepsilon)$ ($6186 > 6144 > 6 \cdot 16^2 \log_2(9e/2)$). -/
theorem eq_Ssum_displayed_counterexample :
    let K : ℕ := 14
    let ε : ℝ := 4 / 9
    0 < ε ∧ ε < 1 / 2 ∧
      6 * ((K : ℝ) + 2) ^ 2 * Real.logb 2 (2 * Real.exp 1 / ε) <
        ∑ k ∈ Finset.Icc 1 K, (blockStates K ε k : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hrhs : 6 * ((14 : ℝ) + 2) ^ 2 * Real.logb 2 (2 * Real.exp 1 / (4 / 9 : ℝ)) < 6144 := by
    have harg_lt : 2 * Real.exp 1 / (4 / 9 : ℝ) < (2 : ℝ) ^ (4 : ℕ) := by
      have he := exp_one_le_256_div_81
      linarith [show 2 * (256 / 81 : ℝ) / (4 / 9 : ℝ) = 128 / 9 by norm_num]
    have hlog4 : Real.logb 2 (2 * Real.exp 1 / (4 / 9 : ℝ)) < 4 := by
      have h1 := Real.logb_lt_logb one_lt_two (by positivity) harg_lt
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
    nlinarith
  have hterm : ∀ k ∈ Finset.Icc 1 14,
      (3 + 96 * (4 + (if k ≤ 3 ∨ 12 ≤ k then (1 : ℝ) else 0) +
        (if k = 1 ∨ k = 14 then (1 : ℝ) else 0)) : ℝ) ≤
        (blockStates 14 (4 / 9) k : ℝ) := by
    intro k hk
    obtain ⟨hk1, hk14⟩ := Finset.mem_Icc.mp hk
    have hk_cast : ((14 + 2 : ℕ) : ℝ) = 16 := by norm_num
    have hk_cast' : ((14 : ℕ) : ℝ) + 2 = 16 := by norm_num
    have harg_eq :
        2 / ((4 / 9 : ℝ) * (((k : ℝ) + 1) / 16 - 1 / 16) * (1 - ((k : ℝ) + 1) / 16)) =
        (1152 : ℝ) / ((k : ℝ) * (15 - (k : ℝ))) := by
      have hden : (4 / 9 : ℝ) * (((k : ℝ) + 1) / 16 - 1 / 16) * (1 - ((k : ℝ) + 1) / 16) =
          (k : ℝ) * (15 - (k : ℝ)) / 576 := by ring
      rw [hden, div_div_eq_mul_div]; ring
    have hden_pos : (0 : ℝ) < (k : ℝ) * (15 - (k : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : (k : ℝ) ≤ 14 := by exact_mod_cast hk14
      nlinarith
    have hcast15 : (15 : ℝ) - (k : ℝ) = ((15 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ 15)]; norm_num
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ 1152 / ((k : ℝ) * (15 - (k : ℝ))) := by
      rw [le_div_iff₀ hden_pos, hcast15]
      have hden_le : k * (15 - k) ≤ 56 := by interval_cases k <;> norm_num
      have hden_le_r : (k : ℝ) * ((15 - k : ℕ) : ℝ) ≤ 56 := by exact_mod_cast hden_le
      linarith
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 (1152 / ((k : ℝ) * (15 - (k : ℝ)))) := by
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h4
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    have hlog5 : ∀ _hk_mid : k ≤ 3 ∨ 12 ≤ k,
        (5 : ℝ) ≤ Real.logb 2 (1152 / ((k : ℝ) * (15 - (k : ℝ)))) := by
      intro hk_mid
      have hden_le : k * (15 - k) ≤ 36 := by
        rcases hk_mid with h | h <;> interval_cases k <;> norm_num
      have hden_le_r : (k : ℝ) * ((15 - k : ℕ) : ℝ) ≤ 36 := by exact_mod_cast hden_le
      have h5 : (2 : ℝ) ^ (5 : ℕ) ≤ 1152 / ((k : ℝ) * (15 - (k : ℝ))) := by
        rw [le_div_iff₀ hden_pos, hcast15]; linarith
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h5
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    have hlog6 : ∀ _hk_end : k = 1 ∨ k = 14,
        (6 : ℝ) ≤ Real.logb 2 (1152 / ((k : ℝ) * (15 - (k : ℝ)))) := by
      intro hk_end
      have hden_le : k * (15 - k) ≤ 14 := by rcases hk_end with rfl | rfl <;> norm_num
      have hden_le_r : (k : ℝ) * ((15 - k : ℕ) : ℝ) ≤ 14 := by exact_mod_cast hden_le
      have h6 : (2 : ℝ) ^ (6 : ℕ) ≤ 1152 / ((k : ℝ) * (15 - (k : ℝ))) := by
        rw [le_div_iff₀ hden_pos, hcast15]; linarith
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h6
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    have hlog_ge : 4 + (if k ≤ 3 ∨ 12 ≤ k then (1 : ℝ) else 0) +
        (if k = 1 ∨ k = 14 then (1 : ℝ) else 0) ≤
        Real.logb 2 (1152 / ((k : ℝ) * (15 - (k : ℝ)))) := by
      by_cases ha : k ≤ 3 ∨ 12 ≤ k
      · by_cases hb : k = 1 ∨ k = 14
        · simp only [ha, hb, ↓reduceIte]; linarith [hlog6 hb]
        · simp only [ha, hb, ↓reduceIte]; linarith [hlog5 ha]
      · by_cases hb : k = 1 ∨ k = 14
        · exfalso; rcases hb with rfl | rfl <;> omega
        · simp only [ha, hb, ↓reduceIte]; linarith [hlog4]
    rw [blockStates_def, minStatesForEps_def, Nat.cast_add, Nat.cast_ofNat,
      hk_cast, hk_cast', harg_eq]
    have hceil : (16 : ℝ) * 6 * Real.logb 2 (1152 / ((k : ℝ) * (15 - (k : ℝ)))) ≤
        (Nat.ceil ((16 : ℝ) * 6 * Real.logb 2 (1152 / ((k : ℝ) * (15 - (k : ℝ))))) : ℝ) :=
      Nat.le_ceil _
    nlinarith
  have hsum_lb : (6186 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 14, (blockStates 14 (4 / 9) k : ℝ) := by
    calc (6186 : ℝ)
        = ∑ k ∈ Finset.Icc 1 14,
            (3 + 96 * (4 + (if k ≤ 3 ∨ 12 ≤ k then (1 : ℝ) else 0) +
              (if k = 1 ∨ k = 14 then (1 : ℝ) else 0))) := by
          norm_num [Finset.sum_Icc_succ_top]
      _ ≤ ∑ k ∈ Finset.Icc 1 14, (blockStates 14 (4 / 9) k : ℝ) := Finset.sum_le_sum hterm
  linarith

end Papers.arxiv_2206_09390
