module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03731.WordValuedEntropy

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Approximation, Asymptotic KL Divergence, and Shaping Feasibility (`arXiv:2205.03731v1`)

This module formalizes the Markov edge approximation $\hat{\mathbf{E}}$, Lemma 4
(`state::lemma::entropy_rate_bound`), Remark 1 (`state::rmk::iid`), and the shaping feasibility
entropy inequality from Section III.C of Liu–Li–Huang–Siegel (`arXiv:2205.03731v1`):
1. Asymptotic edge transition kernel `hatEdgeKernel`
   ($t^H_{ij} = \hat{P}_{e_{ij}} / \hat{P}_{v_i}$), stochasticity
   `isStochasticMatrix_hatEdgeKernel`, and Markov prefix law `hatEdgePrefixPMF` ($\hat{P}(e_1^n)$)
   on `Fin n → V × V`.
2. Support inclusion and exact log-probability formula
   `neg_logb_toReal_hatEdgePrefixPMF_wordValuedEdgePrefixVec` for encoded edge prefixes.
3. Normalized KL divergence `prefixKLDiv` ($D_2(E_1^n \Vert \hat{E}_1^n)$), nonnegativity
   `prefixKLDiv_nonneg`, Lemma 4 (`tendsto_asymptoticNormalizedKL`), Remark 1
   (`tendsto_asymptoticNormalizedKL_eq_zero`), and the shaping feasibility entropy bound
   (`shaping_feasibility_entropy_bound`).

## Main declarations

- `hatEdgeKernel`, `isStochasticMatrix_hatEdgeKernel`, `edgeFlowEntropyRate_asymptoticEdgeProb_eq`.
- `hatEdgePrefixPMF`, `hatEdgePrefixPMF_wordValuedEdgePrefixVec_ne_zero`,
  `neg_logb_toReal_hatEdgePrefixPMF_wordValuedEdgePrefixVec`.
- `prefixKLDiv`, `prefixKLDiv_nonneg`, `tendsto_asymptoticNormalizedKL`,
  `tendsto_asymptoticNormalizedKL_eq_zero`, `shaping_feasibility_entropy_bound`.

## Source correspondence

- `paper.tex:669-698`: Markov transition matrix $t^H_{ij}$,
  $\hat{P}(e_1^n)$, normalized KL divergence, Lemma 4 (`state::lemma::entropy_rate_bound`), and
  Remark 1 (`state::rmk::iid`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open scoped BigOperators ENNReal Matrix Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section MarkovApproximation

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

/-- Markov approximation transition kernel $t^H_{ij} = \hat{P}_{e_{ij}} / \hat{P}_{v_i}$ on the
channel state graph (`paper.tex:672`), completed to a stochastic row when $\hat{P}_{v_i} = 0$. -/
def hatEdgeKernel (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if 0 < asymptoticStateProb φ src hVG i
    then asymptoticEdgeProb φ src hVG (i, j) / asymptoticStateProb φ src hVG i
    else if j = φ.startState then 1 else 0

lemma hatEdgeKernel_def [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    hatEdgeKernel φ src hVG = Matrix.of fun i j ↦
      if 0 < asymptoticStateProb φ src hVG i
      then asymptoticEdgeProb φ src hVG (i, j) / asymptoticStateProb φ src hVG i
      else if j = φ.startState then 1 else 0 := by
  classical
  ext i j
  simp only [hatEdgeKernel]
  congr!

@[simp]
lemma hatEdgeKernel_apply [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (i j : V) :
    hatEdgeKernel φ src hVG i j =
      if 0 < asymptoticStateProb φ src hVG i
      then asymptoticEdgeProb φ src hVG (i, j) / asymptoticStateProb φ src hVG i
      else if j = φ.startState then 1 else 0 := by
  rw [hatEdgeKernel_def, Matrix.of_apply]

lemma hatEdgeKernel_apply_of_pos (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {i : V}
    (hi : 0 < asymptoticStateProb φ src hVG i) (j : V) :
    hatEdgeKernel φ src hVG i j =
      asymptoticEdgeProb φ src hVG (i, j) / asymptoticStateProb φ src hVG i := by
  classical
  rw [hatEdgeKernel_apply, ite_eq_left hi]

lemma hatEdgeKernel_nonneg (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (i j : V) :
    0 ≤ hatEdgeKernel φ src hVG i j := by
  classical
  rw [hatEdgeKernel_apply]
  split_ifs with hi _
  · exact div_nonneg (asymptoticEdgeProb_nonneg φ src hVG (i, j)) hi.le
  · exact zero_le_one
  · exact le_rfl

/-- `hatEdgeKernel φ src hVG` is a row-stochastic matrix. -/
theorem isStochasticMatrix_hatEdgeKernel (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStochasticMatrix (hatEdgeKernel φ src hVG) := by
  classical
  refine ⟨hatEdgeKernel_nonneg φ src hVG, fun i ↦ ?_⟩
  by_cases hi : 0 < asymptoticStateProb φ src hVG i
  · have hrow : ∀ j : V, hatEdgeKernel φ src hVG i j =
        asymptoticEdgeProb φ src hVG (i, j) / asymptoticStateProb φ src hVG i :=
      hatEdgeKernel_apply_of_pos φ src hVG hi
    simp_rw [hrow, ← Finset.sum_div, ← asymptoticStateProb_apply]
    exact div_self hi.ne'
  · have hrow : ∀ j : V, hatEdgeKernel φ src hVG i j = if j = φ.startState then 1 else 0 :=
      fun j ↦ by rw [hatEdgeKernel_apply, ite_eq_right hi]
    simp_rw [hrow, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Entropy rate of the asymptotic stationary edge flow equals
`∑ e, asymptoticEdgeProb e * (-log₂ (hatEdgeKernel e.1 e.2))`. -/
lemma edgeFlowEntropyRate_asymptoticEdgeProb_eq (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) =
      ∑ e : V × V, asymptoticEdgeProb φ src hVG e *
        (-Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2)) := by
  rw [edgeFlowEntropyRate_def, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : asymptoticEdgeProb φ src hVG (i, j) = 0
  · rw [hij, zero_mul, neg_zero, zero_mul]
  · have hij_pos : 0 < asymptoticEdgeProb φ src hVG (i, j) :=
      lt_of_le_of_ne (asymptoticEdgeProb_nonneg φ src hVG (i, j)) (Ne.symm hij)
    have hm_pos : 0 < asymptoticStateProb φ src hVG i :=
      hij_pos.trans_le (by
        rw [asymptoticStateProb_apply]
        exact Finset.single_le_sum (fun k _ ↦ asymptoticEdgeProb_nonneg φ src hVG (i, k))
          (Finset.mem_univ j))
    rw [← asymptoticStateProb_def, ← hatEdgeKernel_apply_of_pos φ src hVG hm_pos j, mul_neg]

private def hatChainWeight (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (m : ℕ)
    (v : Fin (m + 1) → V × V) : ℝ := by
  classical
  exact if ∀ t : Fin m, (v t.castSucc).2 = (v t.succ).1
    then asymptoticEdgeProb φ src hVG (v 0) *
      ∏ t : Fin m, hatEdgeKernel φ src hVG (v t.succ).1 (v t.succ).2
    else 0

private lemma hatChainWeight_nonneg (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (m : ℕ)
    (v : Fin (m + 1) → V × V) : 0 ≤ hatChainWeight φ src hVG m v := by
  classical
  dsimp only [hatChainWeight]
  split_ifs
  · exact mul_nonneg (asymptoticEdgeProb_nonneg φ src hVG _)
      (Finset.prod_nonneg fun _ _ ↦ hatEdgeKernel_nonneg φ src hVG _ _)
  · exact le_rfl

private lemma hatChainWeight_snoc [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (m : ℕ)
    (w : Fin (m + 1) → V × V) (e : V × V) :
    hatChainWeight φ src hVG (m + 1) (Fin.snoc w e) =
      hatChainWeight φ src hVG m w *
        (if (w (Fin.last m)).2 = e.1 then hatEdgeKernel φ src hVG e.1 e.2 else 0) := by
  classical
  dsimp only [hatChainWeight]
  have hzero : (Fin.snoc w e : Fin (m + 2) → V × V) 0 = w 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  have hcond : (∀ t : Fin (m + 1),
        ((Fin.snoc w e : Fin (m + 2) → V × V) t.castSucc).2 =
          ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).1) ↔
      (∀ t : Fin m, (w t.castSucc).2 = (w t.succ).1) ∧ (w (Fin.last m)).2 = e.1 := by
    rw [Fin.forall_fin_succ']
    refine and_congr (forall_congr' fun t ↦ ?_) ?_
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  have hprod : (∏ t : Fin (m + 1),
        hatEdgeKernel φ src hVG ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).1
          ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).2) =
      (∏ t : Fin m, hatEdgeKernel φ src hVG (w t.succ).1 (w t.succ).2) *
        hatEdgeKernel φ src hVG e.1 e.2 := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    · rw [Fin.succ_last, Fin.snoc_last]
  by_cases hw : ∀ t : Fin m, (w t.castSucc).2 = (w t.succ).1 <;>
    by_cases he : (w (Fin.last m)).2 = e.1
  · have hall : ∀ t : Fin (m + 1), ((Fin.snoc w e : Fin (m + 2) → V × V) t.castSucc).2 =
        ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).1 := hcond.mpr ⟨hw, he⟩
    rw [ite_eq_left hall, ite_eq_left hw, ite_eq_left he, hzero, hprod, mul_assoc]
  · have hnot : ¬ ∀ t : Fin (m + 1), ((Fin.snoc w e : Fin (m + 2) → V × V) t.castSucc).2 =
        ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).1 := fun h ↦ he (hcond.mp h).2
    rw [ite_eq_right hnot, ite_eq_left hw, ite_eq_right he, mul_zero]
  · have hnot : ¬ ∀ t : Fin (m + 1), ((Fin.snoc w e : Fin (m + 2) → V × V) t.castSucc).2 =
        ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).1 := fun h ↦ hw (hcond.mp h).1
    rw [ite_eq_right hnot, ite_eq_right hw, zero_mul]
  · have hnot : ¬ ∀ t : Fin (m + 1), ((Fin.snoc w e : Fin (m + 2) → V × V) t.castSucc).2 =
        ((Fin.snoc w e : Fin (m + 2) → V × V) t.succ).1 := fun h ↦ hw (hcond.mp h).1
    rw [ite_eq_right hnot, ite_eq_right hw, zero_mul]

private lemma sum_hatChainWeight_eq_one (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ∀ m : ℕ, ∑ v : Fin (m + 1) → V × V, hatChainWeight φ src hVG m v = 1
  | 0 => by
    classical
    have h0 : ∀ v : Fin 1 → V × V,
        hatChainWeight φ src hVG 0 v = asymptoticEdgeProb φ src hVG (v 0) := fun v ↦ by
      dsimp only [hatChainWeight]
      rw [ite_eq_left (fun t : Fin 0 ↦ Fin.elim0 t), Fin.prod_univ_zero, mul_one]
    simp_rw [h0]
    let eqv : (Fin 1 → V × V) ≃ (V × V) := Equiv.funUnique (Fin 1) (V × V)
    rw [← eqv.symm.sum_comp]
    simpa [eqv] using (isProbDist_asymptoticEdgeProb φ src hVG).sum_eq_one
  | m + 1 => by
    let _ : DecidableEq V := Classical.decEq V
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ V × V)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have hstep : ∀ w : Fin (m + 1) → V × V,
        (∑ e : V × V, hatChainWeight φ src hVG (m + 1)
          ((Fin.snocEquiv (fun _ : Fin (m + 2) ↦ V × V)) (e, w))) =
          hatChainWeight φ src hVG m w := fun w ↦ by
      have hsnoc : ∀ e : V × V,
          hatChainWeight φ src hVG (m + 1)
            ((Fin.snocEquiv (fun _ : Fin (m + 2) ↦ V × V)) (e, w)) =
            hatChainWeight φ src hVG m w *
              (if (w (Fin.last m)).2 = e.1 then hatEdgeKernel φ src hVG e.1 e.2 else 0) :=
        fun e ↦ hatChainWeight_snoc φ src hVG m w e
      simp_rw [hsnoc, ← Finset.mul_sum, Fintype.sum_prod_type]
      have hinner : (∑ a : V, ∑ b : V,
            if (w (Fin.last m)).2 = a then hatEdgeKernel φ src hVG a b else 0) = 1 :=
        calc (∑ a : V, ∑ b : V,
              if (w (Fin.last m)).2 = a then hatEdgeKernel φ src hVG a b else 0)
            = ∑ b : V, if (w (Fin.last m)).2 = (w (Fin.last m)).2
                then hatEdgeKernel φ src hVG (w (Fin.last m)).2 b else 0 :=
              Finset.sum_eq_single (w (Fin.last m)).2
                (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right ha.symm)
                (fun h ↦ False.elim (h (Finset.mem_univ _)))
          _ = ∑ b : V, hatEdgeKernel φ src hVG (w (Fin.last m)).2 b :=
              Finset.sum_congr rfl fun b _ ↦ ite_eq_left rfl
          _ = 1 := (isStochasticMatrix_hatEdgeKernel φ src hVG).row_sum _
      rw [hinner, mul_one]
    simp_rw [hstep]
    exact sum_hatChainWeight_eq_one φ src hVG m

private lemma isProbDist_hatChainWeight (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (m : ℕ) :
    IsProbDist (hatChainWeight φ src hVG m) :=
  isProbDist_iff.mpr ⟨hatChainWeight_nonneg φ src hVG m, sum_hatChainWeight_eq_one φ src hVG m⟩

/-- Probability mass function $\hat{P}(e_1^n)$ of the Markov edge approximation $\hat{\mathbf{E}}$
on `Fin n → V × V` (`paper.tex:675`). -/
def hatEdgePrefixPMF (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ∀ n : ℕ, PMF (Fin n → V × V)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => (isProbDist_hatChainWeight φ src hVG m).toPMF

@[simp]
lemma hatEdgePrefixPMF_zero (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    hatEdgePrefixPMF φ src hVG 0 = PMF.pure Fin.elim0 := by
  simp only [hatEdgePrefixPMF]

@[simp]
lemma hatEdgePrefixPMF_succ_apply [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (m : ℕ) (v : Fin (m + 1) → V × V) :
    hatEdgePrefixPMF φ src hVG (m + 1) v =
      ENNReal.ofReal
        (if ∀ t : Fin m, (v t.castSucc).2 = (v t.succ).1
        then asymptoticEdgeProb φ src hVG (v 0) *
          ∏ t : Fin m, hatEdgeKernel φ src hVG (v t.succ).1 (v t.succ).2
        else 0) := by
  classical
  simp only [hatEdgePrefixPMF, IsProbDist.toPMF_apply, hatChainWeight]
  congr!

lemma toReal_hatEdgePrefixPMF_succ [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (m : ℕ) (v : Fin (m + 1) → V × V) :
    (hatEdgePrefixPMF φ src hVG (m + 1) v).toReal =
      if ∀ t : Fin m, (v t.castSucc).2 = (v t.succ).1
      then asymptoticEdgeProb φ src hVG (v 0) *
        ∏ t : Fin m, hatEdgeKernel φ src hVG (v t.succ).1 (v t.succ).2
      else 0 := by
  classical
  simp only [hatEdgePrefixPMF, IsProbDist.toReal_toPMF_apply, hatChainWeight]
  congr!

end MarkovApproximation

section SupportAndLogFormula

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

private lemma walkEdges_getElem_zero_fst : ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t)
    (hp : 0 < (walkEdges ch p).length), ((walkEdges ch p)[0]'hp).1 = s := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => intro hp; simp at hp
  | @cons u t' q e ih =>
    intro _
    cases q with
    | nil => simp
    | @cons w _ q' e₁ =>
      have hlen : 0 < (walkEdges ch (q'.cons e₁)).length := by simp
      have happ : ((walkEdges ch (q'.cons e₁) ++ [(u, t')])[0]'(by
          rw [List.length_append]; omega)).1 = ((walkEdges ch (q'.cons e₁))[0]'hlen).1 := by
        rw [List.getElem_append_left hlen]
      simpa only [walkEdges_cons] using happ.trans (ih hlen)

omit [Fintype X] in
private lemma wordValuedEdgeAt_zero_fst (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    (wordValuedEdgeAt φ xs 0).1 = φ.startState := by
  have hlen : 0 < (encodeWordSeq φ xs 0).length := by
    rw [encodeWordSeq_def, length_walkEdges]
    exact φ.pos_length _ _
  have h0 := wordValuedEdgeAt_cumCodewordLength_add φ xs hlen
  rw [cumCodewordLength_zero, zero_add] at h0
  rw [h0]
  have hfst := walkEdges_getElem_zero_fst (φ.codewalk (encodeStateSeq φ xs 0) (xs 0))
    (by simpa [encodeWordSeq_def] using hlen)
  simpa [encodeWordSeq_def] using hfst

private lemma asymptoticEdgeProb_pos_of_mem_walkEdges (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {s : V} (hs : s ∈ VG)
    (w : Fin q → X) {e : V × V} (he : e ∈ walkEdges ch (φ.codewalk s w)) :
    0 < asymptoticEdgeProb φ src hVG e := by
  classical
  have hocc : 0 < (countEdgeOcc e (walkEdges ch (φ.codewalk s w)) : ℝ) := by
    rw [countEdgeOcc_def, Nat.cast_pos]
    exact List.count_pos_iff.mpr he
  have hstat : 0 < codewordStationaryDist φ src hVG (⟨s, hs⟩, w) := by
    rw [codewordStationaryDist_apply]
    exact mul_pos (stateStationaryDist_pos_of_mem φ src hVG hs) (wordPMF_toReal_pos src q w)
  have hterm : 0 < codewordStationaryDist φ src hVG (⟨s, hs⟩, w) *
      (countEdgeOcc e (walkEdges ch (φ.codewalk s w)) : ℝ) := mul_pos hstat hocc
  have hexp : 0 < expectedEdgeCount φ src hVG e := by
    rw [expectedEdgeCount_def]
    refine hterm.trans_le (Finset.single_le_sum
      (f := fun p : StateSub VG × (Fin q → X) ↦ codewordStationaryDist φ src hVG p *
        (countEdgeOcc e (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℝ))
      (fun p _ ↦ mul_nonneg ((codewordStationaryDist_isProbDist φ src hVG).nonneg p)
        (Nat.cast_nonneg _))
      (Finset.mem_univ ((⟨s, hs⟩, w) : StateSub VG × (Fin q → X))))
  rw [asymptoticEdgeProb_apply]
  exact div_pos hexp (lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG))

private lemma asymptoticEdgeProb_pos_wordValuedEdgeAt (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (xs : ℕ → (Fin q → X)) (k : ℕ) :
    0 < asymptoticEdgeProb φ src hVG (wordValuedEdgeAt φ xs k) := by
  set m := blockOfEdgeIndex φ xs k
  have h1 : cumCodewordLength φ xs m ≤ k := cumCodewordLength_blockOfEdgeIndex_le φ xs k
  have h2 : k < cumCodewordLength φ xs (m + 1) := lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs k
  have hi : k - cumCodewordLength φ xs m < (encodeWordSeq φ xs m).length := by
    rw [encodeWordSeq_def, length_walkEdges]; rw [cumCodewordLength_succ] at h2; omega
  have hk_eq : cumCodewordLength φ xs m + (k - cumCodewordLength φ xs m) = k := by omega
  have he_eq :
      wordValuedEdgeAt φ xs k = (encodeWordSeq φ xs m)[k - cumCodewordLength φ xs m]'hi := by
    simpa only [hk_eq] using wordValuedEdgeAt_cumCodewordLength_add φ xs hi
  have he_mem : wordValuedEdgeAt φ xs k ∈
      walkEdges ch (φ.codewalk (encodeStateSeq φ xs m) (xs m)) := by
    rw [he_eq, ← encodeWordSeq_def]
    exact List.getElem_mem hi
  exact asymptoticEdgeProb_pos_of_mem_walkEdges φ src hVG
    (encodeStateSeq_mem_of_isClosedIrred hVG xs m) (xs m) he_mem

private lemma asymptoticStateProb_pos_of_edge_pos (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {i j : V}
    (hpos : 0 < asymptoticEdgeProb φ src hVG (i, j)) :
    0 < asymptoticStateProb φ src hVG i := by
  rw [asymptoticStateProb_apply]
  exact hpos.trans_le (Finset.single_le_sum (fun k _ ↦ asymptoticEdgeProb_nonneg φ src hVG (i, k))
    (Finset.mem_univ j))

lemma asymptoticStateProb_startState_pos (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    0 < asymptoticStateProb φ src hVG φ.startState := by
  let xs : ℕ → (Fin q → X) := fun _ _ ↦ src.nonempty.some
  have h0 := asymptoticEdgeProb_pos_wordValuedEdgeAt φ src hVG xs 0
  rw [← wordValuedEdgeAt_zero_fst φ xs]
  exact asymptoticStateProb_pos_of_edge_pos φ src hVG h0

/-- Every encoded edge prefix of length `m + 1` has strictly positive probability under
`hatEdgePrefixPMF φ src hVG (m + 1)`. -/
theorem hatEdgePrefixPMF_wordValuedEdgePrefixVec_ne_zero (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (xs : ℕ → (Fin q → X)) (m : ℕ) :
    hatEdgePrefixPMF φ src hVG (m + 1) (wordValuedEdgePrefixVec φ xs (m + 1)) ≠ 0 := by
  classical
  let v := wordValuedEdgePrefixVec φ xs (m + 1)
  have hchain : ∀ t : Fin m, (v t.castSucc).2 = (v t.succ).1 := fun t ↦ by
    have hval := (isValidEdgeSeq_def ch _).mp (isValidEdgeSeq_wordValuedEdgePrefix φ xs (m + 1))
    have hlen : (wordValuedEdgePrefix φ xs (m + 1)).length = m + 1 :=
      length_wordValuedEdgePrefix φ xs (m + 1)
    have hlt := t.isLt
    have ht1 : t.1 < (wordValuedEdgePrefix φ xs (m + 1)).length := by rw [hlen]; omega
    have ht2 : t.1 + 1 < (wordValuedEdgePrefix φ xs (m + 1)).length := by rw [hlen]; omega
    have hstep := List.isChain_iff_getElem.mp hval.2 t.1 (by rw [hlen]; omega)
    rw [getElem_wordValuedEdgePrefix φ xs ht1, getElem_wordValuedEdgePrefix φ xs ht2] at hstep
    simpa only [v, wordValuedEdgePrefixVec_apply, Fin.val_castSucc, Fin.val_succ] using hstep
  have hpos0 : 0 < asymptoticEdgeProb φ src hVG (v 0) := by
    simpa only [v, wordValuedEdgePrefixVec_apply, Fin.val_zero] using
      asymptoticEdgeProb_pos_wordValuedEdgeAt φ src hVG xs 0
  have hpos_ker : ∀ t : Fin m, 0 < hatEdgeKernel φ src hVG (v t.succ).1 (v t.succ).2 := fun t ↦ by
    have he : 0 < asymptoticEdgeProb φ src hVG (v t.succ) := by
      simpa only [v, wordValuedEdgePrefixVec_apply] using
        asymptoticEdgeProb_pos_wordValuedEdgeAt φ src hVG xs t.succ.1
    have hs := asymptoticStateProb_pos_of_edge_pos φ src hVG he
    rw [hatEdgeKernel_apply_of_pos φ src hVG hs]
    exact div_pos he hs
  have hpos_val : 0 < asymptoticEdgeProb φ src hVG (v 0) *
      ∏ t : Fin m, hatEdgeKernel φ src hVG (v t.succ).1 (v t.succ).2 :=
    mul_pos hpos0 (Finset.prod_pos fun t _ ↦ hpos_ker t)
  rw [hatEdgePrefixPMF_succ_apply, ite_eq_left hchain]
  exact ENNReal.ofReal_pos.mpr hpos_val |>.ne'

private lemma sum_fin_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (v : Fin n → α) (f : α → ℝ) :
    ∑ t : Fin n, f (v t) = ∑ a : α, ((List.ofFn v).count a : ℝ) * f a := by
  have hterm : ∀ t : Fin n, f (v t) = ∑ a : α, if v t = a then f a else 0 :=
    fun t ↦ by simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcnt : ∀ (k : ℕ) (u : Fin k → α),
      ∑ t : Fin k, (if u t = a then (1 : ℝ) else 0) = ((List.ofFn u).count a : ℝ) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons, Nat.cast_add, ih]
      simp [beq_iff_eq, add_comm]
  rw [← hcnt n v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

/-- **Exact Markov log-probability formula**: for any input stream `xs` and horizon `m + 1`,
`-log₂ P̂(E₁^{m+1}) = -log₂ P̂_{v₀} + ∑ e, N_e(E₁^{m+1}) * (-log₂ t^H_e)`. -/
theorem neg_logb_toReal_hatEdgePrefixPMF_wordValuedEdgePrefixVec [DecidableEq V]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (xs : ℕ → (Fin q → X)) (m : ℕ) :
    -Real.logb 2 (hatEdgePrefixPMF φ src hVG (m + 1)
        (wordValuedEdgePrefixVec φ xs (m + 1))).toReal =
      -Real.logb 2 (asymptoticStateProb φ src hVG φ.startState) +
        ∑ e : V × V, (countEdgeOcc e (wordValuedEdgePrefix φ xs (m + 1)) : ℝ) *
          (-Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2)) := by
  let v := wordValuedEdgePrefixVec φ xs (m + 1)
  have hchain : ∀ t : Fin m, (v t.castSucc).2 = (v t.succ).1 := fun t ↦ by
    have hval := (isValidEdgeSeq_def ch _).mp (isValidEdgeSeq_wordValuedEdgePrefix φ xs (m + 1))
    have hlen : (wordValuedEdgePrefix φ xs (m + 1)).length = m + 1 :=
      length_wordValuedEdgePrefix φ xs (m + 1)
    have hlt := t.isLt
    have ht1 : t.1 < (wordValuedEdgePrefix φ xs (m + 1)).length := by rw [hlen]; omega
    have ht2 : t.1 + 1 < (wordValuedEdgePrefix φ xs (m + 1)).length := by rw [hlen]; omega
    have hstep := List.isChain_iff_getElem.mp hval.2 t.1 (by rw [hlen]; omega)
    rw [getElem_wordValuedEdgePrefix φ xs ht1, getElem_wordValuedEdgePrefix φ xs ht2] at hstep
    simpa only [v, wordValuedEdgePrefixVec_apply, Fin.val_castSucc, Fin.val_succ] using hstep
  have hfst : (v 0).1 = φ.startState := by
    simpa only [v, wordValuedEdgePrefixVec_apply, Fin.val_zero] using wordValuedEdgeAt_zero_fst φ xs
  have hs0 : 0 < asymptoticStateProb φ src hVG φ.startState :=
    asymptoticStateProb_startState_pos φ src hVG
  have hker_pos : ∀ t : Fin (m + 1),
      0 < hatEdgeKernel φ src hVG (v t).1 (v t).2 := fun t ↦ by
    have he : 0 < asymptoticEdgeProb φ src hVG (v t) := by
      simpa only [v, wordValuedEdgePrefixVec_apply] using
        asymptoticEdgeProb_pos_wordValuedEdgeAt φ src hVG xs t.1
    have hs := asymptoticStateProb_pos_of_edge_pos φ src hVG he
    rw [hatEdgeKernel_apply_of_pos φ src hVG hs]
    exact div_pos he hs
  have hmass : (hatEdgePrefixPMF φ src hVG (m + 1) v).toReal =
      asymptoticStateProb φ src hVG φ.startState *
        ∏ t : Fin (m + 1), hatEdgeKernel φ src hVG (v t).1 (v t).2 := by
    rw [toReal_hatEdgePrefixPMF_succ, ite_eq_left hchain, Fin.prod_univ_succ]
    have he0 : asymptoticEdgeProb φ src hVG (v 0) =
        asymptoticStateProb φ src hVG φ.startState *
          hatEdgeKernel φ src hVG (v 0).1 (v 0).2 := by
      have hs0' : 0 < asymptoticStateProb φ src hVG (v 0).1 := hfst ▸ hs0
      rw [← hfst, hatEdgeKernel_apply_of_pos φ src hVG hs0', mul_div_cancel₀ _ hs0'.ne',
        Prod.mk.eta]
    rw [he0, mul_assoc]
  have hprod_pos : 0 < ∏ t : Fin (m + 1), hatEdgeKernel φ src hVG (v t).1 (v t).2 :=
    Finset.prod_pos fun t _ ↦ hker_pos t
  rw [hmass, Real.logb_mul hs0.ne' hprod_pos.ne',
    Real.logb_prod Finset.univ _ fun t _ ↦ (hker_pos t).ne', neg_add, ← Finset.sum_neg_distrib]
  congr 1
  have hsum_eq := sum_fin_eq_sum_count (m + 1) v
    (fun e : V × V ↦ -Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2))
  simpa only [v, list_ofFn_wordValuedEdgePrefixVec, countEdgeOcc_def] using hsum_eq

end SupportAndLogFormula

section NormalizedKLLemma4

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

/-- Finite-horizon base-2 KL divergence $D_2(E_1^n \Vert \hat{E}_1^n)$ between `edgePrefixPMF` and
the Markov approximation `hatEdgePrefixPMF` (`paper.tex:678`). -/
def prefixKLDiv (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (n : ℕ) : ℝ :=
  (Real.log 2)⁻¹ *
    InformationTheory.discreteKLDiv
      (fun v ↦ (edgePrefixPMF φ src n v).toReal)
      (fun v ↦ (hatEdgePrefixPMF φ src hVG n v).toReal)

lemma prefixKLDiv_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (n : ℕ) :
    prefixKLDiv φ src hVG n =
      (Real.log 2)⁻¹ *
        InformationTheory.discreteKLDiv
          (fun v ↦ (edgePrefixPMF φ src n v).toReal)
          (fun v ↦ (hatEdgePrefixPMF φ src hVG n v).toReal) := by
  simp only [prefixKLDiv]

private lemma hatEdgePrefixPMF_toReal_ne_zero_of_edgePrefixPMF (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (n : ℕ)
    {v : Fin n → V × V} (hp : (edgePrefixPMF φ src n v).toReal ≠ 0) :
    (hatEdgePrefixPMF φ src hVG n v).toReal ≠ 0 := by
  classical
  have hp_ne : edgePrefixPMF φ src n v ≠ 0 := fun h ↦ hp (by simp [h])
  have hex : ∃ w : Fin (n + 1) → (Fin q → X),
      v = wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) n := by
    by_contra hnone
    push Not at hnone
    apply hp_ne
    rw [edgePrefixPMF_def, PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right (hnone w)
  obtain ⟨w, rfl⟩ := hex
  cases n with
  | zero =>
    have h0 : wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) 0 =
        Fin.elim0 := funext fun t ↦ Fin.elim0 t
    rw [h0, hatEdgePrefixPMF_zero, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
    exact one_ne_zero
  | succ m =>
    have hne := hatEdgePrefixPMF_wordValuedEdgePrefixVec_ne_zero φ src hVG
      (extendWords (fun _ ↦ src.nonempty.some) w) m
    exact (ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)).ne'

/-- Nonnegativity of `prefixKLDiv φ src hVG n` ($0 \le D_2(E_1^n \Vert \hat{E}_1^n)$). -/
theorem prefixKLDiv_nonneg (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (n : ℕ) :
    0 ≤ prefixKLDiv φ src hVG n := by
  rw [prefixKLDiv_def]
  refine mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le) ?_
  refine InformationTheory.discreteKLDiv_nonneg
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one _) (PMF.sum_toReal_eq_one _) fun v hq ↦ ?_
  by_contra hp
  exact hatEdgePrefixPMF_toReal_ne_zero_of_edgePrefixPMF φ src hVG n hp hq

private lemma pmfEntropyBase_two_eq_sum {α : Type*} [Fintype α] (p : PMF α) :
    InformationTheory.pmfEntropyBase 2 p =
      ∑ a : α, (p a).toReal * (-Real.logb 2 (p a).toReal) := by
  rw [InformationTheory.pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb, Nat.cast_ofNat]
  ring

private lemma prefixKLDiv_eq_crossEntropy_sub (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (n : ℕ) :
    prefixKLDiv φ src hVG n =
      (∑ v : Fin n → V × V, (edgePrefixPMF φ src n v).toReal *
        (-Real.logb 2 (hatEdgePrefixPMF φ src hVG n v).toReal)) -
        InformationTheory.pmfEntropyBase 2 (edgePrefixPMF φ src n) := by
  rw [prefixKLDiv_def, discreteKLDiv_eq_sum, pmfEntropyBase_two_eq_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hp : (edgePrefixPMF φ src n v).toReal = 0
  · simp [hp]
  · have hp_pos : 0 < (edgePrefixPMF φ src n v).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hq_pos : 0 < (hatEdgePrefixPMF φ src hVG n v).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg
        (Ne.symm (hatEdgePrefixPMF_toReal_ne_zero_of_edgePrefixPMF φ src hVG n hp))
    rw [← div_eq_inv_mul, mul_div_assoc, ← Real.logb, Real.logb_div hp_pos.ne' hq_pos.ne']
    ring

private lemma integrable_countEdgeOcc_prefix [DecidableEq V] [MeasurableSpace X]
    [MeasurableSingletonClass X] (φ : FSCode ch X q) (src : IIDSource X) (e : V × V) (n : ℕ) :
    Integrable (fun xs ↦ (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ))
      (Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)) := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (fun xs ↦ (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ)) :=
    (Measurable.of_discrete (f := fun l : List (V × V) ↦ (countEdgeOcc e l : ℝ))).comp
      (measurable_wordValuedEdgePrefix φ n)
  refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun xs ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (countEdgeOcc_def e _ ▸ List.count_le_length.trans_eq
    (length_wordValuedEdgePrefix φ xs n))

private lemma crossEntropy_hatEdgePrefixPMF_succ_eq [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (m : ℕ) :
    (∑ v : Fin (m + 1) → V × V, (edgePrefixPMF φ src (m + 1) v).toReal *
        (-Real.logb 2 (hatEdgePrefixPMF φ src hVG (m + 1) v).toReal)) =
      (-Real.logb 2 (asymptoticStateProb φ src hVG φ.startState)) +
        ∑ e : V × V, (∫ xs : ℕ → (Fin q → X),
          (countEdgeOcc e (wordValuedEdgePrefix φ xs (m + 1)) : ℝ)
            ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)) *
          (-Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2)) := by
  let μInf := Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)
  let g : (Fin (m + 1) → V × V) → ℝ :=
    fun v ↦ -Real.logb 2 (hatEdgePrefixPMF φ src hVG (m + 1) v).toReal
  have h1 : (∑ v : Fin (m + 1) → V × V, (edgePrefixPMF φ src (m + 1) v).toReal * g v) =
      ∫ xs : ℕ → (Fin q → X), g (wordValuedEdgePrefixVec φ xs (m + 1)) ∂μInf := by
    simp_rw [← smul_eq_mul]
    rw [← PMF.integral_eq_sum (edgePrefixPMF φ src (m + 1)) g,
      edgePrefixPMF_toMeasure_eq_map φ src (m + 1),
      MeasureTheory.integral_map (measurable_wordValuedEdgePrefixVec φ (m + 1)).aemeasurable
        (Measurable.of_discrete (f := g)).stronglyMeasurable.aestronglyMeasurable]
  rw [h1]
  have hpoint : (fun xs : ℕ → (Fin q → X) ↦ g (wordValuedEdgePrefixVec φ xs (m + 1))) =
      fun xs ↦ (-Real.logb 2 (asymptoticStateProb φ src hVG φ.startState)) +
        ∑ e : V × V, (countEdgeOcc e (wordValuedEdgePrefix φ xs (m + 1)) : ℝ) *
          (-Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2)) :=
    funext fun xs ↦ neg_logb_toReal_hatEdgePrefixPMF_wordValuedEdgePrefixVec φ src hVG xs m
  rw [hpoint, integral_add (integrable_const _) (integrable_finsetSum _ fun e _ ↦
    (integrable_countEdgeOcc_prefix φ src e (m + 1)).mul_const _),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun e _ ↦
      (integrable_countEdgeOcc_prefix φ src e (m + 1)).mul_const _]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ integral_mul_const _ _

/-- **Lemma 4 (`state::lemma::entropy_rate_bound`, `paper.tex:687`)**:
when `1 ≤ q`, the asymptotic normalized KL divergence between `E_1^n` and its Markov approximation
`Ê_1^n` equals `H(Ê) - H₂(X) / f`. -/
theorem tendsto_asymptoticNormalizedKL (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ ↦ prefixKLDiv φ src hVG n / (n : ℝ)) atTop
      (𝓝 (edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) -
        InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG)) := by
  classical
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let c₀ : ℝ := -Real.logb 2 (asymptoticStateProb φ src hVG φ.startState)
  have hc₀ : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := c₀)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hcross : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ)⁻¹ +
      ∑ e : V × V, ((1 / (n : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ)
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)) *
        (-Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2))) atTop
      (𝓝 (edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG))) := by
    have hsum := tendsto_finsetSum Finset.univ fun e (_ : e ∈ Finset.univ) ↦
      (tendsto_asymptoticEdgeProb φ src hVG e).mul
        (tendsto_const_nhds (x := -Real.logb 2 (hatEdgeKernel φ src hVG e.1 e.2)))
    rw [← edgeFlowEntropyRate_asymptoticEdgeProb_eq φ src hVG] at hsum
    simpa only [zero_add] using hc₀.add hsum
  have hlim := hcross.sub (tendsto_codewordEntropyRate φ src hVG hq)
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  cases n with
  | zero => omega
  | succ m =>
    dsimp only
    rw [prefixKLDiv_eq_crossEntropy_sub, sub_div, crossEntropy_hatEdgePrefixPMF_succ_eq]
    congr 1
    rw [add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [one_div, div_eq_mul_inv]
    ring

/-- **Remark 1 (`state::rmk::iid`, `paper.tex:695`)**:
when `H(Ê) = H₂(X) / f`, the asymptotic normalized KL divergence vanishes. -/
theorem tendsto_asymptoticNormalizedKL_eq_zero (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q)
    (heq : edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) =
      InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG) :
    Tendsto (fun n : ℕ ↦ prefixKLDiv φ src hVG n / (n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_asymptoticNormalizedKL φ src hVG hq
  rwa [heq, sub_self] at h

/-- **Shaping feasibility entropy bound (Eqs. (29)/(33))**:
when `1 ≤ q`, every valid finite-state code satisfies
`H₂(X) / f ≤ H(P̂_e)`. -/
theorem shaping_feasibility_entropy_bound (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q) :
    InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG ≤
      edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) := by
  have hnn : ∀ n : ℕ, 0 ≤ prefixKLDiv φ src hVG n / (n : ℝ) := fun n ↦
    div_nonneg (prefixKLDiv_nonneg φ src hVG n) (Nat.cast_nonneg n)
  have hlim := ge_of_tendsto (tendsto_asymptoticNormalizedKL φ src hVG hq)
    (Eventually.of_forall hnn)
  exact sub_nonneg.mp hlim

end NormalizedKLLemma4

end Papers.arxiv_2205_03731

end
