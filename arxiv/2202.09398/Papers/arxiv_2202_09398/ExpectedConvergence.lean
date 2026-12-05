module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09398.ConvergenceTime

import PaperLib.LinearAlgebra.Matrix.PowerRootLimit
import Papers.arxiv_2202_09398.MatrixDecomposition

/-!
# Expected Convergence Time of PPAC Under Finite Second Moments

This module formalizes the finite-second-moment condition, initial $L^2$ consensus error bound,
Bochner integrability, uniform non-asymptotic logarithmic expectation bound, and asymptotic
Big-$O$ bound as $\varepsilon \to 0^+$ for the convergence time $t_\varepsilon$ of the Provably
Private Averaging Consensus (PPAC) protocol under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.HasPPACFiniteSecondMoments`,
  `Papers.arxiv_2202_09398.hasPPACFiniteSecondMoments_def`,
  `Papers.arxiv_2202_09398.hasPPACFiniteSecondMoments_iff`,
  `Papers.arxiv_2202_09398.HasPPACFiniteSecondMoments.memLp`: $L^2(P)$ membership for all
  $2|E|$ PPAC randomness sources.
* `Papers.arxiv_2202_09398.integral_norm_ppacInit_sub_consensusVec_sq_le`: integrability and
  moment bound $\mathbb{E}[\|\mathbf{v}(0) - \mathbf{u}^*\|_2^2] \le |V| (d_{\max}^2 + 1)^2
  (\mu_{\max}^2 + \sigma_{\max}^2)$.
* `Papers.arxiv_2202_09398.integrable_ppacConvTimeRV`,
  `Papers.arxiv_2202_09398.integral_ppacConvTimeRV_le`,
  `Papers.arxiv_2202_09398.integral_ppacConvTimeRV_isBigO`: Bochner integrability of
  $t_\varepsilon$ for all $\varepsilon > 0$, uniform non-asymptotic logarithmic upper bound for
  $\varepsilon \in (0, 2]$, and $\mathbb{E}[t_\varepsilon] = \mathcal{O}(\log((1 + \mu_{\max}^2 +
  \sigma_{\max}^2) / \varepsilon))$ as $\varepsilon \to 0^+$.

## Source correspondence

*  part (iii), `\eqref{ad2}` in `arxiv.tex`:
  `HasPPACFiniteSecondMoments`, `integrable_ppacConvTimeRV`, `integral_ppacConvTimeRV_le`,
  `integral_ppacConvTimeRV_isBigO`.
* `\eqref{a38}`–`\eqref{46}` in `appendix.tex`:
  `integral_norm_ppacInit_sub_consensusVec_sq_le`, `integral_ppacConvTimeRV_le`.

## Formalization Notes

* In  part (iii) (`\eqref{ad2}`, `arxiv.tex`,
  lines 458–468, and `appendix.tex`, lines 639–677,
  `arXiv:2202.09398`),  (`IsPPACRandomness`) omits finite second moments (shown
  necessary in `Papers.arxiv_2202_09398.HeavyTailCounterexample`), supplied here by
  `HasPPACFiniteSecondMoments`. In addition, line 642 of
  `appendix.tex` infers
  $\|W - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top\|_2 < 1$ directly from
  $\rho(W - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top) < 1$, which need not hold for non-normal
  consensus matrices; we establish `integral_ppacConvTimeRV_le` and
  `integral_ppacConvTimeRV_isBigO` for arbitrary consensus matrices via Gelfand's spectral radius
  formula without requiring symmetry or normality of $W$.
-/

public section

namespace Papers.arxiv_2202_09398

open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

section ExpectedConvTime

variable {V Ω : Type*}

/-- Finite-second-moment condition for PPAC randomness sources: every random variable
`ppacSourceRV G m u η · s` ($s \in \mathrm{PPACSourceIdx}$) belongs to $L^2(P)$. -/
def HasPPACFiniteSecondMoments [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) : Prop :=
  ∀ s : PPACSourceIdx G m, MeasureTheory.MemLp (fun ω ↦ ppacSourceRV G m u η ω s) 2 P

/-- Logical characterization of `HasPPACFiniteSecondMoments`. -/
theorem hasPPACFiniteSecondMoments_def [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) :
    HasPPACFiniteSecondMoments G m u η P ↔
      ∀ s : PPACSourceIdx G m,
        MeasureTheory.MemLp (fun ω ↦ ppacSourceRV G m u η ω s) 2 P := by rfl

@[simp, grind =] theorem hasPPACFiniteSecondMoments_iff [MeasurableSpace Ω] (G : SimpleGraph V)
    (m : V → V) (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) :
    HasPPACFiniteSecondMoments G m u η P ↔
      ∀ s : PPACSourceIdx G m,
        MeasureTheory.MemLp (fun ω ↦ ppacSourceRV G m u η ω s) 2 P := by rfl

/-- Projection extracting $L^2(P)$ membership of source $s$ from `HasPPACFiniteSecondMoments`. -/
theorem HasPPACFiniteSecondMoments.memLp [MeasurableSpace Ω] {G : SimpleGraph V} {m : V → V}
    {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}
    (h : HasPPACFiniteSecondMoments G m u η P) (s : PPACSourceIdx G m) :
    MeasureTheory.MemLp (fun ω ↦ ppacSourceRV G m u η ω s) 2 P := h s

private noncomputable def ppacErrSourceCoeff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : V → V) (i : V) : PPACSourceIdx G m → ℝ
  | Sum.inl j =>
      if G.Adj i j ∧ i = m j then 1 - (Fintype.card V : ℝ)⁻¹ else -(Fintype.card V : ℝ)⁻¹
  | Sum.inr p =>
      if G.Adj i p.1.1 ∧ i = m p.1.1 then -1
      else if G.Adj i p.1.1 ∧ i ≠ m p.1.1 ∧ p.1.2 = i then 1
      else 0

private lemma ppacInit_sub_consensusVec_eq_sum_ppacErrSourceCoeff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacInit G m u η i - Matrix.consensusVec u i =
      ∑ s : PPACSourceIdx G m, ppacErrSourceCoeff G m i s * ppacSourceVec G m u η s := by
  have hv : ppacInit G m u η i =
      (∑ j : V, (if G.Adj i j ∧ i = m j then (1 : ℝ) else 0) * u j) +
        ∑ p : PPACNoiseIdx G m,
          (if G.Adj i p.1.1 ∧ i = m p.1.1 then (-1 : ℝ)
            else if G.Adj i p.1.1 ∧ i ≠ m p.1.1 ∧ p.1.2 = i then 1 else 0) * η p := by
    rw [ppacInit_apply]
    have hrow : ∀ k ∈ G.neighborFinset i, ppacFragmentMatrix G m u η k i =
        (if i = m k then u k - ∑ p : PPACNoiseIdx G m, (if p.1.1 = k then η p else 0)
          else ∑ p : PPACNoiseIdx G m, (if p.1 = (k, i) then η p else 0)) := fun k hk ↦ by
      have hadj : G.Adj k i := ((G.mem_neighborFinset i k).mp hk).symm
      by_cases hmk : i = m k
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmk hnot,
          ppacFragmentMatrix_apply_of_eq_choice G m hadj hmk]
        congr 1; symm; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp ↦ ⟨p.1.2, (Finset.mem_filter.mp hp).2 ▸ p.2.1,
            (Finset.mem_filter.mp hp).2 ▸ p.2.2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · exact fun a ha b hb hab ↦ Subtype.ext (Prod.ext
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
            (congrArg Subtype.val hab))
        · exact fun q _ ↦ ⟨⟨(k, q.1), q.2.1, q.2.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact fun p hp ↦ congrArg η (Subtype.ext (Prod.ext (Finset.mem_filter.mp hp).2 rfl))
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hmk,
          ppacFragmentMatrix_apply_of_adj_ne G m hadj hmk]
        symm
        have heq : ∀ p : PPACNoiseIdx G m, (p.1 = (k, i)) ↔ p = ⟨(k, i), hadj, hmk⟩ := fun p ↦
          ⟨fun hp ↦ Subtype.ext hp, fun hp ↦ congrArg Subtype.val hp⟩
        simp [heq]
    rw [Finset.sum_congr rfl hrow]
    have hsplit : ∀ k ∈ G.neighborFinset i,
        (if i = m k then u k - ∑ p : PPACNoiseIdx G m, (if p.1.1 = k then η p else 0)
          else ∑ p : PPACNoiseIdx G m, (if p.1 = (k, i) then η p else 0)) =
        (if i = m k then u k else 0) + ∑ p : PPACNoiseIdx G m,
          (if i = m k then (if p.1.1 = k then -η p else 0)
            else (if p.1 = (k, i) then η p else 0)) := fun k _ ↦ by
      split_ifs with hmk
      · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        exact congrArg (u k + ·) (Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp)
      · rw [zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      have hsub : (G.neighborFinset i).filter (fun k ↦ i = m k) =
          Finset.univ.filter (fun k ↦ G.Adj i k ∧ i = m k) := by ext k; simp [G.mem_neighborFinset]
      rw [hsub]; simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp_in : p.1.1 ∈ G.neighborFinset i
      · have hp_adj : G.Adj i p.1.1 := (G.mem_neighborFinset i p.1.1).mp hp_in
        rw [Finset.sum_eq_single p.1.1]
        · by_cases hmk : i = m p.1.1
          · simp [hmk, hmk ▸ hp_adj]
          · by_cases hp2 : p.1.2 = i <;> simp [hp_adj, hmk, hp2, Prod.ext_iff]
        · intro k _ hkne; by_cases hmk : i = m k <;> simp [hmk, Prod.ext_iff, hkne.symm]
        · intro hnot; exact absurd hp_in hnot
      · have hnadj : ¬ G.Adj i p.1.1 := fun h ↦ hp_in ((G.mem_neighborFinset i p.1.1).mpr h)
        simp only [hnadj, false_and, ite_false, zero_mul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkne : p.1.1 ≠ k := fun h ↦ hp_in (h ▸ hk)
        by_cases hmk : i = m k <;> simp [hmk, Prod.ext_iff, hkne]
  rw [hv, Fintype.sum_sum_type]
  have hcons : Matrix.consensusVec u i = ∑ j : V, (Fintype.card V : ℝ)⁻¹ * u j := by
    rw [Matrix.consensusVec_apply, div_eq_inv_mul, Finset.mul_sum]
  have hrearr : (∑ j : V, (if G.Adj i j ∧ i = m j then (1 : ℝ) else 0) * u j) +
      (∑ p : PPACNoiseIdx G m, (if G.Adj i p.1.1 ∧ i = m p.1.1 then (-1 : ℝ)
        else if G.Adj i p.1.1 ∧ i ≠ m p.1.1 ∧ p.1.2 = i then 1 else 0) * η p) -
      ∑ j : V, (Fintype.card V : ℝ)⁻¹ * u j =
      ((∑ j : V, (if G.Adj i j ∧ i = m j then (1 : ℝ) else 0) * u j) -
        ∑ j : V, (Fintype.card V : ℝ)⁻¹ * u j) +
      ∑ p : PPACNoiseIdx G m, (if G.Adj i p.1.1 ∧ i = m p.1.1 then (-1 : ℝ)
        else if G.Adj i p.1.1 ∧ i ≠ m p.1.1 ∧ p.1.2 = i then 1 else 0) * η p := by ring
  rw [hcons, hrearr, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Finset.sum_congr rfl fun p _ ↦ by simp only [ppacErrSourceCoeff, ppacSourceVec_inr])
  simp only [ppacErrSourceCoeff, ppacSourceVec_inl]; split_ifs <;> ring

private lemma sum_abs_ppacErrSourceCoeff_le [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V} (hm : IsNeighborChoice G m) (i : V) :
    ∑ s : PPACSourceIdx G m, |ppacErrSourceCoeff G m i s| ≤ (G.maxDegree : ℝ) ^ 2 + 1 := by
  rw [Fintype.sum_sum_type]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinl : ∑ j : V, |ppacErrSourceCoeff G m i (Sum.inl j)| ≤ (G.degree i : ℝ) + 1 := by
    have hle_j : ∀ j : V, |ppacErrSourceCoeff G m i (Sum.inl j)| ≤
        (if G.Adj i j ∧ i = m j then (1 : ℝ) else 0) + (Fintype.card V : ℝ)⁻¹ := fun j ↦ by
      dsimp [ppacErrSourceCoeff]; split_ifs
      · have hc1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
        rw [abs_of_nonneg (by linarith [inv_le_one_of_one_le₀ hc1])]
        linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ by positivity]
      · rw [abs_neg, abs_of_nonneg (by positivity), zero_add]
    refine (Finset.sum_le_sum fun j _ ↦ hle_j j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
    gcongr; rw [← Finset.sum_filter]
    have hsub : (Finset.univ.filter fun j : V ↦ G.Adj i j ∧ i = m j).card ≤ G.degree i := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun j hj ↦
        (G.mem_neighborFinset i j).mpr (Finset.mem_filter.mp hj).2.1
    exact_mod_cast (by simpa using hsub :
      ∑ _j ∈ Finset.univ.filter (fun j : V ↦ G.Adj i j ∧ i = m j), (1 : ℝ) ≤ G.degree i)
  have hnoise_sum : ∑ p : PPACNoiseIdx G m, |ppacErrSourceCoeff G m i (Sum.inr p)| ≤
      (G.degree i : ℝ) * ((G.maxDegree : ℝ) - 1) := by
    have hp_le : ∀ p : PPACNoiseIdx G m, |ppacErrSourceCoeff G m i (Sum.inr p)| ≤
        if G.Adj i p.1.1 ∧ (i = m p.1.1 ∨ (i ≠ m p.1.1 ∧ p.1.2 = i)) then (1 : ℝ) else 0 := by
      intro p; dsimp [ppacErrSourceCoeff]
      by_cases h1 : G.Adj i p.1.1 ∧ i = m p.1.1
      · have hor : G.Adj i p.1.1 ∧ (i = m p.1.1 ∨ (i ≠ m p.1.1 ∧ p.1.2 = i)) :=
          ⟨h1.1, Or.inl h1.2⟩
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h1 hnot,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hor hnot]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        by_cases h2 : G.Adj i p.1.1 ∧ i ≠ m p.1.1 ∧ p.1.2 = i
        · have hor : G.Adj i p.1.1 ∧ (i = m p.1.1 ∨ (i ≠ m p.1.1 ∧ p.1.2 = i)) :=
            ⟨h2.1, Or.inr h2.2⟩
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h2 hnot,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hor hnot]
          norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, abs_zero]
          split_ifs <;> linarith
    refine (Finset.sum_le_sum fun p _ ↦ hp_le p).trans ?_
    have hfiber : (∑ p : PPACNoiseIdx G m,
        if G.Adj i p.1.1 ∧ (i = m p.1.1 ∨ (i ≠ m p.1.1 ∧ p.1.2 = i)) then (1 : ℝ) else 0) =
        ∑ k ∈ G.neighborFinset i, ∑ q : { q : V // G.Adj k q ∧ q ≠ m k },
          if i = m k ∨ (i ≠ m k ∧ q.1 = i) then (1 : ℝ) else 0 := by
      have heq_univ : (∑ p : PPACNoiseIdx G m,
          if G.Adj i p.1.1 ∧ (i = m p.1.1 ∨ (i ≠ m p.1.1 ∧ p.1.2 = i)) then (1 : ℝ) else 0) =
          ∑ k : V, ∑ q : { q : V // G.Adj k q ∧ q ≠ m k },
            if G.Adj i k ∧ (i = m k ∨ (i ≠ m k ∧ q.1 = i)) then (1 : ℝ) else 0 := by
        rw [← Fintype.sum_sigma']
        exact Fintype.sum_equiv (ppacNoiseIdxSigmaEquiv G m) _ _
          fun p ↦ by rw [ppacNoiseIdxSigmaEquiv_apply]
      rw [heq_univ]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
      · exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [(G.mem_neighborFinset i k).mp hk]
      · intro k _ hkn
        simp [show ¬ G.Adj i k from fun h ↦ hkn ((G.mem_neighborFinset i k).mpr h)]
    rw [hfiber]
    have hk_bound : ∀ k ∈ G.neighborFinset i,
        (∑ q : { q : V // G.Adj k q ∧ q ≠ m k },
          if i = m k ∨ (i ≠ m k ∧ q.1 = i) then (1 : ℝ) else 0) ≤
          (G.maxDegree : ℝ) - 1 := fun k hk ↦ by
      have hadj : G.Adj k i := ((G.mem_neighborFinset i k).mp hk).symm
      by_cases hmk : i = m k
      · simp only [hmk, true_or, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one]
        have hcard_q : Fintype.card { q : V // G.Adj k q ∧ q ≠ m k } = G.degree k - 1 := by
          rw [← G.card_neighborFinset_eq_degree,
            ← Finset.card_erase_of_mem ((G.mem_neighborFinset k (m k)).mpr (hm.adj k)),
            Fintype.card_of_subtype ((G.neighborFinset k).erase (m k))
              (fun q ↦ by simp [Finset.mem_erase, G.mem_neighborFinset, and_comm])]
        have hk_deg := G.degree_le_maxDegree k
        have hd1 : 1 ≤ G.maxDegree := (Nat.succ_le_of_lt (hm.adj k).degree_pos_left).trans hk_deg
        rw [hcard_q]
        have hle : ((G.degree k - 1 : ℕ) : ℝ) ≤ ((G.maxDegree - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hk_deg 1
        rwa [Nat.cast_sub hd1, Nat.cast_one] at hle
      · simp only [hmk, false_or, ne_eq, not_false_eq_true, true_and]
        let q0 : { q : V // G.Adj k q ∧ q ≠ m k } := ⟨i, hadj, hmk⟩
        have hsingle : (∑ q : { q : V // G.Adj k q ∧ q ≠ m k },
            if q.1 = i then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single q0]
          · simp [q0]
          · intro q _ hqne; simp [show q.1 ≠ i from fun h ↦ hqne (Subtype.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ q0) hnot
        rw [hsingle]
        have hsub2 : ({i, m k} : Finset V) ⊆ G.neighborFinset k := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with hvi | hmem
          · exact hvi ▸ (G.mem_neighborFinset k i).mpr hadj
          · exact Finset.mem_singleton.mp hmem ▸ (G.mem_neighborFinset k (m k)).mpr (hm.adj k)
        have hcard2 : 2 ≤ G.degree k :=
          Finset.card_pair hmk ▸ G.card_neighborFinset_eq_degree k ▸ Finset.card_le_card hsub2
        have hd2 : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by
          exact_mod_cast hcard2.trans (G.degree_le_maxDegree k)
        linarith
    refine (Finset.sum_le_sum hk_bound).trans_eq ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hdeg_le : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) := by
    exact_mod_cast G.degree_le_maxDegree i
  calc
    (∑ j : V, |ppacErrSourceCoeff G m i (Sum.inl j)|) +
        ∑ p : PPACNoiseIdx G m, |ppacErrSourceCoeff G m i (Sum.inr p)|
        ≤ ((G.degree i : ℝ) + 1) + (G.degree i : ℝ) * ((G.maxDegree : ℝ) - 1) :=
          add_le_add hinl hnoise_sum
    _ = (G.degree i : ℝ) * (G.maxDegree : ℝ) + 1 := by ring
    _ ≤ (G.maxDegree : ℝ) * (G.maxDegree : ℝ) + 1 := by gcongr
    _ = (G.maxDegree : ℝ) ^ 2 + 1 := by ring

private lemma sum_sq_ppacErrSourceCoeff_le [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V} (hm : IsNeighborChoice G m) (i : V) :
    ∑ s : PPACSourceIdx G m, ppacErrSourceCoeff G m i s ^ 2 ≤ (G.maxDegree : ℝ) ^ 2 + 1 := by
  have hle1 : ∀ s : PPACSourceIdx G m, |ppacErrSourceCoeff G m i s| ≤ 1 := fun s ↦ by
    rcases s with j | p
    · dsimp [ppacErrSourceCoeff]
      have hc1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
      have hinv_le : (Fintype.card V : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      split_ifs
      · rw [abs_of_nonneg (by linarith)]
        linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ by positivity]
      · rw [abs_neg, abs_of_nonneg (by positivity)]; exact hinv_le
    · dsimp [ppacErrSourceCoeff]; split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun s _ ↦ ?_).trans (sum_abs_ppacErrSourceCoeff_le G hm i)
  have h0 := abs_nonneg (ppacErrSourceCoeff G m i s)
  nlinarith [hle1 s, sq_abs (ppacErrSourceCoeff G m i s)]

/-- Under a neighbor choice $m$, `IsPPACRandomness G m u η P`, and
`HasPPACFiniteSecondMoments G m u η P` on a nonempty finite vertex type $V$, the squared initial
Euclidean consensus error $\|\mathbf{v}(0) - \mathbf{u}^*\|_2^2$ is $P$-integrable with expectation
bounded by $|V| (d_{\max}^2 + 1)^2 (\mu_{\max}^2 + \sigma_{\max}^2)$. -/
theorem integral_norm_ppacInit_sub_consensusVec_sq_le [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace Ω] (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}
    (hRand : IsPPACRandomness G m u η P) (hL2 : HasPPACFiniteSecondMoments G m u η P) :
    Integrable (fun ω ↦
        ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2) P ∧
      ∫ ω, ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2 ∂P ≤
        (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 *
          (ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P) := by
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hcoord_eq : ∀ i : V, (fun ω ↦ ppacInit G m (u ω) (η ω) i - Matrix.consensusVec (u ω) i) =
      ∑ s : PPACSourceIdx G m, fun ω ↦ ppacErrSourceCoeff G m i s * ppacSourceRV G m u η ω s :=
    fun i ↦ funext fun ω ↦ by
      rw [ppacInit_sub_consensusVec_eq_sum_ppacErrSourceCoeff G m (u ω) (η ω) i,
        Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [ppacSourceRV_apply]
  have hcoord_memLp : ∀ i : V, MemLp (fun ω ↦ ppacInit G m (u ω) (η ω) i -
      Matrix.consensusVec (u ω) i) 2 P := fun i ↦ by
    rw [hcoord_eq i]; exact memLp_finsetSum' _ fun s _ ↦ (hL2.memLp s).const_mul _
  have hcoord_int_sq : ∀ i : V, Integrable (fun ω ↦
      (ppacInit G m (u ω) (η ω) i - Matrix.consensusVec (u ω) i) ^ 2) P := fun i ↦
    (hcoord_memLp i).integrable_sq
  have hnorm_sq_eq : (fun ω ↦ ‖WithLp.toLp 2
      (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2) =
      fun ω ↦ ∑ i : V, (ppacInit G m (u ω) (η ω) i - Matrix.consensusVec (u ω) i) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  refine ⟨hnorm_sq_eq ▸ integrable_finsetSum _ fun i _ ↦ hcoord_int_sq i, ?_⟩
  have hcoord_bound : ∀ i : V,
      ∫ ω, (ppacInit G m (u ω) (η ω) i - Matrix.consensusVec (u ω) i) ^ 2 ∂P ≤
        ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 *
          (ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P) := fun i ↦ by
    let X : Ω → ℝ := fun ω ↦ ppacInit G m (u ω) (η ω) i - Matrix.consensusVec (u ω) i
    have hE_sq_le : (∫ ω, X ω ∂P) ^ 2 + ProbabilityTheory.variance X P = ∫ ω, X ω ^ 2 ∂P := by
      have hv := ProbabilityTheory.variance_eq_sub (hcoord_memLp i)
      change ProbabilityTheory.variance X P = (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 at hv
      linarith
    have hdmax_pos : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (hm.adj i).degree_pos_left).trans (G.degree_le_maxDegree i)
    have hmean_bound : |∫ ω, X ω ∂P| ≤ ((G.maxDegree : ℝ) ^ 2 + 1) * ppacMeanMax G m u η P := by
      have hX_sum : (fun ω ↦ X ω) = fun ω ↦ ∑ s : PPACSourceIdx G m,
          ppacErrSourceCoeff G m i s * ppacSourceRV G m u η ω s := by
        ext ω; simpa [X] using congrFun (hcoord_eq i) ω
      rw [hX_sum,
        integral_finsetSum _ fun s _ ↦ ((hL2.memLp s).const_mul _).integrable one_le_two]
      simp_rw [integral_const_mul, ← ppacSourceMean_def]
      calc
        |∑ s : PPACSourceIdx G m, ppacErrSourceCoeff G m i s * ppacSourceMean G m u η P s|
            ≤ ∑ s : PPACSourceIdx G m, |ppacErrSourceCoeff G m i s| * ppacMeanMax G m u η P := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_ppacSourceMean_le_ppacMeanMax G m u η P s)
                (abs_nonneg _)
        _ = (∑ s : PPACSourceIdx G m, |ppacErrSourceCoeff G m i s|) * ppacMeanMax G m u η P :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((G.maxDegree : ℝ) ^ 2 + 1) * ppacMeanMax G m u η P :=
            mul_le_mul_of_nonneg_right (sum_abs_ppacErrSourceCoeff_le G hm i)
              (ppacMeanMax_nonneg G m u η P)
    have hvar_bound : ProbabilityTheory.variance X P ≤
        ((G.maxDegree : ℝ) ^ 2 + 1) * ppacVarMax G m u η P := by
      have hind_terms : Set.Pairwise ((Finset.univ : Finset (PPACSourceIdx G m)) : Set _)
          fun s t ↦ (fun ω ↦ ppacErrSourceCoeff G m i s * ppacSourceRV G m u η ω s) ⟂ᵢ[P]
            (fun ω ↦ ppacErrSourceCoeff G m i t * ppacSourceRV G m u η ω t) := fun s _ t _ hst ↦
        (hRand.iIndepFun.indepFun hst).comp
          (measurable_id.const_mul (ppacErrSourceCoeff G m i s))
          (measurable_id.const_mul (ppacErrSourceCoeff G m i t))
      rw [show X = ∑ s : PPACSourceIdx G m,
        fun ω ↦ ppacErrSourceCoeff G m i s * ppacSourceRV G m u η ω s from hcoord_eq i,
        IndepFun.variance_sum (fun s _ ↦ (hL2.memLp s).const_mul _) hind_terms]
      calc
        ∑ s : PPACSourceIdx G m,
            ProbabilityTheory.variance
              (fun ω ↦ ppacErrSourceCoeff G m i s * ppacSourceRV G m u η ω s) P
            ≤ ∑ s : PPACSourceIdx G m, ppacErrSourceCoeff G m i s ^ 2 * ppacVarMax G m u η P :=
              Finset.sum_le_sum fun s _ ↦ by
                rw [ProbabilityTheory.variance_const_mul, ← ppacSourceVar_def]
                exact mul_le_mul_of_nonneg_left (ppacSourceVar_le_ppacVarMax G m u η P s)
                  (sq_nonneg _)
        _ = (∑ s : PPACSourceIdx G m, ppacErrSourceCoeff G m i s ^ 2) * ppacVarMax G m u η P :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((G.maxDegree : ℝ) ^ 2 + 1) * ppacVarMax G m u η P :=
            mul_le_mul_of_nonneg_right (sum_sq_ppacErrSourceCoeff_le G hm i)
              (ppacVarMax_nonneg G m u η P)
    have hmean_sq : (∫ ω, X ω ∂P) ^ 2 ≤
        ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 * ppacMeanMax G m u η P ^ 2 := by
      have h1 : |∫ ω, X ω ∂P| ^ 2 ≤ (((G.maxDegree : ℝ) ^ 2 + 1) * ppacMeanMax G m u η P) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hmean_bound 2
      rwa [sq_abs, mul_pow] at h1
    have hvar_le_sq : ProbabilityTheory.variance X P ≤
        ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 * ppacVarMax G m u η P :=
      hvar_bound.trans (mul_le_mul_of_nonneg_right (by nlinarith [hdmax_pos])
        (ppacVarMax_nonneg G m u η P))
    change ∫ ω, X ω ^ 2 ∂P ≤ _; linarith [hE_sq_le]
  rw [hnorm_sq_eq, integral_finsetSum _ fun i _ ↦ hcoord_int_sq i]
  exact (Finset.sum_le_sum fun i _ ↦ hcoord_bound i).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])

private lemma exists_gelfand_l2_bound_of_isConsensusMatrix [Fintype V] [Nonempty V]
    [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix) :
    ∃ (K α : ℝ), 1 ≤ K ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ (t : ℕ) (x : V → ℝ),
      ‖WithLp.toLp 2 (((W - Matrix.completeConsensus V) ^ t) *ᵥ x)‖ ≤
        K * α ^ t * ‖WithLp.toLp 2 x‖ := by
  let E : Matrix V V ℝ := W - Matrix.completeConsensus V
  have hρ_lt : E.realSpectralRadius < 1 := hW.realSpectralRadius_lt_one
  let α : ℝ := max (1 / 2) ((E.realSpectralRadius + 1) / 2)
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα_lt : α < 1 := max_lt (by norm_num) (by linarith)
  have hρ_lt_α : E.realSpectralRadius < α :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcol : ∀ j : V, ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ,
      ‖WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1)‖ ≤ C * α ^ t := fun j ↦ by
    obtain ⟨L, _, hL_le, hL_tend⟩ := E.exists_tendsto_norm_pow_mulVec_rpow (Pi.single j 1)
    have hev : ∀ᶠ t : ℕ in atTop,
        ‖WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1)‖ ^ (1 / (t : ℝ)) < α ∧ 1 ≤ t :=
      (hL_tend.eventually (gt_mem_nhds (hL_le.trans_lt hρ_lt_α))).and (eventually_ge_atTop 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖WithLp.toLp 2 ((E ^ k) *ᵥ Pi.single j 1)‖ / α ^ k
    have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
      div_nonneg (norm_nonneg _) (pow_nonneg hα_pos.le k))
    refine ⟨C, hC, fun t ↦ ?_⟩
    by_cases ht : t < N
    · have hle_sum : ‖WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1)‖ / α ^ t ≤
          ∑ k ∈ Finset.range N, ‖WithLp.toLp 2 ((E ^ k) *ᵥ Pi.single j 1)‖ / α ^ k :=
        Finset.single_le_sum
          (fun k _ ↦ div_nonneg (norm_nonneg (WithLp.toLp 2 ((E ^ k) *ᵥ Pi.single j 1)))
            (pow_nonneg hα_pos.le k))
          (Finset.mem_range.mpr ht)
      have hle_C : ‖WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1)‖ / α ^ t ≤ C :=
        hle_sum.trans (le_add_of_nonneg_left zero_le_one)
      exact (div_le_iff₀ (pow_pos hα_pos t)).mp hle_C
    · have ht1 : 1 ≤ t := (hN t (Nat.not_lt.mp ht)).2
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        (hN t (Nat.not_lt.mp ht)).1.le ht_pos.le
      rw [one_div, Real.rpow_inv_rpow (norm_nonneg _) ht_pos.ne', Real.rpow_natCast] at h1
      exact h1.trans (le_mul_of_one_le_left (pow_nonneg hα_pos.le t) hC)
  choose C hC_ge hC_bound using hcol
  let K : ℝ := ∑ j : V, C j
  have hK : 1 ≤ K := (hC_ge (Classical.arbitrary V)).trans
    (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hC_ge j))
      (Finset.mem_univ (Classical.arbitrary V)))
  refine ⟨K, α, hK, ⟨hα_pos, hα_lt⟩, fun t x ↦ ?_⟩
  have hx_eq : x = ∑ j : V, x j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hmul_eq : (E ^ t) *ᵥ x = ∑ j : V, x j • ((E ^ t) *ᵥ Pi.single j 1) := by
    conv_lhs => rw [hx_eq]
    change (E ^ t).mulVecLin (∑ j : V, x j • Pi.single j 1) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul (E ^ t).mulVecLin (x j) (Pi.single j 1)
  let toLpAdd : (V → ℝ) →+ EuclideanSpace ℝ V :=
    { toFun := WithLp.toLp 2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have htoLp_eq : WithLp.toLp 2 ((E ^ t) *ᵥ x) =
      ∑ j : V, x j • WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1) := by
    change toLpAdd ((E ^ t) *ᵥ x) = _
    rw [hmul_eq, map_sum]
    rfl
  rw [htoLp_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : V, ‖x j • WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1)‖
      = ∑ j : V, |x j| * ‖WithLp.toLp 2 ((E ^ t) *ᵥ Pi.single j 1)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : V, ‖WithLp.toLp 2 x‖ * (C j * α ^ t) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (hC_bound j t) (norm_nonneg _)
            (norm_nonneg _)
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) j
    _ = K * α ^ t * ‖WithLp.toLp 2 x‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp [K]; ring

private lemma aemeasurable_ppacConvTimeRV [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace Ω] (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}
    (hRand : IsPPACRandomness G m u η P) {ε : ℝ} (hε : 0 < ε) :
    AEMeasurable (fun ω ↦ ppacConvTimeRV G m W u η ε ω) P := by
  have herr_ae : ∀ t : ℕ, AEMeasurable (fun ω ↦
      ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t) -
        WithLp.toLp 2 (Matrix.consensusVec (u ω))‖) P := fun t ↦ by
    let φ : (PPACSourceIdx G m → ℝ) → ℝ := fun g ↦
      ‖WithLp.toLp 2 (fun i : V ↦ ppacCoeffVec G m W i t ⬝ᵥ g -
          (∑ j : V, g (Sum.inl j)) / (Fintype.card V : ℝ))‖
    have hcont : Continuous φ := by
      refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
      simp only [dotProduct]; fun_prop
    have heq : (fun ω ↦ ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t) -
        WithLp.toLp 2 (Matrix.consensusVec (u ω))‖) =
        fun ω ↦ φ (ppacSourceRV G m u η ω) := by
      ext ω; dsimp [φ]
      change ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t - Matrix.consensusVec (u ω))‖ = _
      congr 1; congr 1; ext i
      rw [Pi.sub_apply, ppacState_eq_dotProduct_ppacCoeffVec G hm W (u ω) (η ω) i t,
        Matrix.consensusVec_apply, ppacSourceRV_def]
      simp only [ppacSourceVec_inl]
    exact heq ▸ hcont.measurable.comp_aemeasurable hRand.aemeasurable_sourceRV
  refine aemeasurable_to_countable' fun k ↦ ?_
  have hset : (fun ω ↦ ppacConvTimeRV G m W u η ε ω) ⁻¹' {k} =
      { ω | ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) k) -
          WithLp.toLp 2 (Matrix.consensusVec (u ω))‖ ≤ ε } ∩
        ⋂ j ∈ (Finset.range k : Set ℕ),
          { ω | ε < ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) j) -
              WithLp.toLp 2 (Matrix.consensusVec (u ω))‖ } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Finset.mem_coe, Finset.mem_range, ppacConvTimeRV_apply, ppacConvTime_def]
    refine ⟨?_, fun ⟨hle, hgt⟩ ↦ le_antisymm (seqConvTime_le_of_le hle) ?_⟩
    · rintro rfl
      exact ⟨seqConvTime_mem (tendsto_toLp_ppacState_consensusVec G hm hW (u ω) (η ω)) hε,
        fun j hj ↦ lt_norm_sub_of_lt_seqConvTime hj⟩
    · by_contra hlt; push Not at hlt
      exact (hgt _ hlt).not_ge
        (seqConvTime_mem (tendsto_toLp_ppacState_consensusVec G hm hW (u ω) (η ω)) hε)
  exact hset ▸ NullMeasurableSet.inter ((herr_ae k).nullMeasurable measurableSet_Iic)
    (NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range k)) fun j _ ↦
      (herr_ae j).nullMeasurable measurableSet_Ioi)

private lemma log_bound_integrable_and_jensen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    Integrable (fun ω ↦ Real.log (B * (1 + Y ω) / ε)) P ∧
      ∫ ω, Real.log (B * (1 + Y ω) / ε) ∂P ≤ Real.log (B * (1 + ∫ ω, Y ω ∂P) / ε) := by
  let Z : Ω → ℝ := fun ω ↦ B * (1 + Y ω) / ε
  have hZ_int : Integrable Z P := ((integrable_const (1 : ℝ)).add hY_int).const_mul B |>.div_const ε
  have hZ_ge : ∀ ω, B / ε ≤ Z ω := fun ω ↦
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hB.le (by linarith [hY_nn ω])) hε.le
  have hBe_pos : 0 < B / ε := div_pos hB hε
  have hcont : ContinuousOn Real.log (Set.Ici (B / ε)) :=
    Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le hBe_pos hx).ne'
  have hlogZ_int : Integrable (Real.log ∘ Z) P := by
    refine ((integrable_const |Real.log (B / ε)|).add hZ_int).mono'
      (Real.measurable_log.comp_aemeasurable hZ_int.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hZ_pos : 0 < Z ω := lt_of_lt_of_le hBe_pos (hZ_ge ω)
    have hle_Z : Real.log (Z ω) ≤ Z ω := (Real.log_le_sub_one_of_pos hZ_pos).trans (by linarith)
    have hge_low : Real.log (B / ε) ≤ Real.log (Z ω) := Real.log_le_log hBe_pos (hZ_ge ω)
    simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (B / ε)), hZ_pos],
      by linarith [abs_nonneg (Real.log (B / ε)), hle_Z]⟩
  refine ⟨hlogZ_int, ?_⟩
  have hconc : ConcaveOn ℝ (Set.Ici (B / ε)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset
      (fun x hx ↦ lt_of_lt_of_le hBe_pos hx) (convex_Ici _)
  have hjensen := hconc.le_map_integral hcont isClosed_Ici (Filter.Eventually.of_forall hZ_ge)
    hZ_int hlogZ_int
  have hint_Z : ∫ ω, Z ω ∂P = B * (1 + ∫ ω, Y ω ∂P) / ε := by
    dsimp [Z]; rw [integral_div, integral_const_mul, integral_add (integrable_const _) hY_int,
      integral_const, probReal_univ, one_smul]
  rwa [hint_Z] at hjensen

private lemma ppacConvTime_le_of_gelfand [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V} (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix) {K α : ℝ} (hK : 1 ≤ K)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ (t : ℕ) (x : V → ℝ),
      ‖WithLp.toLp 2 (((W - Matrix.completeConsensus V) ^ t) *ᵥ x)‖ ≤
        K * α ^ t * ‖WithLp.toLp 2 x‖)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2) :
    (ppacConvTime G m W u η ε : ℝ) ≤ (1 / Real.log (1 / α)) *
      Real.log (2 * K * (1 + ‖WithLp.toLp 2 (ppacInit G m u η - Matrix.consensusVec u)‖ ^ 2) /
        ε) + 1 := by
  have h0_eq : ‖WithLp.toLp 2 (ppacState G m W u η 0) - WithLp.toLp 2 (Matrix.consensusVec u)‖ =
      ‖WithLp.toLp 2 (ppacInit G m u η - Matrix.consensusVec u)‖ := by
    rw [ppacState_zero]; rfl
  rw [ppacConvTime_def, ← h0_eq]
  refine seqConvTime_le_of_pow_mul_le (x := fun t ↦ WithLp.toLp 2 (ppacState G m W u η t))
    (xStar := WithLp.toLp 2 (Matrix.consensusVec u)) hK hα hε_pos hε_le fun t ↦ ?_
  rw [h0_eq]
  have hcons_eq : Matrix.consensusVec (ppacInit G m u η) = Matrix.consensusVec u :=
    funext fun i ↦ by rw [Matrix.consensusVec_apply, Matrix.consensusVec_apply, sum_ppacInit G hm]
  have hdiff : WithLp.toLp 2 (ppacState G m W u η t) - WithLp.toLp 2 (Matrix.consensusVec u) =
      WithLp.toLp 2 (((W - Matrix.completeConsensus V) ^ t) *ᵥ
        (ppacInit G m u η - Matrix.consensusVec u)) := by
    change WithLp.toLp 2 (ppacState G m W u η t - Matrix.consensusVec u) = _
    rw [ppacState_def, ← hcons_eq,
      Matrix.mulVec_pow_sub_consensusVec hW.mulVec_one hW.transpose_mulVec_one, hcons_eq]
  exact hdiff ▸ hpow t (ppacInit G m u η - Matrix.consensusVec u)

/-- Under a neighbor choice $m$, a consensus matrix $W$, `IsPPACRandomness G m u η P`, and
`HasPPACFiniteSecondMoments G m u η P` on a nonempty finite vertex type $V$, the PPAC convergence
time $\omega \mapsto (t_\varepsilon(\omega) : \mathbb{R})$ is Bochner-integrable under $P$ for
every $\varepsilon > 0$. -/
theorem integrable_ppacConvTimeRV [Fintype V] [Nonempty V] [DecidableEq V] [MeasurableSpace Ω]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V} (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix) {u : Ω → V → ℝ}
    {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω} (hRand : IsPPACRandomness G m u η P)
    (hL2 : HasPPACFiniteSecondMoments G m u η P) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ (ppacConvTimeRV G m W u η ε ω : ℝ)) P := by
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hε₀_pos : 0 < min ε 2 := lt_min hε two_pos
  obtain ⟨K, α, hK, hα, hpow⟩ := exists_gelfand_l2_bound_of_isConsensusMatrix hW
  obtain ⟨hY_int, _⟩ := integral_norm_ppacInit_sub_consensusVec_sq_le G hm hRand hL2
  obtain ⟨hlog_int, _⟩ := log_bound_integrable_and_jensen
    (Y := fun ω ↦ ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hY_int (by positivity : 0 < 2 * K) hε₀_pos
  have hae : AEStronglyMeasurable (fun ω ↦ (ppacConvTimeRV G m W u η ε ω : ℝ)) P :=
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_ppacConvTimeRV G hm hW hRand hε)).aestronglyMeasurable
  refine ((hlog_int.const_mul (1 / Real.log (1 / α))).add (integrable_const 1)).mono' hae
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ppacConvTimeRV_apply]
  have hmono : ppacConvTime G m W (u ω) (η ω) ε ≤ ppacConvTime G m W (u ω) (η ω) (min ε 2) :=
    ppacConvTime_anti G hm hW (u ω) (η ω) hε₀_pos (min_le_left ε 2)
  exact (Nat.cast_le.mpr hmono).trans
    (ppacConvTime_le_of_gelfand G hm hW hK hα hpow (u ω) (η ω) hε₀_pos (min_le_right ε 2))

/-- For any neighbor choice $m$ on $G$ and consensus matrix $W$ on a nonempty finite vertex type
$V$, there exist positive constants $A, B > 0$ depending only on $W$ such that for all
$(u, \eta, P)$ satisfying `IsPPACRandomness` and `HasPPACFiniteSecondMoments` and all
$\varepsilon \in (0, 2]$,
$\mathbb{E}[t_\varepsilon] \le A \log(B (1 + |V| (d_{\max}^2 + 1)^2 (\mu_{\max}^2 +
\sigma_{\max}^2)) / \varepsilon) + 1$. -/
theorem integral_ppacConvTimeRV_le [Fintype V] [Nonempty V] [DecidableEq V] [MeasurableSpace Ω]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V} (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix) :
    ∃ (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω},
        IsPPACRandomness G m u η P → HasPPACFiniteSecondMoments G m u η P →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 2 →
          ∫ ω, (ppacConvTimeRV G m W u η ε ω : ℝ) ∂P ≤
            A * Real.log (B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 *
              (ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P)) / ε) + 1 := by
  obtain ⟨K, α, hK, hα, hpow⟩ := exists_gelfand_l2_bound_of_isConsensusMatrix hW
  have hA_pos : 0 < 1 / Real.log (1 / α) :=
    one_div_pos.mpr (Real.log_pos (one_lt_one_div hα.1 hα.2))
  refine ⟨1 / Real.log (1 / α), 2 * K, hA_pos, by positivity,
    fun {u η P} hRand hL2 {ε} hε_pos hε_le ↦ ?_⟩
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  obtain ⟨hY_int, hY_bound⟩ := integral_norm_ppacInit_sub_consensusVec_sq_le G hm hRand hL2
  obtain ⟨hlog_int, hjensen⟩ := log_bound_integrable_and_jensen
    (Y := fun ω ↦ ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hY_int (by positivity : 0 < 2 * K) hε_pos
  have hint_mono : ∫ ω, (ppacConvTimeRV G m W u η ε ω : ℝ) ∂P ≤
      ∫ ω, ((1 / Real.log (1 / α)) * Real.log (2 * K * (1 +
        ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2) / ε) + 1) ∂P :=
    integral_mono (integrable_ppacConvTimeRV G hm hW hRand hL2 hε_pos)
      ((hlog_int.const_mul _).add (integrable_const 1))
      fun ω ↦ by
        rw [ppacConvTimeRV_apply]
        exact ppacConvTime_le_of_gelfand G hm hW hK hα hpow (u ω) (η ω) hε_pos hε_le
  rw [integral_add (hlog_int.const_mul _) (integrable_const 1), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint_mono
  have hEY_nn : 0 ≤ ∫ ω,
      ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlog_mono : Real.log (2 * K * (1 + ∫ ω,
      ‖WithLp.toLp 2 (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω))‖ ^ 2 ∂P) / ε) ≤
      Real.log (2 * K * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 *
        (ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P)) / ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hY_bound]) (by positivity)) hε_pos.le)
  exact hint_mono.trans
    (by linarith [mul_le_mul_of_nonneg_left (hjensen.trans hlog_mono) hA_pos.le])

/-- Under a neighbor choice $m$, a consensus matrix $W$, `IsPPACRandomness G m u η P`, and
`HasPPACFiniteSecondMoments G m u η P` on a nonempty finite vertex type $V$, the expected
convergence time satisfies $\mathbb{E}[t_\varepsilon] = \mathcal{O}(\log((1 + \mu_{\max}^2 +
\sigma_{\max}^2) / \varepsilon))$ as $\varepsilon \to 0^+$. -/
theorem integral_ppacConvTimeRV_isBigO [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace Ω] (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}
    (hRand : IsPPACRandomness G m u η P) (hL2 : HasPPACFiniteSecondMoments G m u η P) :
    (fun ε : ℝ ↦ ∫ ω, (ppacConvTimeRV G m W u η ε ω : ℝ) ∂P) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ Real.log ((1 + ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P) / ε) := by
  obtain ⟨A, B, hA_pos, hB_pos, hbound⟩ := integral_ppacConvTimeRV_le (Ω := Ω) G hm hW
  let S : ℝ := ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P
  have hS_nn : 0 ≤ S := add_nonneg (sq_nonneg _) (ppacVarMax_nonneg G m u η P)
  let M : ℝ := max (Real.exp 1)
    (B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2))
  have hM_ge_e : Real.exp 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := (Real.exp_pos 1).trans_le hM_ge_e
  have hlogM_ge1 : 1 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos 1) hM_ge_e; rwa [Real.log_exp] at this
  refine Asymptotics.IsBigO.of_bound ((A + 1) * Real.log M + A) ?_
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / Real.exp 1) :=
    eventually_nhdsWithin_iff.mpr ((gt_mem_nhds (by positivity)).mono fun _ hlt hp ↦ ⟨hp, hlt⟩)
  filter_upwards [hev] with ε ⟨hε_pos, hε_lt⟩
  have hε_le2 : ε ≤ 2 := by
    linarith [div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (Real.exp_pos 1).le]
  have hnum_le : B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 * S) ≤
      M * (1 + S) := by
    have hc_nn : 0 ≤ (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 := by positivity
    have h1 : B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 * S) ≤
        B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2) * (1 + S) := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have h1S_div_gt : Real.exp 1 < (1 + S) / ε := by
    rw [lt_div_iff₀ hε_pos]; linarith [(lt_div_iff₀' (Real.exp_pos 1)).mp hε_lt]
  have hlog_rhs_ge1 : 1 ≤ Real.log ((1 + S) / ε) := by
    have := Real.log_le_log (Real.exp_pos 1) h1S_div_gt.le; rwa [Real.log_exp] at this
  have hlog_lhs_le : Real.log (B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 *
      S) / ε) ≤ Real.log M + Real.log ((1 + S) / ε) := by
    have hdiv_le : B * (1 + (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) ^ 2 + 1) ^ 2 * S) / ε ≤
        M * ((1 + S) / ε) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum_le hε_pos.le
    exact (Real.log_le_log (div_pos (mul_pos hB_pos (by positivity)) hε_pos) hdiv_le).trans_eq
      (Real.log_mul hM_pos.ne' ((Real.exp_pos 1).trans h1S_div_gt).ne')
  rw [show 1 + ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P = 1 + S by dsimp [S]; ring,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by linarith : 0 ≤ Real.log ((1 + S) / ε))]
  have hmul_ge : 1 ≤ Real.log M * Real.log ((1 + S) / ε) :=
    one_le_mul_of_one_le_of_one_le hlogM_ge1 hlog_rhs_ge1
  have hA_mul : A * Real.log M ≤ A * Real.log M * Real.log ((1 + S) / ε) :=
    le_mul_of_one_le_right (mul_nonneg hA_pos.le (by linarith)) hlog_rhs_ge1
  exact (hbound hRand hL2 hε_pos hε_le2).trans
    (by linarith [mul_le_mul_of_nonneg_left hlog_lhs_le hA_pos.le])

end ExpectedConvTime

end Papers.arxiv_2202_09398
