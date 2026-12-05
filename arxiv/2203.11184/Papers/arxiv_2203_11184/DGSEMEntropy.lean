module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Accuracy
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.Nonconservative
public import Papers.arxiv_2203_11184.SemiDiscreteDGSEM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Semi-Discrete DGSEM Entropy Inequality (Theorem 3.1 (iv))

Formalization of Theorem 3.1 (iv) (`eqn: semi-discrete entropy inequality`, eq. (37)) and its
pure-phase specialization for the SG-gamma model (`dgsem_entropy_production_eq`,
`thm_dgsem_entropy_inequality`, `thm_dgsem_entropy_inequality_purePhase`,
`thm_dgsem_entropy_inequality_hasDerivAt`, and
`thm_dgsem_entropy_inequality_purePhase_hasDerivAt`) from Abgrall, Rai, Renac
(`arXiv:2203.11184`) under standard Lean axioms (see `DGSEMEntropyWitness.lean` for
`witness_dgsem_entropy_inequality_purePhase_hasDerivAt`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix Topology
open NumericalAnalysis.SummationByParts

private lemma sbp_scalar_pair_xi {P : ℕ}
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (G : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → ℝ) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k * G i k j +
         w k * w j * gllDiffMatrix P k i * G i k j) =
      ∑ j : Fin (P + 1), w j * (G (Fin.last P) (Fin.last P) j - G 0 0 j) := by
  have h1 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k * G i k j +
           w k * w j * gllDiffMatrix P k i * G i k j)) =
        ∑ j : Fin (P + 1), ∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          w j * ((if i = Fin.last P ∧ k = Fin.last P then 1 else 0) -
            (if i = 0 ∧ k = 0 then 1 else 0)) * G i k j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hMul :
        w i * w j * gllDiffMatrix P i k + w k * w j * gllDiffMatrix P k i =
          w j * (w i * gllDiffMatrix P i k + w k * gllDiffMatrix P k i) := by ring
    calc w i * w j * gllDiffMatrix P i k * G i k j +
          w k * w j * gllDiffMatrix P k i * G i k j
        = (w i * w j * gllDiffMatrix P i k + w k * w j * gllDiffMatrix P k i) * G i k j := by ring
      _ = w j * (w i * gllDiffMatrix P i k + w k * gllDiffMatrix P k i) * G i k j := by rw [hMul]
      _ = _ := by rw [hSBP i k]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSplit :
      (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
        w j * ((if i = Fin.last P ∧ k = Fin.last P then 1 else 0) -
          (if i = 0 ∧ k = 0 then 1 else 0)) * G i k j) =
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          (if i = Fin.last P ∧ k = Fin.last P then w j * G i k j else 0)) -
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          (if i = 0 ∧ k = 0 then w j * G i k j else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hP_ik h0_ik
    · exfalso
      have h0P : (0 : Fin (P + 1)) = Fin.last P := h0_ik.1.symm.trans hP_ik.1
      have hv := congrArg Fin.val h0P
      simp at hv
      omega
    · ring
    · ring
    · ring
  rw [hSplit, mul_sub]
  congr 1
  · rw [Finset.sum_eq_single (Fin.last P)]
    · rw [Finset.sum_eq_single (Fin.last P)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ (Fin.last P)) hm
    · intro i _ hi; refine Finset.sum_eq_zero fun k _ => by simp [hi]
    · intro hm; exact absurd (Finset.mem_univ (Fin.last P)) hm
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm
    · intro i _ hi; refine Finset.sum_eq_zero fun k _ => by simp [hi]
    · intro hm; exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm

private lemma sbp_scalar_pair_eta {P : ℕ}
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (G : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → ℝ) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P j k * G i j k +
         w i * w k * gllDiffMatrix P k j * G i j k) =
      ∑ i : Fin (P + 1), w i * (G i (Fin.last P) (Fin.last P) - G i 0 0) := by
  have h1 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k * G i j k +
           w i * w k * gllDiffMatrix P k j * G i j k)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * ((if j = Fin.last P ∧ k = Fin.last P then 1 else 0) -
            (if j = 0 ∧ k = 0 then 1 else 0)) * G i j k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hMul :
        w i * w j * gllDiffMatrix P j k + w i * w k * gllDiffMatrix P k j =
          w i * (w j * gllDiffMatrix P j k + w k * gllDiffMatrix P k j) := by ring
    calc w i * w j * gllDiffMatrix P j k * G i j k +
          w i * w k * gllDiffMatrix P k j * G i j k
        = (w i * w j * gllDiffMatrix P j k + w i * w k * gllDiffMatrix P k j) * G i j k := by ring
      _ = w i * (w j * gllDiffMatrix P j k + w k * gllDiffMatrix P k j) * G i j k := by rw [hMul]
      _ = _ := by rw [hSBP j k]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSplit :
      (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        w i * ((if j = Fin.last P ∧ k = Fin.last P then 1 else 0) -
          (if j = 0 ∧ k = 0 then 1 else 0)) * G i j k) =
        (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (if j = Fin.last P ∧ k = Fin.last P then w i * G i j k else 0)) -
        (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (if j = 0 ∧ k = 0 then w i * G i j k else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hP_jk h0_jk
    · exfalso
      have h0P : (0 : Fin (P + 1)) = Fin.last P := h0_jk.1.symm.trans hP_jk.1
      have hv := congrArg Fin.val h0P
      simp at hv
      omega
    · ring
    · ring
    · ring
  rw [hSplit, mul_sub]
  congr 1
  · rw [Finset.sum_eq_single (Fin.last P)]
    · rw [Finset.sum_eq_single (Fin.last P)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ (Fin.last P)) hm
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro hm; exact absurd (Finset.mem_univ (Fin.last P)) hm
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro hm; exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm

/-- Semi-discrete entropy production identity (Theorem 3.1 (iv), eq. (37) prior to applying
boundary entropy stability): for consistent EC volume fluctuations, the discrete entropy rate
plus numerical entropy flux sum equals minus half the boundary entropy dissipation sum. -/
theorem dgsem_entropy_production_eq {P d : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (hVolPos : elementVolume w jac ≠ 0)
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus dBndPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hEC : EntropyConservativeFluct Ω qVec vEnt hVol dVolMinus dVolPlus)
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ)
    (hSemi : dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U dU uPlus t)
    (hU : ∀ i j : Fin (P + 1), U t i j ∈ Ω) :
    elementVolume w jac *
        cellAverage w jac (fun i j => vEnt (U t i j) ⬝ᵥ dU t i j) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          entropyNumerFlux qVec vEnt
            (fluctMinus hBnd dBndMinus) (fluctPlus hBnd dBndPlus)
            (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) =
      -(1 / 2 : ℝ) * ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          ((vEnt (edgeState P (U t) e k) ⬝ᵥ
              fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) +
            vEnt (uPlus t e k) ⬝ᵥ
              fluctPlus hBnd dBndPlus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) -
           (qVec (uPlus t e k) - qVec (edgeState P (U t) e k)) ⬝ᵥ nEdge e k) := by
  rcases hLink with ⟨hLinkXi, hLinkEta⟩
  rw [dgsemSemiDiscrete_def] at hSemi
  have hDotSemi :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        vEnt (U t i j) ⬝ᵥ
          ((w i * w j * jac i j) • dU t i j +
            dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
              metricXi metricEta JEdge nEdge (U t) (uPlus t) i j)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hSemi i j, dotProduct_zero]
  simp_rw [dotProduct_add, dgsemSpatialResidual_def, dotProduct_add, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib] at hDotSemi
  have hTimeEnt :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          w i * w j * jac i j * (vEnt (U t i j) ⬝ᵥ dU t i j)) =
        elementVolume w jac *
          cellAverage w jac (fun i j => vEnt (U t i j) ⬝ᵥ dU t i j) := by
    have hSmul := (elementVolume_smul_cellAverage hVolPos
      (fun i j => vEnt (U t i j) ⬝ᵥ dU t i j)).symm
    simpa only [smul_eq_mul] using hSmul
  have hBndEnt :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          phiEdge P e i j k * w k * JEdge e k *
            (vEnt (U t i j) ⬝ᵥ fluctMinus hBnd dBndMinus (U t i j) (uPlus t e k) (nEdge e k))) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k *
            (vEnt (edgeState P (U t) e k) ⬝ᵥ
              fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) := by
    have hEq :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
            phiEdge P e i j k * w k * JEdge e k *
              (vEnt (U t i j) ⬝ᵥ fluctMinus hBnd dBndMinus (U t i j) (uPlus t e k) (nEdge e k))) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
            phiEdge P e i j k *
              (w k * JEdge e k *
                (vEnt (edgeState P (U t) e k) ⬝ᵥ
                  fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k)
                    (nEdge e k))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : edgeNode P e k = (i, j)
      · have hi : (edgeNode P e k).1 = i := congrArg Prod.fst h
        have hj : (edgeNode P e k).2 = j := congrArg Prod.snd h
        simp only [edgeState_apply, hi, hj, mul_assoc]
      · simp [phiEdge_apply, h]
    rw [hEq]
    exact sum_phiEdge (fun e k =>
      w k * JEdge e k *
        (vEnt (edgeState P (U t) e k) ⬝ᵥ
          fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)))
  have hECPair : ∀ uA uB : Fin (d + 4) → ℝ, uA ∈ Ω → uB ∈ Ω → ∀ n : Fin d → ℝ,
      vEnt uA ⬝ᵥ fluctTilde hVol dVolMinus dVolPlus uA uB n =
        (vEnt uA ⬝ᵥ fluctMinus hVol dVolMinus uA uB n +
          vEnt uB ⬝ᵥ fluctMinus hVol dVolMinus uB uA n) -
          (qVec uA - qVec uB) ⬝ᵥ n := by
    intro uA uB huA huB n
    rw [fluctTilde_def, dotProduct_sub]
    have hEC_ba := hEC uB huB uA huA n
    have hSub :
        (qVec uA - qVec uB) ⬝ᵥ n = -((qVec uB - qVec uA) ⬝ᵥ n) := by
      rw [← neg_sub (qVec uB) (qVec uA), neg_dotProduct]
    linarith
  have hXiEnt :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          w i * w j * ∑ k : Fin (P + 1),
            gllDiffMatrix P i k *
              (vEnt (U t i j) ⬝ᵥ
                fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t k j)
                  (normalAvgXi metricXi i k j))) =
        (∑ j : Fin (P + 1),
          (w j * JEdge .xiPos j * (qVec (U t (Fin.last P) j) ⬝ᵥ nEdge .xiPos j) +
           w j * JEdge .xiNeg j * (qVec (U t 0 j) ⬝ᵥ nEdge .xiNeg j))) -
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi k j) := by
    have hExpand :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            w i * w j * ∑ k : Fin (P + 1),
              gllDiffMatrix P i k *
                (vEnt (U t i j) ⬝ᵥ
                  fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t k j)
                    (normalAvgXi metricXi i k j))) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k *
              (vEnt (U t i j) ⬝ᵥ
                fluctMinus hVol dVolMinus (U t i j) (U t k j)
                  (normalAvgXi metricXi i k j) +
               vEnt (U t k j) ⬝ᵥ
                fluctMinus hVol dVolMinus (U t k j) (U t i j)
                  (normalAvgXi metricXi i k j))) -
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k *
              (qVec (U t i j) ⬝ᵥ normalAvgXi metricXi i k j)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k *
              (qVec (U t k j) ⬝ᵥ normalAvgXi metricXi i k j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hECPair (U t i j) (U t k j) (hU i j) (hU k j), sub_dotProduct]
      ring
    -- The first triple sum vanishes by SBP because the integrand is symmetric in (i, k) and
    -- vanishes at i=k by consistency!
    have hFirstZero :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * w j * gllDiffMatrix P i k *
            (vEnt (U t i j) ⬝ᵥ
              fluctMinus hVol dVolMinus (U t i j) (U t k j)
                (normalAvgXi metricXi i k j) +
             vEnt (U t k j) ⬝ᵥ
              fluctMinus hVol dVolMinus (U t k j) (U t i j)
                (normalAvgXi metricXi i k j))) = 0 := by
      let S : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → ℝ := fun i k j =>
        vEnt (U t i j) ⬝ᵥ
          fluctMinus hVol dVolMinus (U t i j) (U t k j) (normalAvgXi metricXi i k j) +
        vEnt (U t k j) ⬝ᵥ
          fluctMinus hVol dVolMinus (U t k j) (U t i j) (normalAvgXi metricXi i k j)
      have hS_sym : ∀ i k j, S k i j = S i k j := fun i k j => by
        simp only [S, normalAvgXi_swap metricXi i k j, add_comm]
      have hSwapS :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P i k * S i k j) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w k * w j * gllDiffMatrix P k i * S i k j := by
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hS_sym i k j]
      have hSBP_S := sbp_scalar_pair_xi hP w hSBP S
      have hDiagZero : ∀ a : Fin (P + 1), ∀ j : Fin (P + 1), S a a j = 0 := by
        intro a j
        rcases hConsVol (U t a j) (hU a j) (normalAvgXi metricXi a a j) with ⟨hh, hdM, _⟩
        have hfl : fluctMinus hVol dVolMinus (U t a j) (U t a j)
            (normalAvgXi metricXi a a j) = 0 := by
          rw [fluctMinus_def, hh, hdM, sub_self, add_zero]
        simp only [S, hfl, dotProduct_zero, add_zero]
      have hBndS :
          (∑ j : Fin (P + 1), w j * (S (Fin.last P) (Fin.last P) j - S 0 0 j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hDiagZero, hDiagZero, sub_zero, mul_zero]
      simp_rw [Finset.sum_add_distrib] at hSBP_S
      linarith
    -- Swap i <-> k in the third sum:
    have hSwapQ :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k *
              (qVec (U t k j) ⬝ᵥ normalAvgXi metricXi i k j)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w k * w j * gllDiffMatrix P k i *
              (qVec (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [normalAvgXi_swap metricXi i k j]
    -- Use SBP on Q: w_k D_{ki} = (delta_{ip}delta_{kp} - delta_{i0}delta_{k0}) - w_i D_{ik}
    have hSBP_Q := sbp_scalar_pair_xi hP w hSBP
      (fun i k j => qVec (U t i j) ⬝ᵥ normalAvgXi metricXi i k j)
    have hQBnd :
        (∑ j : Fin (P + 1), w j *
          (qVec (U t (Fin.last P) j) ⬝ᵥ normalAvgXi metricXi (Fin.last P) (Fin.last P) j -
           qVec (U t 0 j) ⬝ᵥ normalAvgXi metricXi 0 0 j)) =
          ∑ j : Fin (P + 1),
            (w j * JEdge .xiPos j * (qVec (U t (Fin.last P) j) ⬝ᵥ nEdge .xiPos j) +
             w j * JEdge .xiNeg j * (qVec (U t 0 j) ⬝ᵥ nEdge .xiNeg j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [normalAvgXi_self, normalAvgXi_self, (hLinkXi j).1, (hLinkXi j).2,
        dotProduct_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    -- Use sum_gllDiffMatrix_row to reduce 2 * normalAvgXi = metricXi_{ij} + metricXi_{kj}:
    have hRowVanish :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi i j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp_rw [show ∀ k : Fin (P + 1), w i * w j * gllDiffMatrix P i k *
          (qVec (U t i j) ⬝ᵥ metricXi i j) =
          gllDiffMatrix P i k * (w i * w j * (qVec (U t i j) ⬝ᵥ metricXi i j)) by intro; ring,
        ← Finset.sum_mul, sum_gllDiffMatrix_row, zero_mul]
    have hQDouble :
        2 * (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k *
              (qVec (U t i j) ⬝ᵥ normalAvgXi metricXi i k j)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi k j) := by
      have hStep :
          2 * (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P i k *
                (qVec (U t i j) ⬝ᵥ normalAvgXi metricXi i k j)) =
            (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi i j)) +
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi k j) := by
        simp_rw [Finset.mul_sum, normalAvgXi_apply, dotProduct_smul, dotProduct_add, smul_eq_mul]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hStep, hRowVanish, zero_add]
    rw [hExpand, hFirstZero, zero_sub, hSwapQ]
    simp_rw [Finset.sum_add_distrib] at hSBP_Q
    linarith
  have hEtaEnt :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          w i * w j * ∑ k : Fin (P + 1),
            gllDiffMatrix P j k *
              (vEnt (U t i j) ⬝ᵥ
                fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t i k)
                  (normalAvgEta metricEta i j k))) =
        (∑ i : Fin (P + 1),
          (w i * JEdge .etaPos i * (qVec (U t i (Fin.last P)) ⬝ᵥ nEdge .etaPos i) +
           w i * JEdge .etaNeg i * (qVec (U t i 0) ⬝ᵥ nEdge .etaNeg i))) -
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i k) := by
    have hExpand :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            w i * w j * ∑ k : Fin (P + 1),
              gllDiffMatrix P j k *
                (vEnt (U t i j) ⬝ᵥ
                  fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t i k)
                    (normalAvgEta metricEta i j k))) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k *
              (vEnt (U t i j) ⬝ᵥ
                fluctMinus hVol dVolMinus (U t i j) (U t i k)
                  (normalAvgEta metricEta i j k) +
               vEnt (U t i k) ⬝ᵥ
                fluctMinus hVol dVolMinus (U t i k) (U t i j)
                  (normalAvgEta metricEta i j k))) -
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k *
              (qVec (U t i j) ⬝ᵥ normalAvgEta metricEta i j k)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k *
              (qVec (U t i k) ⬝ᵥ normalAvgEta metricEta i j k)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hECPair (U t i j) (U t i k) (hU i j) (hU i k), sub_dotProduct]
      ring
    have hFirstZero :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * w j * gllDiffMatrix P j k *
            (vEnt (U t i j) ⬝ᵥ
              fluctMinus hVol dVolMinus (U t i j) (U t i k)
                (normalAvgEta metricEta i j k) +
             vEnt (U t i k) ⬝ᵥ
              fluctMinus hVol dVolMinus (U t i k) (U t i j)
                (normalAvgEta metricEta i j k))) = 0 := by
      let S : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → ℝ := fun i j k =>
        vEnt (U t i j) ⬝ᵥ
          fluctMinus hVol dVolMinus (U t i j) (U t i k) (normalAvgEta metricEta i j k) +
        vEnt (U t i k) ⬝ᵥ
          fluctMinus hVol dVolMinus (U t i k) (U t i j) (normalAvgEta metricEta i j k)
      have hS_sym : ∀ i j k, S i k j = S i j k := fun i j k => by
        simp only [S, normalAvgEta_swap metricEta i j k, add_comm]
      have hSwapS :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P j k * S i j k) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w k * gllDiffMatrix P k j * S i j k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hS_sym i j k]
      have hSBP_S := sbp_scalar_pair_eta hP w hSBP S
      have hDiagZero : ∀ i a : Fin (P + 1), S i a a = 0 := by
        intro i a
        rcases hConsVol (U t i a) (hU i a) (normalAvgEta metricEta i a a) with ⟨hh, hdM, _⟩
        have hfl : fluctMinus hVol dVolMinus (U t i a) (U t i a)
            (normalAvgEta metricEta i a a) = 0 := by
          rw [fluctMinus_def, hh, hdM, sub_self, add_zero]
        simp only [S, hfl, dotProduct_zero, add_zero]
      have hBndS :
          (∑ i : Fin (P + 1), w i * (S i (Fin.last P) (Fin.last P) - S i 0 0)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hDiagZero, hDiagZero, sub_zero, mul_zero]
      simp_rw [Finset.sum_add_distrib] at hSBP_S
      linarith
    have hSwapQ :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k *
              (qVec (U t i k) ⬝ᵥ normalAvgEta metricEta i j k)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w k * gllDiffMatrix P k j *
              (qVec (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [normalAvgEta_swap metricEta i j k]
    have hSBP_Q := sbp_scalar_pair_eta hP w hSBP
      (fun i j k => qVec (U t i j) ⬝ᵥ normalAvgEta metricEta i j k)
    have hQBnd :
        (∑ i : Fin (P + 1), w i *
          (qVec (U t i (Fin.last P)) ⬝ᵥ normalAvgEta metricEta i (Fin.last P) (Fin.last P) -
           qVec (U t i 0) ⬝ᵥ normalAvgEta metricEta i 0 0)) =
          ∑ i : Fin (P + 1),
            (w i * JEdge .etaPos i * (qVec (U t i (Fin.last P)) ⬝ᵥ nEdge .etaPos i) +
             w i * JEdge .etaNeg i * (qVec (U t i 0) ⬝ᵥ nEdge .etaNeg i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normalAvgEta_self, normalAvgEta_self, (hLinkEta i).1, (hLinkEta i).2,
        dotProduct_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hRowVanish :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp_rw [show ∀ k : Fin (P + 1), w i * w j * gllDiffMatrix P j k *
          (qVec (U t i j) ⬝ᵥ metricEta i j) =
          gllDiffMatrix P j k * (w i * w j * (qVec (U t i j) ⬝ᵥ metricEta i j)) by intro; ring,
        ← Finset.sum_mul, sum_gllDiffMatrix_row, zero_mul]
    have hQDouble :
        2 * (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k *
              (qVec (U t i j) ⬝ᵥ normalAvgEta metricEta i j k)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i k) := by
      have hStep :
          2 * (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P j k *
                (qVec (U t i j) ⬝ᵥ normalAvgEta metricEta i j k)) =
            (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i j)) +
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i k) := by
        simp_rw [Finset.mul_sum, normalAvgEta_apply, dotProduct_smul, dotProduct_add, smul_eq_mul]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hStep, hRowVanish, zero_add]
    rw [hExpand, hFirstZero, zero_sub, hSwapQ]
    simp_rw [Finset.sum_add_distrib] at hSBP_Q
    linarith
  have hMetQVanish :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi k j)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i k)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    have hMet := hMet20 i j
    have hTerm : ∀ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k * (qVec (U t i j) ⬝ᵥ metricXi k j) +
         w i * w j * gllDiffMatrix P j k * (qVec (U t i j) ⬝ᵥ metricEta i k)) =
          w i * w j * (qVec (U t i j) ⬝ᵥ
            (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k)) := by
      intro k
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hTerm, ← Finset.mul_sum, ← dotProduct_sum, hMet, dotProduct_zero, mul_zero]
  have hEdgeQ :
      (∑ j : Fin (P + 1),
        (w j * JEdge .xiPos j * (qVec (U t (Fin.last P) j) ⬝ᵥ nEdge .xiPos j) +
         w j * JEdge .xiNeg j * (qVec (U t 0 j) ⬝ᵥ nEdge .xiNeg j))) +
      (∑ i : Fin (P + 1),
        (w i * JEdge .etaPos i * (qVec (U t i (Fin.last P)) ⬝ᵥ nEdge .etaPos i) +
         w i * JEdge .etaNeg i * (qVec (U t i 0) ⬝ᵥ nEdge .etaNeg i))) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k * (qVec (edgeState P (U t) e k) ⬝ᵥ nEdge e k) := by
    rw [sum_quadEdge]
    simp_rw [edgeState_apply, edgeNode_xiNeg, edgeNode_xiPos, edgeNode_etaNeg, edgeNode_etaPos]
    simp_rw [Finset.sum_add_distrib]
    ring
  have hVolEnt :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          w i * w j * (vEnt (U t i j) ⬝ᵥ
            dgsemVolumeFluctSum hVol dVolMinus dVolPlus (U t)
              (normalAvgXi metricXi) (normalAvgEta metricEta) i j)) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k * (qVec (edgeState P (U t) e k) ⬝ᵥ nEdge e k) := by
    simp_rw [dgsemVolumeFluctSum_def]
    have hSplitVol :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            w i * w j * (vEnt (U t i j) ⬝ᵥ
              ∑ k : Fin (P + 1),
                (gllDiffMatrix P i k •
                    fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t k j)
                      (normalAvgXi metricXi i k j) +
                  gllDiffMatrix P j k •
                    fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t i k)
                      (normalAvgEta metricEta i j k)))) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
              w i * w j * ∑ k : Fin (P + 1),
                gllDiffMatrix P i k *
                  (vEnt (U t i j) ⬝ᵥ
                    fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t k j)
                      (normalAvgXi metricXi i k j))) +
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
              w i * w j * ∑ k : Fin (P + 1),
                gllDiffMatrix P j k *
                  (vEnt (U t i j) ⬝ᵥ
                    fluctTilde hVol dVolMinus dVolPlus (U t i j) (U t i k)
                      (normalAvgEta metricEta i j k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_add_distrib, dotProduct_add, mul_add, dotProduct_sum, dotProduct_sum]
      simp_rw [dotProduct_smul, smul_eq_mul]
    rw [hSplitVol, hXiEnt, hEtaEnt]
    linear_combination -hMetQVanish + hEdgeQ
  rw [hTimeEnt, hVolEnt, hBndEnt] at hDotSemi
  -- Now compare with Q(u^-, u^+, n) via eq. (38) and entropy stability eq. (34):
  -- V^- . D^- + q^- . n = Q(u^-, u^+, n) + 1/2 (V^- . D^- + V^+ . D^+ - (q^+ - q^-) . n).
  have hDiff :
      (∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          (qVec (edgeState P (U t) e k) ⬝ᵥ nEdge e k +
            vEnt (edgeState P (U t) e k) ⬝ᵥ
              fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k))) -
      (∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          entropyNumerFlux qVec vEnt
            (fluctMinus hBnd dBndMinus) (fluctPlus hBnd dBndPlus)
            (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) =
        (1 / 2 : ℝ) * ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k *
            ((vEnt (edgeState P (U t) e k) ⬝ᵥ
                fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) +
              vEnt (uPlus t e k) ⬝ᵥ
                fluctPlus hBnd dBndPlus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) -
             (qVec (uPlus t e k) - qVec (edgeState P (U t) e k)) ⬝ᵥ nEdge e k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [entropyNumerFlux_def, add_dotProduct, sub_dotProduct]
    ring
  have hBndCombined :
      (∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k * (qVec (edgeState P (U t) e k) ⬝ᵥ nEdge e k)) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          (vEnt (edgeState P (U t) e k) ⬝ᵥ
            fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k))) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k *
            (qVec (edgeState P (U t) e k) ⬝ᵥ nEdge e k +
              vEnt (edgeState P (U t) e k) ⬝ᵥ
                fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

/-- Theorem 3.1 (iv): Semi-discrete entropy inequality
`|κ| d/dt ⟨η(u_h)⟩_κ + ∑_{e,k} ω_k J_e^k Q(u_h^-(x_e^k), u_h^+(x_e^k), n_e^k) ≤ 0`
(eq. (37), `eqn: semi-discrete entropy inequality`) when the volume fluctuations are EC (eq. (33))
and the interface fluctuations are entropy stable (eq. (34)). -/
theorem thm_dgsem_entropy_inequality {P d : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (hwNonneg : ∀ k : Fin (P + 1), 0 ≤ w k)
    (hVolPos : elementVolume w jac ≠ 0)
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus dBndPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (hJEdgeNonneg : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hEC : EntropyConservativeFluct Ω qVec vEnt hVol dVolMinus dVolPlus)
    (hES : EntropyStableFluct Ω qVec vEnt hBnd dBndMinus dBndPlus)
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ)
    (hSemi : dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U dU uPlus t)
    (hU : ∀ i j : Fin (P + 1), U t i j ∈ Ω)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), uPlus t e k ∈ Ω) :
    elementVolume w jac *
        cellAverage w jac (fun i j => vEnt (U t i j) ⬝ᵥ dU t i j) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          entropyNumerFlux qVec vEnt
            (fluctMinus hBnd dBndMinus) (fluctPlus hBnd dBndPlus)
            (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) ≤ 0 := by
  have hProd := dgsem_entropy_production_eq hP w jac hSBP hVolPos qVec vEnt hVol dVolMinus dVolPlus
    hBnd dBndMinus dBndPlus metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hEC U dU uPlus t
    hSemi hU
  have hESNonneg :
      0 ≤ ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          ((vEnt (edgeState P (U t) e k) ⬝ᵥ
              fluctMinus hBnd dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) +
            vEnt (uPlus t e k) ⬝ᵥ
              fluctPlus hBnd dBndPlus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) -
           (qVec (uPlus t e k) - qVec (edgeState P (U t) e k)) ⬝ᵥ nEdge e k) := by
    refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun k _ => ?_
    have hEdgeU : edgeState P (U t) e k ∈ Ω := by
      rw [edgeState_apply]
      exact hU (edgeNode P e k).1 (edgeNode P e k).2
    have hES_ek := hES (edgeState P (U t) e k) hEdgeU (uPlus t e k) (huPlus e k) (nEdge e k)
    exact mul_nonneg (mul_nonneg (hwNonneg k) (hJEdgeNonneg e k)) (sub_nonneg.mpr hES_ek)
  linarith

/-- Pure-phase specialization of Theorem 3.1 (iv) for the SG-gamma model using the repaired
entropy-conservative volume fluctuations (`hEC`, `dECMinus`, `dECPlus`). -/
theorem thm_dgsem_entropy_inequality_purePhase {P d : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (hwNonneg : ∀ k : Fin (P + 1), 0 ≤ w k)
    (hVolPos : elementVolume w jac ≠ 0)
    {Cv Γ₀ pi₀ : ℝ} (hCv : 0 < Cv)
    (hBnd dBndMinus dBndPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (hJEdgeNonneg : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hES : EntropyStableFluct {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
      (entropyFluxVec Cv) (entropyVars Cv) hBnd dBndMinus dBndPlus)
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ)
    (hSemi : dgsemSemiDiscrete w jac (hEC Cv) dECMinus dECPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U dU uPlus t)
    (hU : ∀ i j : Fin (P + 1),
      Admissible (U t i j) ∧ gammaParam (U t i j) = Γ₀ ∧ piParam (U t i j) = pi₀)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      Admissible (uPlus t e k) ∧ gammaParam (uPlus t e k) = Γ₀ ∧ piParam (uPlus t e k) = pi₀) :
    elementVolume w jac *
        cellAverage w jac (fun i j => entropyVars Cv (U t i j) ⬝ᵥ dU t i j) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        w k * JEdge e k *
          entropyNumerFlux (entropyFluxVec Cv) (entropyVars Cv)
            (fluctMinus hBnd dBndMinus) (fluctPlus hBnd dBndPlus)
            (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) ≤ 0 := by
  let ΩPure : Set (Fin (d + 4) → ℝ) :=
    {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
  have hConsVol : ConsistentFluctuations ΩPure (hEC Cv) dECMinus dECPlus := by
    intro u hu n
    rcases hu with ⟨huAdm, _, _⟩
    exact ⟨isConsistentFlux_hEC hCv n u huAdm, dECMinus_self u n, dECPlus_self u n⟩
  have hECVol : EntropyConservativeFluct ΩPure
      (entropyFluxVec Cv) (entropyVars Cv) (hEC Cv) dECMinus dECPlus := by
    intro uM huM uP huP n
    rcases huM with ⟨huMAdm, hΓM, hPiM⟩
    rcases huP with ⟨huPAdm, hΓP, hPiP⟩
    exact prop_EC_fluctuation_flux hCv (mem_admissibleSet_iff.mp huMAdm)
      (mem_admissibleSet_iff.mp huPAdm) (hΓM.trans hΓP.symm) (hPiM.trans hPiP.symm) n
  exact thm_dgsem_entropy_inequality hP w jac hSBP hwNonneg hVolPos
    (entropyFluxVec Cv) (entropyVars Cv) (hEC Cv) dECMinus dECPlus
    hBnd dBndMinus dBndPlus metricXi metricEta JEdge hJEdgeNonneg nEdge hLink hMet20
    hConsVol hECVol hES U dU uPlus t hSemi
    (fun i j => ⟨mem_admissibleSet_iff.mpr (hU i j).1, (hU i j).2⟩)
    (fun e k => ⟨mem_admissibleSet_iff.mpr (huPlus e k).1, (huPlus e k).2⟩)

private lemma hasDerivAt_cellAverage {P : ℕ}
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    {f : ℝ → Fin (P + 1) → Fin (P + 1) → ℝ}
    {f' : Fin (P + 1) → Fin (P + 1) → ℝ} {t : ℝ}
    (hf : ∀ i j : Fin (P + 1), HasDerivAt (fun s => f s i j) (f' i j) t) :
    HasDerivAt (fun s => cellAverage w jac (fun i j => f s i j))
      (cellAverage w jac f') t := by
  simp_rw [cellAverage_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hf i j).const_mul (w i * w j * jac i j / elementVolume w jac)

/-- Time-derivative (`HasDerivAt` / `deriv`) formulation of Theorem 3.1 (iv)
(`eqn: semi-discrete entropy inequality`, eq. (37)): when `s ↦ U s i j` has derivative
`dU t i j` at `t` and `η` is differentiable at each nodal state `U t i j` with gradient
`vEnt (U t i j)`, the cell average `s ↦ ⟨η(U s)⟩_κ` has derivative `⟨vEnt(U t) · dU t⟩_κ`
and satisfies eq. (37) with EC volume fluctuations (eq. (33),
`Eqn: chap 3 entropy conserv defn nc`), entropy-stable interface fluctuations (eq. (34),
`Eqn: chap 3 entropy stable defn nc`), and numerical entropy flux eq. (38)
(`eq:entropy_numer_flux`). -/
theorem thm_dgsem_entropy_inequality_hasDerivAt {P d : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (hwNonneg : ∀ k : Fin (P + 1), 0 ≤ w k)
    (hVolPos : elementVolume w jac ≠ 0)
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus dBndPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (hJEdgeNonneg : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hEC : EntropyConservativeFluct Ω qVec vEnt hVol dVolMinus dVolPlus)
    (hES : EntropyStableFluct Ω qVec vEnt hBnd dBndMinus dBndPlus)
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ)
    (hSemi : dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U dU uPlus t)
    (hU : ∀ i j : Fin (P + 1), U t i j ∈ Ω)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), uPlus t e k ∈ Ω)
    (η : (Fin (d + 4) → ℝ) → ℝ)
    (hOde : ∀ i j : Fin (P + 1), HasDerivAt (fun s => U s i j) (dU t i j) t)
    (hDiff : ∀ i j : Fin (P + 1), DifferentiableAt ℝ η (U t i j))
    (hGrad : ∀ (i j : Fin (P + 1)) (v : Fin (d + 4) → ℝ),
      fderiv ℝ η (U t i j) v = vEnt (U t i j) ⬝ᵥ v) :
    HasDerivAt (fun s => cellAverage w jac (fun i j => η (U s i j)))
        (cellAverage w jac (fun i j => vEnt (U t i j) ⬝ᵥ dU t i j)) t ∧
      elementVolume w jac * deriv (fun s => cellAverage w jac (fun i j => η (U s i j))) t +
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k *
            entropyNumerFlux qVec vEnt
              (fluctMinus hBnd dBndMinus) (fluctPlus hBnd dBndPlus)
              (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) ≤ 0 := by
  have hNode : ∀ i j : Fin (P + 1),
      HasDerivAt (fun s => η (U s i j)) (vEnt (U t i j) ⬝ᵥ dU t i j) t := by
    intro i j
    have hComp := (hDiff i j).hasFDerivAt.comp_hasDerivAt t (hOde i j)
    exact hComp.congr_deriv (hGrad i j (dU t i j))
  have hAvg := hasDerivAt_cellAverage w jac hNode
  refine ⟨hAvg, ?_⟩
  rw [hAvg.deriv]
  exact thm_dgsem_entropy_inequality hP w jac hSBP hwNonneg hVolPos qVec vEnt
    hVol dVolMinus dVolPlus hBnd dBndMinus dBndPlus metricXi metricEta JEdge hJEdgeNonneg nEdge
    hLink hMet20 hConsVol hEC hES U dU uPlus t hSemi hU huPlus

/-- Pure-phase time-derivative (`HasDerivAt` / `deriv`) specialization of Theorem 3.1 (iv)
(`eqn: semi-discrete entropy inequality`, eq. (37)) for the SG-gamma model: when `s ↦ U s i j`
remains in the pure-phase slice `Γ = Γ₀, Π = Π₀` on a neighborhood of `t` with derivative
`dU t i j`, the pure-phase Gibbs chain rule (`hasDerivAt_entropy_purePhase`, eqs. (12)–(15),
`main.tex:301–316`) yields `HasDerivAt` of `⟨η(U s)⟩_κ` and eq. (37). -/
theorem thm_dgsem_entropy_inequality_purePhase_hasDerivAt {P d : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (hwNonneg : ∀ k : Fin (P + 1), 0 ≤ w k)
    (hVolPos : elementVolume w jac ≠ 0)
    {Cv Γ₀ pi₀ : ℝ} (hCv : 0 < Cv)
    (hBnd dBndMinus dBndPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (hJEdgeNonneg : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hES : EntropyStableFluct {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
      (entropyFluxVec Cv) (entropyVars Cv) hBnd dBndMinus dBndPlus)
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ)
    (hSemi : dgsemSemiDiscrete w jac (hEC Cv) dECMinus dECPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U dU uPlus t)
    (hU : ∀ i j : Fin (P + 1),
      Admissible (U t i j) ∧ gammaParam (U t i j) = Γ₀ ∧ piParam (U t i j) = pi₀)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      Admissible (uPlus t e k) ∧ gammaParam (uPlus t e k) = Γ₀ ∧ piParam (uPlus t e k) = pi₀)
    (hOde : ∀ i j : Fin (P + 1), HasDerivAt (fun s => U s i j) (dU t i j) t)
    (hPureNbhd : ∀ᶠ s in 𝓝 t, ∀ i j : Fin (P + 1),
      gammaParam (U s i j) = Γ₀ ∧ piParam (U s i j) = pi₀) :
    HasDerivAt (fun s => cellAverage w jac (fun i j => entropy Cv (U s i j)))
        (cellAverage w jac (fun i j => entropyVars Cv (U t i j) ⬝ᵥ dU t i j)) t ∧
      elementVolume w jac *
          deriv (fun s => cellAverage w jac (fun i j => entropy Cv (U s i j))) t +
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          w k * JEdge e k *
            entropyNumerFlux (entropyFluxVec Cv) (entropyVars Cv)
              (fluctMinus hBnd dBndMinus) (fluctPlus hBnd dBndPlus)
              (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) ≤ 0 := by
  have hNode : ∀ i j : Fin (P + 1),
      HasDerivAt (fun s => entropy Cv (U s i j)) (entropyVars Cv (U t i j) ⬝ᵥ dU t i j) t := by
    intro i j
    have hComp := hasDerivAt_pi.mp (hOde i j)
    have hΓZero : gammaParam (dU t i j) = 0 := by
      have h1 : HasDerivAt (fun s => gammaParam (U s i j)) (gammaParam (dU t i j)) t := by
        simpa only [gammaParam_def] using hComp ⟨d + 2, by omega⟩
      have h2 : HasDerivAt (fun s => gammaParam (U s i j)) 0 t :=
        (hasDerivAt_const t Γ₀).congr_of_eventuallyEq (hPureNbhd.mono fun s hs => (hs i j).1)
      exact h1.unique h2
    have hPiZero : piParam (dU t i j) = 0 := by
      have h1 : HasDerivAt (fun s => piParam (U s i j)) (piParam (dU t i j)) t := by
        simpa only [piParam_def] using hComp ⟨d + 3, by omega⟩
      have h2 : HasDerivAt (fun s => piParam (U s i j)) 0 t :=
        (hasDerivAt_const t pi₀).congr_of_eventuallyEq (hPureNbhd.mono fun s hs => (hs i j).2)
      exact h1.unique h2
    have hΓpos : 0 < Γ₀ := by
      rw [← (hU i j).2.1]
      exact (hU i j).1.gammaParam_pos
    have hρ : HasDerivAt (fun s => density (U s i j)) (density (dU t i j)) t := by
      simpa only [density_def] using hComp ⟨0, Nat.zero_lt_succ (d + 3)⟩
    have hρv : ∀ m : Fin d,
        HasDerivAt (fun s => momentum (U s i j) m) (momentum (dU t i j) m) t := fun m => by
      simpa only [momentum_def] using hComp ⟨m.1 + 1, by omega⟩
    have hρE : HasDerivAt (fun s => totalEnergy (U s i j)) (totalEnergy (dU t i j)) t := by
      simpa only [totalEnergy_def] using hComp ⟨d + 1, by omega⟩
    have hUtEq : mkState (density (U t i j)) (momentum (U t i j)) (totalEnergy (U t i j))
        Γ₀ pi₀ = U t i j := by
      rw [← (hU i j).2.1, ← (hU i j).2.2, mkState_eta]
    have hdUtEq : mkState (density (dU t i j)) (momentum (dU t i j)) (totalEnergy (dU t i j))
        0 0 = dU t i j := by
      simpa only [hΓZero, hPiZero] using mkState_eta (dU t i j)
    have hPureDeriv :=
      hasDerivAt_entropy_purePhase (Cv := Cv) hΓpos hρ hρv hρE (hUtEq ▸ (hU i j).1)
    dsimp only at hPureDeriv
    rw [hUtEq, hdUtEq] at hPureDeriv
    refine hPureDeriv.congr_of_eventuallyEq (hPureNbhd.mono fun s hs => ?_)
    have hUsEq : U s i j = mkState (density (U s i j)) (momentum (U s i j))
        (totalEnergy (U s i j)) Γ₀ pi₀ := by
      rw [← (hs i j).1, ← (hs i j).2, mkState_eta]
    exact congrArg (entropy Cv) hUsEq
  have hAvg := hasDerivAt_cellAverage w jac hNode
  refine ⟨hAvg, ?_⟩
  rw [hAvg.deriv]
  exact thm_dgsem_entropy_inequality_purePhase hP w jac hSBP hwNonneg hVolPos hCv
    hBnd dBndMinus dBndPlus metricXi metricEta JEdge hJEdgeNonneg nEdge hLink hMet20
    hES U dU uPlus t hSemi hU huPlus

end

end Papers.arxiv_2203_11184
