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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2202_09398.BasisPursuit
public import Papers.arxiv_2202_09398.MatrixDecomposition

/-!
# Informative Sequences and Non-Redundant Observation Matrices in PPAC

This module formalizes the sequential row-stream greedy basis pursuit construction, the
informative sequence $((j_1, t_1), \dots, (j_k, t_k))$, the finite-horizon informative count
$q(t)$, the last informative timestamp $t_k$, and the full-row-rank informative observation
matrices $\mathfrak{R}_i^r$ and column-deleted submatrices $\mathfrak{R}_{i,-j}^r$ in the Provably
Private Averaging Consensus (PPAC) protocol under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.ppacRowStream`,
  `Papers.arxiv_2202_09398.mem_basisPursuitIdxSet_ppacRowStream_of_lt`,
  `Papers.arxiv_2202_09398.mem_basisPursuitIdxFinset_ppacRowStream_of_lt`,
  `Papers.arxiv_2202_09398.ppacStreamDecode`, `Papers.arxiv_2202_09398.ppacStreamEncode`,
  `Papers.arxiv_2202_09398.ppacInformativeSeq`,
  `Papers.arxiv_2202_09398.nodup_ppacInformativeSeq`,
  `Papers.arxiv_2202_09398.pairwise_le_map_snd_ppacInformativeSeq`,
  `Papers.arxiv_2202_09398.basisPursuit_ppacRowStream_eq`: sequential row stream of
  $\mathfrak{R}_i(\infty)$, stream index encoding/decoding, ordered non-redundant informative
  sequence, and exact characterization of its greedy basis-pursuit image.
* `Papers.arxiv_2202_09398.ppacInformativeCount`,
  `Papers.arxiv_2202_09398.ppacInformativeCount_le_length`,
  `Papers.arxiv_2202_09398.ppacInformativeCount_mono`,
  `Papers.arxiv_2202_09398.getElem_snd_le_iff_lt_ppacInformativeCount`,
  `Papers.arxiv_2202_09398.ppacInformativeCount_spec`,
  `Papers.arxiv_2202_09398.ppacLastInformativeTime`,
  `Papers.arxiv_2202_09398.snd_le_ppacLastInformativeTime_of_mem`,
  `Papers.arxiv_2202_09398.ppacInformativeCount_eq_length_of_ge`: informative count $q(t)$ and
  last informative timestamp $t_k$.
* `Papers.arxiv_2202_09398.PPACInformativeRowIdx`,
  `Papers.arxiv_2202_09398.ppacInformativeObsVec`,
  `Papers.arxiv_2202_09398.ppacInformativeObsRV`,
  `Papers.arxiv_2202_09398.ppacInformativeMatrix`,
  `Papers.arxiv_2202_09398.ppacInformativeSubmatrix`,
  `Papers.arxiv_2202_09398.ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix`,
  `Papers.arxiv_2202_09398.ppacInformativeObsVec_eq_smul_add_mulVec_submatrix`,
  `Papers.arxiv_2202_09398.linearIndependent_ppacInformativeMatrix_rows`,
  `Papers.arxiv_2202_09398.rank_ppacInformativeMatrix`,
  `Papers.arxiv_2202_09398.rank_ppacInformativeSubmatrix_eq_iff_col_mem_span`,
  `Papers.arxiv_2202_09398.rank_ppacInformativeSubmatrix_eq_or_add_one`: accumulated informative
  observations $\mathfrak{D}_i^r$, full row rank of $\mathfrak{R}_i^r$, and the rank dichotomy on
  $\mathfrak{R}_{i,-j}^r$.

## Source correspondence

* `\eqref{a322}`, , `\eqref{acc data}`, `\eqref{ae}`, `\eqref{case1}`,
  `\eqref{case2}` in `arxiv.tex`: `ppacRowStream`,
  `ppacInformativeSeq`, `basisPursuit_ppacRowStream_eq`, `ppacInformativeCount`,
  `ppacInformativeCount_spec`, `ppacLastInformativeTime`, `PPACInformativeRowIdx`,
  `ppacInformativeObsVec`, `ppacInformativeObsRV`, `ppacInformativeMatrix`,
  `ppacInformativeSubmatrix`, `ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix`,
  `ppacInformativeObsVec_eq_smul_add_mulVec_submatrix`,
  `linearIndependent_ppacInformativeMatrix_rows`, `rank_ppacInformativeMatrix`,
  `rank_ppacInformativeSubmatrix_eq_iff_col_mem_span`,
  `rank_ppacInformativeSubmatrix_eq_or_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix

/-! ### 1. Row-Stream Greedy Basis Pursuit and Informative Sequence -/

section InformativeSequence
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (m : V → V) (W : Matrix V V ℝ) (i : V)

/-- Sequential row enumeration $\{\mathbf{a}_s\}_{s=0}^\infty$ of $\mathfrak{R}_i(\infty)$, listing
all preparation rows $[\Delta_i; \Lambda_i]$ first and then the neighbor coefficient vectors
$\mathbf{p}_\ell(\tau)$ ordered by time $\tau \ge 0$ (`0` when node $i$ is isolated). -/
noncomputable def ppacRowStream (s : ℕ) : PPACSourceIdx G m → ℝ :=
  if hs : s < Fintype.card (PPACPrepRowIdx G m i) then
    ppacPrepMatrix G m i ((Fintype.equivFin (PPACPrepRowIdx G m i)).symm ⟨s, hs⟩)
  else if hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } then
    ppacCoeffVec G m W ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm
      ⟨(s - Fintype.card (PPACPrepRowIdx G m i)) % Fintype.card { ℓ : V // G.Adj i ℓ },
        Nat.mod_lt _ hd⟩).1
      ((s - Fintype.card (PPACPrepRowIdx G m i)) / Fintype.card { ℓ : V // G.Adj i ℓ })
  else 0

/-- Definitional unfolding of `ppacRowStream`. -/
theorem ppacRowStream_def (s : ℕ) :
    ppacRowStream G m W i s =
      if hs : s < Fintype.card (PPACPrepRowIdx G m i) then
        ppacPrepMatrix G m i ((Fintype.equivFin (PPACPrepRowIdx G m i)).symm ⟨s, hs⟩)
      else if hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } then
        ppacCoeffVec G m W ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm
          ⟨(s - Fintype.card (PPACPrepRowIdx G m i)) % Fintype.card { ℓ : V // G.Adj i ℓ },
            Nat.mod_lt _ hd⟩).1
          ((s - Fintype.card (PPACPrepRowIdx G m i)) / Fintype.card { ℓ : V // G.Adj i ℓ })
      else 0 := by rfl

/-- Preparation-phase evaluation of `ppacRowStream` for indices $s < |\mathrm{PPACPrepRowIdx}|$. -/
@[grind =] theorem ppacRowStream_of_lt {s : ℕ}
    (hs : s < Fintype.card (PPACPrepRowIdx G m i)) :
    ppacRowStream G m W i s =
      ppacPrepMatrix G m i ((Fintype.equivFin (PPACPrepRowIdx G m i)).symm ⟨s, hs⟩) := by
  rw [ppacRowStream_def]; split_ifs; rfl

/-- Consensus-phase evaluation of `ppacRowStream` when node $i$ has at least one neighbor. -/
theorem ppacRowStream_of_ge_of_pos {s : ℕ} (hs : Fintype.card (PPACPrepRowIdx G m i) ≤ s)
    (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }) :
    ppacRowStream G m W i s =
      ppacCoeffVec G m W ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm
        ⟨(s - Fintype.card (PPACPrepRowIdx G m i)) % Fintype.card { ℓ : V // G.Adj i ℓ },
          Nat.mod_lt _ hd⟩).1
        ((s - Fintype.card (PPACPrepRowIdx G m i)) / Fintype.card { ℓ : V // G.Adj i ℓ }) := by
  rw [ppacRowStream_def]
  split_ifs with h1
  · exact absurd hs (not_le_of_gt h1)
  · rfl

/-- Consensus-phase evaluation of `ppacRowStream` when node $i$ is isolated. -/
theorem ppacRowStream_of_ge_of_eq_zero {s : ℕ} (hs : Fintype.card (PPACPrepRowIdx G m i) ≤ s)
    (hd : Fintype.card { ℓ : V // G.Adj i ℓ } = 0) : ppacRowStream G m W i s = 0 := by
  rw [ppacRowStream_def]
  split_ifs with h1
  · exact absurd hs (not_le_of_gt h1)
  · omega
  · rfl

/-- Every preparation-phase index $s < |\mathrm{PPACPrepRowIdx}|$ is selected by greedy basis
pursuit on `ppacRowStream` because the preparation rows are linearly independent. -/
theorem mem_basisPursuitIdxSet_ppacRowStream_of_lt {s : ℕ}
    (hs : s < Fintype.card (PPACPrepRowIdx G m i)) :
    s ∈ basisPursuitIdxSet (ppacRowStream G m W i) := by
  rw [mem_basisPursuitIdxSet_iff_notMem_span]; intro hmem
  let e_prep := Fintype.equivFin (PPACPrepRowIdx G m i)
  let r₀ : PPACPrepRowIdx G m i := e_prep.symm ⟨s, hs⟩
  have hli := linearIndependent_iff_notMem_span.mp (linearIndependent_ppacPrepMatrix_rows G m i) r₀
  have hsub : ppacRowStream G m W i '' (basisPursuitPrefix (ppacRowStream G m W i) s : Set ℕ) ⊆
      (fun r ↦ ppacPrepMatrix G m i r) '' (Set.univ \ {r₀}) := by
    rintro _ ⟨t, ht_pref, rfl⟩
    have ht_lt : t < s := lt_of_mem_basisPursuitPrefix ht_pref
    have ht_prep : t < Fintype.card (PPACPrepRowIdx G m i) := ht_lt.trans hs
    refine ⟨e_prep.symm ⟨t, ht_prep⟩, ?_, (ppacRowStream_of_lt G m W i ht_prep).symm⟩
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact fun heq ↦ ht_lt.ne (congrArg Fin.val (e_prep.symm.injective heq))
  rw [ppacRowStream_of_lt G m W i hs] at hmem
  exact hli (Submodule.span_mono hsub hmem)

/-- Every preparation-phase index $s < |\mathrm{PPACPrepRowIdx}|$ belongs to
`basisPursuitIdxFinset (ppacRowStream G m W i)`. -/
theorem mem_basisPursuitIdxFinset_ppacRowStream_of_lt {s : ℕ}
    (hs : s < Fintype.card (PPACPrepRowIdx G m i)) :
    s ∈ basisPursuitIdxFinset (ppacRowStream G m W i) :=
  mem_basisPursuitIdxFinset.mpr (mem_basisPursuitIdxSet_ppacRowStream_of_lt G m W i hs)

/-- When node $i$ has no neighbors, no stream index $s \ge |\mathrm{PPACPrepRowIdx}|$ is selected
by greedy basis pursuit on `ppacRowStream`. -/
theorem not_mem_basisPursuitIdxSet_ppacRowStream_of_card_eq_zero
    (hd : Fintype.card { ℓ : V // G.Adj i ℓ } = 0) {s : ℕ}
    (hs : Fintype.card (PPACPrepRowIdx G m i) ≤ s) :
    s ∉ basisPursuitIdxSet (ppacRowStream G m W i) := by
  rw [mem_basisPursuitIdxSet_iff_notMem_span, ppacRowStream_of_ge_of_eq_zero G m W i hs hd]
  exact fun h ↦ h (Submodule.zero_mem _)

/-- Decoding map sending a post-preparation row-stream index $s \ge |\mathrm{PPACPrepRowIdx}|$ to
the corresponding neighbor-time pair $(\ell, \tau)$ when node $i$ has at least one neighbor. -/
noncomputable def ppacStreamDecode
    (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }) (s : ℕ) : { ℓ : V // G.Adj i ℓ } × ℕ :=
  let d_prep := Fintype.card (PPACPrepRowIdx G m i)
  let d_nbr := Fintype.card { ℓ : V // G.Adj i ℓ }
  ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm ⟨(s - d_prep) % d_nbr, Nat.mod_lt _ hd⟩,
    (s - d_prep) / d_nbr)

/-- Definitional unfolding of `ppacStreamDecode`. -/
theorem ppacStreamDecode_def (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }) (s : ℕ) :
    ppacStreamDecode G m i hd s =
      let d_prep := Fintype.card (PPACPrepRowIdx G m i)
      let d_nbr := Fintype.card { ℓ : V // G.Adj i ℓ }
      ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm ⟨(s - d_prep) % d_nbr, Nat.mod_lt _ hd⟩,
        (s - d_prep) / d_nbr) := by rfl

/-- Encoding map sending a neighbor-time pair $(\ell, \tau)$ at node $i$ to its sequential index in
`ppacRowStream`. -/
noncomputable def ppacStreamEncode (p : { ℓ : V // G.Adj i ℓ } × ℕ) : ℕ :=
  Fintype.card (PPACPrepRowIdx G m i) + Fintype.card { ℓ : V // G.Adj i ℓ } * p.2 +
    (Fintype.equivFin { ℓ : V // G.Adj i ℓ } p.1).1

/-- Definitional unfolding of `ppacStreamEncode`. -/
theorem ppacStreamEncode_def (p : { ℓ : V // G.Adj i ℓ } × ℕ) :
    ppacStreamEncode G m i p =
      Fintype.card (PPACPrepRowIdx G m i) + Fintype.card { ℓ : V // G.Adj i ℓ } * p.2 +
        (Fintype.equivFin { ℓ : V // G.Adj i ℓ } p.1).1 := by rfl

/-- Every encoded neighbor-time pair has stream index at least $|\mathrm{PPACPrepRowIdx}|$. -/
theorem le_ppacStreamEncode (p : { ℓ : V // G.Adj i ℓ } × ℕ) :
    Fintype.card (PPACPrepRowIdx G m i) ≤ ppacStreamEncode G m i p := by
  rw [ppacStreamEncode_def]; omega

/-- Encoding is left-inverse to decoding on stream indices $s \ge |\mathrm{PPACPrepRowIdx}|$. -/
theorem ppacStreamEncode_decode (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }) {s : ℕ}
    (hs : Fintype.card (PPACPrepRowIdx G m i) ≤ s) :
    ppacStreamEncode G m i (ppacStreamDecode G m i hd s) = s := by
  dsimp only [ppacStreamEncode, ppacStreamDecode]; simp only [Equiv.apply_symm_apply]
  have := Nat.div_add_mod (s - Fintype.card (PPACPrepRowIdx G m i))
    (Fintype.card { ℓ : V // G.Adj i ℓ }); omega

/-- Decoding is left-inverse to encoding on all neighbor-time pairs at node $i$. -/
theorem ppacStreamDecode_encode (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ })
    (p : { ℓ : V // G.Adj i ℓ } × ℕ) :
    ppacStreamDecode G m i hd (ppacStreamEncode G m i p) = p := by
  rcases p with ⟨ℓ, τ⟩; dsimp only [ppacStreamDecode, ppacStreamEncode]
  let d_prep := Fintype.card (PPACPrepRowIdx G m i)
  let d_nbr := Fintype.card { ℓ : V // G.Adj i ℓ }
  let idx := Fintype.equivFin { ℓ : V // G.Adj i ℓ } ℓ
  have hsub : d_prep + d_nbr * τ + idx.1 - d_prep = idx.1 + d_nbr * τ := by omega
  have hmod : (idx.1 + d_nbr * τ) % d_nbr = idx.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt idx.2]
  have hdiv : (idx.1 + d_nbr * τ) / d_nbr = τ := by
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_zero_iff.mpr (Or.inr idx.2), zero_add]
  refine Prod.ext ?_ (by change (d_prep + d_nbr * τ + idx.1 - d_prep) / d_nbr = τ; rw [hsub, hdiv])
  apply (Fintype.equivFin { ℓ : V // G.Adj i ℓ }).injective; rw [Equiv.apply_symm_apply]
  exact Fin.ext (by change (d_prep + d_nbr * τ + idx.1 - d_prep) % d_nbr = idx.1; rw [hsub, hmod])

/-- Evaluating `ppacRowStream` at an encoded neighbor-time pair $(\ell, \tau)$ recovers the
consensus coefficient row vector `ppacCoeffVec G m W ℓ τ`. -/
theorem ppacRowStream_encode (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ })
    (p : { ℓ : V // G.Adj i ℓ } × ℕ) :
    ppacRowStream G m W i (ppacStreamEncode G m i p) = ppacCoeffVec G m W p.1.1 p.2 := by
  rw [ppacRowStream_of_ge_of_pos G m W i (le_ppacStreamEncode G m i p) hd]
  have hdec := ppacStreamDecode_encode G m i hd p
  have h1 := congrArg (fun q ↦ q.1.1) hdec
  have h2 := congrArg Prod.snd hdec
  dsimp only [ppacStreamDecode] at h1 h2; rw [h1, h2]

/-- Sorted list of greedy basis-pursuit stream indices $s \ge |\mathrm{PPACPrepRowIdx}|$ on
`ppacRowStream`. -/
noncomputable def ppacInformativeStreamList : List ℕ :=
  ((basisPursuitIdxFinset (ppacRowStream G m W i)).filter
    (Fintype.card (PPACPrepRowIdx G m i) ≤ ·)).sort (· ≤ ·)

/-- Definitional unfolding of `ppacInformativeStreamList`. -/
theorem ppacInformativeStreamList_def :
    ppacInformativeStreamList G m W i =
      ((basisPursuitIdxFinset (ppacRowStream G m W i)).filter
        (Fintype.card (PPACPrepRowIdx G m i) ≤ ·)).sort (· ≤ ·) := by rfl

/-- Membership characterization for `ppacInformativeStreamList`. -/
@[simp, grind =] theorem mem_ppacInformativeStreamList_iff {s : ℕ} :
    s ∈ ppacInformativeStreamList G m W i ↔
      s ∈ basisPursuitIdxSet (ppacRowStream G m W i) ∧
        Fintype.card (PPACPrepRowIdx G m i) ≤ s := by
  simp [ppacInformativeStreamList]

/-- **Informative sequence** $((j_1, t_1), \dots, (j_k, t_k))$ at node $i$, obtained from the
ordered greedy basis-pursuit indices $s \ge |\mathrm{PPACPrepRowIdx}|$ of `ppacRowStream`. -/
noncomputable def ppacInformativeSeq : List ({ ℓ : V // G.Adj i ℓ } × ℕ) :=
  if hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } then
    (((basisPursuitIdxFinset (ppacRowStream G m W i)).filter
      (Fintype.card (PPACPrepRowIdx G m i) ≤ ·)).sort (· ≤ ·)).map fun s ↦
      ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm
          ⟨(s - Fintype.card (PPACPrepRowIdx G m i)) % Fintype.card { ℓ : V // G.Adj i ℓ },
            Nat.mod_lt _ hd⟩,
        (s - Fintype.card (PPACPrepRowIdx G m i)) / Fintype.card { ℓ : V // G.Adj i ℓ })
  else []

/-- Definitional unfolding of `ppacInformativeSeq`. -/
theorem ppacInformativeSeq_def :
    ppacInformativeSeq G m W i =
      if hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } then
        (((basisPursuitIdxFinset (ppacRowStream G m W i)).filter
          (Fintype.card (PPACPrepRowIdx G m i) ≤ ·)).sort (· ≤ ·)).map fun s ↦
          ((Fintype.equivFin { ℓ : V // G.Adj i ℓ }).symm
              ⟨(s - Fintype.card (PPACPrepRowIdx G m i)) % Fintype.card { ℓ : V // G.Adj i ℓ },
                Nat.mod_lt _ hd⟩,
            (s - Fintype.card (PPACPrepRowIdx G m i)) / Fintype.card { ℓ : V // G.Adj i ℓ })
      else [] := by rfl

/-- When node $i$ has at least one neighbor, `ppacInformativeSeq` is obtained by mapping
`ppacStreamDecode` across `ppacInformativeStreamList`. -/
theorem ppacInformativeSeq_eq_map_of_pos (hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }) :
    ppacInformativeSeq G m W i =
      (ppacInformativeStreamList G m W i).map (ppacStreamDecode G m i hd) := by
  simp [ppacInformativeSeq, ppacInformativeStreamList, ppacStreamDecode, hd]

/-- A neighbor-time pair $p$ belongs to `ppacInformativeSeq` if and only if its encoded stream
index belongs to `basisPursuitIdxSet (ppacRowStream G m W i)`. -/
theorem mem_ppacInformativeSeq_iff_encode_mem {p : { ℓ : V // G.Adj i ℓ } × ℕ} :
    p ∈ ppacInformativeSeq G m W i ↔
      ppacStreamEncode G m i p ∈ basisPursuitIdxSet (ppacRowStream G m W i) := by
  have hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } := Fintype.card_pos_iff.mpr ⟨p.1⟩
  rw [ppacInformativeSeq_eq_map_of_pos G m W i hd, List.mem_map]
  refine ⟨?_, fun hmem ↦ ⟨ppacStreamEncode G m i p,
    (mem_ppacInformativeStreamList_iff G m W i).mpr ⟨hmem, le_ppacStreamEncode G m i p⟩,
    ppacStreamDecode_encode G m i hd p⟩⟩
  rintro ⟨s, hs_mem, rfl⟩
  exact (ppacStreamEncode_decode G m i hd
    ((mem_ppacInformativeStreamList_iff G m W i).mp hs_mem).2).symm ▸
      ((mem_ppacInformativeStreamList_iff G m W i).mp hs_mem).1

/-- Node $i$'s informative sequence has no duplicate neighbor-time pairs. -/
theorem nodup_ppacInformativeSeq : (ppacInformativeSeq G m W i).Nodup := by
  by_cases hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }
  · rw [ppacInformativeSeq_eq_map_of_pos G m W i hd]
    refine List.Nodup.map_on (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (Finset.sort_nodup _ _)
    rw [← ppacStreamEncode_decode G m i hd ((mem_ppacInformativeStreamList_iff G m W i).mp hs₁).2,
      heq, ppacStreamEncode_decode G m i hd ((mem_ppacInformativeStreamList_iff G m W i).mp hs₂).2]
  · simp [ppacInformativeSeq, hd]

/-- The timestamps $(t_1, \dots, t_k)$ of `ppacInformativeSeq` are nondecreasing
($0 \le t_1 \le \dots \le t_k$). -/
theorem pairwise_le_map_snd_ppacInformativeSeq :
    List.Pairwise (· ≤ ·) ((ppacInformativeSeq G m W i).map Prod.snd) := by
  by_cases hd : 0 < Fintype.card { ℓ : V // G.Adj i ℓ }
  · rw [ppacInformativeSeq_eq_map_of_pos G m W i hd, List.map_map]
    exact (Finset.pairwise_sort _ (· ≤ ·)).map _ fun _ _ hle ↦
      Nat.div_le_div_right (Nat.sub_le_sub_right hle _)
  · simp [ppacInformativeSeq, hd]

/-- Greedy basis pursuit on `ppacRowStream` produces the union of all preparation rows
$[\Delta_i; \Lambda_i]$ and the coefficient vectors $\{\mathbf{p}_{j_r}(t_r)\}$ indexed by
`ppacInformativeSeq`. -/
theorem basisPursuit_ppacRowStream_eq :
    basisPursuit (ppacRowStream G m W i) = Set.range (ppacPrepMatrix G m i) ∪
      (fun p : { ℓ : V // G.Adj i ℓ } × ℕ ↦ ppacCoeffVec G m W p.1.1 p.2) ''
        { p | p ∈ ppacInformativeSeq G m W i } := by
  ext v; rw [mem_basisPursuit_iff, Set.mem_union]
  constructor
  · rintro ⟨s, hs_idx, rfl⟩
    rcases lt_or_ge s (Fintype.card (PPACPrepRowIdx G m i)) with hs_lt | hs_ge
    · exact Or.inl ⟨_, (ppacRowStream_of_lt G m W i hs_lt).symm⟩
    · rcases Nat.eq_zero_or_pos (Fintype.card { ℓ : V // G.Adj i ℓ }) with hd0 | hd_pos
      · exact False.elim (not_mem_basisPursuitIdxSet_ppacRowStream_of_card_eq_zero G m W i
          hd0 hs_ge hs_idx)
      · refine Or.inr ⟨ppacStreamDecode G m i hd_pos s, ?_,
          (ppacRowStream_of_ge_of_pos G m W i hs_ge hd_pos).symm⟩
        rw [Set.mem_ofPred, ppacInformativeSeq_eq_map_of_pos G m W i hd_pos, List.mem_map]
        exact ⟨s, (mem_ppacInformativeStreamList_iff G m W i).mpr ⟨hs_idx, hs_ge⟩, rfl⟩
  · rintro (⟨r, rfl⟩ | ⟨p, hp_mem, rfl⟩)
    · have hs_lt := (Fintype.equivFin (PPACPrepRowIdx G m i) r).2
      refine ⟨(Fintype.equivFin (PPACPrepRowIdx G m i) r).1,
        mem_basisPursuitIdxSet_ppacRowStream_of_lt G m W i hs_lt, ?_⟩
      rw [ppacRowStream_of_lt G m W i hs_lt]; simp
    · have hd_pos : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } := Fintype.card_pos_iff.mpr ⟨p.1⟩
      exact ⟨ppacStreamEncode G m i p, (mem_ppacInformativeSeq_iff_encode_mem G m W i).mp hp_mem,
        ppacRowStream_encode G m W i hd_pos p⟩

/-! ### 2. Informative Count and Last Informative Timestamp -/

/-- **Informative count** $q(t) \in \{0, \dots, k\}$ at node $i$: the number of informative-sequence
entries $(j_r, t_r)$ with timestamp $t_r \le t$. -/
noncomputable def ppacInformativeCount (t : ℕ) : ℕ :=
  ((ppacInformativeSeq G m W i).filter fun p ↦ p.2 ≤ t).length

/-- Definitional unfolding of `ppacInformativeCount`. -/
theorem ppacInformativeCount_def (t : ℕ) :
    ppacInformativeCount G m W i t =
      ((ppacInformativeSeq G m W i).filter fun p ↦ p.2 ≤ t).length := by rfl

/-- `ppacInformativeCount` never exceeds the length of `ppacInformativeSeq`. -/
theorem ppacInformativeCount_le_length (t : ℕ) :
    ppacInformativeCount G m W i t ≤ (ppacInformativeSeq G m W i).length :=
  List.length_filter_le _ _

private lemma length_filter_le_of_imp {α : Type*} (l : List α) {p q : α → Bool}
    (hpq : ∀ a, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    by_cases hp : p a = true
    · simp [hp, hpq a hp, ih]
    · by_cases hq : q a = true <;> simp [hp, hq] <;> omega

/-- `ppacInformativeCount` is monotone in the horizon $t$. -/
theorem ppacInformativeCount_mono : Monotone (ppacInformativeCount G m W i) := fun _ _ ht ↦
  length_filter_le_of_imp _ fun _ hp ↦ decide_eq_true (le_trans (of_decide_eq_true hp) ht)

private lemma getElem_snd_le_iff_lt_length_filter {α : Type*} :
    ∀ {l : List (α × ℕ)}, List.Pairwise (· ≤ ·) (l.map Prod.snd) →
      ∀ (t : ℕ) (idx : Fin l.length), l[idx].2 ≤ t ↔ idx.1 < (l.filter fun p ↦ p.2 ≤ t).length
  | [], _, _, idx => Fin.elim0 idx
  | a :: tail, hpw, t, idx => by
    rw [List.map_cons, List.pairwise_cons] at hpw; rcases hpw with ⟨ha_le, hpw_tail⟩
    by_cases ha : a.2 ≤ t
    · have hflt : ((a :: tail).filter fun p ↦ p.2 ≤ t) = a :: tail.filter fun p ↦ p.2 ≤ t := by
        simp [ha]
      refine Fin.cases (by simp [hflt, ha]) (fun idx' ↦ ?_) idx
      simp only [Fin.val_succ, hflt, List.length_cons, add_lt_add_iff_right]
      exact getElem_snd_le_iff_lt_length_filter hpw_tail t idx'
    · have htail : ∀ b ∈ tail, ¬ b.2 ≤ t := fun b hb hbt ↦
        ha (le_trans (ha_le b.2 (List.mem_map_of_mem hb)) hbt)
      have hflt : ((a :: tail).filter fun p ↦ p.2 ≤ t) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by
          simp only [decide_eq_true_eq]; exact (List.mem_cons.mp hb).elim (· ▸ ha) (htail b)
      have hnot : ¬ (a :: tail)[idx].2 ≤ t :=
        (List.mem_cons.mp (List.getElem_mem idx.2)).elim (congrArg Prod.snd · ▸ ha)
          (htail (a :: tail)[idx])
      exact iff_of_false hnot (by simp [hflt])

/-- A 0-indexed entry `idx` of `ppacInformativeSeq` has timestamp $\le t$ if and only if
`idx.1 < ppacInformativeCount G m W i t`. -/
theorem getElem_snd_le_iff_lt_ppacInformativeCount (t : ℕ)
    (idx : Fin (ppacInformativeSeq G m W i).length) :
    (ppacInformativeSeq G m W i)[idx].2 ≤ t ↔ idx.1 < ppacInformativeCount G m W i t :=
  getElem_snd_le_iff_lt_length_filter (pairwise_le_map_snd_ppacInformativeSeq G m W i) t idx

/-- Specification of $q(t)$ (`ppacInformativeCount`): when some informative entry has timestamp
$\le t$, $q(t) \in \{1, \dots, k\}$ is the largest $1$-indexed position $r$ with $t_r \le t$;
otherwise $q(t) = 0$. -/
theorem ppacInformativeCount_spec (t : ℕ) :
    ((∃ p ∈ ppacInformativeSeq G m W i, p.2 ≤ t) →
      ∃ hpos : 1 ≤ ppacInformativeCount G m W i t,
        ∃ hle : ppacInformativeCount G m W i t ≤ (ppacInformativeSeq G m W i).length,
          ((ppacInformativeSeq G m W i)[ppacInformativeCount G m W i t - 1]'(by omega)).2 ≤ t ∧
          ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ (ppacInformativeSeq G m W i).length),
            ((ppacInformativeSeq G m W i)[r - 1]'(by omega)).2 ≤ t →
              r ≤ ppacInformativeCount G m W i t) ∧
    ((∀ p ∈ ppacInformativeSeq G m W i, t < p.2) → ppacInformativeCount G m W i t = 0) := by
  refine ⟨fun ⟨p, hp_mem, hp_le⟩ ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hp_mem
    have hlt_q := (getElem_snd_le_iff_lt_ppacInformativeCount G m W i t ⟨idx, hidx_lt⟩).mp hp_le
    refine ⟨by omega, ppacInformativeCount_le_length G m W i t,
      (getElem_snd_le_iff_lt_ppacInformativeCount G m W i t
        ⟨ppacInformativeCount G m W i t - 1, by
          have := ppacInformativeCount_le_length G m W i t; omega⟩).mpr (by dsimp only; omega),
      fun r hr1 hrk hr_le ↦ ?_⟩
    have hr_lt : r - 1 < ppacInformativeCount G m W i t :=
      (getElem_snd_le_iff_lt_ppacInformativeCount G m W i t ⟨r - 1, by omega⟩).mp hr_le
    omega
  · rw [ppacInformativeCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    exact fun p hp ↦ by simp [not_le_of_gt (hall p hp)]

/-- **Last informative timestamp** $t_k$ at node $i$ (`0` when `ppacInformativeSeq` is empty). -/
noncomputable def ppacLastInformativeTime : ℕ :=
  ((ppacInformativeSeq G m W i).getLast?.map Prod.snd).getD 0

/-- Definitional unfolding of `ppacLastInformativeTime`. -/
theorem ppacLastInformativeTime_def :
    ppacLastInformativeTime G m W i =
      ((ppacInformativeSeq G m W i).getLast?.map Prod.snd).getD 0 := by rfl

private lemma pairwise_le_getLast {l : List ℕ} (hpw : List.Pairwise (· ≤ ·) l) :
    ∀ {a : ℕ} (hne : l ≠ []), a ∈ l → a ≤ l.getLast hne := by
  induction l with
  | nil => intro _ hne; exact False.elim (hne rfl)
  | cons x tail ih =>
    rw [List.pairwise_cons] at hpw; intro a hne ha
    rcases tail with _ | ⟨y, rest⟩
    · simp only [List.mem_singleton] at ha; simp [ha]
    · have htail_ne : y :: rest ≠ [] := List.cons_ne_nil y rest
      rw [List.getLast_cons htail_ne]
      exact (List.mem_cons.mp ha).elim
        (fun h ↦ h ▸ le_trans (hpw.1 y (List.mem_cons_self ..))
          (ih hpw.2 htail_ne (List.mem_cons_self ..)))
        (ih hpw.2 htail_ne)

/-- Every pair in `ppacInformativeSeq` has timestamp at most `ppacLastInformativeTime`. -/
theorem snd_le_ppacLastInformativeTime_of_mem {p : { ℓ : V // G.Adj i ℓ } × ℕ}
    (hp : p ∈ ppacInformativeSeq G m W i) : p.2 ≤ ppacLastInformativeTime G m W i := by
  have hne : ppacInformativeSeq G m W i ≠ [] := List.ne_nil_of_mem hp
  have hmap_ne : (ppacInformativeSeq G m W i).map Prod.snd ≠ [] := by simp [hne]
  have hlast : ppacLastInformativeTime G m W i =
      ((ppacInformativeSeq G m W i).map Prod.snd).getLast hmap_ne := by
    rw [ppacLastInformativeTime_def, List.getLast?_eq_some_getLast hne, List.getLast_map]; rfl
  rw [hlast]
  exact pairwise_le_getLast (pairwise_le_map_snd_ppacInformativeSeq G m W i) hmap_ne
    (List.mem_map_of_mem hp)

/-- For every horizon $t \ge t_k$, $q(t)$ equals the full length $k$ of `ppacInformativeSeq`. -/
theorem ppacInformativeCount_eq_length_of_ge {t : ℕ} (ht : ppacLastInformativeTime G m W i ≤ t) :
    ppacInformativeCount G m W i t = (ppacInformativeSeq G m W i).length := by
  rw [ppacInformativeCount_def, List.filter_eq_self.mpr]
  exact fun p hp ↦ decide_eq_true (le_trans (snd_le_ppacLastInformativeTime_of_mem G m W i hp) ht)

/-! ### 3. Informative Observation Matrices and Rank Dichotomy -/

/-- Row index type for node $i$'s accumulated informative data $\mathfrak{D}_i^r$ and matrix
$\mathfrak{R}_i^r$, stacking the preparation block with the first $\min(r, k)$ entries of
`ppacInformativeSeq`. -/
abbrev PPACInformativeRowIdx (r : ℕ) : Type _ :=
  PPACPrepRowIdx G m i ⊕ { idx : Fin (ppacInformativeSeq G m W i).length // idx.1 < r }

/-- Accumulated non-redundant observed data vector $\mathfrak{D}_i^r$ at node $i$. -/
noncomputable def ppacInformativeObsVec (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) (r : ℕ) :
    PPACInformativeRowIdx G m W i r → ℝ :=
  Sum.elim (ppacPrepVec G m u η i) fun idx ↦
    ppacState G m W u η (ppacInformativeSeq G m W i)[idx.1].2
      (ppacInformativeSeq G m W i)[idx.1].1.1

/-- Explicit `Sum.elim` formula for `ppacInformativeObsVec`. -/
theorem ppacInformativeObsVec_def (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) (r : ℕ) :
    ppacInformativeObsVec G m W u η i r = Sum.elim (ppacPrepVec G m u η i) fun idx ↦
      ppacState G m W u η (ppacInformativeSeq G m W i)[idx.1].2
        (ppacInformativeSeq G m W i)[idx.1].1.1 := by rfl

@[simp, grind =] theorem ppacInformativeObsVec_inl (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (r : ℕ) (row : PPACPrepRowIdx G m i) :
    ppacInformativeObsVec G m W u η i r (Sum.inl row) = ppacPrepVec G m u η i row := by rfl

@[simp, grind =] theorem ppacInformativeObsVec_inr (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (r : ℕ) (idx : { idx : Fin (ppacInformativeSeq G m W i).length // idx.1 < r }) :
    ppacInformativeObsVec G m W u η i r (Sum.inr idx) =
      ppacState G m W u η (ppacInformativeSeq G m W i)[idx.1].2
        (ppacInformativeSeq G m W i)[idx.1].1.1 := by rfl

/-- Random-variable lift of node $i$'s accumulated informative data $\mathfrak{D}_i^r$. -/
noncomputable def ppacInformativeObsRV {Ω : Type*} (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (r : ℕ) (ω : Ω) :
    PPACInformativeRowIdx G m W i r → ℝ :=
  ppacInformativeObsVec G m W (u ω) (η ω) i r

/-- Explicit formula for `ppacInformativeObsRV` at sample point $\omega$. -/
theorem ppacInformativeObsRV_def {Ω : Type*} (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ)
    (i : V) (r : ℕ) (ω : Ω) :
    ppacInformativeObsRV G m W u η i r ω = ppacInformativeObsVec G m W (u ω) (η ω) i r := by rfl

@[simp, grind =] theorem ppacInformativeObsRV_apply {Ω : Type*} (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (r : ℕ) (ω : Ω)
    (row : PPACInformativeRowIdx G m W i r) :
    ppacInformativeObsRV G m W u η i r ω row =
      ppacInformativeObsVec G m W (u ω) (η ω) i r row := by rfl

/-- Informative observation matrix $\mathfrak{R}_i^r$ satisfying
$\mathfrak{D}_i^r = \mathfrak{R}_i^r \mathbf{g}$. -/
noncomputable def ppacInformativeMatrix (i : V) (r : ℕ) :
    Matrix (PPACInformativeRowIdx G m W i r) (PPACSourceIdx G m) ℝ :=
  Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun idx ↦
    ppacCoeffVec G m W (ppacInformativeSeq G m W i)[idx.1].1.1
      (ppacInformativeSeq G m W i)[idx.1].2)

/-- Explicit `Sum.elim` formula for `ppacInformativeMatrix`. -/
theorem ppacInformativeMatrix_def (i : V) (r : ℕ) :
    ppacInformativeMatrix G m W i r = Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun idx ↦
      ppacCoeffVec G m W (ppacInformativeSeq G m W i)[idx.1].1.1
        (ppacInformativeSeq G m W i)[idx.1].2) := by rfl

@[simp, grind =] theorem ppacInformativeMatrix_inl (i : V) (r : ℕ) (row : PPACPrepRowIdx G m i) :
    ppacInformativeMatrix G m W i r (Sum.inl row) = ppacPrepMatrix G m i row := by rfl

@[simp, grind =] theorem ppacInformativeMatrix_inr (i : V) (r : ℕ)
    (idx : { idx : Fin (ppacInformativeSeq G m W i).length // idx.1 < r }) :
    ppacInformativeMatrix G m W i r (Sum.inr idx) =
      ppacCoeffVec G m W (ppacInformativeSeq G m W i)[idx.1].1.1
        (ppacInformativeSeq G m W i)[idx.1].2 := by rfl

/-- Column-$j$-deleted informative submatrix $\mathfrak{R}_{i,-j}^r$ obtained by removing column
$\mathrm{inl}\,j$ (corresponding to $u_j$) from $\mathfrak{R}_i^r$. -/
noncomputable def ppacInformativeSubmatrix (i j : V) (r : ℕ) :
    Matrix (PPACInformativeRowIdx G m W i r) { s : PPACSourceIdx G m // s ≠ Sum.inl j } ℝ :=
  (ppacInformativeMatrix G m W i r).submatrix id Subtype.val

/-- Explicit `Matrix.submatrix` formula for `ppacInformativeSubmatrix`. -/
theorem ppacInformativeSubmatrix_def (i j : V) (r : ℕ) :
    ppacInformativeSubmatrix G m W i j r =
      (ppacInformativeMatrix G m W i r).submatrix id Subtype.val := by rfl

@[simp, grind =] theorem ppacInformativeSubmatrix_apply (i j : V) (r : ℕ)
    (row : PPACInformativeRowIdx G m W i r) (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) :
    ppacInformativeSubmatrix G m W i j r row s =
      ppacInformativeMatrix G m W i r row s.1 := by rfl

/-- Matrix-vector decomposition $\mathfrak{D}_i^r = \mathfrak{R}_i^r \mathbf{g}$ of the accumulated
informative data at node $i$. -/
theorem ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix {m : V → V}
    (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (r : ℕ) :
    ppacInformativeObsVec G m W u η i r =
      ppacInformativeMatrix G m W i r *ᵥ ppacSourceVec G m u η := by
  ext row; rcases row with row | idx
  · rw [ppacInformativeObsVec_inl, ppacPrepVec_eq_mulVec_ppacPrepMatrix G m u η i]; rfl
  · rw [ppacInformativeObsVec_inr, ppacState_eq_dotProduct_ppacCoeffVec G hm W u η _ _]; rfl

/-- Column-split decomposition $\mathfrak{D}_i^r = u_j \mathbf{a} + \mathfrak{R}_{i,-j}^r
\mathbf{g}_{-j}$ separating private value $u_j$ from the remaining $2|E| - 1$ sources. -/
theorem ppacInformativeObsVec_eq_smul_add_mulVec_submatrix {m : V → V}
    (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i j : V) (r : ℕ) :
    ppacInformativeObsVec G m W u η i r =
      u j • (fun row ↦ ppacInformativeMatrix G m W i r row (Sum.inl j)) +
        ppacInformativeSubmatrix G m W i j r *ᵥ
          fun s : { s : PPACSourceIdx G m // s ≠ Sum.inl j } ↦ ppacSourceVec G m u η s.1 := by
  rw [ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm W u η i r]; ext row
  rw [Matrix.mulVec_apply_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_apply_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inl j)),
    mul_comm (u j), ppacSourceVec_inl]
  congr 1
  exact Finset.sum_bij (fun s hs ↦ ⟨s, Finset.ne_of_mem_erase hs⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩) fun _ _ ↦ rfl

private noncomputable def informativeRowToBasisIdx (r : ℕ) :
    PPACInformativeRowIdx G m W i r → basisPursuitIdxSet (ppacRowStream G m W i)
  | Sum.inl row =>
    ⟨(Fintype.equivFin (PPACPrepRowIdx G m i) row).1,
      mem_basisPursuitIdxSet_ppacRowStream_of_lt G m W i
        (Fintype.equivFin (PPACPrepRowIdx G m i) row).2⟩
  | Sum.inr idx =>
    ⟨ppacStreamEncode G m i (ppacInformativeSeq G m W i)[idx.1],
      (mem_ppacInformativeSeq_iff_encode_mem G m W i).mp (List.getElem_mem _)⟩

private lemma informativeRowToBasisIdx_injective (r : ℕ) :
    Function.Injective (informativeRowToBasisIdx G m W i r) := by
  intro r₁ r₂ heq; have hval := congrArg Subtype.val heq
  rcases r₁ with row₁ | idx₁ <;> rcases r₂ with row₂ | idx₂
  · dsimp only [informativeRowToBasisIdx] at hval
    exact congrArg Sum.inl ((Fintype.equivFin (PPACPrepRowIdx G m i)).injective (Fin.ext hval))
  · exfalso; dsimp only [informativeRowToBasisIdx] at hval
    have := (Fintype.equivFin (PPACPrepRowIdx G m i) row₁).2
    have := le_ppacStreamEncode G m i (ppacInformativeSeq G m W i)[idx₂.1]; omega
  · exfalso; dsimp only [informativeRowToBasisIdx] at hval
    have := (Fintype.equivFin (PPACPrepRowIdx G m i) row₂).2
    have := le_ppacStreamEncode G m i (ppacInformativeSeq G m W i)[idx₁.1]; omega
  · dsimp only [informativeRowToBasisIdx] at hval
    have hd_pos := Fintype.card_pos_iff.mpr ⟨(ppacInformativeSeq G m W i)[idx₁.1].1⟩
    have hp_eq : (ppacInformativeSeq G m W i)[idx₁.1] = (ppacInformativeSeq G m W i)[idx₂.1] := by
      rw [← ppacStreamDecode_encode G m i hd_pos (ppacInformativeSeq G m W i)[idx₁.1], hval,
        ppacStreamDecode_encode G m i hd_pos]
    exact congrArg Sum.inr (Subtype.ext (Fin.ext
      ((List.Nodup.getElem_inj_iff (nodup_ppacInformativeSeq G m W i)).mp hp_eq)))

/-- All rows of the informative observation matrix $\mathfrak{R}_i^r$ are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_ppacInformativeMatrix_rows (r : ℕ) :
    LinearIndependent ℝ (ppacInformativeMatrix G m W i r) := by
  have hcomp : ppacInformativeMatrix G m W i r =
      (fun s : basisPursuitIdxSet (ppacRowStream G m W i) ↦
        ppacRowStream G m W i s.1) ∘ informativeRowToBasisIdx G m W i r := by
    ext row col; rcases row with row | idx
    · dsimp only [Function.comp_apply, informativeRowToBasisIdx]
      rw [ppacInformativeMatrix_inl, ppacRowStream_of_lt G m W i
        (Fintype.equivFin (PPACPrepRowIdx G m i) row).2]; simp
    · dsimp only [Function.comp_apply, informativeRowToBasisIdx]
      rw [ppacInformativeMatrix_inr, ppacRowStream_encode G m W i
        (Fintype.card_pos_iff.mpr ⟨(ppacInformativeSeq G m W i)[idx.1].1⟩)]
  rw [hcomp]
  exact (linearIndependent_basisPursuitIdxSet (ppacRowStream G m W i)).comp _
    (informativeRowToBasisIdx_injective G m W i r)

/-- The informative observation matrix $\mathfrak{R}_i^r$ has full row rank equal to
$|\mathrm{PPACInformativeRowIdx}|$. -/
theorem rank_ppacInformativeMatrix (r : ℕ) :
    (ppacInformativeMatrix G m W i r).rank = Fintype.card (PPACInformativeRowIdx G m W i r) :=
  (linearIndependent_ppacInformativeMatrix_rows G m W i r).rank_matrix

/-- Removing column $j$ cannot increase the rank of $\mathfrak{R}_i^r$. -/
theorem rank_ppacInformativeSubmatrix_le (j : V) (r : ℕ) :
    (ppacInformativeSubmatrix G m W i j r).rank ≤ (ppacInformativeMatrix G m W i r).rank :=
  Matrix.rank_submatrix_le _ id Subtype.val

private lemma span_col_ppacInformativeMatrix_eq_sup (j : V) (r : ℕ) :
    Submodule.span ℝ (Set.range (ppacInformativeMatrix G m W i r).col) =
      (ℝ ∙ (ppacInformativeMatrix G m W i r).col (Sum.inl j)) ⊔
        Submodule.span ℝ (Set.range (ppacInformativeSubmatrix G m W i j r).col) := by
  rw [← Submodule.span_insert]; congr 1; ext v; simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    by_cases hs : s = Sum.inl j
    · exact Or.inl (hs ▸ rfl)
    · exact Or.inr ⟨⟨s, hs⟩, by ext; rfl⟩
  · rintro (rfl | ⟨s, rfl⟩)
    · exact ⟨Sum.inl j, rfl⟩
    · exact ⟨s.1, by ext; rfl⟩

/-- Rank preservation $\mathrm{rank}(\mathfrak{R}_{i,-j}^r) = \mathrm{rank}(\mathfrak{R}_i^r)$
holds if and only if column $\mathrm{inl}\,j$ of $\mathfrak{R}_i^r$ lies in the linear span of the
columns of $\mathfrak{R}_{i,-j}^r$. -/
theorem rank_ppacInformativeSubmatrix_eq_iff_col_mem_span (j : V) (r : ℕ) :
    (ppacInformativeSubmatrix G m W i j r).rank = (ppacInformativeMatrix G m W i r).rank ↔
      (ppacInformativeMatrix G m W i r).col (Sum.inl j) ∈
        Submodule.span ℝ (Set.range (ppacInformativeSubmatrix G m W i j r).col) := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span ℝ (Set.range (ppacInformativeSubmatrix G m W i j r).col) ≤
      Submodule.span ℝ (Set.range (ppacInformativeMatrix G m W i r).col) := by
    rw [span_col_ppacInformativeMatrix_eq_sup G m W i j r]; exact le_sup_right
  refine ⟨fun hfin ↦ ?_, fun hmem ↦ ?_⟩
  · rw [Submodule.eq_of_le_of_finrank_eq hle hfin]; exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
  · have heq : Submodule.span ℝ (Set.range (ppacInformativeMatrix G m W i r).col) =
        Submodule.span ℝ (Set.range (ppacInformativeSubmatrix G m W i j r).col) := by
      rw [span_col_ppacInformativeMatrix_eq_sup G m W i j r, sup_eq_right,
        Submodule.span_singleton_le_iff_mem]; exact hmem
    rw [heq]

/-- **Rank dichotomy on $\mathfrak{R}_{i,-j}^r$**: removing column $\mathrm{inl}\,j$ from
$\mathfrak{R}_i^r$ either preserves the rank or drops the rank by exactly $1$. -/
theorem rank_ppacInformativeSubmatrix_eq_or_add_one (j : V) (r : ℕ) :
    (ppacInformativeSubmatrix G m W i j r).rank = (ppacInformativeMatrix G m W i r).rank ∨
      (ppacInformativeSubmatrix G m W i j r).rank + 1 =
        (ppacInformativeMatrix G m W i r).rank := by
  by_cases hv : (ppacInformativeMatrix G m W i r).col (Sum.inl j) ∈
      Submodule.span ℝ (Set.range (ppacInformativeSubmatrix G m W i j r).col)
  · exact Or.inl ((rank_ppacInformativeSubmatrix_eq_iff_col_mem_span G m W i j r).mpr hv)
  · right
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      span_col_ppacInformativeMatrix_eq_sup G m W i j r, sup_comm,
      Submodule.finrank_sup_span_singleton hv]

end InformativeSequence

end Papers.arxiv_2202_09398
