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

public import PaperLib.LinearAlgebra.Matrix.PowerRootLimit
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2202_09398.InformativeSequence

/-!
# Informative Horizon Bounds and Spanning Reduction of Privacy Leakage

This module formalizes the finite- and infinite-horizon row-span reductions of mutual-information
privacy leakage in the Provably Private Averaging Consensus (PPAC) protocol, together with the
minimal-polynomial upper bound and graph-eccentricity lower bound on the last informative
timestamp $t_k$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.informativeToObsRow`,
  `Papers.arxiv_2202_09398.ppacObsVec_comp_informativeToObsRow`,
  `Papers.arxiv_2202_09398.ppacObsMatrix_comp_informativeToObsRow`,
  `Papers.arxiv_2202_09398.span_range_ppacObsMatrix_eq`,
  `Papers.arxiv_2202_09398.span_range_ppacObsInfRow_eq`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakageInf_eq_ppacPrivacyLeakage_of_ge`: row-span
  equivalence between full observed histories and accumulated informative histories, and
  stabilization of privacy leakage $\pi_i^{(j)}(t) = \pi_i^{(j)}(\infty)$ for all $t \ge t_k$.
* `Papers.arxiv_2202_09398.ppacCoeffVec_mem_span_range_natDegree_minpoly`,
  `Papers.arxiv_2202_09398.snd_add_one_le_natDegree_minpoly_of_mem_ppacInformativeSeq`,
  `Papers.arxiv_2202_09398.ppacLastInformativeTime_le_natDegree_minpoly_sub_one`:
  minimal-polynomial degree upper bound $t_k \le \deg(\mu_W) - 1 \le |V| - 1$.
* `Papers.arxiv_2202_09398.eccent_ne_top_of_connected`,
  `Papers.arxiv_2202_09398.radius_ne_top_of_connected`,
  `Papers.arxiv_2202_09398.ppacFirstHeardTime`,
  `Papers.arxiv_2202_09398.ppacAlpha_eq_zero_of_lt_dist`,
  `Papers.arxiv_2202_09398.ppacAlpha_dist_pos`,
  `Papers.arxiv_2202_09398.ppacFirstHeardTime_set_nonempty`,
  `Papers.arxiv_2202_09398.ppacFirstHeardTime_eq_dist`,
  `Papers.arxiv_2202_09398.eccent_sub_two_le_ppacLastInformativeTime`: exact first-heard time
  $\tau_j^{(i)} = d_G(i, m_j)$ and graph-radius/eccentricity lower bound
  $r(G) - 2 \le \mathrm{ecc}_G(i) - 2 \le t_k$.

## Source correspondence

*  in `arxiv.tex` and
  `appendix.tex`: `span_range_ppacObsMatrix_eq`,
  `span_range_ppacObsInfRow_eq`, `ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs`,
  `ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs`,
  `ppacPrivacyLeakageInf_eq_ppacPrivacyLeakage_of_ge`.
*  in `arxiv.tex` and
  `appendix.tex`:
  `ppacCoeffVec_mem_span_range_natDegree_minpoly`,
  `snd_add_one_le_natDegree_minpoly_of_mem_ppacInformativeSeq`,
  `ppacLastInformativeTime_le_natDegree_minpoly_sub_one`.
*  in `arxiv.tex` and
  `appendix.tex`: `ppacFirstHeardTime`,
  `ppacFirstHeardTime_eq_dist`, `eccent_sub_two_le_ppacLastInformativeTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix

/-! ### 1. Spanning Reduction of Privacy Leakage -/

section SpanningReduction
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (m : V → V) (W : Matrix V V ℝ) (i : V)

/-- Row-index embedding sending each row of node $i$'s accumulated informative observation at
count $q(t)$ into the corresponding row of the finite-horizon observation up to time $t$. -/
noncomputable def informativeToObsRow (t : ℕ) :
    PPACInformativeRowIdx G m W i (ppacInformativeCount G m W i t) → PPACObsRowIdx G m i t
  | Sum.inl row => Sum.inl row
  | Sum.inr idx =>
    let p := (ppacInformativeSeq G m W i)[idx.1]
    Sum.inr (p.1, ⟨p.2, Nat.lt_succ_of_le
      ((getElem_snd_le_iff_lt_ppacInformativeCount G m W i t idx.1).mpr idx.2)⟩)

/-- Definitional unfolding of `informativeToObsRow`. -/
theorem informativeToObsRow_def (t : ℕ)
    (row : PPACInformativeRowIdx G m W i (ppacInformativeCount G m W i t)) :
    informativeToObsRow G m W i t row =
      match row with
      | Sum.inl r => Sum.inl r
      | Sum.inr idx =>
        let p := (ppacInformativeSeq G m W i)[idx.1]
        Sum.inr (p.1, ⟨p.2, Nat.lt_succ_of_le
          ((getElem_snd_le_iff_lt_ppacInformativeCount G m W i t idx.1).mpr idx.2)⟩) := by
  cases row <;> rfl

/-- Restricting the finite-horizon observation vector $\mathfrak{D}_i(t)$ along
`informativeToObsRow` recovers the informative observation vector $\mathfrak{D}_i^{q(t)}$. -/
theorem ppacObsVec_comp_informativeToObsRow (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (t : ℕ)
    (row : PPACInformativeRowIdx G m W i (ppacInformativeCount G m W i t)) :
    ppacObsVec G m W u η i t (informativeToObsRow G m W i t row) =
      ppacInformativeObsVec G m W u η i (ppacInformativeCount G m W i t) row := by
  rcases row with row | idx <;> simp [informativeToObsRow]

/-- Restricting the finite-horizon observation matrix $\mathfrak{R}_i(t)$ along
`informativeToObsRow` recovers the informative observation matrix $\mathfrak{R}_i^{q(t)}$. -/
theorem ppacObsMatrix_comp_informativeToObsRow (t : ℕ)
    (row : PPACInformativeRowIdx G m W i (ppacInformativeCount G m W i t)) :
    ppacObsMatrix G m W i t (informativeToObsRow G m W i t row) =
      ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t) row := by
  rcases row with row | idx <;> simp [informativeToObsRow]

/-- At every finite horizon $t$, the rows of $\mathfrak{R}_i(t)$ and the rows of
$\mathfrak{R}_i^{q(t)}$ span the exact same subspace of $\mathbb{R}^{2|E|}$. -/
theorem span_range_ppacObsMatrix_eq (t : ℕ) :
    Submodule.span ℝ (Set.range (ppacObsMatrix G m W i t)) =
      Submodule.span ℝ
        (Set.range (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨row | ⟨ℓ, τ⟩, rfl⟩
    · rw [ppacObsMatrix_inl]
      exact Submodule.subset_span ⟨Sum.inl row, ppacInformativeMatrix_inl G m W i _ row⟩
    · rw [ppacObsMatrix_inr]
      have hd_pos : 0 < Fintype.card { q : V // G.Adj i q } := Fintype.card_pos_iff.mpr ⟨ℓ⟩
      let s := ppacStreamEncode G m i (ℓ, τ.1)
      rw [← ppacRowStream_encode G m W i hd_pos (ℓ, τ.1)]
      refine Submodule.span_mono ?_ (mem_span_basisPursuit_of_le _ s)
      rintro _ ⟨u, ⟨hu_idx, hu_le⟩, rfl⟩
      rcases lt_or_ge u (Fintype.card (PPACPrepRowIdx G m i)) with hu_lt | hu_ge
      · rw [ppacRowStream_of_lt G m W i hu_lt]
        exact ⟨Sum.inl ((Fintype.equivFin (PPACPrepRowIdx G m i)).symm ⟨u, hu_lt⟩),
          ppacInformativeMatrix_inl G m W i _ _⟩
      · have hp_mem : ppacStreamDecode G m i hd_pos u ∈ ppacInformativeSeq G m W i := by
          rw [ppacInformativeSeq_eq_map_of_pos G m W i hd_pos]
          exact List.mem_map_of_mem
            ((mem_ppacInformativeStreamList_iff G m W i).mpr ⟨hu_idx, hu_ge⟩)
        obtain ⟨idx, hidx_lt, hp_get⟩ := List.mem_iff_getElem.mp hp_mem
        have hp_snd_le : (ppacStreamDecode G m i hd_pos u).2 ≤ t := by
          have h1 : u - Fintype.card (PPACPrepRowIdx G m i) ≤
              Fintype.card { q : V // G.Adj i q } * τ.1 +
                (Fintype.equivFin { q : V // G.Adj i q } ℓ).1 := by
            dsimp only [s] at hu_le
            rw [ppacStreamEncode_def] at hu_le
            dsimp only at hu_le
            omega
          have h2 : (u - Fintype.card (PPACPrepRowIdx G m i)) /
              Fintype.card { q : V // G.Adj i q } ≤ τ.1 := by
            have := (Fintype.equivFin { q : V // G.Adj i q } ℓ).2
            rw [Nat.div_le_iff_le_mul_add_pred hd_pos]; omega
          rw [ppacStreamDecode_def]
          exact h2.trans (Nat.lt_succ_iff.mp τ.2)
        have hidx_q := (getElem_snd_le_iff_lt_ppacInformativeCount G m W i t ⟨idx, hidx_lt⟩).mp
          (hp_get.symm ▸ hp_snd_le)
        refine ⟨Sum.inr ⟨⟨idx, hidx_lt⟩, hidx_q⟩, ?_⟩
        rw [ppacInformativeMatrix_inr]; simp only [Fin.getElem_fin, hp_get]
        rw [ppacStreamDecode_def]
        exact (ppacRowStream_of_ge_of_pos G m W i hu_ge hd_pos).symm
  · rintro _ ⟨row, rfl⟩
    exact ⟨informativeToObsRow G m W i t row, ppacObsMatrix_comp_informativeToObsRow G m W i t row⟩

/-- The infinite-horizon row family $\mathfrak{R}_i(\infty)$ and the full informative matrix
$\mathfrak{R}_i^k$ ($k = |\mathrm{ppacInformativeSeq}|$) span the exact same subspace of
$\mathbb{R}^{2|E|}$. -/
theorem span_range_ppacObsInfRow_eq :
    Submodule.span ℝ (Set.range (ppacObsInfRow G m W i)) =
      Submodule.span ℝ
        (Set.range (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length)) := by
  have hbp_eq : basisPursuit (ppacRowStream G m W i) =
      Set.range (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length) := by
    rw [basisPursuit_ppacRowStream_eq G m W i]; ext v
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro (⟨row, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨Sum.inl row, ppacInformativeMatrix_inl G m W i _ row⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨Sum.inr ⟨⟨idx, hidx⟩, hidx⟩, ppacInformativeMatrix_inr G m W i _ _⟩
    · rintro ⟨row | idx, rfl⟩
      · rw [ppacInformativeMatrix_inl]; exact Or.inl ⟨row, rfl⟩
      · rw [ppacInformativeMatrix_inr]
        exact Or.inr ⟨(ppacInformativeSeq G m W i)[idx.1], List.getElem_mem _, rfl⟩
  rw [← hbp_eq]; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨row | p, rfl⟩
    · rw [ppacObsInfRow_inl]
      have hs_eq : ppacRowStream G m W i (Fintype.equivFin (PPACPrepRowIdx G m i) row).1 =
          ppacPrepMatrix G m i row := by
        rw [ppacRowStream_of_lt G m W i (Fintype.equivFin (PPACPrepRowIdx G m i) row).2]; simp
      rw [← hs_eq]; exact mem_span_basisPursuit _ _
    · rw [ppacObsInfRow_inr, ← ppacRowStream_encode G m W i (Fintype.card_pos_iff.mpr ⟨p.1⟩) p]
      exact mem_span_basisPursuit _ _
  · intro _ hv
    obtain ⟨s, hs_idx, rfl⟩ := mem_basisPursuit_iff.mp hv
    rcases lt_or_ge s (Fintype.card (PPACPrepRowIdx G m i)) with hs_lt | hs_ge
    · rw [ppacRowStream_of_lt G m W i hs_lt]
      exact ⟨Sum.inl ((Fintype.equivFin (PPACPrepRowIdx G m i)).symm ⟨s, hs_lt⟩),
        ppacObsInfRow_inl G m W i _⟩
    · rcases Nat.eq_zero_or_pos (Fintype.card { q : V // G.Adj i q }) with hd0 | hd_pos
      · exact False.elim (not_mem_basisPursuitIdxSet_ppacRowStream_of_card_eq_zero G m W i
          hd0 hs_ge hs_idx)
      · rw [← ppacStreamEncode_decode G m i hd_pos hs_ge,
          ppacRowStream_encode G m W i hd_pos (ppacStreamDecode G m i hd_pos s)]
        exact ⟨Sum.inr (ppacStreamDecode G m i hd_pos s), ppacObsInfRow_inr G m W i _⟩

/-- Finite-horizon spanning reduction of privacy leakage: under a neighbor choice $m$ and the PPAC
randomness model, $\mathcal{I}(\mathfrak{D}_i(t); u_j) = \mathcal{I}(\mathfrak{D}_i^{q(t)}; u_j)$.
-/
theorem ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) (t : ℕ) :
    ppacPrivacyLeakage G m W u η P i j t =
      InformationTheory.mutualInfoRV
        (ppacInformativeObsRV G m W u η i (ppacInformativeCount G m W i t))
        (fun ω ↦ u ω j) P := by
  have : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hobs : ppacObsRV G m W u η i t =
      fun ω row ↦ ppacObsMatrix G m W i t row ⬝ᵥ ppacSourceRV G m u η ω := by
    funext ω row
    rw [ppacObsRV_apply, ppacObsVec_eq_mulVec_ppacObsMatrix G hm W (u ω) (η ω) i t,
      ← ppacSourceRV_def]; rfl
  have hinf : ppacInformativeObsRV G m W u η i (ppacInformativeCount G m W i t) =
      fun ω row ↦ ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t) row ⬝ᵥ
        ppacSourceRV G m u η ω := by
    funext ω row
    rw [ppacInformativeObsRV_apply,
      ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm W (u ω) (η ω) i _,
      ← ppacSourceRV_def]; rfl
  rw [ppacPrivacyLeakage_def, hobs, hinf]
  exact mutualInfoRV_pi_dotProduct_eq_of_span_eq hRand.aemeasurable_sourceRV
    (hRand.aemeasurable_u j) (span_range_ppacObsMatrix_eq G m W i t)

/-- Infinite-horizon spanning reduction of privacy leakage: under a neighbor choice $m$ and the
PPAC randomness model, $\mathcal{I}(\mathfrak{D}_i(\infty); u_j) =
\mathcal{I}(\mathfrak{D}_i^k; u_j)$ where $k = |\mathrm{ppacInformativeSeq}|$. -/
theorem ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) :
    ppacPrivacyLeakageInf G m W u η P i j =
      InformationTheory.mutualInfoRV
        (ppacInformativeObsRV G m W u η i (ppacInformativeSeq G m W i).length)
        (fun ω ↦ u ω j) P := by
  have : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hobs : ppacObsInfRV G m W u η i =
      fun ω row ↦ ppacObsInfRow G m W i row ⬝ᵥ ppacSourceRV G m u η ω := by
    funext ω row
    rw [ppacObsInfRV_apply, ppacObsInfVec_apply_eq_dotProduct G hm W (u ω) (η ω) i row,
      ppacSourceRV_def]
  have hinf : ppacInformativeObsRV G m W u η i (ppacInformativeSeq G m W i).length =
      fun ω row ↦ ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length row ⬝ᵥ
        ppacSourceRV G m u η ω := by
    funext ω row
    rw [ppacInformativeObsRV_apply,
      ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm W (u ω) (η ω) i _,
      ← ppacSourceRV_def]; rfl
  rw [ppacPrivacyLeakageInf_def, hobs, hinf]
  exact mutualInfoRV_pi_dotProduct_eq_of_span_eq hRand.aemeasurable_sourceRV
    (hRand.aemeasurable_u j) (span_range_ppacObsInfRow_eq G m W i)

/-- Every consensus iteration after $t_k$ (`ppacLastInformativeTime`) is redundant: for all
$t \ge t_k$, $\pi_i^{(j)}(\infty) = \pi_i^{(j)}(t)$. -/
theorem ppacPrivacyLeakageInf_eq_ppacPrivacyLeakage_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ)
    (i j : V) {t : ℕ} (ht : ppacLastInformativeTime G m W i ≤ t) :
    ppacPrivacyLeakageInf G m W u η P i j = ppacPrivacyLeakage G m W u η P i j t := by
  rw [ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs G hm hRand W i j,
    ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs G hm hRand W i j t,
    ppacInformativeCount_eq_length_of_ge G m W i ht]

end SpanningReduction

/-! ### 2. Minimal-Polynomial Upper Bound on Last Informative Time -/

section MinpolyBound
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : V → V)
  (W : Matrix V V ℝ)

/-- Every coefficient vector $\mathbf{p}_\ell(t)$ lies in the $\mathbb{R}$-linear span of
$\{\mathbf{p}_\ell(s) : s < \deg(\mu_W)\}$. -/
theorem ppacCoeffVec_mem_span_range_natDegree_minpoly (ℓ : V) (t : ℕ) :
    ppacCoeffVec G m W ℓ t ∈ Submodule.span ℝ
      ((fun s : ℕ ↦ ppacCoeffVec G m W ℓ s) '' ↑(Finset.range (minpoly ℝ W).natDegree)) := by
  let L : Matrix V V ℝ →ₗ[ℝ] (PPACSourceIdx G m → ℝ) :=
    { toFun := fun M ↦ Sum.elim (fun j ↦ M ℓ (m j)) (fun p ↦ M ℓ p.1.2 - M ℓ (m p.1.1))
      map_add' := fun M₁ M₂ ↦ by ext s; rcases s with j | p <;> simp [sub_add_sub_comm]
      map_smul' := fun c M ↦ by ext s; rcases s with j | p <;> simp [mul_sub] }
  have hL : ∀ s : ℕ, L (W ^ s) = ppacCoeffVec G m W ℓ s := fun s ↦ by
    ext idx; rcases idx with j | p
    · rw [ppacCoeffVec_inl, ppacAlpha_def]; rfl
    · rw [ppacCoeffVec_inr, ppacBeta_def]; rfl
  have hmem := Submodule.apply_mem_span_image_of_mem_span L
    (Matrix.pow_mem_span_range_natDegree_minpoly W t)
  rw [← Set.image_comp] at hmem; simpa [Function.comp_def, hL] using hmem

variable [DecidableRel G.Adj]

/-- Every pair $(j_r, t_r)$ in `ppacInformativeSeq` satisfies $t_r + 1 \le \deg(\mu_W) \le |V|$. -/
theorem snd_add_one_le_natDegree_minpoly_of_mem_ppacInformativeSeq (i : V)
    {p : { ℓ : V // G.Adj i ℓ } × ℕ} (hp : p ∈ ppacInformativeSeq G m W i) :
    p.2 + 1 ≤ (minpoly ℝ W).natDegree ∧ (minpoly ℝ W).natDegree ≤ Fintype.card V := by
  refine ⟨?_, Matrix.natDegree_minpoly_le_card W⟩
  by_contra hnot
  have hge_deg : (minpoly ℝ W).natDegree ≤ p.2 := by omega
  have hd_pos : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } := Fintype.card_pos_iff.mpr ⟨p.1⟩
  refine mem_basisPursuitIdxSet_iff_notMem_span.mp
    ((mem_ppacInformativeSeq_iff_encode_mem G m W i).mp hp) ?_
  rw [ppacRowStream_encode G m W i hd_pos p]
  refine Submodule.span_le.mpr ?_ (ppacCoeffVec_mem_span_range_natDegree_minpoly G m W p.1.1 p.2)
  rintro _ ⟨τ, hτ_mem, rfl⟩; dsimp only
  have hτ_lt : τ < p.2 := (Finset.mem_range.mp hτ_mem).trans_le hge_deg
  let s' := ppacStreamEncode G m i (p.1, τ)
  have hs'_lt : s' < ppacStreamEncode G m i p := by
    dsimp only [s']
    rw [ppacStreamEncode_def, ppacStreamEncode_def]
    have := Nat.mul_le_mul_left (Fintype.card { ℓ : V // G.Adj i ℓ }) hτ_lt
    have := (Fintype.equivFin { ℓ : V // G.Adj i ℓ } p.1).2; nlinarith
  rw [← ppacRowStream_encode G m W i hd_pos (p.1, τ)]
  refine Submodule.span_mono (Set.image_mono fun u hu ↦ ?_)
    (mem_span_basisPursuit_of_le (ppacRowStream G m W i) s')
  exact mem_basisPursuitPrefix_iff_mem_idxSet_and_lt.mpr ⟨hu.1, hu.2.trans_lt hs'_lt⟩

/-- Minimal-polynomial degree bound on the last informative time $t_k$:
$1 \le \deg(\mu_W)$, $t_k \le \deg(\mu_W) - 1$, and $\deg(\mu_W) - 1 \le |V| - 1$. -/
theorem ppacLastInformativeTime_le_natDegree_minpoly_sub_one (i : V) :
    1 ≤ (minpoly ℝ W).natDegree ∧ ppacLastInformativeTime G m W i ≤ (minpoly ℝ W).natDegree - 1 ∧
      (minpoly ℝ W).natDegree - 1 ≤ Fintype.card V - 1 := by
  have : Nonempty V := ⟨i⟩
  have hdeg_pos : 1 ≤ (minpoly ℝ W).natDegree := Matrix.one_le_natDegree_minpoly W
  have hdeg_le : (minpoly ℝ W).natDegree ≤ Fintype.card V := Matrix.natDegree_minpoly_le_card W
  refine ⟨hdeg_pos, ?_, by omega⟩
  by_cases hne : ppacInformativeSeq G m W i = []
  · simp [ppacLastInformativeTime_def, hne]
  · have hlt := (snd_add_one_le_natDegree_minpoly_of_mem_ppacInformativeSeq G m W i
      (List.getLast_mem hne)).1
    have hlast : ppacLastInformativeTime G m W i =
        ((ppacInformativeSeq G m W i).getLast hne).2 := by
      rw [ppacLastInformativeTime_def, List.getLast?_eq_some_getLast hne]; rfl
    omega

end MinpolyBound

/-! ### 3. First-Heard Time and Eccentricity Lower Bound -/

section FiniteGraphMetric
variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Every vertex in a finite connected graph has finite eccentricity. -/
theorem eccent_ne_top_of_connected (hconn : G.Connected) (i : V) : G.eccent i ≠ ⊤ := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite i
  exact hv ▸ SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn i v)

/-- Every finite connected graph has finite radius. -/
theorem radius_ne_top_of_connected (hconn : G.Connected) : G.radius ≠ ⊤ := by
  have : Nonempty V := hconn.nonempty; exact G.radius_ne_top_iff.mpr hconn

end FiniteGraphMetric

section PrepZeroCol
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : V → V}

private lemma ppacPrepMatrix_inl_col_eq_zero_of_ne_of_not_adj {i j₀ : V} (hne : j₀ ≠ i)
    (hnadj : ¬ G.Adj j₀ i) (row : PPACPrepRowIdx G m i) :
    ppacPrepMatrix G m i row (Sum.inl j₀) = 0 := by
  rcases row with (⟨⟩ | ℓ) | ℓ
  · rw [ppacPrepMatrix_inl, ppacDeltaMatrix_def]; simp [hne]
  · rw [ppacPrepMatrix_inl, ppacDeltaMatrix_def]; simp
  · rw [ppacPrepMatrix_inr, ppacLambdaMatrix_def]
    have hne_ℓ : j₀ ≠ ℓ.1 := fun h ↦ hnadj (h ▸ ℓ.2)
    by_cases hm_eq : i = m ℓ.1 <;> simp [hm_eq, hne_ℓ]

end PrepZeroCol

section DistanceBounds
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : V → V)
  (W : Matrix V V ℝ)

/-- **First-heard time** $\tau_j^{(i)} = \inf\{t \in \mathbb{N} : \alpha_j^i(t) \ne 0\}$ at which
node $j$'s private value $u_j$ first enters $v_i(t)$ with a nonzero coefficient. -/
noncomputable def ppacFirstHeardTime (i j : V) : ℕ := sInf { t : ℕ | ppacAlpha G m W i t j ≠ 0 }

/-- Definitional unfolding of `ppacFirstHeardTime`. -/
theorem ppacFirstHeardTime_def (i j : V) :
    ppacFirstHeardTime G m W i j = sInf { t : ℕ | ppacAlpha G m W i t j ≠ 0 } := by rfl

section ConnectedWalkBounds
variable {G m W} [DecidableRel G.Adj]

/-- On a connected graph with $W \sim A_G$, $\alpha_j^i(t) = 0$ for all $t < d_G(i, m_j)$. -/
theorem ppacAlpha_eq_zero_of_lt_dist (hconn : G.Connected)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) {i j : V} {t : ℕ}
    (ht : t < G.dist i (m j)) : ppacAlpha G m W i t j = 0 := by
  rw [ppacAlpha_def]; exact pow_apply_eq_zero_of_lt_dist G hW_supp (hconn i (m j)) ht

/-- On a connected graph with $W \ge 0$ and $W \sim A_G$, $\alpha_j^i(d_G(i, m_j)) > 0$. -/
theorem ppacAlpha_dist_pos (hconn : G.Connected) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) (i j : V) :
    0 < ppacAlpha G m W i (G.dist i (m j)) j := by
  rw [ppacAlpha_def]
  exact pow_dist_apply_pos_of_reachable G hW_nonneg hW_supp (hconn i (m j))

/-- On a connected graph with $W \ge 0$ and $W \sim A_G$, the set of times $t$ with
$\alpha_j^i(t) \ne 0$ is nonempty. -/
theorem ppacFirstHeardTime_set_nonempty (hconn : G.Connected) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) (i j : V) :
    { t : ℕ | ppacAlpha G m W i t j ≠ 0 }.Nonempty :=
  ⟨G.dist i (m j), (ppacAlpha_dist_pos hconn hW_nonneg hW_supp i j).ne'⟩

/-- Exact first-heard time: on a connected graph with $W \ge 0$ and $W \sim A_G$,
$\tau_j^{(i)} = d_G(i, m_j)$. -/
theorem ppacFirstHeardTime_eq_dist (hconn : G.Connected) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) (i j : V) :
    ppacFirstHeardTime G m W i j = G.dist i (m j) := by
  rw [ppacFirstHeardTime_def]
  refine le_antisymm (Nat.sInf_le (ppacAlpha_dist_pos hconn hW_nonneg hW_supp i j).ne')
    (le_csInf (ppacFirstHeardTime_set_nonempty hconn hW_nonneg hW_supp i j) fun t ht ↦ ?_)
  by_contra hlt; exact ht (ppacAlpha_eq_zero_of_lt_dist hconn hW_supp (lt_of_not_ge hlt))

/-- Graph-radius and eccentricity lower bound on the last informative time $t_k$: on a connected
graph with neighbor choice $m$, $W \ge 0$, and $W \sim A_G$,
$r(G) - 2 \le \mathrm{ecc}_G(i) - 2 \le t_k$ in $\mathbb{Z}$. -/
theorem eccent_sub_two_le_ppacLastInformativeTime (hconn : G.Connected)
    (hm : IsNeighborChoice G m) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) (i : V) :
    ((G.radius.toNat : ℤ) - 2) ≤ ((G.eccent i).toNat : ℤ) - 2 ∧
      ((G.eccent i).toNat : ℤ) - 2 ≤ (ppacLastInformativeTime G m W i : ℤ) := by
  have hrad_le_ecc : G.radius.toNat ≤ (G.eccent i).toNat :=
    ENat.toNat_le_toNat G.radius_le_eccent (eccent_ne_top_of_connected hconn i)
  refine ⟨by omega, ?_⟩
  rcases le_or_gt (G.eccent i).toNat 2 with hle2 | hgt2
  · omega
  · obtain ⟨j₀, hj₀_edist⟩ := G.exists_edist_eq_eccent_of_finite i
    have hj₀_dist : G.dist i j₀ = (G.eccent i).toNat := by
      rw [← hj₀_edist, ← (hconn i j₀).coe_dist_eq_edist, ENat.toNat_natCast]
    have hj₀_ne : j₀ ≠ i := by rintro rfl; simp [SimpleGraph.dist_self] at hj₀_dist; omega
    have hnadj_j₀ : ¬ G.Adj j₀ i := fun hadj ↦ by
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm; omega
    have hd_pos : 0 < Fintype.card { ℓ : V // G.Adj i ℓ } :=
      Fintype.card_pos_iff.mpr ⟨⟨m i, hm.adj i⟩⟩
    let A : Set ℕ := { s : ℕ | ppacRowStream G m W i s (Sum.inl j₀) ≠ 0 }
    have hA_ne : A.Nonempty := by
      let p₀ : { ℓ : V // G.Adj i ℓ } × ℕ := (⟨m i, hm.adj i⟩, G.dist (m i) (m j₀))
      refine ⟨ppacStreamEncode G m i p₀, ?_⟩
      rw [Set.mem_ofPred, ppacRowStream_encode G m W i hd_pos p₀, ppacCoeffVec_inl]
      exact (ppacAlpha_dist_pos hconn hW_nonneg hW_supp (m i) j₀).ne'
    let s_star := sInf A
    have hs_mem : ppacRowStream G m W i s_star (Sum.inl j₀) ≠ 0 := Nat.sInf_mem hA_ne
    have hs_lt_zero : ∀ s' < s_star, ppacRowStream G m W i s' (Sum.inl j₀) = 0 := fun s' hs' ↦
      Decidable.byContradiction fun hne ↦ hs'.not_ge (Nat.sInf_le hne)
    have hs_ge : Fintype.card (PPACPrepRowIdx G m i) ≤ s_star := le_of_not_gt fun hlt ↦ hs_mem (by
      rw [ppacRowStream_of_lt G m W i hlt]
      exact ppacPrepMatrix_inl_col_eq_zero_of_ne_of_not_adj hj₀_ne hnadj_j₀ _)
    let p_star := ppacStreamDecode G m i hd_pos s_star
    have hp_star_mem : p_star ∈ ppacInformativeSeq G m W i := by
      rw [mem_ppacInformativeSeq_iff_encode_mem G m W i, ppacStreamEncode_decode G m i hd_pos hs_ge,
        mem_basisPursuitIdxSet_iff_notMem_span]
      intro hspan
      have hker : ppacRowStream G m W i s_star ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl j₀)) := by
        refine Submodule.span_le.mpr ?_ hspan
        rintro _ ⟨s', hs'_pref, rfl⟩; exact hs_lt_zero s' (lt_of_mem_basisPursuitPrefix hs'_pref)
      exact hs_mem hker
    have hdist_le : G.dist p_star.1.1 (m j₀) ≤ p_star.2 := by
      by_contra hgt; apply hs_mem
      rw [← ppacStreamEncode_decode G m i hd_pos hs_ge, ppacRowStream_encode G m W i hd_pos p_star,
        ppacCoeffVec_inl]
      exact ppacAlpha_eq_zero_of_lt_dist hconn hW_supp (lt_of_not_ge hgt)
    have := snd_le_ppacLastInformativeTime_of_mem G m W i hp_star_mem
    have : G.dist i j₀ ≤ G.dist i p_star.1.1 + G.dist p_star.1.1 j₀ := hconn.dist_triangle
    have : G.dist p_star.1.1 j₀ ≤ G.dist p_star.1.1 (m j₀) + G.dist (m j₀) j₀ := hconn.dist_triangle
    have : G.dist i p_star.1.1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr p_star.1.2
    have : G.dist (m j₀) j₀ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hm.adj j₀).symm
    omega

end ConnectedWalkBounds
end DistanceBounds

end Papers.arxiv_2202_09398
