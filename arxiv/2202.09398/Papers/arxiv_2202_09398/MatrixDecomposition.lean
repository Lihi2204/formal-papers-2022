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

public import Papers.arxiv_2202_09398.Defs

/-!
# Matrix-Vector Decomposition for PPAC Observed Histories

This module formalizes the linear matrix-vector representation $\mathfrak{D}_i(t) =
\mathfrak{R}_i(t) \mathbf{g}$ of each node's finite- and infinite-horizon observed histories in
the Provably Private Averaging Consensus (PPAC) protocol, together with linear independence of the
stacked preparation-phase rows $[\Delta_i ; \Lambda_i]$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.ppacAlpha`, `Papers.arxiv_2202_09398.ppacBeta`,
  `Papers.arxiv_2202_09398.ppacCoeffVec`,
  `Papers.arxiv_2202_09398.ppacState_eq_sum_alpha_add_sum_beta`,
  `Papers.arxiv_2202_09398.ppacState_eq_dotProduct_ppacCoeffVec`: consensus trajectory
  coefficients $\alpha_j^i(t) = [W^t]_{i, m_j}$ and $\beta_{k\ell}^i(t) = [W^t]_{i, \ell} -
  [W^t]_{i, m_k}$, row vector $\mathbf{p}_i(t)$, and dot-product expansion $v_i(t) =
  \mathbf{p}_i(t) \cdot \mathbf{g}$.
* `Papers.arxiv_2202_09398.ppacDeltaMatrix`, `Papers.arxiv_2202_09398.ppacLambdaMatrix`,
  `Papers.arxiv_2202_09398.ppacPrepMatrix`,
  `Papers.arxiv_2202_09398.eq_of_ppacPrepMatrix_ne_zero`,
  `Papers.arxiv_2202_09398.ppacPrepMatrix_row_ne_zero`,
  `Papers.arxiv_2202_09398.linearIndependent_ppacPrepMatrix_rows`: preparation-phase blocks
  $\Delta_i$, $\Lambda_i$, stacked preparation matrix $[\Delta_i ; \Lambda_i]$, column-disjoint
  support, and linear independence of its rows over $\mathbb{R}$.
* `Papers.arxiv_2202_09398.ppacObsMatrix`, `Papers.arxiv_2202_09398.ppacObsInfRow`,
  `Papers.arxiv_2202_09398.ppacPrepVec_eq_mulVec_ppacPrepMatrix`,
  `Papers.arxiv_2202_09398.ppacObsVec_eq_mulVec_ppacObsMatrix`,
  `Papers.arxiv_2202_09398.ppacObsInfVec_apply_eq_dotProduct`: finite- and infinite-horizon
  observation matrices $\mathfrak{R}_i(t)$, $\mathfrak{R}_i(\infty)$ and the exact linear
  representations $\mathfrak{D}_i(t) = \mathfrak{R}_i(t)\mathbf{g}$ and $\mathfrak{D}_i(\infty)_r
  = \mathfrak{R}_i(\infty)_r \cdot \mathbf{g}$.

## Source correspondence

* , `\eqref{a9}`, `\eqref{obs1}`, `\eqref{coeff}`, `\eqref{a16}`, `\eqref{vectorize}`,
  `\eqref{a23}`, `\eqref{a322}` in `arxiv.tex` and
  `appendix.tex`: `ppacAlpha`, `ppacBeta`, `ppacCoeffVec`,
  `ppacState_eq_sum_alpha_add_sum_beta`, `ppacState_eq_dotProduct_ppacCoeffVec`,
  `ppacDeltaMatrix`, `ppacLambdaMatrix`, `ppacPrepMatrix`,
  `linearIndependent_ppacPrepMatrix_rows`, `ppacObsMatrix`, `ppacObsInfRow`,
  `ppacPrepVec_eq_mulVec_ppacPrepMatrix`, `ppacObsVec_eq_mulVec_ppacObsMatrix`,
  `ppacObsInfVec_apply_eq_dotProduct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix

variable {V : Type*}

section Coeffs

variable [Fintype V] [DecidableEq V]

/-- Coefficient $\alpha_j^i(t) = [W^t]_{i, m_j}$ multiplying $u_j$ in $v_i(t)$. -/
noncomputable def ppacAlpha (_G : SimpleGraph V) (m : V → V) (W : Matrix V V ℝ) (i : V)
    (t : ℕ) (j : V) : ℝ := (W ^ t) i (m j)

variable (G : SimpleGraph V) (m : V → V)

/-- Coefficient $\beta_{k\ell}^i(t) = [W^t]_{i, \ell} - [W^t]_{i, m_k}$ multiplying
$\Gamma_{k\ell}$ in $v_i(t)$ for $(k,\ell) \in S$. -/
noncomputable def ppacBeta (W : Matrix V V ℝ) (i : V) (t : ℕ) (p : PPACNoiseIdx G m) : ℝ :=
  (W ^ t) i p.1.2 - (W ^ t) i (m p.1.1)

/-- Concatenated coefficient row vector $\mathbf{p}_i(t)$ expressing $v_i(t)$ as
$\mathbf{p}_i(t)^\top \mathbf{g}$. -/
noncomputable def ppacCoeffVec (W : Matrix V V ℝ) (i : V) (t : ℕ) : PPACSourceIdx G m → ℝ :=
  Sum.elim (ppacAlpha G m W i t) (ppacBeta G m W i t)

/-- Explicit matrix-power formula for `ppacAlpha`. -/
theorem ppacAlpha_def (W : Matrix V V ℝ) (i : V) (t : ℕ) (j : V) :
    ppacAlpha G m W i t j = (W ^ t) i (m j) := by rfl

/-- Explicit matrix-power difference formula for `ppacBeta`. -/
theorem ppacBeta_def (W : Matrix V V ℝ) (i : V) (t : ℕ) (p : PPACNoiseIdx G m) :
    ppacBeta G m W i t p = (W ^ t) i p.1.2 - (W ^ t) i (m p.1.1) := by rfl

/-- Explicit `Sum.elim` formula for `ppacCoeffVec`. -/
theorem ppacCoeffVec_def (W : Matrix V V ℝ) (i : V) (t : ℕ) :
    ppacCoeffVec G m W i t = Sum.elim (ppacAlpha G m W i t) (ppacBeta G m W i t) := by rfl

@[simp, grind =] theorem ppacCoeffVec_inl (W : Matrix V V ℝ) (i : V) (t : ℕ) (j : V) :
    ppacCoeffVec G m W i t (Sum.inl j) = ppacAlpha G m W i t j := by rfl

@[simp, grind =] theorem ppacCoeffVec_inr (W : Matrix V V ℝ) (i : V) (t : ℕ)
    (p : PPACNoiseIdx G m) : ppacCoeffVec G m W i t (Sum.inr p) = ppacBeta G m W i t p := by rfl

/-- Explicit expansion of $v_i(t)$ in terms of the private values $\{u_j\}_{j \in V}$ and
pure-noise fragments $\{\Gamma_{k\ell}\}_{(k,\ell) \in S}$. -/
theorem ppacState_eq_sum_alpha_add_sum_beta [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (t : ℕ) :
    ppacState G m W u η t i =
      (∑ j : V, ppacAlpha G m W i t j * u j) +
        ∑ p : PPACNoiseIdx G m, ppacBeta G m W i t p * η p := by
  rw [ppacState_def, Matrix.mulVec_apply_eq_sum]
  simp_rw [ppacInit_apply_eq_sum_univ G m u η, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ k : V,
      ∑ ℓ : V, (W ^ t) i ℓ * ppacFragmentMatrix G m u η k ℓ =
        ppacAlpha G m W i t k * u k +
          ∑ q : { q : V // G.Adj k q ∧ q ≠ m k },
            ((W ^ t) i q.1 - (W ^ t) i (m k)) * η ⟨(k, q.1), q.2.1, q.2.2⟩ := fun k ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset k))]
    · have hmem : m k ∈ G.neighborFinset k := (G.mem_neighborFinset k (m k)).mpr (hm.adj k)
      rw [← Finset.add_sum_erase _ _ hmem, ppacFragmentMatrix_apply_choice G m (hm.adj k)]
      have herase :
          ∑ ℓ ∈ (G.neighborFinset k).erase (m k),
              (W ^ t) i ℓ * ppacFragmentMatrix G m u η k ℓ =
            ∑ q : { q : V // G.Adj k q ∧ q ≠ m k },
              (W ^ t) i q.1 * η ⟨(k, q.1), q.2.1, q.2.2⟩ :=
        Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ, (G.mem_neighborFinset k ℓ).mp
          (Finset.mem_of_mem_erase hℓ), Finset.ne_of_mem_erase hℓ⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun q _ ↦ ⟨q.1, Finset.mem_erase.mpr ⟨q.2.2, (G.mem_neighborFinset k q.1).mpr q.2.1⟩,
            rfl⟩)
          fun ℓ hℓ ↦ by
            rw [ppacFragmentMatrix_apply_of_adj_ne G m
              ((G.mem_neighborFinset k ℓ).mp (Finset.mem_of_mem_erase hℓ))
              (Finset.ne_of_mem_erase hℓ)]
      rw [herase, mul_sub, Finset.mul_sum, sub_add_eq_add_sub, add_sub_assoc,
        ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, ppacAlpha_def]
    · intro ℓ _ hℓ
      rw [ppacFragmentMatrix_apply_of_not_adj G m
          (fun h ↦ hℓ ((G.mem_neighborFinset k ℓ).mpr h)), mul_zero]
  simp_rw [hrow, Finset.sum_add_distrib]; congr 1
  rw [← Fintype.sum_sigma']
  exact (Fintype.sum_equiv (ppacNoiseIdxSigmaEquiv G m) _ _
    fun ⟨⟨_, _⟩, _, _⟩ ↦ by rw [ppacNoiseIdxSigmaEquiv_apply]; simp [ppacBeta_def]).symm

/-- Vectorized decomposition $v_i(t) = \mathbf{p}_i(t) \cdot \mathbf{g}$. -/
theorem ppacState_eq_dotProduct_ppacCoeffVec [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (t : ℕ) :
    ppacState G m W u η t i = ppacCoeffVec G m W i t ⬝ᵥ ppacSourceVec G m u η := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp [ppacState_eq_sum_alpha_add_sum_beta G hm W u η i t]

end Coeffs

section PrepMatrices

variable [DecidableEq V] (G : SimpleGraph V) (m : V → V)

/-- Matrix $\Delta_i$ representing node $i$'s private value $u_i$ and outgoing pure-noise
fragments $\{\Gamma_{i\ell}\}_{\ell \in N_i \setminus \{m_i\}}$ in terms of $\mathbf{g}$. -/
noncomputable def ppacDeltaMatrix (i : V) :
    Matrix (PPACDeltaRowIdx G m i) (PPACSourceIdx G m) ℝ :=
  Matrix.of fun r s ↦ match r with
    | Sum.inl () => if s = Sum.inl i then 1 else 0
    | Sum.inr ℓ => if s = Sum.inr ⟨(i, ℓ.1), ℓ.2.1, ℓ.2.2⟩ then 1 else 0

/-- Matrix $\Lambda_i$ representing node $i$'s incoming fragments
$\{\Gamma_{\ell i}\}_{\ell \in N_i}$ in terms of $\mathbf{g}$. -/
noncomputable def ppacLambdaMatrix (i : V) :
    Matrix (PPACLambdaRowIdx G i) (PPACSourceIdx G m) ℝ :=
  Matrix.of fun ℓ s ↦
    if i = m ℓ.1 then match s with
      | Sum.inl j => if j = ℓ.1 then 1 else 0 | Sum.inr p => if p.1.1 = ℓ.1 then -1 else 0
    else match s with
      | Sum.inl _ => 0 | Sum.inr p => if p.1 = (ℓ.1, i) then 1 else 0

/-- Stacked preparation-phase coefficient matrix $[\Delta_i ; \Lambda_i]$. -/
noncomputable def ppacPrepMatrix (i : V) :
    Matrix (PPACPrepRowIdx G m i) (PPACSourceIdx G m) ℝ :=
  Matrix.of (Sum.elim (ppacDeltaMatrix G m i) (ppacLambdaMatrix G m i))

/-- Explicit matrix formula for `ppacDeltaMatrix`. -/
theorem ppacDeltaMatrix_def (i : V) :
    ppacDeltaMatrix G m i = Matrix.of fun r s ↦ match r with
      | Sum.inl () => if s = Sum.inl i then 1 else 0
      | Sum.inr ℓ => if s = Sum.inr ⟨(i, ℓ.1), ℓ.2.1, ℓ.2.2⟩ then 1 else 0 := by rfl

/-- Explicit matrix formula for `ppacLambdaMatrix`. -/
theorem ppacLambdaMatrix_def (i : V) :
    ppacLambdaMatrix G m i = Matrix.of fun ℓ s ↦
      if i = m ℓ.1 then match s with
        | Sum.inl j => if j = ℓ.1 then 1 else 0 | Sum.inr p => if p.1.1 = ℓ.1 then -1 else 0
      else match s with
        | Sum.inl _ => 0 | Sum.inr p => if p.1 = (ℓ.1, i) then 1 else 0 := by rfl

/-- Explicit `Sum.elim` formula for `ppacPrepMatrix`. -/
theorem ppacPrepMatrix_def (i : V) :
    ppacPrepMatrix G m i =
      Matrix.of (Sum.elim (ppacDeltaMatrix G m i) (ppacLambdaMatrix G m i)) := by rfl
@[simp, grind =] theorem ppacPrepMatrix_inl (i : V) (r : PPACDeltaRowIdx G m i) :
    ppacPrepMatrix G m i (Sum.inl r) = ppacDeltaMatrix G m i r := by rfl
@[simp, grind =] theorem ppacPrepMatrix_inr (i : V) (ℓ : PPACLambdaRowIdx G i) :
    ppacPrepMatrix G m i (Sum.inr ℓ) = ppacLambdaMatrix G m i ℓ := by rfl

private def ppacPrepWitnessCol (i : V) : PPACPrepRowIdx G m i → PPACSourceIdx G m
  | Sum.inl (Sum.inl ()) => Sum.inl i
  | Sum.inl (Sum.inr ℓ) => Sum.inr ⟨(i, ℓ.1), ℓ.2.1, ℓ.2.2⟩
  | Sum.inr ℓ => if h : i = m ℓ.1 then Sum.inl ℓ.1 else Sum.inr ⟨(ℓ.1, i), ℓ.2, h⟩

private theorem ppacPrepMatrix_witnessCol_eq_one (i : V) (r : PPACPrepRowIdx G m i) :
    ppacPrepMatrix G m i r (ppacPrepWitnessCol G m i r) = 1 := by
  rcases r with (⟨⟩ | ℓ) | ℓ
  · simp [ppacPrepWitnessCol, ppacDeltaMatrix]
  · simp [ppacPrepWitnessCol, ppacDeltaMatrix]
  · by_cases h : i = m ℓ.1 <;> simp [ppacPrepWitnessCol, ppacLambdaMatrix, h]

private lemma ppacDeltaMatrix_ne_zero {i : V} {r : PPACDeltaRowIdx G m i}
    {s : PPACSourceIdx G m} (h : ppacDeltaMatrix G m i r s ≠ 0) :
    (r = Sum.inl () ∧ s = Sum.inl i) ∨
      ∃ ℓ, r = Sum.inr ℓ ∧ s = Sum.inr ⟨(i, ℓ.1), ℓ.2.1, ℓ.2.2⟩ := by
  rcases r with ⟨⟩ | ℓ <;> rcases s with j | p
  · exact Or.inl ⟨rfl, congrArg Sum.inl (by simpa [ppacDeltaMatrix] using h)⟩
  · exfalso; simp [ppacDeltaMatrix] at h
  · exfalso; simp [ppacDeltaMatrix] at h
  · exact Or.inr ⟨ℓ, rfl, congrArg Sum.inr (by simpa [ppacDeltaMatrix] using h)⟩

private lemma ppacLambdaMatrix_ne_zero {i : V} {ℓ : PPACLambdaRowIdx G i}
    {s : PPACSourceIdx G m} (h : ppacLambdaMatrix G m i ℓ s ≠ 0) :
    (s = Sum.inl ℓ.1 ∧ i = m ℓ.1) ∨ ∃ p, s = Sum.inr p ∧ p.1.1 = ℓ.1 := by
  rcases s with j | p
  · by_cases hm : i = m ℓ.1
    · exact Or.inl ⟨congrArg Sum.inl (by simpa [ppacLambdaMatrix, hm] using h), hm⟩
    · exfalso; simp [ppacLambdaMatrix, hm] at h
  · refine Or.inr ⟨p, rfl, ?_⟩
    by_cases hm : i = m ℓ.1
    · simpa [ppacLambdaMatrix, hm] using h
    · exact congrArg Prod.fst (by simpa [ppacLambdaMatrix, hm] using h)

private lemma not_ppacDelta_and_ppacLambda_ne_zero {i : V} {r : PPACDeltaRowIdx G m i}
    {ℓ : PPACLambdaRowIdx G i} {s : PPACSourceIdx G m}
    (h₁ : ppacDeltaMatrix G m i r s ≠ 0) (h₂ : ppacLambdaMatrix G m i ℓ s ≠ 0) : False := by
  rcases ppacDeltaMatrix_ne_zero G m h₁ with ⟨rfl, hs1⟩ | ⟨q, rfl, hs1⟩ <;>
    rcases ppacLambdaMatrix_ne_zero G m h₂ with ⟨hs2, _⟩ | ⟨p, hs2, hp⟩
  · exact ℓ.2.ne (Sum.inl.inj (hs1.symm.trans hs2)).symm
  · cases hs1.symm.trans hs2
  · cases hs1.symm.trans hs2
  · have hip : i = p.1.1 := congrArg (fun x : PPACNoiseIdx G m ↦ x.1.1)
      (Sum.inr.inj (hs1.symm.trans hs2))
    exact ℓ.2.ne (hip.trans hp).symm

/-- Each column of the stacked preparation matrix $[\Delta_i ; \Lambda_i]$ contains at most one
nonzero entry. -/
theorem eq_of_ppacPrepMatrix_ne_zero (i : V) {r₁ r₂ : PPACPrepRowIdx G m i}
    {s : PPACSourceIdx G m} (h₁ : ppacPrepMatrix G m i r₁ s ≠ 0)
    (h₂ : ppacPrepMatrix G m i r₂ s ≠ 0) : r₁ = r₂ := by
  rcases r₁ with r₁ | ℓ₁ <;> rcases r₂ with r₂ | ℓ₂
  · rw [ppacPrepMatrix_inl] at h₁ h₂
    rcases ppacDeltaMatrix_ne_zero G m h₁ with ⟨rfl, hs1⟩ | ⟨ℓ₁, rfl, hs1⟩ <;>
      rcases ppacDeltaMatrix_ne_zero G m h₂ with ⟨rfl, hs2⟩ | ⟨ℓ₂, rfl, hs2⟩
    · rfl
    · cases hs1.symm.trans hs2
    · cases hs1.symm.trans hs2
    · have hℓ : ℓ₁.1 = ℓ₂.1 := congrArg (fun x : PPACNoiseIdx G m ↦ x.1.2)
        (Sum.inr.inj (hs1.symm.trans hs2))
      exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext hℓ)
  · rw [ppacPrepMatrix_inl] at h₁; rw [ppacPrepMatrix_inr] at h₂
    exact False.elim (not_ppacDelta_and_ppacLambda_ne_zero G m h₁ h₂)
  · rw [ppacPrepMatrix_inr] at h₁; rw [ppacPrepMatrix_inl] at h₂
    exact False.elim (not_ppacDelta_and_ppacLambda_ne_zero G m h₂ h₁)
  · rw [ppacPrepMatrix_inr] at h₁ h₂
    rcases ppacLambdaMatrix_ne_zero G m h₁ with ⟨hs1, _⟩ | ⟨p, hs1, hp1⟩ <;>
      rcases ppacLambdaMatrix_ne_zero G m h₂ with ⟨hs2, _⟩ | ⟨q, hs2, hp2⟩
    · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (hs1.symm.trans hs2)))
    · cases hs1.symm.trans hs2
    · cases hs1.symm.trans hs2
    · have hpq : p.1.1 = q.1.1 := congrArg (fun x : PPACNoiseIdx G m ↦ x.1.1)
        (Sum.inr.inj (hs1.symm.trans hs2))
      exact congrArg Sum.inr (Subtype.ext (hp1.symm.trans (hpq.trans hp2)))

/-- Every row of the stacked preparation matrix $[\Delta_i ; \Lambda_i]$ is nonzero. -/
theorem ppacPrepMatrix_row_ne_zero (i : V) (r : PPACPrepRowIdx G m i) :
    ppacPrepMatrix G m i r ≠ 0 := by
  intro hr
  have h1 := ppacPrepMatrix_witnessCol_eq_one G m i r
  rw [hr] at h1; norm_num at h1

/-- All rows of the stacked preparation matrix $[\Delta_i ; \Lambda_i]$ are linearly independent
over $\mathbb{R}$ because each column has at most one nonzero entry and every row is nonzero. -/
theorem linearIndependent_ppacPrepMatrix_rows (i : V) :
    LinearIndependent ℝ (fun r : PPACPrepRowIdx G m i ↦ ppacPrepMatrix G m i r) := by
  rw [linearIndependent_iff']
  intro s g hsum r hrs
  have hcol := congr_fun hsum (ppacPrepWitnessCol G m i r)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
  have hsingle :
      ∑ r' ∈ s, g r' * ppacPrepMatrix G m i r' (ppacPrepWitnessCol G m i r) =
        g r * ppacPrepMatrix G m i r (ppacPrepWitnessCol G m i r) := by
    refine Finset.sum_eq_single r (fun r' _ hne ↦ ?_) (fun h ↦ absurd hrs h)
    by_cases hnz : ppacPrepMatrix G m i r' (ppacPrepWitnessCol G m i r) = 0
    · rw [hnz, mul_zero]
    · exfalso
      have h1 : ppacPrepMatrix G m i r (ppacPrepWitnessCol G m i r) ≠ 0 := by
        rw [ppacPrepMatrix_witnessCol_eq_one]; exact one_ne_zero
      exact hne (eq_of_ppacPrepMatrix_ne_zero G m i hnz h1)
  rw [hsingle, ppacPrepMatrix_witnessCol_eq_one, mul_one] at hcol
  exact hcol

end PrepMatrices

section ObsMatrices

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : V → V)

/-- Finite-horizon observation matrix $\mathfrak{R}_i(t)$ satisfying
$\mathfrak{D}_i(t) = \mathfrak{R}_i(t) \mathbf{g}$. -/
noncomputable def ppacObsMatrix (W : Matrix V V ℝ) (i : V) (t : ℕ) :
    Matrix (PPACObsRowIdx G m i t) (PPACSourceIdx G m) ℝ :=
  Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun p ↦ ppacCoeffVec G m W p.1.1 p.2.1)

/-- Explicit `Sum.elim` formula for `ppacObsMatrix`. -/
theorem ppacObsMatrix_def (W : Matrix V V ℝ) (i : V) (t : ℕ) :
    ppacObsMatrix G m W i t =
      Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun p ↦ ppacCoeffVec G m W p.1.1 p.2.1) := by rfl
@[simp, grind =] theorem ppacObsMatrix_inl (W : Matrix V V ℝ) (i : V) (t : ℕ)
    (r : PPACPrepRowIdx G m i) :
    ppacObsMatrix G m W i t (Sum.inl r) = ppacPrepMatrix G m i r := by rfl
@[simp, grind =] theorem ppacObsMatrix_inr (W : Matrix V V ℝ) (i : V) (t : ℕ)
    (p : { ℓ : V // G.Adj i ℓ } × Fin (t + 1)) :
    ppacObsMatrix G m W i t (Sum.inr p) = ppacCoeffVec G m W p.1.1 p.2.1 := by rfl

/-- Infinite-horizon row family $\mathfrak{R}_i(\infty)$ indexed by `PPACObsInfRowIdx`. -/
noncomputable def ppacObsInfRow (W : Matrix V V ℝ) (i : V) :
    PPACObsInfRowIdx G m i → PPACSourceIdx G m → ℝ :=
  Sum.elim (ppacPrepMatrix G m i) fun p ↦ ppacCoeffVec G m W p.1.1 p.2

/-- Explicit `Sum.elim` formula for `ppacObsInfRow`. -/
theorem ppacObsInfRow_def (W : Matrix V V ℝ) (i : V) :
    ppacObsInfRow G m W i =
      Sum.elim (ppacPrepMatrix G m i) fun p ↦ ppacCoeffVec G m W p.1.1 p.2 := by rfl
@[simp, grind =] theorem ppacObsInfRow_inl (W : Matrix V V ℝ) (i : V)
    (r : PPACPrepRowIdx G m i) :
    ppacObsInfRow G m W i (Sum.inl r) = ppacPrepMatrix G m i r := by rfl
@[simp, grind =] theorem ppacObsInfRow_inr (W : Matrix V V ℝ) (i : V)
    (p : { ℓ : V // G.Adj i ℓ } × ℕ) :
    ppacObsInfRow G m W i (Sum.inr p) = ppacCoeffVec G m W p.1.1 p.2 := by rfl

variable [DecidableRel G.Adj]

private theorem ppacDeltaMatrix_mulVec (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V)
    (r : PPACDeltaRowIdx G m i) :
    (ppacDeltaMatrix G m i *ᵥ ppacSourceVec G m u η) r =
      Sum.elim (fun _ ↦ u i) (fun ℓ ↦ ppacFragmentMatrix G m u η i ℓ.1) r := by
  rw [Matrix.mulVec_apply_eq_sum]
  rcases r with ⟨⟩ | ℓ
  · simp [ppacDeltaMatrix]
  · simp [ppacDeltaMatrix, ppacFragmentMatrix_apply_of_adj_ne G m ℓ.2.1 ℓ.2.2]

private theorem ppacLambdaMatrix_mulVec (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V)
    (ℓ : PPACLambdaRowIdx G i) :
    (ppacLambdaMatrix G m i *ᵥ ppacSourceVec G m u η) ℓ =
      ppacFragmentMatrix G m u η ℓ.1 i := by
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
  by_cases h : i = m ℓ.1
  · rw [ppacFragmentMatrix_apply_of_eq_choice G m ℓ.2 h]
    have h1 : ∑ j : V, ppacLambdaMatrix G m i ℓ (Sum.inl j) *
        ppacSourceVec G m u η (Sum.inl j) = u ℓ.1 := by simp [ppacLambdaMatrix, h]
    have h2 : ∑ p : PPACNoiseIdx G m, ppacLambdaMatrix G m i ℓ (Sum.inr p) *
        ppacSourceVec G m u η (Sum.inr p) =
        -∑ q : { q : V // G.Adj ℓ.1 q ∧ q ≠ m ℓ.1 }, η ⟨(ℓ.1, q.1), q.2.1, q.2.2⟩ := by
      simp only [ppacLambdaMatrix, Matrix.of_apply, h, ↓reduceIte, ppacSourceVec_inr]
      have hite : ∀ p : PPACNoiseIdx G m,
          (if p.1.1 = ℓ.1 then (-1 : ℝ) else 0) * η p =
            if p.1.1 = ℓ.1 then -η p else 0 := fun p ↦ by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij (fun p hp ↦ ⟨p.1.2, (Finset.mem_filter.mp hp).2 ▸ p.2.1,
        (Finset.mem_filter.mp hp).2 ▸ p.2.2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm) (congrArg Subtype.val hab))
      · exact fun q _ ↦ ⟨⟨(ℓ.1, q.1), q.2.1, q.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro p hp
        congr 1; exact Subtype.ext (Prod.ext (Finset.mem_filter.mp hp).2 rfl)
    rw [h1, h2, sub_eq_add_neg]
  · rw [ppacFragmentMatrix_apply_of_adj_ne G m ℓ.2 h]
    have h1 : ∑ j : V, ppacLambdaMatrix G m i ℓ (Sum.inl j) *
        ppacSourceVec G m u η (Sum.inl j) = 0 := by simp [ppacLambdaMatrix, h]
    have h2 : ∑ p : PPACNoiseIdx G m, ppacLambdaMatrix G m i ℓ (Sum.inr p) *
        ppacSourceVec G m u η (Sum.inr p) = η ⟨(ℓ.1, i), ℓ.2, h⟩ := by
      have heq : ∀ p : PPACNoiseIdx G m, (p.1 = (ℓ.1, i)) ↔ p = ⟨(ℓ.1, i), ℓ.2, h⟩ := fun p ↦
        ⟨fun hp ↦ Subtype.ext hp, fun hp ↦ congrArg Subtype.val hp⟩
      simp [ppacLambdaMatrix, h, heq]
    rw [h1, h2, zero_add]

/-- The stacked preparation-phase data equals $[\Delta_i; \Lambda_i] \mathbf{g}$. -/
theorem ppacPrepVec_eq_mulVec_ppacPrepMatrix (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacPrepVec G m u η i = ppacPrepMatrix G m i *ᵥ ppacSourceVec G m u η := by
  ext r; rcases r with r | ℓ
  · rw [ppacPrepVec_def, Sum.elim_inl]
    exact (ppacDeltaMatrix_mulVec G m u η i r).symm
  · rw [ppacPrepVec_inr]
    exact (ppacLambdaMatrix_mulVec G m u η i ℓ).symm

/-- Finite-horizon matrix-vector decomposition $\mathfrak{D}_i(t) = \mathfrak{R}_i(t)\mathbf{g}$.
-/
theorem ppacObsVec_eq_mulVec_ppacObsMatrix {m : V → V} (hm : IsNeighborChoice G m)
    (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) (t : ℕ) :
    ppacObsVec G m W u η i t = ppacObsMatrix G m W i t *ᵥ ppacSourceVec G m u η := by
  ext r; rcases r with r | p
  · rw [ppacObsVec_inl, ppacPrepVec_eq_mulVec_ppacPrepMatrix G m u η i]; rfl
  · rw [ppacObsVec_inr, ppacState_eq_dotProduct_ppacCoeffVec G hm W u η p.1.1 p.2.1]; rfl

/-- Rowwise dot-product decomposition of the infinite-horizon observed data
$\mathfrak{D}_i(\infty)$. -/
theorem ppacObsInfVec_apply_eq_dotProduct {m : V → V} (hm : IsNeighborChoice G m)
    (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V)
    (r : PPACObsInfRowIdx G m i) :
    ppacObsInfVec G m W u η i r = ppacObsInfRow G m W i r ⬝ᵥ ppacSourceVec G m u η := by
  rcases r with r | p
  · rw [ppacObsInfVec_inl, ppacPrepVec_eq_mulVec_ppacPrepMatrix G m u η i]; rfl
  · rw [ppacObsInfVec_inr, ppacState_eq_dotProduct_ppacCoeffVec G hm W u η p.1.1 p.2]; rfl

end ObsMatrices

end Papers.arxiv_2202_09398
