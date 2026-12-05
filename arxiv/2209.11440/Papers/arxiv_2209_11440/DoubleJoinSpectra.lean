module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha, "Distance
   spectra of some double join of graphs and some new families of distance equienergetic
   graphs", arXiv:2209.11440, https://arxiv.org/abs/2209.11440. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11440.RegularSpectralHelpers

/-!
# Distance Spectra of Double Joins of Merged Subdivision Graphs (Section 3)

This module formalizes Theorems 3.3, 3.4, 3.5, and 3.6 (together with Figure 1.1) of
Rakshith B. R. and B. J. Manjunatha (`arXiv:2209.11440`,
`Distance_spectra_of_some_double_join.tex:242-382`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

/-! ### 2. Master double-join distance spectrum reduction -/

private lemma pair_div_two_congr {s₁ s₂ d₁ d₂ : ℝ} (hs : s₁ = s₂) (hd : d₁ = d₂) :
    ({(s₁ + Real.sqrt d₁) / 2, (s₁ - Real.sqrt d₁) / 2} : Multiset ℝ) =
      {(s₂ + Real.sqrt d₂) / 2, (s₂ - Real.sqrt d₂) / 2} := by
  rw [hs, hd]

/-- Master spectral formula for `distanceSpectrum (doubleJoin G H₁ H₂ G₁ G₂)` whenever its
reindexed distance matrix has the partitioned form `𝒫[A, B, C, D, M, 1, 2, 3]` with
`A = aJ • J_m + aI • I_m + aL • A(L(G))`, `B = bJ • J_n + bI • I_n + bA • A(G)`, and
`M = cJ • J_{m × n} + cM • M(G)`. -/
theorem master_doubleJoin_distanceSpectrum {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ : SimpleGraph G.edgeSet}
    {H₂ : SimpleGraph V}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (aJ aI aL bJ bI bA cJ cM : ℝ)
    (ht_ne : cJ * (Fintype.card V : ℝ) + 2 * cM ≠ 0)
    (hmat :
      let m := Fintype.card G.edgeSet
      let n := Fintype.card V
      let p := Fintype.card V₁
      let q := Fintype.card V₂
      let eE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
      let eV : Fin n ≃ V := (Fintype.equivFin V).symm
      let e₁ : Fin p ≃ V₁ := (Fintype.equivFin V₁).symm
      let e₂ : Fin q ≃ V₂ := (Fintype.equivFin V₂).symm
      ((doubleJoin G H₁ H₂ G₁ G₂).distanceMatrix ℝ).reindex
          (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
        partitionedMatrix
          (aJ • onesMatrix (Fin m) (Fin m) + aI • 1 +
            aL • (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm)
          (bJ • onesMatrix (Fin n) (Fin n) + bI • 1 +
            bA • (G.adjMatrix ℝ).reindex eV.symm eV.symm)
          ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
          ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
          (cJ • onesMatrix (Fin m) (Fin n) +
            cM • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm)
          1 2 3) :
    let m := Fintype.card G.edgeSet
    let n := Fintype.card V
    let p := Fintype.card V₁
    let q := Fintype.card V₂
    let a := aJ * (m : ℝ) + aI + aL * (2 * (r : ℝ) - 2)
    let b := bJ * (n : ℝ) + bI + bA * (r : ℝ)
    let c := 2 * ((p : ℝ) - 1) - (r₁ : ℝ)
    let d := 2 * ((q : ℝ) - 1) - (r₂ : ℝ)
    let t := cJ * (n : ℝ) + 2 * cM
    let aTail : Fin n → ℝ := fun j ↦ aI + aL * (G.adjEigenvalues j + (r : ℝ) - 2)
    let bTail : Fin n → ℝ := fun j ↦ bI + bA * G.adjEigenvalues j
    distanceSpectrum (doubleJoin G H₁ H₂ G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (p - 1) ↦ -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (q - 1) ↦ -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      Multiset.replicate (m - n) (aI + aL * (-2)) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {((aTail idx + bTail idx) +
            Real.sqrt ((aTail idx - bTail idx) ^ 2 +
              4 * cM ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
         ((aTail idx + bTail idx) -
            Real.sqrt ((aTail idx - bTail idx) ^ 2 +
              4 * cM ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) +
      (partitionedQuotientMatrix a b c d m n p q 1 2 3 t).charpoly.roots := by
  intro m n p q a b c d t aTail bTail
  have hn : 0 < n := Fintype.card_pos
  have hp : 0 < p := Fintype.card_pos
  have hq : 0 < q := Fintype.card_pos
  have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
  let eE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let e₁ : Fin p ≃ V₁ := (Fintype.equivFin V₁).symm
  let e₂ : Fin q ≃ V₂ := (Fintype.equivFin V₂).symm
  obtain ⟨svd, ht_svd, ha_svd, hb_svd, hσ_svd⟩ :=
    exists_sharedSVD_of_regularGraph hn eE eV rfl rfl hG hr aJ aI aL bJ bI bA cJ cM ht_ne
  have hA := isConstRowSumSymm_lineGraph_combo eE hG (by omega) aJ aI aL
  have hB := isConstRowSumSymm_adj_combo eV hG bJ bI bA
  have hC := isConstRowSumSymm_two_ones_sub_adjMatrix e₁ hG₁
  have hD := isConstRowSumSymm_two_ones_sub_adjMatrix e₂ hG₂
  obtain ⟨_, hroots⟩ := roots_charpoly_partitionedMatrix hn hmn hp hq 1 2 3 hA hB hC hD svd
  have hcp_dist :
      distanceSpectrum (doubleJoin G H₁ H₂ G₁ G₂) =
        (((doubleJoin G H₁ H₂ G₁ G₂).distanceMatrix ℝ).reindex
          (doubleJoinEquiv eE eV e₁ e₂).symm
          (doubleJoinEquiv eE eV e₁ e₂).symm).charpoly.roots := by
    rw [distanceSpectrum_def, Matrix.charpoly_reindex]
  rw [hcp_dist, hmat, hroots]
  have hC_er := erase_roots_charpoly_two_ones_sub_adjMatrix hG₁
  have hD_er := erase_roots_charpoly_two_ones_sub_adjMatrix hG₂
  have hextra :
      (Finset.univ.val.map fun idx : Fin (m - n) ↦ svd.aEig ⟨n + idx.1, by omega⟩) =
        Multiset.replicate (m - n) (aI + aL * (-2)) := by
    have hconst : ∀ idx : Fin (m - n), svd.aEig ⟨n + idx.1, by omega⟩ = aI + aL * (-2) := by
      intro idx
      have hne0 : (⟨n + idx.1, by omega⟩ : Fin m).1 ≠ 0 := by dsimp; omega
      have hnot_lt : ¬(n + idx.1 < n) := by omega
      rw [ha_svd ⟨n + idx.1, by omega⟩ hne0]
      simp [hnot_lt]
    simp_rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hquad :
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        {((svd.aEig ⟨i.1 + 1, by omega⟩ + svd.bEig ⟨i.1 + 1, by omega⟩) +
            Real.sqrt ((svd.aEig ⟨i.1 + 1, by omega⟩ - svd.bEig ⟨i.1 + 1, by omega⟩) ^ 2 +
              4 * svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) / 2,
         ((svd.aEig ⟨i.1 + 1, by omega⟩ + svd.bEig ⟨i.1 + 1, by omega⟩) -
            Real.sqrt ((svd.aEig ⟨i.1 + 1, by omega⟩ - svd.bEig ⟨i.1 + 1, by omega⟩) ^ 2 +
              4 * svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) / 2}) =
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {((aTail idx + bTail idx) +
            Real.sqrt ((aTail idx - bTail idx) ^ 2 +
              4 * cM ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
         ((aTail idx + bTail idx) -
            Real.sqrt ((aTail idx - bTail idx) ^ 2 +
              4 * cM ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) := by
    congr 1
    funext i
    have hne_m : (⟨i.1 + 1, by omega⟩ : Fin m).1 ≠ 0 := by dsimp; omega
    have hne_n : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
    have hlt_n : i.1 + 1 < n := by omega
    have ha_i : svd.aEig ⟨i.1 + 1, by omega⟩ = aTail ⟨i.1 + 1, by omega⟩ := by
      rw [ha_svd _ hne_m]
      simp [aTail, hlt_n]
    have hb_i : svd.bEig ⟨i.1 + 1, by omega⟩ = bTail ⟨i.1 + 1, by omega⟩ := by
      rw [hb_svd _ hne_n]
      simp [bTail]
    have hσ_i : svd.σ ⟨i.1 + 1, by omega⟩ ^ 2 =
        cM ^ 2 * (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + (r : ℝ)) := by
      rw [hσ_svd _ hne_n, mul_pow]
      simp only [finCongr_apply, Fin.cast_eq_self]
      rw [Real.sq_sqrt (adjEigenvalues_add_degree_nonneg hG ⟨i.1 + 1, by omega⟩)]
    dsimp only
    rw [ha_i, hb_i, hσ_i]
    exact pair_div_two_congr rfl (by ring)
  have hσ0_sq : svd.σ ⟨0, hn⟩ ^ 2 = svd.t ^ 2 * (m : ℝ) / (n : ℝ) :=
    svd_sigma_zero_sq_eq hn hmn svd
  have hquart :
      (partitionedQuarticPoly a b c d m n p q 1 2 3 svd.t (svd.σ ⟨0, hn⟩)).roots =
        (partitionedQuotientMatrix a b c d m n p q 1 2 3 t).charpoly.roots := by
    rw [← charpoly_partitionedQuotientMatrix_eq_quarticPoly a b c d hn 1 2 3 svd.t
      (svd.σ ⟨0, hn⟩) hσ0_sq, ht_svd]
  rw [hC_er, hD_er, hextra, hquad, hquart]

/-! ### 3. Quotient matrices and Theorems 3.3, 3.4, 3.5, 3.6 + Figure 1.1 -/

/-- Helper identifying `partitionedQuotientMatrix` with any concrete `4 × 4` double-join quotient
matrix once `(0, 0)`, `(0, 1)`, `(1, 1)`, and the division entry `(1, 0)` match. -/
private lemma partitionedQuotientMatrix_eq_of_row10 {a b c d : ℝ} {m n p q : ℕ}
    {t a' t' b10 b' : ℝ} (hn_ne : (n : ℝ) ≠ 0)
    (ha : a = a') (ht : t = t') (hb : b = b') (hb10 : t * (m : ℝ) = b10 * (n : ℝ)) :
    partitionedQuotientMatrix a b c d m n p q 1 2 3 t =
      !![a', t', (p : ℝ), 2 * (q : ℝ);
         b10, b', 2 * (p : ℝ), (q : ℝ);
         (m : ℝ), 2 * (n : ℝ), c, 3 * (q : ℝ);
         2 * (m : ℝ), (n : ℝ), 3 * (p : ℝ), d] := by
  have hdiv : t * (m : ℝ) / (n : ℝ) = b10 := (div_eq_iff hn_ne).mpr hb10
  subst ha ht hb
  rw [partitionedQuotientMatrix_def, hdiv, one_mul, one_mul, one_mul, one_mul]

private lemma regular_two_le_setup {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    3 ≤ Fintype.card V ∧
    (2 : ℝ) * (Fintype.card V : ℝ) + 2 * (-1 : ℝ) ≠ 0 ∧
    (∀ v : V, ∃ e : G.edgeSet, v ∈ (e : Sym2 V)) ∧
    (2 : ℝ) * (Fintype.card G.edgeSet : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) ∧
    (Fintype.card V : ℝ) ≠ 0 := by
  have hn3 : 3 ≤ Fintype.card V := by have := degree_succ_le_card_of_regular hG; omega
  have ht_ne : (2 : ℝ) * (Fintype.card V : ℝ) + 2 * (-1 : ℝ) ≠ 0 := by
    have hcast : (3 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn3
    linarith
  exact ⟨hn3, ht_ne, exists_incident_edge_of_isRegularOfDegree hG (by omega),
    by exact_mod_cast two_mul_card_edgeSet_eq_card_mul_degree hG,
    Nat.cast_ne_zero.mpr (by omega)⟩

private lemma bot_or_lineGraph_svd_profile {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r t_deg : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {H : SimpleGraph G.edgeSet} [instH : DecidableRel H.Adj]
    (hH_reg : H.IsRegularOfDegree t_deg) (hH : H = ⊥ ∨ H = G.lineGraph) :
    (H = ⊥ ∧ t_deg = 0 ∧ ∀ i : Fin (Fintype.card G.edgeSet), H.adjEigenvalues i = 0) ∨
    (H = G.lineGraph ∧ t_deg = 2 * r - 2 ∧
      ∀ i : Fin (Fintype.card G.edgeSet), H.adjEigenvalues i =
        if h : i.1 < Fintype.card V then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2) ∨
    (H = G.lineGraphᶜ ∧ t_deg = Fintype.card G.edgeSet - 1 - (2 * r - 2) ∧
      ∀ i : Fin (Fintype.card G.edgeSet), H.adjEigenvalues i =
        if h : i.1 < Fintype.card V then
          1 - (r : ℝ) - G.adjEigenvalues ⟨i.1, h⟩ else 1) := by
  have hm_pos : 0 < Fintype.card G.edgeSet :=
    lt_of_lt_of_le Fintype.card_pos (card_le_card_edgeSet_of_two_le_degree hG hr)
  obtain ⟨e₀⟩ : Nonempty G.edgeSet := Fintype.card_pos_iff.mp hm_pos
  let iBot : DecidableRel (⊥ : SimpleGraph G.edgeSet).Adj := inferInstance
  let iLG : DecidableRel G.lineGraph.Adj := inferInstance
  rcases hH with rfl | rfl
  · have hinst : instH = iBot := Subsingleton.elim _ _
    subst hinst
    exact Or.inl ⟨rfl, by simpa using (hH_reg e₀).symm, fun i ↦ adjEigenvalues_bot i⟩
  · have hinst : instH = iLG := Subsingleton.elim _ _
    subst hinst
    exact Or.inr (Or.inl ⟨rfl,
      (hH_reg e₀).symm.trans (lineGraph_isRegularOfDegree hG (by omega) e₀),
      fun i ↦ adjEigenvalues_lineGraph_of_isRegularOfDegree hG hr i⟩)

/-- The `4 × 4` quotient matrix of **Theorem 3.3**
(`Distance_spectra_of_some_double_join.tex:252-253`). -/
def thm3_3QuotientMatrix (m n p q r r₁ r₂ : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 * ((m : ℝ) - 1)), (3 * (n : ℝ) - 4), (p : ℝ), (2 * (q : ℝ));
     (3 * (m : ℝ) - 2 * (r : ℝ)), (2 * ((n : ℝ) - 1)), (2 * (p : ℝ)), (q : ℝ);
     (m : ℝ), (2 * (n : ℝ)), (2 * ((p : ℝ) - 1) - (r₁ : ℝ)), (3 * (q : ℝ));
     (2 * (m : ℝ)), (n : ℝ), (3 * (p : ℝ)), (2 * ((q : ℝ) - 1) - (r₂ : ℝ))]

/-- The `4 × 4` quotient matrix of **Theorem 3.4**
(`Distance_spectra_of_some_double_join.tex:287-288`). -/
def thm3_4QuotientMatrix (m n p q r r₁ r₂ t_deg : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 * ((m : ℝ) - 1) - (t_deg : ℝ)), (2 * ((n : ℝ) - 1)), (p : ℝ), (2 * (q : ℝ));
     (2 * (m : ℝ) - (r : ℝ)), ((n : ℝ) + (r : ℝ) - 1), (2 * (p : ℝ)), (q : ℝ);
     (m : ℝ), (2 * (n : ℝ)), (2 * ((p : ℝ) - 1) - (r₁ : ℝ)), (3 * (q : ℝ));
     (2 * (m : ℝ)), (n : ℝ), (3 * (p : ℝ)), (2 * ((q : ℝ) - 1) - (r₂ : ℝ))]

/-- The `4 × 4` quotient matrix of **Theorem 3.5**
(`Distance_spectra_of_some_double_join.tex:323-325`). -/
def thm3_5QuotientMatrix (m n p q r r₁ r₂ t_deg : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![((m : ℝ) - 1), (2 * ((n : ℝ) - 1)), (p : ℝ), (2 * (q : ℝ));
     (2 * (m : ℝ) - (r : ℝ)), (2 * ((n : ℝ) - 1) - (t_deg : ℝ)), (2 * (p : ℝ)), (q : ℝ);
     (m : ℝ), (2 * (n : ℝ)), (2 * ((p : ℝ) - 1) - (r₁ : ℝ)), (3 * (q : ℝ));
     (2 * (m : ℝ)), (n : ℝ), (3 * (p : ℝ)), (2 * ((q : ℝ) - 1) - (r₂ : ℝ))]

/-- The `4 × 4` quotient matrix of **Theorem 3.6**
(`Distance_spectra_of_some_double_join.tex:359-360`). -/
def thm3_6QuotientMatrix (m n p q r r₁ r₂ t_deg : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 * ((m : ℝ) - 1) - (t_deg : ℝ)), (2 * ((n : ℝ) - 1)), (p : ℝ), (2 * (q : ℝ));
     (2 * (m : ℝ) - (r : ℝ)), ((n : ℝ) - 1), (2 * (p : ℝ)), (q : ℝ);
     (m : ℝ), (2 * (n : ℝ)), (2 * ((p : ℝ) - 1) - (r₁ : ℝ)), (3 * (q : ℝ));
     (2 * (m : ℝ)), (n : ℝ), (3 * (p : ℝ)), (2 * ((q : ℝ) - 1) - (r₂ : ℝ))]

/-- **Theorem 3.3 (sharp repaired theorem)**
(`Distance_spectra_of_some_double_join.tex:242-255`, ):
For any nonempty `r`-regular graph `G` with `2 ≤ r` (`n = |V(G)|`, `m = |E(G)|`), nonempty
`r₁`-regular graph `G₁` of order `p`, and nonempty `r₂`-regular graph `G₂` of order `q`, the
distance spectrum of `[S(G)]^{\overline{K_m}}_{\overline{K_n}} ∨ {G₁∘, G₂•}` consists of:
1. `-(λ_i(G₁) + 2)` (`i = 2, …, p`) and `-(λ_j(G₂) + 2)` (`j = 2, …, q`),
2. `-2` with multiplicity `m - n`,
3. `-2 ± 2 √(λ_i(G) + r)` (`i = 2, …, n`, repairing the missing factor of `2` on `L249`), and
4. the four eigenvalues of `thm3_3QuotientMatrix m n p q r r₁ r₂`. -/
theorem thm3_3_distanceSpectrum_bot_bot {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    let m := Fintype.card G.edgeSet
    let n := Fintype.card V
    let p := Fintype.card V₁
    let q := Fintype.card V₂
    distanceSpectrum (doubleJoin G ⊥ ⊥ G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (p - 1) ↦ -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (q - 1) ↦ -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      Multiset.replicate (m - n) (-2 : ℝ) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {-2 + 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ)),
         -2 - 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ))}) +
      (thm3_3QuotientMatrix m n p q r r₁ r₂).charpoly.roots := by
  intro m n p q
  have hn3 : 3 ≤ n := by have := degree_succ_le_card_of_regular hG; omega
  have ht_ne : (3 : ℝ) * (n : ℝ) + 2 * (-2 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
    linarith
  have hdeg := exists_incident_edge_of_isRegularOfDegree hG (by omega)
  have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊥) (H₂ := ⊥) hG hr hG₁ hG₂
    2 (-2) 0 2 (-2) 0 3 (-2) ht_ne (by
      dsimp only
      rw [reindex_distanceMatrix_doubleJoin_bot_bot hdeg,
        two_ones_sub_adjMatrix_bot (Fintype.equivFin G.edgeSet).symm
          ((G.lineGraph.adjMatrix ℝ).reindex _ _),
        two_ones_sub_adjMatrix_bot (Fintype.equivFin V).symm
          ((G.adjMatrix ℝ).reindex _ _)])
  dsimp only at hspec
  rw [hspec]
  have hrep : (-2 : ℝ) + 0 * (-2) = -2 := by ring
  have hquad :
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {(((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-2 + 0 * G.adjEigenvalues idx)) +
            Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
              (-2 + 0 * G.adjEigenvalues idx)) ^ 2 +
              4 * (-2 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
         (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-2 + 0 * G.adjEigenvalues idx)) -
            Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
              (-2 + 0 * G.adjEigenvalues idx)) ^ 2 +
              4 * (-2 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {-2 + 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ)),
         -2 - 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ))}) := by
    congr 1
    funext i
    let idx : Fin n := ⟨i.1 + 1, by omega⟩
    have hnn : 0 ≤ G.adjEigenvalues idx + (r : ℝ) := adjEigenvalues_add_degree_nonneg hG idx
    have hsq :
        Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
            (-2 + 0 * G.adjEigenvalues idx)) ^ 2 +
            4 * (-2 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ))) =
          4 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ)) := by
      have hinside :
          ((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
              (-2 + 0 * G.adjEigenvalues idx)) ^ 2 +
              4 * (-2 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)) =
            (4 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnn]
        ring
      rw [hinside, Real.sqrt_sq (by positivity)]
    dsimp only
    rw [hsq]
    have h1 :
        ((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2) + (-2 + 0 * G.adjEigenvalues idx)) +
            4 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ))) / 2 =
          -2 + 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ)) := by ring
    have h2 :
        ((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2) + (-2 + 0 * G.adjEigenvalues idx)) -
            4 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ))) / 2 =
          -2 - 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ)) := by ring
    rw [h1, h2]
  have hQ :
      partitionedQuotientMatrix (2 * (m : ℝ) + -2 + 0 * (2 * (r : ℝ) - 2))
          (2 * (n : ℝ) + -2 + 0 * (r : ℝ))
          (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
          m n p q 1 2 3 (3 * (n : ℝ) + 2 * -2) =
        thm3_3QuotientMatrix m n p q r r₁ r₂ := by
    have h2m : (2 : ℝ) * m = n * r := by
      exact_mod_cast two_mul_card_edgeSet_eq_card_mul_degree hG
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact partitionedQuotientMatrix_eq_of_row10 hn_ne (by ring) (by ring) (by ring)
      (by linear_combination -2 * h2m)
  rw [hrep, hquad, hQ]

/-- **Theorem 3.4 (sharp repaired unified theorem)**
(`Distance_spectra_of_some_double_join.tex:277-290`):
For any nonempty `r`-regular triangle-free (`G.CliqueFree 3`) graph `G` with `2 ≤ r`, nonempty
`r₁`-regular `G₁` of order `p`, nonempty `r₂`-regular `G₂` of order `q`, and `t_deg`-regular
`H ∈ {⊥, G.lineGraph, G.lineGraphᶜ}` with SVD-aligned eigenvalues `μH : Fin m → ℝ`, gives the
exact distance spectrum of `[S(G)]^H_{\overline{G}} ∨ {G₁∘, G₂•}` (repairing the unbound `l - k - 3`
placeholder on `L284` to `λ_i(G) - μ_i(H) - 3` and aligning `μ_i(H)` with the joint SVD basis). -/
theorem thm3_4_distanceSpectrum_compl {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {H : SimpleGraph G.edgeSet}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ t_deg : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (μH : Fin (Fintype.card G.edgeSet) → ℝ)
    (hH :
      (H = ⊥ ∧ t_deg = 0 ∧ ∀ i, μH i = 0) ∨
      (H = G.lineGraph ∧ t_deg = 2 * r - 2 ∧
        ∀ i : Fin (Fintype.card G.edgeSet),
          μH i = if h : i.1 < Fintype.card V then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2) ∨
      (H = G.lineGraphᶜ ∧ t_deg = Fintype.card G.edgeSet - 1 - (2 * r - 2) ∧
        ∀ i : Fin (Fintype.card G.edgeSet),
          μH i = if h : i.1 < Fintype.card V then 1 - (r : ℝ) - G.adjEigenvalues ⟨i.1, h⟩ else 1)) :
    let m := Fintype.card G.edgeSet
    let n := Fintype.card V
    let p := Fintype.card V₁
    let q := Fintype.card V₂
    distanceSpectrum (doubleJoin G H Gᶜ G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (p - 1) ↦ -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (q - 1) ↦ -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      (Finset.univ.val.map fun idx : Fin (m - n) ↦
        -(2 + μH ⟨n + idx.1, by have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩)) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idxV : Fin n := ⟨i.1 + 1, by omega⟩
        let idxE : Fin m :=
          ⟨i.1 + 1, by have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩
        {((G.adjEigenvalues idxV - μH idxE - 3) +
            Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
              2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
         ((G.adjEigenvalues idxV - μH idxE - 3) -
            Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
              2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) +
      (thm3_4QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots := by
  intro m n p q
  have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
  obtain ⟨hn3, ht_ne, hdeg, h2m, hn_ne⟩ := regular_two_le_setup hG hr
  rcases hH with ⟨rfl, rfl, hμ⟩ | ⟨rfl, rfl, hμ⟩ | ⟨rfl, rfl, hμ⟩
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊥) (H₂ := Gᶜ) hG hr hG₁ hG₂
      2 (-2) 0 1 (-1) 1 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_compl hcf ⊥ hdeg,
          two_ones_sub_adjMatrix_bot (Fintype.equivFin G.edgeSet).symm
            ((G.lineGraph.adjMatrix ℝ).reindex _ _),
          two_ones_sub_adjMatrix_compl (Fintype.equivFin V).symm])
    dsimp only at hspec
    rw [hspec]
    have hextra :
        Multiset.replicate (m - n) ((-2 : ℝ) + 0 * (-2)) =
          Finset.univ.val.map fun idx : Fin (m - n) ↦ -(2 + μH ⟨n + idx.1, by omega⟩) := by
      simp_rw [hμ, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
      congr 1; ring
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) +
              Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) -
              Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idxV : Fin n := ⟨i.1 + 1, by omega⟩
          let idxE : Fin m := ⟨i.1 + 1, by omega⟩
          {((G.adjEigenvalues idxV - μH idxE - 3) +
              Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
                2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
           ((G.adjEigenvalues idxV - μH idxE - 3) -
              Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
                2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) := by
      congr 1; funext i; dsimp only; rw [hμ]; exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (2 * (m : ℝ) + -2 + 0 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 1 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_4QuotientMatrix m n p q r r₁ r₂ 0 :=
      partitionedQuotientMatrix_eq_of_row10 hn_ne (by simp; ring) (by ring) (by ring)
        (by linear_combination -1 * h2m)
    rw [hextra, hquad, hQ]
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := G.lineGraph) (H₂ := Gᶜ) hG hr hG₁ hG₂
      2 (-2) (-1) 1 (-1) 1 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_compl hcf G.lineGraph hdeg,
          two_ones_sub_adjMatrix_self (Fintype.equivFin G.edgeSet).symm,
          two_ones_sub_adjMatrix_compl (Fintype.equivFin V).symm])
    dsimp only at hspec
    rw [hspec]
    have hextra :
        Multiset.replicate (m - n) ((-2 : ℝ) + (-1) * (-2)) =
          Finset.univ.val.map fun idx : Fin (m - n) ↦ -(2 + μH ⟨n + idx.1, by omega⟩) := by
      have hconst : ∀ idx : Fin (m - n),
          -(2 + μH ⟨n + idx.1, by omega⟩) = (-2 : ℝ) + (-1) * (-2) := by
        intro idx
        have hnot : ¬(n + idx.1 < Fintype.card V) := by omega
        rw [hμ]; simp only [hnot, ↓reduceDIte]; ring
      simp_rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) +
              Real.sqrt (((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) -
              Real.sqrt (((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idxV : Fin n := ⟨i.1 + 1, by omega⟩
          let idxE : Fin m := ⟨i.1 + 1, by omega⟩
          {((G.adjEigenvalues idxV - μH idxE - 3) +
              Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
                2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
           ((G.adjEigenvalues idxV - μH idxE - 3) -
              Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
                2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) := by
      congr 1; funext i
      have hlt : i.1 + 1 < Fintype.card V := by omega
      dsimp only; rw [hμ]; simp only [hlt, ↓reduceDIte]
      exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (2 * (m : ℝ) + -2 + -1 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 1 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_4QuotientMatrix m n p q r r₁ r₂ (2 * r - 2) := by
      have h2r : 2 ≤ 2 * r := by omega
      exact partitionedQuotientMatrix_eq_of_row10 hn_ne
        (by rw [Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]; ring)
        (by ring) (by ring) (by linear_combination -1 * h2m)
    rw [hextra, hquad, hQ]
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := G.lineGraphᶜ) (H₂ := Gᶜ) hG hr hG₁ hG₂
      1 (-1) 1 1 (-1) 1 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_compl hcf G.lineGraphᶜ hdeg,
          two_ones_sub_adjMatrix_compl (Fintype.equivFin G.edgeSet).symm,
          two_ones_sub_adjMatrix_compl (Fintype.equivFin V).symm])
    dsimp only at hspec
    rw [hspec]
    have hextra :
        Multiset.replicate (m - n) ((-1 : ℝ) + 1 * (-2)) =
          Finset.univ.val.map fun idx : Fin (m - n) ↦ -(2 + μH ⟨n + idx.1, by omega⟩) := by
      have hconst : ∀ idx : Fin (m - n),
          -(2 + μH ⟨n + idx.1, by omega⟩) = (-1 : ℝ) + 1 * (-2) := by
        intro idx
        have hnot : ¬(n + idx.1 < Fintype.card V) := by omega
        rw [hμ]; simp only [hnot, ↓reduceDIte]; ring
      simp_rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) +
              Real.sqrt (((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) -
              Real.sqrt (((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idxV : Fin n := ⟨i.1 + 1, by omega⟩
          let idxE : Fin m := ⟨i.1 + 1, by omega⟩
          {((G.adjEigenvalues idxV - μH idxE - 3) +
              Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
                2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
           ((G.adjEigenvalues idxV - μH idxE - 3) -
              Real.sqrt ((G.adjEigenvalues idxV + μH idxE) ^ 2 +
                2 * μH idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) := by
      congr 1; funext i
      have hlt : i.1 + 1 < Fintype.card V := by omega
      dsimp only; rw [hμ]; simp only [hlt, ↓reduceDIte]
      exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (1 * (m : ℝ) + -1 + 1 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 1 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_4QuotientMatrix m n p q r r₁ r₂ (m - 1 - (2 * r - 2)) := by
      have hm_le := two_mul_degree_sub_one_le_card_edgeSet hG hr
      have h2r : 2 ≤ 2 * r := by omega
      have h1m : 1 ≤ m := by omega
      have hsub : 2 * r - 2 ≤ m - 1 := by omega
      exact partitionedQuotientMatrix_eq_of_row10 hn_ne
        (by rw [Nat.cast_sub hsub, Nat.cast_sub h1m, Nat.cast_sub h2r]; push_cast; ring)
        (by ring) (by ring) (by linear_combination -1 * h2m)
    rw [hextra, hquad, hQ]

/-- **Theorem 3.4 (sorted `H.adjEigenvalues` corollary for `H ∈ {⊥, G.lineGraph}`)**
(`Distance_spectra_of_some_double_join.tex:277-290`):
When `H = ⊥` or `H = G.lineGraph`, the SVD-aligned eigenvalues `μH` coincide identically with the
sorted non-increasing `H.adjEigenvalues`. -/
theorem thm3_4_distanceSpectrum_compl_of_bot_or_lineGraph {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {H : SimpleGraph G.edgeSet} [instH : DecidableRel H.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ t_deg : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hH_reg : H.IsRegularOfDegree t_deg)
    (hH : H = ⊥ ∨ H = G.lineGraph) :
    distanceSpectrum (doubleJoin G H Gᶜ G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (Fintype.card V₁ - 1) ↦
          -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (Fintype.card V₂ - 1) ↦
          -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      (Finset.univ.val.map fun idx : Fin (Fintype.card G.edgeSet - Fintype.card V) ↦
        -(2 + H.adjEigenvalues
          ⟨Fintype.card V + idx.1, by
            have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩)) +
      (Finset.univ.val.bind fun i : Fin (Fintype.card V - 1) ↦
        let idxV : Fin (Fintype.card V) := ⟨i.1 + 1, by omega⟩
        let idxE : Fin (Fintype.card G.edgeSet) :=
          ⟨i.1 + 1, by have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩
        {((G.adjEigenvalues idxV - H.adjEigenvalues idxE - 3) +
            Real.sqrt ((G.adjEigenvalues idxV + H.adjEigenvalues idxE) ^ 2 +
              2 * H.adjEigenvalues idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
         ((G.adjEigenvalues idxV - H.adjEigenvalues idxE - 3) -
            Real.sqrt ((G.adjEigenvalues idxV + H.adjEigenvalues idxE) ^ 2 +
              2 * H.adjEigenvalues idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) +
      (thm3_4QuotientMatrix (Fintype.card G.edgeSet) (Fintype.card V) (Fintype.card V₁)
        (Fintype.card V₂) r r₁ r₂ t_deg).charpoly.roots :=
  thm3_4_distanceSpectrum_compl hcf hG hr hG₁ hG₂ H.adjEigenvalues
    (bot_or_lineGraph_svd_profile hG hr hH_reg hH)

/-- **Theorem 3.5 (sharp unified theorem)**
(`Distance_spectra_of_some_double_join.tex:313-327`):
For any nonempty `r`-regular graph `G` with `2 ≤ r`, nonempty `r₁`-regular `G₁` of order `p`,
nonempty `r₂`-regular `G₂` of order `q`, and `t_deg`-regular `H ∈ {⊥, ⊤, G, Gᶜ}` with SVD-aligned
eigenvalues `μH : Fin n → ℝ`, gives the exact distance spectrum of
`[S(G)]^{K_m}_H ∨ {G₁∘, G₂•}`. -/
theorem thm3_5_distanceSpectrum_top_left {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph V}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ t_deg : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (μH : Fin (Fintype.card V) → ℝ)
    (hH :
      (H = ⊥ ∧ t_deg = 0 ∧ ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = 0) ∨
      (H = ⊤ ∧ t_deg = Fintype.card V - 1 ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = -1) ∨
      (H = G ∧ t_deg = r ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = G.adjEigenvalues i) ∨
      (H = Gᶜ ∧ t_deg = Fintype.card V - 1 - r ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = -1 - G.adjEigenvalues i)) :
    let m := Fintype.card G.edgeSet
    let n := Fintype.card V
    let p := Fintype.card V₁
    let q := Fintype.card V₂
    distanceSpectrum (doubleJoin G ⊤ H G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (p - 1) ↦ -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (q - 1) ↦ -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      Multiset.replicate (m - n) (-1 : ℝ) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {((-3 - μH idx) +
            Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
         ((-3 - μH idx) -
            Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) +
      (thm3_5QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots := by
  intro m n p q
  obtain ⟨hn3, ht_ne, hdeg, h2m, hn_ne⟩ := regular_two_le_setup hG hr
  have hrep : (-1 : ℝ) + 0 * (-2) = -1 := by ring
  rcases hH with ⟨rfl, rfl, hμ⟩ | ⟨rfl, rfl, hμ⟩ | ⟨hH_eq, ht_eq, hμ⟩ | ⟨rfl, rfl, hμ⟩
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊤) (H₂ := ⊥) hG hr hG₁ hG₂
      1 (-1) 0 2 (-2) 0 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_left ⊥ hdeg,
          two_ones_sub_adjMatrix_top (Fintype.equivFin G.edgeSet).symm
            ((G.lineGraph.adjMatrix ℝ).reindex _ _),
          two_ones_sub_adjMatrix_bot (Fintype.equivFin V).symm
            ((G.adjMatrix ℝ).reindex _ _)])
    dsimp only at hspec
    rw [hspec, hrep]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-2 + 0 * G.adjEigenvalues idx)) +
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-2 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-2 + 0 * G.adjEigenvalues idx)) -
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-2 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idx) +
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
           ((-3 - μH idx) -
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      dsimp only; rw [hμ _ hne]; exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (1 * (m : ℝ) + -1 + 0 * (2 * (r : ℝ) - 2))
            (2 * (n : ℝ) + -2 + 0 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_5QuotientMatrix m n p q r r₁ r₂ 0 :=
      partitionedQuotientMatrix_eq_of_row10 hn_ne (by ring) (by ring) (by simp; ring)
        (by linear_combination -1 * h2m)
    rw [hquad, hQ]
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊤) (H₂ := ⊤) hG hr hG₁ hG₂
      1 (-1) 0 1 (-1) 0 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_left ⊤ hdeg,
          two_ones_sub_adjMatrix_top (Fintype.equivFin G.edgeSet).symm
            ((G.lineGraph.adjMatrix ℝ).reindex _ _),
          two_ones_sub_adjMatrix_top (Fintype.equivFin V).symm
            ((G.adjMatrix ℝ).reindex _ _)])
    dsimp only at hspec
    rw [hspec, hrep]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) +
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) -
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idx) +
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
           ((-3 - μH idx) -
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      dsimp only; rw [hμ _ hne]; exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (1 * (m : ℝ) + -1 + 0 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 0 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_5QuotientMatrix m n p q r r₁ r₂ (n - 1) := by
      have h1n : 1 ≤ n := by omega
      exact partitionedQuotientMatrix_eq_of_row10 hn_ne (by ring) (by ring)
        (by rw [Nat.cast_sub h1n, Nat.cast_one]; ring) (by linear_combination -1 * h2m)
    rw [hquad, hQ]
  · cases hH_eq.symm
    cases ht_eq
    have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊤) (H₂ := G) hG hr hG₁ hG₂
      1 (-1) 0 2 (-2) (-1) 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_left G hdeg,
          two_ones_sub_adjMatrix_top (Fintype.equivFin G.edgeSet).symm
            ((G.lineGraph.adjMatrix ℝ).reindex _ _),
          two_ones_sub_adjMatrix_self (Fintype.equivFin V).symm])
    dsimp only at hspec
    rw [hspec, hrep]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-2 + -1 * G.adjEigenvalues idx)) +
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-2 + -1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-2 + -1 * G.adjEigenvalues idx)) -
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-2 + -1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idx) +
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
           ((-3 - μH idx) -
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      dsimp only; rw [hμ _ hne]; exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (1 * (m : ℝ) + -1 + 0 * (2 * (r : ℝ) - 2))
            (2 * (n : ℝ) + -2 + -1 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_5QuotientMatrix m n p q r r₁ r₂ r :=
      partitionedQuotientMatrix_eq_of_row10 hn_ne (by ring) (by ring) (by ring)
        (by linear_combination -1 * h2m)
    rw [hquad, hQ]
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊤) (H₂ := Gᶜ) hG hr hG₁ hG₂
      1 (-1) 0 1 (-1) 1 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_left Gᶜ hdeg,
          two_ones_sub_adjMatrix_top (Fintype.equivFin G.edgeSet).symm
            ((G.lineGraph.adjMatrix ℝ).reindex _ _),
          two_ones_sub_adjMatrix_compl (Fintype.equivFin V).symm])
    dsimp only at hspec
    rw [hspec, hrep]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) +
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 1 * G.adjEigenvalues idx)) -
              Real.sqrt (((-1 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 1 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idx) +
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
           ((-3 - μH idx) -
              Real.sqrt ((μH idx + 1) ^ 2 + 4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      dsimp only; rw [hμ _ hne]; exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (1 * (m : ℝ) + -1 + 0 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 1 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_5QuotientMatrix m n p q r r₁ r₂ (n - 1 - r) := by
      have h1n : 1 ≤ n := by omega
      have hrn : r ≤ n - 1 := by have := degree_succ_le_card_of_regular hG; omega
      exact partitionedQuotientMatrix_eq_of_row10 hn_ne (by ring) (by ring)
        (by rw [Nat.cast_sub hrn, Nat.cast_sub h1n, Nat.cast_one]; ring)
        (by linear_combination -1 * h2m)
    rw [hquad, hQ]

/-- **Theorem 3.5 (sorted `H.adjEigenvalues` corollary for `H ∈ {⊥, ⊤, G}`)**
(`Distance_spectra_of_some_double_join.tex:313-327`):
When `H ∈ {⊥, ⊤, G}`, the SVD-aligned eigenvalues `μH` coincide identically with the sorted
non-increasing `H.adjEigenvalues`. -/
theorem thm3_5_distanceSpectrum_top_left_of_bot_top_or_self {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [instG : DecidableRel G.Adj]
    {H : SimpleGraph V} [instH : DecidableRel H.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ t_deg : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hH_reg : H.IsRegularOfDegree t_deg)
    (hH : H = ⊥ ∨ H = ⊤ ∨ H = G) :
    let m := Fintype.card G.edgeSet
    let n := Fintype.card V
    let p := Fintype.card V₁
    let q := Fintype.card V₂
    distanceSpectrum (doubleJoin G ⊤ H G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (p - 1) ↦ -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (q - 1) ↦ -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      Multiset.replicate (m - n) (-1 : ℝ) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idx : Fin n := ⟨i.1 + 1, by omega⟩
        {((-3 - H.adjEigenvalues idx) +
            Real.sqrt ((H.adjEigenvalues idx + 1) ^ 2 +
              4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
         ((-3 - H.adjEigenvalues idx) -
            Real.sqrt ((H.adjEigenvalues idx + 1) ^ 2 +
              4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) +
      (thm3_5QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let iBot : DecidableRel (⊥ : SimpleGraph V).Adj := inferInstance
  let iTop : DecidableRel (⊤ : SimpleGraph V).Adj := inferInstance
  rcases hH with rfl | rfl | hself
  · have hinst : instH = iBot := Subsingleton.elim _ _
    subst hinst
    have ht0 : t_deg = 0 := by simpa using (hH_reg v₀).symm
    exact thm3_5_distanceSpectrum_top_left hG hr hG₁ hG₂
      (⊥ : SimpleGraph V).adjEigenvalues
      (Or.inl ⟨rfl, ht0, fun i _ ↦ adjEigenvalues_bot i⟩)
  · have hinst : instH = iTop := Subsingleton.elim _ _
    subst hinst
    have ht_top : t_deg = Fintype.card V - 1 :=
      (hH_reg v₀).symm.trans (SimpleGraph.IsRegularOfDegree.top v₀)
    exact thm3_5_distanceSpectrum_top_left hG hr hG₁ hG₂
      (⊤ : SimpleGraph V).adjEigenvalues
      (Or.inr (Or.inl ⟨rfl, ht_top, fun i hi ↦ adjEigenvalues_top_of_ne_zero i hi⟩))
  · cases hself.symm
    have hinst : instH = instG := Subsingleton.elim _ _
    subst hinst
    have ht_self : t_deg = r := (hH_reg v₀).symm.trans (hG v₀)
    exact thm3_5_distanceSpectrum_top_left hG hr hG₁ hG₂ G.adjEigenvalues
      (Or.inr (Or.inr (Or.inl ⟨rfl, ht_self, fun _ _ ↦ rfl⟩)))

/-- **Figure 1.1 instantiation** (`Distance_spectra_of_some_double_join.tex:95-98`):
The concrete `15`-vertex double join `[S(C_4)]^{K_4}_{\overline{K_4}} ∨ {C_3, K_4}` is connected,
has diameter `3`, and its distance spectrum is given directly by Theorem 3.5 (`H = ⊥`, `t = 0`). -/
theorem fig1_1_doubleJoin_example :
    let G := SimpleGraph.cycleGraph 4
    let G₁ := SimpleGraph.cycleGraph 3
    let G₂ : SimpleGraph (Fin 4) := ⊤
    let Γ := doubleJoin G ⊤ ⊥ G₁ G₂
    Fintype.card ((G.edgeSet ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 4)) = 15 ∧
    Γ.Connected ∧
    Γ.diam = 3 ∧
    distanceSpectrum Γ =
      ((Finset.univ.val.map fun i : Fin (Fintype.card (Fin 3) - 1) ↦
          -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (Fintype.card (Fin 4) - 1) ↦
          -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      (Finset.univ.val.bind fun i : Fin (Fintype.card (Fin 4) - 1) ↦
        let idx : Fin (Fintype.card (Fin 4)) := ⟨i.1 + 1, by omega⟩
        {(-3 + Real.sqrt (1 + 4 * G.adjEigenvalues idx + 8)) / 2,
         (-3 - Real.sqrt (1 + 4 * G.adjEigenvalues idx + 8)) / 2}) +
      (thm3_5QuotientMatrix 4 4 3 4 2 2 3 0).charpoly.roots := by
  intro G G₁ G₂ Γ
  have hG : G.IsRegularOfDegree 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  have hG₁ : G₁.IsRegularOfDegree 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  have hG₂ : G₂.IsRegularOfDegree 3 := SimpleGraph.IsRegularOfDegree.top
  have hm : Fintype.card G.edgeSet = 4 := by
    have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
    rw [Fintype.card_fin] at h2m
    omega
  refine ⟨?_, doubleJoin_connected_of_regular ⊤ ⊥ G₁ G₂ hG (by omega),
    doubleJoin_diam_eq_three_of_regular ⊤ ⊥ G₁ G₂ hG (by omega), ?_⟩
  · simp [hm]
  · have hspec := thm3_5_distanceSpectrum_top_left_of_bot_top_or_self
      (G := G) (H := (⊥ : SimpleGraph (Fin 4))) (G₁ := G₁) (G₂ := G₂)
      hG (by omega) hG₁ hG₂ SimpleGraph.IsRegularOfDegree.bot (Or.inl rfl)
    dsimp only at hspec
    change distanceSpectrum (doubleJoin G ⊤ ⊥ G₁ G₂) = _
    rw [hspec]
    simp only [hm, Fintype.card_fin, Nat.sub_self, Multiset.replicate_zero, add_zero,
      adjEigenvalues_bot, sub_zero, zero_add, one_pow, Nat.cast_ofNat,
      show (4 : ℝ) * 2 = 8 by norm_num]

/-- **Theorem 3.6 (sharp unified theorem)**
(`Distance_spectra_of_some_double_join.tex:349-362`):
For any nonempty `r`-regular graph `G` with `2 ≤ r`, nonempty `r₁`-regular `G₁` of order `p`,
nonempty `r₂`-regular `G₂` of order `q`, and `t_deg`-regular `H ∈ {⊥, G.lineGraph, G.lineGraphᶜ}`
with SVD-aligned eigenvalues `μH : Fin m → ℝ`, gives the exact distance spectrum of
`[S(G)]^H_{K_n} ∨ {G₁∘, G₂•}`. -/
theorem thm3_6_distanceSpectrum_top_right {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph G.edgeSet}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ t_deg : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (μH : Fin (Fintype.card G.edgeSet) → ℝ)
    (hH :
      (H = ⊥ ∧ t_deg = 0 ∧ ∀ i, μH i = 0) ∨
      (H = G.lineGraph ∧ t_deg = 2 * r - 2 ∧
        ∀ i : Fin (Fintype.card G.edgeSet),
          μH i = if h : i.1 < Fintype.card V then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2) ∨
      (H = G.lineGraphᶜ ∧ t_deg = Fintype.card G.edgeSet - 1 - (2 * r - 2) ∧
        ∀ i : Fin (Fintype.card G.edgeSet),
          μH i = if h : i.1 < Fintype.card V then 1 - (r : ℝ) - G.adjEigenvalues ⟨i.1, h⟩ else 1)) :
    let m := Fintype.card G.edgeSet
    let n := Fintype.card V
    let p := Fintype.card V₁
    let q := Fintype.card V₂
    distanceSpectrum (doubleJoin G H ⊤ G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (p - 1) ↦ -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (q - 1) ↦ -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      (Finset.univ.val.map fun idx : Fin (m - n) ↦
        -(2 + μH ⟨n + idx.1, by have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩)) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        let idxV : Fin n := ⟨i.1 + 1, by omega⟩
        let idxE : Fin m :=
          ⟨i.1 + 1, by have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩
        {((-3 - μH idxE) +
            Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2,
         ((-3 - μH idxE) -
            Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2}) +
      (thm3_6QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots := by
  intro m n p q
  have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
  obtain ⟨hn3, ht_ne, hdeg, h2m, hn_ne⟩ := regular_two_le_setup hG hr
  rcases hH with ⟨rfl, rfl, hμ⟩ | ⟨rfl, rfl, hμ⟩ | ⟨rfl, rfl, hμ⟩
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := ⊥) (H₂ := ⊤) hG hr hG₁ hG₂
      2 (-2) 0 1 (-1) 0 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_right ⊥ hdeg,
          two_ones_sub_adjMatrix_bot (Fintype.equivFin G.edgeSet).symm
            ((G.lineGraph.adjMatrix ℝ).reindex _ _),
          two_ones_sub_adjMatrix_top (Fintype.equivFin V).symm
            ((G.adjMatrix ℝ).reindex _ _)])
    dsimp only at hspec
    rw [hspec]
    have hextra :
        Multiset.replicate (m - n) ((-2 : ℝ) + 0 * (-2)) =
          Finset.univ.val.map fun idx : Fin (m - n) ↦ -(2 + μH ⟨n + idx.1, by omega⟩) := by
      simp_rw [hμ, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
      congr 1; ring
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) +
              Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) -
              Real.sqrt (((-2 + 0 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idxV : Fin n := ⟨i.1 + 1, by omega⟩
          let idxE : Fin m := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idxE) +
              Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2,
           ((-3 - μH idxE) -
              Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i; dsimp only; rw [hμ]; exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (2 * (m : ℝ) + -2 + 0 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 0 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_6QuotientMatrix m n p q r r₁ r₂ 0 :=
      partitionedQuotientMatrix_eq_of_row10 hn_ne (by simp; ring) (by ring) (by ring)
        (by linear_combination -1 * h2m)
    rw [hextra, hquad, hQ]
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := G.lineGraph) (H₂ := ⊤) hG hr hG₁ hG₂
      2 (-2) (-1) 1 (-1) 0 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_right G.lineGraph hdeg,
          two_ones_sub_adjMatrix_self (Fintype.equivFin G.edgeSet).symm,
          two_ones_sub_adjMatrix_top (Fintype.equivFin V).symm
            ((G.adjMatrix ℝ).reindex _ _)])
    dsimp only at hspec
    rw [hspec]
    have hextra :
        Multiset.replicate (m - n) ((-2 : ℝ) + (-1) * (-2)) =
          Finset.univ.val.map fun idx : Fin (m - n) ↦ -(2 + μH ⟨n + idx.1, by omega⟩) := by
      have hconst : ∀ idx : Fin (m - n),
          -(2 + μH ⟨n + idx.1, by omega⟩) = (-2 : ℝ) + (-1) * (-2) := by
        intro idx
        have hnot : ¬(n + idx.1 < Fintype.card V) := by omega
        rw [hμ]; simp only [hnot, ↓reduceDIte]; ring
      simp_rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) +
              Real.sqrt (((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) -
              Real.sqrt (((-2 + -1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idxV : Fin n := ⟨i.1 + 1, by omega⟩
          let idxE : Fin m := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idxE) +
              Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2,
           ((-3 - μH idxE) -
              Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i
      have hlt : i.1 + 1 < Fintype.card V := by omega
      dsimp only; rw [hμ]; simp only [hlt, ↓reduceDIte]
      exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (2 * (m : ℝ) + -2 + -1 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 0 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_6QuotientMatrix m n p q r r₁ r₂ (2 * r - 2) := by
      have h2r : 2 ≤ 2 * r := by omega
      exact partitionedQuotientMatrix_eq_of_row10 hn_ne
        (by rw [Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]; ring)
        (by ring) (by ring) (by linear_combination -1 * h2m)
    rw [hextra, hquad, hQ]
  · have hspec := master_doubleJoin_distanceSpectrum (H₁ := G.lineGraphᶜ) (H₂ := ⊤) hG hr hG₁ hG₂
      1 (-1) 1 1 (-1) 0 2 (-1) ht_ne (by
        dsimp only
        rw [reindex_distanceMatrix_doubleJoin_top_right G.lineGraphᶜ hdeg,
          two_ones_sub_adjMatrix_compl (Fintype.equivFin G.edgeSet).symm,
          two_ones_sub_adjMatrix_top (Fintype.equivFin V).symm
            ((G.adjMatrix ℝ).reindex _ _)])
    dsimp only at hspec
    rw [hspec]
    have hextra :
        Multiset.replicate (m - n) ((-1 : ℝ) + 1 * (-2)) =
          Finset.univ.val.map fun idx : Fin (m - n) ↦ -(2 + μH ⟨n + idx.1, by omega⟩) := by
      have hconst : ∀ idx : Fin (m - n),
          -(2 + μH ⟨n + idx.1, by omega⟩) = (-1 : ℝ) + 1 * (-2) := by
        intro idx
        have hnot : ¬(n + idx.1 < Fintype.card V) := by omega
        rw [hμ]; simp only [hnot, ↓reduceDIte]; ring
      simp_rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
    have hquad :
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idx : Fin n := ⟨i.1 + 1, by omega⟩
          {(((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) +
              Real.sqrt (((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2,
           (((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) + (-1 + 0 * G.adjEigenvalues idx)) -
              Real.sqrt (((-1 + 1 * (G.adjEigenvalues idx + (r : ℝ) - 2)) -
                (-1 + 0 * G.adjEigenvalues idx)) ^ 2 +
                4 * (-1 : ℝ) ^ 2 * (G.adjEigenvalues idx + (r : ℝ)))) / 2}) =
        (Finset.univ.val.bind fun i : Fin (n - 1) ↦
          let idxV : Fin n := ⟨i.1 + 1, by omega⟩
          let idxE : Fin m := ⟨i.1 + 1, by omega⟩
          {((-3 - μH idxE) +
              Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2,
           ((-3 - μH idxE) -
              Real.sqrt ((μH idxE + 1) ^ 2 + 4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2}) := by
      congr 1; funext i
      have hlt : i.1 + 1 < Fintype.card V := by omega
      dsimp only; rw [hμ]; simp only [hlt, ↓reduceDIte]
      exact pair_div_two_congr (by ring) (by ring)
    have hQ :
        partitionedQuotientMatrix (1 * (m : ℝ) + -1 + 1 * (2 * (r : ℝ) - 2))
            (1 * (n : ℝ) + -1 + 0 * (r : ℝ))
            (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) (2 * ((q : ℝ) - 1) - (r₂ : ℝ))
            m n p q 1 2 3 (2 * (n : ℝ) + 2 * -1) =
          thm3_6QuotientMatrix m n p q r r₁ r₂ (m - 1 - (2 * r - 2)) := by
      have hm_le := two_mul_degree_sub_one_le_card_edgeSet hG hr
      have h2r : 2 ≤ 2 * r := by omega
      have h1m : 1 ≤ m := by omega
      have hsub : 2 * r - 2 ≤ m - 1 := by omega
      exact partitionedQuotientMatrix_eq_of_row10 hn_ne
        (by rw [Nat.cast_sub hsub, Nat.cast_sub h1m, Nat.cast_sub h2r]; push_cast; ring)
        (by ring) (by ring) (by linear_combination -1 * h2m)
    rw [hextra, hquad, hQ]

/-- **Theorem 3.6 (sorted `H.adjEigenvalues` corollary for `H ∈ {⊥, G.lineGraph}`)**
(`Distance_spectra_of_some_double_join.tex:349-362`):
When `H = ⊥` or `H = G.lineGraph`, the SVD-aligned eigenvalues `μH` coincide identically with the
sorted non-increasing `H.adjEigenvalues`. -/
theorem thm3_6_distanceSpectrum_top_right_of_bot_or_lineGraph {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph G.edgeSet} [instH : DecidableRel H.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r r₁ r₂ t_deg : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hH_reg : H.IsRegularOfDegree t_deg)
    (hH : H = ⊥ ∨ H = G.lineGraph) :
    distanceSpectrum (doubleJoin G H ⊤ G₁ G₂) =
      ((Finset.univ.val.map fun i : Fin (Fintype.card V₁ - 1) ↦
          -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
        (Finset.univ.val.map fun j : Fin (Fintype.card V₂ - 1) ↦
          -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
      (Finset.univ.val.map fun idx : Fin (Fintype.card G.edgeSet - Fintype.card V) ↦
        -(2 + H.adjEigenvalues
          ⟨Fintype.card V + idx.1, by
            have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩)) +
      (Finset.univ.val.bind fun i : Fin (Fintype.card V - 1) ↦
        let idxV : Fin (Fintype.card V) := ⟨i.1 + 1, by omega⟩
        let idxE : Fin (Fintype.card G.edgeSet) :=
          ⟨i.1 + 1, by have := card_le_card_edgeSet_of_two_le_degree hG hr; omega⟩
        {((-3 - H.adjEigenvalues idxE) +
            Real.sqrt ((H.adjEigenvalues idxE + 1) ^ 2 +
              4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2,
         ((-3 - H.adjEigenvalues idxE) -
            Real.sqrt ((H.adjEigenvalues idxE + 1) ^ 2 +
              4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2}) +
      (thm3_6QuotientMatrix (Fintype.card G.edgeSet) (Fintype.card V) (Fintype.card V₁)
        (Fintype.card V₂) r r₁ r₂ t_deg).charpoly.roots :=
  thm3_6_distanceSpectrum_top_right hG hr hG₁ hG₂ H.adjEigenvalues
    (bot_or_lineGraph_svd_profile hG hr hH_reg hH)

end Papers.arxiv_2209_11440
