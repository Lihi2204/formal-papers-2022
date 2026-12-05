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

public import Papers.arxiv_2209_11440.DoubleJoinCounterexamples

/-!
# Families of Distance Equienergetic Double-Join Graphs (Section 4)

This module formalizes Section 4 (`Distance_spectra_of_some_double_join.tex:384-405`) of
Rakshith B. R. and B. J. Manjunatha (`arXiv:2209.11440v1`):

1. Structural properties of `IsCyclePartition`, `cycleUnionGraph`, and `InCycleUnionFamily`
   (`card_cycleUnionVertex`, `cycleUnionGraph_isRegularOfDegree_two`, `inCycleUnionFamily_props`).
2. Zero-trace identity `sum_adjEigenvalues_eq_zero_of_regular` and the core energy-cancellation
   identity `sum_abs_shifted_nonPerron_of_two_regular` (`L401-404`):
   `∑_{i=2}^p |-(λ_i(K) + 2)| = 2p - 4` for every nonempty `2`-regular graph `K` of order `p`.
3. **Theorem 4.1 (i)–(iv)** (`L388-399`) across all four double-join families and both `G₁ ∈ C(𝒫_p)`
   and `G₂ ∈ C(𝒫_q)` variations.
4. **Joint-hypothesis non-vacuity witness (`R17`)**:
   `noncospectral_nonisomorphic_distanceEquienergetic_diam_three_witness`, constructing two
   explicit `17`-vertex double-join graphs `Γ₁` (using `C_6 ∈ C(𝒫_6)`) and `Γ₂` (using
   `C_3 ⊔ C_3 ∈ C(𝒫_6)`) that are connected, have diameter `3`, are distance equienergetic, and
   are provably non-cospectral (`distanceSpectrum Γ₁ ≠ distanceSpectrum Γ₂`) and non-isomorphic
   (`IsEmpty (Γ₁ ≃g Γ₂)`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

/-! ### 1. Cardinality and `2`-regularity of cycle-partition families `C(𝒫_n)` -/

/-- The vertex count of `cycleUnionGraph parts` equals `parts.sum`. -/
theorem card_cycleUnionVertex (parts : List ℕ) :
    Fintype.card (CycleUnionVertex parts) = parts.sum := by
  simp

/-- Every integer `n` admitting a cycle partition `IsCyclePartition n parts` satisfies `3 ≤ n`. -/
theorem three_le_of_isCyclePartition {n : ℕ} {parts : List ℕ} (h : IsCyclePartition n parts) :
    3 ≤ n := by
  rcases h with ⟨hne, hge3, hsum⟩
  cases parts with
  | nil => exact False.elim (hne rfl)
  | cons c cs =>
    have hc : 3 ≤ c := hge3 c List.mem_cons_self
    rw [List.sum_cons] at hsum
    omega

/-- Whenever every part has size `≥ 3`, `cycleUnionGraph parts` is `2`-regular. -/
theorem cycleUnionGraph_isRegularOfDegree_two {parts : List ℕ}
    (hge3 : ∀ c ∈ parts, 3 ≤ c) :
    (cycleUnionGraph parts).IsRegularOfDegree 2 := by
  have hdeg_gen : ∀ (m : ℕ), 3 ≤ m → ∀ z : Fin m, (SimpleGraph.cycleGraph m).degree z = 2 := by
    intro m hm z
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 3 := ⟨m - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  rintro ⟨i, x⟩
  rw [← (cycleUnionGraph parts).card_neighborFinset_eq_degree]
  have hc3 : 3 ≤ parts.get i := hge3 (parts.get i) (List.get_mem parts i)
  have hbij :
      ((cycleUnionGraph parts).neighborFinset ⟨i, x⟩).card =
        ((SimpleGraph.cycleGraph (parts.get i)).neighborFinset x).card := by
    symm
    apply Finset.card_bij (fun (y : Fin (parts.get i)) _ ↦ (⟨i, y⟩ : CycleUnionVertex parts))
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact (cycleUnionGraph_adj_mk parts i x y).mpr hy
    · intro y₁ _ y₂ _ h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · rintro ⟨j, y⟩ hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      rcases hj with ⟨hij, hadj⟩
      dsimp only at hij hadj
      subst hij
      exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  rw [hbij, (SimpleGraph.cycleGraph (parts.get i)).card_neighborFinset_eq_degree]
  exact hdeg_gen (parts.get i) hc3 x

/-- Graph isomorphisms preserve vertex degrees. -/
private lemma degree_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {K₁ : SimpleGraph W₁} [DecidableRel K₁.Adj]
    {K₂ : SimpleGraph W₂} [DecidableRel K₂.Adj]
    (e : K₁ ≃g K₂) (v : W₁) :
    K₁.degree v = K₂.degree (e v) := by
  rw [← K₁.card_neighborFinset_eq_degree, ← K₂.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun u _ ↦ e u)
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact e.map_rel_iff.mpr hu
  · intro _ _ _ _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact hw

/-- Every graph `K` in `C(𝒫_n)` has order `n` (`3 ≤ n`, hence `Nonempty`) and is `2`-regular. -/
theorem inCycleUnionFamily_props {n : ℕ} {W : Type*} [Fintype W]
    {K : SimpleGraph W} [DecidableRel K.Adj] (hK : InCycleUnionFamily n K) :
    Fintype.card W = n ∧ 3 ≤ n ∧ K.IsRegularOfDegree 2 := by
  rcases hK with ⟨parts, hpart, ⟨e⟩⟩
  have hn3 : 3 ≤ n := three_le_of_isCyclePartition hpart
  have hcard : Fintype.card W = n := by
    rw [Fintype.card_congr e.toEquiv, card_cycleUnionVertex, hpart.2.2]
  have hreg_cu := cycleUnionGraph_isRegularOfDegree_two hpart.2.1
  have hreg : K.IsRegularOfDegree 2 := fun v ↦ (degree_eq_of_iso e v).trans (hreg_cu (e v))
  exact ⟨hcard, hn3, hreg⟩

/-! ### 2. Sum of eigenvalues and universal `2p - 4` energy contribution -/

/-- The sum of all adjacency eigenvalues of any nonempty regular simple graph is `0`. -/
theorem sum_adjEigenvalues_eq_zero_of_regular {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {K : SimpleGraph W} [DecidableRel K.Adj] {r : ℕ}
    (hK : K.IsRegularOfDegree r) :
    ∑ j : Fin (Fintype.card W), K.adjEigenvalues j = 0 := by
  let k := Fintype.card W
  have hk : 0 < k := Fintype.card_pos
  let eW : Fin k ≃ W := (Fintype.equivFin W).symm
  obtain ⟨P, hP_orth, _, hK_eq⟩ := exists_sorted_orthogonal_eigenbasis_regular hk eW rfl hK
  have htr_lhs : Matrix.trace ((K.adjMatrix ℝ).reindex eW.symm eW.symm) = 0 := by
    simp [Matrix.trace]
  have hPtP : Pᵀ * P = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have htr_rhs :
      Matrix.trace (P * Matrix.diagonal (fun j : Fin k ↦ K.adjEigenvalues j) * Pᵀ) =
        ∑ j : Fin k, K.adjEigenvalues j := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPtP, Matrix.one_mul, Matrix.trace_diagonal]
  have heq := congrArg Matrix.trace hK_eq
  simp only [finCongr_refl, Equiv.refl_apply] at heq
  linarith

/-- **Key energy identity (`Distance_spectra_of_some_double_join.tex:401-404`)**:
For any nonempty `2`-regular graph `K` on `W` (`p = Fintype.card W`), the sum of `|-(λ_i(K) + 2)|`
over non-Perron indices `i = 2, …, p` equals `2p - 4`, independent of the spectrum of `K`. -/
theorem sum_abs_shifted_nonPerron_of_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : K.IsRegularOfDegree 2) :
    (((Finset.univ.val.map fun i : Fin (Fintype.card W - 1) ↦
        -(K.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)).map abs).sum) =
      2 * (Fintype.card W : ℝ) - 4 := by
  let p := Fintype.card W
  have hp : 0 < p := Fintype.card_pos
  have habs :
      (((Finset.univ.val.map fun i : Fin (p - 1) ↦
          -(K.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)).map abs).sum) =
        ∑ i : Fin (p - 1), (K.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2) := by
    simp only [Multiset.map_map, Function.comp_apply, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_neg]
    exact abs_of_nonneg (by simpa using adjEigenvalues_add_degree_nonneg hK ⟨i.1 + 1, by omega⟩)
  rw [habs]
  have hpred : (p - 1) + 1 = p := Nat.sub_add_cancel hp
  have hsplit :
      (∑ j : Fin p, (K.adjEigenvalues j + 2)) =
        (K.adjEigenvalues ⟨0, hp⟩ + 2) +
          ∑ i : Fin (p - 1), (K.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2) := by
    rw [← Fin.sum_congr' (fun j : Fin p ↦ K.adjEigenvalues j + 2) hpred, Fin.sum_univ_succ]
    rfl
  have htotal : (∑ j : Fin p, (K.adjEigenvalues j + 2)) = 2 * (p : ℝ) := by
    rw [Finset.sum_add_distrib, sum_adjEigenvalues_eq_zero_of_regular hK]
    simp [p, mul_comm]
  have h0 : K.adjEigenvalues ⟨0, hp⟩ = 2 := by simpa using adjEigenvalues_zero_eq_degree hK
  linarith

/-! ### 3. `1`-regular base graph helpers (`r = 1`) for Theorem 4.1 -/

private lemma orth_mul_tr_equi {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : U * Uᵀ = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff]

private lemma orth_tr_mul_equi {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : Uᵀ * U = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff']

private lemma lineGraph_eq_bot_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) :
    G.lineGraph = ⊥ := by
  classical
  ext e₁ e₂
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  have hmem_nbr : ∀ e : G.edgeSet, v ∈ (e : Sym2 V) →
      ∃ w ∈ G.neighborFinset v, (e : Sym2 V) = s(v, w) := by
    intro e hv
    obtain ⟨x, y, hxy, hadj_e⟩ := exists_endpoints_of_edge e
    rw [hxy, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_e, hxy⟩
    · exact ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_e.symm,
        hxy.trans Sym2.eq_swap⟩
  obtain ⟨w₁, hw₁, he₁⟩ := hmem_nbr e₁ hv₁
  obtain ⟨w₂, hw₂, he₂⟩ := hmem_nbr e₂ hv₂
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext (he₁.trans (by rw [h]; exact he₂.symm)))
  have hcard : 2 ≤ (G.neighborFinset v).card := by
    have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hw_ne).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, hG v] at hcard
  omega

private lemma two_ones_sub_edge_r1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    {H : SimpleGraph G.edgeSet} [DecidableRel H.Adj]
    (hH : H = ⊥ ∨ H = G.lineGraph ∨ H = G.lineGraphᶜ) :
    let m := Fintype.card G.edgeSet
    let eE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
    ∃ aJ aI : ℝ,
      (2 : ℝ) • (onesMatrix (Fin m) (Fin m) - 1) - (H.adjMatrix ℝ).reindex eE.symm eE.symm =
        aJ • onesMatrix (Fin m) (Fin m) + aI • 1 := by
  classical
  intro m eE
  have hL_bot : G.lineGraph = ⊥ := lineGraph_eq_bot_of_isRegularOfDegree_one hG
  rcases hH with rfl | rfl | rfl
  · refine ⟨2, -2, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · refine ⟨2, -2, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij, SimpleGraph.adjMatrix_apply, hL_bot]
  · refine ⟨1, -1, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : eE i ≠ eE j := eE.injective.ne hij
      simp [hij, hne, SimpleGraph.adjMatrix_apply, hL_bot]
      ring

private lemma two_ones_sub_vert_r1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H = ⊥ ∨ H = ⊤ ∨ H = G ∨ H = Gᶜ) :
    let n := Fintype.card V
    let eV : Fin n ≃ V := (Fintype.equivFin V).symm
    ∃ bJ bI bA : ℝ,
      (2 : ℝ) • (onesMatrix (Fin n) (Fin n) - 1) - (H.adjMatrix ℝ).reindex eV.symm eV.symm =
        bJ • onesMatrix (Fin n) (Fin n) + bI • 1 +
          bA • (G.adjMatrix ℝ).reindex eV.symm eV.symm := by
  classical
  intro n eV
  rcases hH with rfl | rfl | hself | rfl
  · refine ⟨2, -2, 0, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · refine ⟨1, -1, 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : eV i ≠ eV j := eV.injective.ne hij
      simp [hij, hne, SimpleGraph.adjMatrix_apply]
      ring
  · cases hself.symm
    refine ⟨2, -2, -1, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : G.Adj (eV i) (eV j) <;> simp [hij, hadj, SimpleGraph.adjMatrix_apply]
      ring
  · refine ⟨1, -1, 1, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : eV i ≠ eV j := eV.injective.ne hij
      by_cases hadj : G.Adj (eV i) (eV j) <;>
        simp [hij, hne, hadj, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj] <;> norm_num

private lemma ht_ne_of_deg_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    {cJ cM : ℝ} (hcJ : 0 < cJ) (hsum : 0 < cJ + cM) :
    cJ * (Fintype.card G.edgeSet : ℝ) + cM ≠ 0 := by
  have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hm : (1 : ℝ) ≤ Fintype.card G.edgeSet := by
    exact_mod_cast (by omega : 1 ≤ Fintype.card G.edgeSet)
  nlinarith

private lemma reindex_transpose_incMatrix_mul_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {m n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (hG : G.IsRegularOfDegree 1) :
    let M₀ : Matrix (Fin m) (Fin n) ℝ := (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm
    M₀ᵀ * M₀ = (G.adjMatrix ℝ).reindex eV.symm eV.symm + 1 := by
  ext j₁ j₂
  have h1 := congrFun (congrFun (transpose_edgeVertexIncMatrix_mul hG) (eV j₁)) (eV j₂)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Nat.cast_one, one_smul,
    eV.injective.eq_iff] at h1 ⊢
  rw [← h1]
  exact Equiv.sum_comp eE (fun e ↦ edgeVertexIncMatrix G ℝ e (eV j₁) *
    edgeVertexIncMatrix G ℝ e (eV j₂))

private lemma onesMatrix_mulVec_orth_col {k : ℕ} (hk : 0 < k) {U : Matrix (Fin k) (Fin k) ℝ}
    (hU_orth : U ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hU_col0 : (fun x ↦ U x ⟨0, hk⟩) = ((1 : ℝ) / Real.sqrt k) • onesVec (Fin k))
    (j : Fin k) :
    onesMatrix (Fin k) (Fin k) *ᵥ (fun x ↦ U x j) =
      (if (j : ℕ) = 0 then (k : ℝ) else 0) • (fun x ↦ U x j) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  by_cases hj0 : (j : ℕ) = 0
  · have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj0
    have hj_vec : (fun x ↦ U x j) = ((1 : ℝ) / Real.sqrt k) • onesVec (Fin k) := by
      rw [hj_eq, hU_col0]
    simp only [hj0, ↓reduceIte, hj_vec, Matrix.mulVec_smul]
    have h1 : onesMatrix (Fin k) (Fin k) *ᵥ onesVec (Fin k) = (k : ℝ) • onesVec (Fin k) := by
      ext x; simp [Matrix.mulVec, dotProduct]
    rw [h1, smul_comm]
  · have hj_ne : j ≠ ⟨0, hk⟩ := fun h ↦ hj0 (by simp [h])
    have hdot0 : onesVec (Fin k) ⬝ᵥ (fun x ↦ U x j) = 0 := by
      have hones_eq : onesVec (Fin k) = Real.sqrt k • fun x ↦ U x ⟨0, hk⟩ := by
        rw [hU_col0, smul_smul, mul_one_div_cancel hsk_ne, one_smul]
      rw [hones_eq, smul_dotProduct]
      have h1 := congrFun (congrFun (orth_tr_mul_equi hU_orth) ⟨0, hk⟩) j
      have h0 : (fun x ↦ U x ⟨0, hk⟩) ⬝ᵥ (fun x ↦ U x j) = 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hj_ne.symm,
          ↓reduceIte, dotProduct] using h1
      rw [h0, smul_zero]
    simp only [hj0, ↓reduceIte, zero_smul]
    ext x
    rw [onesVec_def] at hdot0
    simpa only [Matrix.mulVec, onesMatrix_apply, Pi.zero_apply] using hdot0

private lemma adjEigenvalues_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    (j : Fin (Fintype.card V)) :
    G.adjEigenvalues j = if j.1 < Fintype.card G.edgeSet then 1 else -1 := by
  let n := Fintype.card V
  let m := Fintype.card G.edgeSet
  have hn : 0 < n := Fintype.card_pos
  have h2m : 2 * m = n := (two_mul_card_edgeSet_eq_card_mul_degree hG).trans (mul_one _)
  let eE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let M₀ : Matrix (Fin m) (Fin n) ℝ := (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm
  let A_mat : Matrix (Fin n) (Fin n) ℝ := (G.adjMatrix ℝ).reindex eV.symm eV.symm
  have hL_bot : G.lineGraph = ⊥ := lineGraph_eq_bot_of_isRegularOfDegree_one hG
  have hMMt : M₀ * M₀ᵀ = (2 : ℝ) • 1 := by
    ext i₁ i₂
    have h1 := congrFun (congrFun (edgeVertexIncMatrix_mul_transpose G) (eE i₁)) (eE i₂)
    simp only [M₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, SimpleGraph.adjMatrix_apply, hL_bot, SimpleGraph.bot_adj,
      ↓reduceIte, zero_add, eE.injective.eq_iff] at h1 ⊢
    rw [← h1]
    exact Equiv.sum_comp eV (fun v ↦ edgeVertexIncMatrix G ℝ (eE i₁) v *
      edgeVertexIncMatrix G ℝ (eE i₂) v)
  have hMtM : M₀ᵀ * M₀ = A_mat + 1 := reindex_transpose_incMatrix_mul_deg_one eE eV hG
  have hsq_mat : (A_mat + 1) * (A_mat + 1) = (2 : ℝ) • (A_mat + 1) := by
    rw [← hMtM, Matrix.mul_assoc, ← Matrix.mul_assoc M₀, hMMt, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  obtain ⟨V_orth, hV_orth, _, hA_eq⟩ :=
    exists_sorted_orthogonal_eigenbasis_regular hn eV rfl hG
  have hA_eq' : A_mat = V_orth * Matrix.diagonal G.adjEigenvalues * V_orthᵀ := by
    simpa [A_mat] using hA_eq
  have hlam_pm : ∀ k : Fin n, G.adjEigenvalues k = 1 ∨ G.adjEigenvalues k = -1 := by
    intro k
    let v : Fin n → ℝ := fun x ↦ V_orth x k
    have hAv : A_mat *ᵥ v = G.adjEigenvalues k • v := by
      have hAV : A_mat * V_orth = V_orth * Matrix.diagonal G.adjEigenvalues := by
        rw [hA_eq', Matrix.mul_assoc, orth_tr_mul_equi hV_orth, Matrix.mul_one]
      ext x
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, mul_comm (G.adjEigenvalues k)] using congrFun (congrFun hAV x) k
    have hBv : (A_mat + 1) *ᵥ v = (G.adjEigenvalues k + 1) • v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hAv, add_smul, one_smul]
    have hsqv : (2 * (G.adjEigenvalues k + 1)) • v = (G.adjEigenvalues k + 1) ^ 2 • v := by
      calc (2 * (G.adjEigenvalues k + 1)) • v
          = ((A_mat + 1) * (A_mat + 1)) *ᵥ v := by
            rw [hsq_mat, Matrix.smul_mulVec, hBv, smul_smul]
        _ = (G.adjEigenvalues k + 1) ^ 2 • v := by
            rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, hBv, smul_smul, sq]
    have hvv : v ⬝ᵥ v = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct, v]
        using congrFun (congrFun (orth_tr_mul_equi hV_orth) k) k
    have hdot := congrArg (fun w ↦ v ⬝ᵥ w) hsqv
    simp only [dotProduct_smul, smul_eq_mul, hvv, mul_one] at hdot
    rcases mul_eq_zero.mp (by linarith : (G.adjEigenvalues k - 1) * (G.adjEigenvalues k + 1) = 0)
      with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ G.adjEigenvalues k = 1
  have hsum_all : ∑ k : Fin n, (G.adjEigenvalues k + 1) = 2 * (m : ℝ) := by
    rw [Finset.sum_add_distrib, sum_adjEigenvalues_eq_zero_of_regular hG, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast h2m.symm
  have hsum_split : ∑ k : Fin n, (G.adjEigenvalues k + 1) = 2 * (S₁.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ G.adjEigenvalues k = 1)]
    have h1 : ∑ k ∈ S₁, (G.adjEigenvalues k + 1) = 2 * (S₁.card : ℝ) := by
      have : ∑ k ∈ S₁, (G.adjEigenvalues k + 1) = ∑ _k ∈ S₁, (2 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]; norm_num
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬G.adjEigenvalues k = 1),
        (G.adjEigenvalues k + 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [(hlam_pm k).resolve_left (Finset.mem_filter.mp hk).2]; norm_num
    change ∑ k ∈ S₁, (G.adjEigenvalues k + 1) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬G.adjEigenvalues k = 1),
          (G.adjEigenvalues k + 1) = 2 * (S₁.card : ℝ)
    rw [h1, h0, add_zero]
  have hS₁_card : S₁.card = m := by
    have : (2 : ℝ) * (S₁.card : ℝ) = 2 * (m : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) this
  change G.adjEigenvalues j = if j.1 < m then 1 else -1
  by_cases hj : j.1 < m
  · simp only [hj, ↓reduceIte]
    by_contra hne1
    have hjm : G.adjEigenvalues j = -1 := (hlam_pm j).resolve_left hne1
    have hsub : S₁ ⊆ Finset.Iio j := by
      intro k hk
      rw [Finset.mem_Iio]
      have hk1 : G.adjEigenvalues k = 1 := (Finset.mem_filter.mp hk).2
      by_contra hge
      have hanti := G.adjEigenvalues_antitone (not_lt.mp hge)
      linarith
    have hle_m : m ≤ j.1 :=
      hS₁_card.symm.trans_le ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio j))
    omega
  · simp only [hj, ↓reduceIte]
    by_contra hnem1
    have hj1 : G.adjEigenvalues j = 1 := (hlam_pm j).resolve_right hnem1
    have hsub : Finset.Iic j ⊆ S₁ := by
      intro k hk
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      have hanti := G.adjEigenvalues_antitone (Finset.mem_Iic.mp hk)
      rcases hlam_pm k with h1 | hm1
      · exact h1
      · linarith
    have hle_m : j.1 + 1 ≤ m :=
      (Fin.card_Iic j).symm.trans_le ((Finset.card_le_card hsub).trans_eq hS₁_card)
    omega

private lemma exists_sharedSVD_of_degree_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V)
    (hcE : Fintype.card G.edgeSet = m) (hcV : Fintype.card V = n)
    (hG : G.IsRegularOfDegree 1)
    (aJ aI bJ bI bA cJ cM : ℝ) (ht_ne : cJ * (m : ℝ) + cM ≠ 0) :
    let A_mat : Matrix (Fin n) (Fin n) ℝ := (G.adjMatrix ℝ).reindex eV.symm eV.symm
    let M₀ : Matrix (Fin m) (Fin n) ℝ := (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm
    let B : Matrix (Fin n) (Fin n) ℝ := bJ • onesMatrix (Fin n) (Fin n) + bI • 1 + bA • A_mat
    let A : Matrix (Fin m) (Fin m) ℝ := aJ • onesMatrix (Fin m) (Fin m) + aI • 1
    let M' : Matrix (Fin n) (Fin m) ℝ := cJ • onesMatrix (Fin n) (Fin m) + cM • M₀ᵀ
    let lamG : Fin n → ℝ := fun j ↦ if j.1 < m then 1 else -1
    let aEig_fn : Fin n → ℝ := fun j ↦
      if (j : ℕ) = 0 then bJ * (n : ℝ) + bI + bA else bI + bA * lamG j
    let bEig_fn : Fin m → ℝ := fun k ↦ if (k : ℕ) = 0 then aJ * (m : ℝ) + aI else aI
    let σ_fn : Fin m → ℝ := fun k ↦
      if (k : ℕ) = 0 then (cJ * (m : ℝ) + cM) * Real.sqrt 2 else cM * Real.sqrt 2
    ∃ svd : SharedSVDDecomposition hm B A M',
      svd.t = cJ * (m : ℝ) + cM ∧
      svd.aEig = aEig_fn ∧
      svd.bEig = bEig_fn ∧
      svd.σ = σ_fn := by
  intro A_mat M₀ B A M' lamG aEig_fn bEig_fn σ_fn
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have h2m_nat : 2 * m = n := by
    have h2 := two_mul_card_edgeSet_eq_card_mul_degree hG
    rw [hcE, hcV, mul_one] at h2
    exact h2
  have h2m : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h2m_nat.symm
  obtain ⟨V_orth, hV_orth, hV_col0, hA_eq⟩ :=
    exists_sorted_orthogonal_eigenbasis_regular hn eV hcV hG
  have hlamG_eq : (fun j : Fin n ↦ G.adjEigenvalues (finCongr hcV.symm j)) = lamG := by
    funext j
    rw [adjEigenvalues_of_isRegularOfDegree_one hG]
    simp [lamG, hcE]
  have hA_eq' : A_mat = V_orth * Matrix.diagonal lamG * V_orthᵀ := by
    rw [← hlamG_eq]
    exact hA_eq
  have hMtM : M₀ᵀ * M₀ = A_mat + 1 := reindex_transpose_incMatrix_mul_deg_one eE eV hG
  have hMV_gram : (M₀ * V_orth)ᵀ * (M₀ * V_orth) = Matrix.diagonal (fun j ↦ lamG j + 1) := by
    have hdiag : Matrix.diagonal lamG + 1 = Matrix.diagonal (fun j ↦ lamG j + 1) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    calc
      (M₀ * V_orth)ᵀ * (M₀ * V_orth) = V_orthᵀ * (M₀ᵀ * M₀) * V_orth := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V_orthᵀ * (V_orth * Matrix.diagonal lamG * V_orthᵀ + 1) * V_orth := by
        rw [hMtM, hA_eq']
      _ = Matrix.diagonal lamG + 1 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        simp only [← Matrix.mul_assoc, orth_tr_mul_equi hV_orth, Matrix.one_mul]
        rw [Matrix.mul_assoc, orth_tr_mul_equi hV_orth, Matrix.mul_one]
      _ = Matrix.diagonal (fun j ↦ lamG j + 1) := hdiag
  let U_m : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i k ↦ ((1 : ℝ) / Real.sqrt 2) * (M₀ * V_orth) i (Fin.castLE hmn k)
  have hU_entry : ∀ i k : Fin m,
      U_m i k = ((1 : ℝ) / Real.sqrt 2) * (M₀ * V_orth) i (Fin.castLE hmn k) := fun _ _ ↦ rfl
  have hU_orth : U_m ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext k₁ k₂
    let j₁ : Fin n := Fin.castLE hmn k₁
    let j₂ : Fin n := Fin.castLE hmn k₂
    have hgram := congrFun (congrFun hMV_gram j₁) j₂
    rw [Matrix.mul_apply] at hgram
    have hgram' : ∑ i : Fin m, (M₀ * V_orth) i j₁ * (M₀ * V_orth) i j₂ =
        if j₁ = j₂ then lamG j₁ + 1 else 0 := by
      simpa only [Matrix.transpose_apply, Matrix.diagonal_apply] using hgram
    have hmul : (U_mᵀ * U_m) k₁ k₂ = ((1 : ℝ) / Real.sqrt 2) ^ 2 *
        ∑ i : Fin m, (M₀ * V_orth) i j₁ * (M₀ * V_orth) i j₂ := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hU_entry, j₁, j₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hgram']
    have heq_iff : j₁ = j₂ ↔ k₁ = k₂ := by simp [j₁, j₂, Fin.ext_iff]
    by_cases h12 : k₁ = k₂
    · have hj12 : j₁ = j₂ := heq_iff.mpr h12
      have hj2_lt : j₂.1 < m := k₂.2
      rw [h12, Matrix.one_apply_eq]
      simp only [hj12, ↓reduceIte, lamG, hj2_lt]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · have hj12 : j₁ ≠ j₂ := fun h ↦ h12 (heq_iff.mp h)
      simp [h12, hj12]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hM₀_ones : M₀ *ᵥ onesVec (Fin n) = (2 : ℝ) • onesVec (Fin m) := by
    ext i
    have h1 := congrFun (edgeVertexIncMatrix_mulVec_ones G) (eE i)
    simp only [M₀, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    exact Equiv.sum_comp eV (fun v ↦ edgeVertexIncMatrix G ℝ (eE i) v)
  have hU_col0 : (fun i ↦ U_m i ⟨0, hm⟩) = ((1 : ℝ) / Real.sqrt m) • onesVec (Fin m) := by
    ext i
    have hcol : (M₀ * V_orth) i ⟨0, hn⟩ = (M₀ *ᵥ (fun x ↦ V_orth x ⟨0, hn⟩)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hV_col0, Matrix.mulVec_smul, hM₀_ones] at hcol
    simp only [hU_entry, show Fin.castLE hmn ⟨0, hm⟩ = ⟨0, hn⟩ from rfl, hcol, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    rw [show Real.sqrt n = Real.sqrt 2 * Real.sqrt m from by
      rw [h2m, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]]
    field_simp [hs2_ne, hsm_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hM₀V : M₀ * V_orth = U_m * (rectDiag n m (fun _ ↦ Real.sqrt 2))ᵀ := by
    ext i j
    have hRHS : (U_m * (rectDiag n m (fun _ ↦ Real.sqrt 2))ᵀ) i j =
        if h : j.1 < m then Real.sqrt 2 * U_m i ⟨j.1, h⟩ else 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiag_apply]
      by_cases h : j.1 < m
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1, h⟩]
        · simp [mul_comm]
        · intro k _ hk_ne; simp [show (j : ℕ) ≠ (k : ℕ) from fun hv ↦ hk_ne (Fin.ext hv.symm)]
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
      · simp only [h, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [show (j : ℕ) ≠ (k : ℕ) by omega]
    rw [hRHS]
    by_cases h : j.1 < m
    · simp only [h, ↓reduceDIte, hU_entry]
      rw [show Fin.castLE hmn ⟨j.1, h⟩ = j from Fin.ext rfl]
      field_simp [hs2_ne]
    · simp only [h, ↓reduceDIte]
      have hlam : lamG j = -1 := by simp [lamG, h]
      have hgram := congrFun (congrFun hMV_gram j) j
      rw [Matrix.mul_apply] at hgram
      simp only [Matrix.transpose_apply, Matrix.diagonal_apply_eq, hlam] at hgram
      have hsum0 : ∑ r : Fin m, (M₀ * V_orth) r j ^ 2 = 0 := by simp_rw [sq]; linarith
      exact sq_eq_zero_iff.mp <| le_antisymm
        ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ((M₀ * V_orth) r j))
          (Finset.mem_univ i)).trans hsum0.le) (sq_nonneg _)
  have hM₀_tr_svd : M₀ᵀ = V_orth * rectDiag n m (fun _ ↦ Real.sqrt 2) * U_mᵀ := by
    have h1 : M₀ = U_m * (rectDiag n m (fun _ ↦ Real.sqrt 2))ᵀ * V_orthᵀ := by
      rw [← hM₀V, Matrix.mul_assoc, orth_mul_tr_equi hV_orth, Matrix.mul_one]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose h1
  have hJ_svd :
      onesMatrix (Fin n) (Fin m) =
        V_orth * ((Real.sqrt n * Real.sqrt m) • firstCornerMatrix n m) * U_mᵀ := by
    have hV0 : onesVec (Fin n) = Real.sqrt n • fun x ↦ V_orth x ⟨0, hn⟩ := by
      rw [hV_col0, smul_smul, mul_one_div_cancel hsn_ne, one_smul]
    have hU0 : onesVec (Fin m) = Real.sqrt m • fun y ↦ U_m y ⟨0, hm⟩ := by
      rw [hU_col0, smul_smul, mul_one_div_cancel hsm_ne, one_smul]
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, firstCornerMatrix_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [and_self, ↓reduceIte, onesMatrix_apply]
        have hx := congrFun hV0 x; have hy := congrFun hU0 y
        simp only [onesVec_apply, Pi.smul_apply, smul_eq_mul] at hx hy
        nlinarith
      · intro i _ hi_ne; simp [show (i : ℕ) ≠ 0 from fun h ↦ hi_ne (Fin.ext h)]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro j _ hj_ne
      rw [Finset.sum_eq_zero fun _ _ ↦ by simp [show (j : ℕ) ≠ 0 from fun h ↦ hj_ne (Fin.ext h)],
        zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hM'_svd : M' = V_orth * rectDiag n m σ_fn * U_mᵀ := by
    have hcomb :
        (cJ * (Real.sqrt n * Real.sqrt m)) • firstCornerMatrix n m +
          cM • rectDiag n m (fun _ ↦ Real.sqrt 2) = rectDiag n m σ_fn := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, firstCornerMatrix_apply, rectDiag_apply,
        smul_eq_mul, σ_fn]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [hij]
        by_cases hj0 : (j : ℕ) = 0
        · simp only [hj0, and_self, ↓reduceIte]
          rw [show Real.sqrt n = Real.sqrt 2 * Real.sqrt m from by
            rw [h2m, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]]
          have hsm2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
          linear_combination cJ * Real.sqrt 2 * hsm2
        · simp [hj0]
      · have hnot0 : ¬((i : ℕ) = 0 ∧ (j : ℕ) = 0) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
        simp [hij, hnot0]
    calc
      M' = cJ • (V_orth * ((Real.sqrt n * Real.sqrt m) • firstCornerMatrix n m) * U_mᵀ) +
            cM • (V_orth * rectDiag n m (fun _ ↦ Real.sqrt 2) * U_mᵀ) := by
          dsimp only [M']; rw [hJ_svd, hM₀_tr_svd]
      _ = V_orth * ((cJ * (Real.sqrt n * Real.sqrt m)) • firstCornerMatrix n m +
            cM • rectDiag n m (fun _ ↦ Real.sqrt 2)) * U_mᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = V_orth * rectDiag n m σ_fn * U_mᵀ := by rw [hcomb]
  have hM'_ones : M' *ᵥ onesVec (Fin m) = (cJ * (m : ℝ) + cM) • onesVec (Fin n) := by
    have hM₀_tr_ones : M₀ᵀ *ᵥ onesVec (Fin m) = onesVec (Fin n) := by
      ext j
      have h1 := congrFun (transpose_edgeVertexIncMatrix_mulVec_ones_of_regular hG) (eV j)
      simp only [M₀, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Matrix.reindex_apply,
        Equiv.symm_symm, Matrix.submatrix_apply, onesVec_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, Nat.cast_one] at h1 ⊢
      rw [← h1]
      exact Equiv.sum_comp eE (fun e ↦ edgeVertexIncMatrix G ℝ e (eV j))
    have hJ_ones : onesMatrix (Fin n) (Fin m) *ᵥ onesVec (Fin m) = (m : ℝ) • onesVec (Fin n) := by
      ext j; simp [Matrix.mulVec, dotProduct]
    ext j
    simp only [M', Matrix.add_mulVec, Matrix.smul_mulVec, hJ_ones, hM₀_tr_ones,
      Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul]
    ring
  have ha_eigvec : ∀ j : Fin n, B *ᵥ (fun x ↦ V_orth x j) = aEig_fn j • (fun x ↦ V_orth x j) := by
    intro j
    let v_j : Fin n → ℝ := fun x ↦ V_orth x j
    have hA_vj : A_mat *ᵥ v_j = lamG j • v_j := by
      have hAV : A_mat * V_orth = V_orth * Matrix.diagonal lamG := by
        rw [hA_eq', Matrix.mul_assoc, orth_tr_mul_equi hV_orth, Matrix.mul_one]
      ext x
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, v_j, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, mul_comm (lamG j)] using congrFun (congrFun hAV x) j
    have hJ_vj : onesMatrix (Fin n) (Fin n) *ᵥ v_j =
        (if (j : ℕ) = 0 then (n : ℝ) else 0) • v_j :=
      onesMatrix_mulVec_orth_col hn hV_orth hV_col0 j
    change B *ᵥ v_j = aEig_fn j • v_j
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ_vj, hA_vj]
    ext x
    by_cases hj0 : (j : ℕ) = 0
    · rw [show lamG j = 1 from by simp [lamG, hj0, hm]]
      simp only [aEig_fn, hj0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [aEig_fn, hj0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hb_eigvec : ∀ k : Fin m, A *ᵥ (fun x ↦ U_m x k) = bEig_fn k • (fun x ↦ U_m x k) := by
    intro k
    have hJ_uk := onesMatrix_mulVec_orth_col hm hU_orth hU_col0 k
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ_uk]
    ext x
    by_cases hk0 : (k : ℕ) = 0 <;>
      simp only [bEig_fn, hk0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hσ0_ne : σ_fn ⟨0, hm⟩ ≠ 0 := by
    simp only [σ_fn, ↓reduceIte]
    exact mul_ne_zero ht_ne hs2_ne
  exact ⟨⟨V_orth, U_m, σ_fn, aEig_fn, bEig_fn, cJ * (m : ℝ) + cM, hV_orth, hU_orth,
    hσ0_ne, hM'_svd, ha_eigvec, hb_eigvec, hM'_ones, hU_col0⟩, rfl, rfl, rfl, rfl⟩

private lemma reindex_partitionedMatrix_swap {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (s k l : ℝ) :
    (partitionedMatrix A B C D M s k l).reindex
        (Equiv.sumCongr (Equiv.sumComm (Fin m) (Fin n)) (Equiv.sumComm (Fin p) (Fin q)))
        (Equiv.sumCongr (Equiv.sumComm (Fin m) (Fin n)) (Equiv.sumComm (Fin p) (Fin q))) =
      partitionedMatrix B A D C Mᵀ s k l := by
  ext x y
  rcases x with (j | i) | (v | u) <;> rcases y with (j' | i') | (v' | u') <;>
    simp [partitionedMatrix_def]

private noncomputable def sharedDoubleJoinR1Poly (m n p q r₁ r₂ : ℕ) (hmn : m ≤ n)
    (aJ aI bJ bI bA cJ cM : ℝ) : ℝ[X] :=
  let a := aJ * (m : ℝ) + aI
  let b := bJ * (n : ℝ) + bI + bA
  let c := 2 * ((p : ℝ) - 1) - (r₁ : ℝ)
  let d := 2 * ((q : ℝ) - 1) - (r₂ : ℝ)
  let t := cJ * (m : ℝ) + cM
  let σ0 := t * Real.sqrt 2
  let aEig_fn : Fin n → ℝ := fun j ↦
    if (j : ℕ) = 0 then b else bI + bA * (if j.1 < m then 1 else -1)
  let bEig_fn : Fin m → ℝ := fun k ↦ if (k : ℕ) = 0 then a else aI
  let σ_fn : Fin m → ℝ := fun k ↦ if (k : ℕ) = 0 then σ0 else cM * Real.sqrt 2
  partitionedQuarticPoly b a d c n m q p 1 2 3 t σ0 *
    (∏ k : Fin (m - 1),
      ((Polynomial.X - Polynomial.C (aEig_fn ⟨k.1 + 1, by omega⟩)) *
        (Polynomial.X - Polynomial.C (bEig_fn ⟨k.1 + 1, by omega⟩)) -
        Polynomial.C (σ_fn ⟨k.1 + 1, by omega⟩ ^ 2))) *
    (∏ idx : Fin (n - m),
      (Polynomial.X - Polynomial.C (aEig_fn ⟨m + idx.1, by omega⟩)))

private lemma roots_tail_of_prod_X_sub_C {r : ℕ} (hr : 0 < r) (c : ℝ) (g : Fin r → ℝ)
    {P : ℝ[X]} (hg0 : g ⟨0, hr⟩ = c)
    (hP : P = ∏ i : Fin r, (Polynomial.X - Polynomial.C (g i))) :
    (∏ i : Fin (r - 1), (Polynomial.X - Polynomial.C (g ⟨i.1 + 1, by omega⟩))).roots =
      P.roots.erase c := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hprod : P = (Polynomial.X - Polynomial.C c) *
      ∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ)) := by
    rw [hP, Fin.prod_univ_succ, ← hg0]
    rfl
  have hmon : (∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmul_ne : ((Polynomial.X - Polynomial.C c) *
      ∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ))) ≠ 0 :=
    ((Polynomial.monic_X_sub_C c).mul hmon).ne_zero
  rw [hprod, Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, Multiset.singleton_add,
    Multiset.erase_cons_head]
  rfl

private lemma monic_quad_sub_C (x y z : ℝ) :
    ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y) - Polynomial.C z).Monic := by
  have h1 : ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y)).Monic :=
    (Polynomial.monic_X_sub_C x).mul (Polynomial.monic_X_sub_C y)
  have h2 : ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y)).natDegree = 2 := by
    compute_degree!
  have hdeg : (Polynomial.C z).degree <
      ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y)).degree := by
    rw [Polynomial.degree_eq_natDegree h1.ne_zero, h2]
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  exact h1.sub_of_left hdeg

private def DoubleJoinR1MatEq {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (aJ aI bJ bI bA cJ cM : ℝ) : Prop :=
  let m := Fintype.card G.edgeSet; let n := Fintype.card V
  let p := Fintype.card V₁; let q := Fintype.card V₂
  let eE := (Fintype.equivFin G.edgeSet).symm; let eV := (Fintype.equivFin V).symm
  let e₁ := (Fintype.equivFin V₁).symm; let e₂ := (Fintype.equivFin V₂).symm
  ((doubleJoin G H₁ H₂ G₁ G₂).distanceMatrix ℝ).reindex
      (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
    partitionedMatrix
      (aJ • onesMatrix (Fin m) (Fin m) + aI • 1)
      (bJ • onesMatrix (Fin n) (Fin n) + bI • 1 +
        bA • (G.adjMatrix ℝ).reindex eV.symm eV.symm)
      ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
      ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
      (cJ • onesMatrix (Fin m) (Fin n) +
        cM • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm) 1 2 3

private lemma sum_abs_erase_two_ones_sub_of_two_regular {W : Type*} [Fintype W]
    [Nonempty W] {K : SimpleGraph W} [DecidableRel K.Adj] {k : ℕ}
    (hk : Fintype.card W = k) (hK : K.IsRegularOfDegree 2) :
    ((((2 : ℝ) • (onesMatrix (Fin (Fintype.card W)) (Fin (Fintype.card W)) - 1) -
        (K.adjMatrix ℝ).reindex ((Fintype.equivFin W).symm.symm)
          ((Fintype.equivFin W).symm.symm)).charpoly.roots.erase
        (2 * ((Fintype.card W : ℝ) - 1) - ((2 : ℕ) : ℝ))).map abs).sum =
      2 * (k : ℝ) - 4 := by
  classical
  rw [erase_roots_charpoly_two_ones_sub_adjMatrix hK,
    sum_abs_shifted_nonPerron_of_two_regular hK, hk]

private lemma distanceEnergy_doubleJoin_r1 {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ : SimpleGraph G.edgeSet} {H₂ : SimpleGraph V}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG : G.IsRegularOfDegree 1)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (aJ aI bJ bI bA cJ cM : ℝ) (ht_ne : cJ * (Fintype.card G.edgeSet : ℝ) + cM ≠ 0)
    (hmat : DoubleJoinR1MatEq G H₁ H₂ G₁ G₂ aJ aI bJ bI bA cJ cM) :
    let m := Fintype.card G.edgeSet; let n := Fintype.card V
    let p := Fintype.card V₁; let q := Fintype.card V₂
    let e₁ : Fin p ≃ V₁ := (Fintype.equivFin V₁).symm
    let e₂ : Fin q ≃ V₂ := (Fintype.equivFin V₂).symm
    let C_mat := (2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) -
      (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm
    let D_mat := (2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) -
      (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm
    ∀ hmn : m ≤ n,
    distanceEnergy (doubleJoin G H₁ H₂ G₁ G₂) =
      ((sharedDoubleJoinR1Poly m n p q r₁ r₂ hmn aJ aI bJ bI bA cJ cM).roots.map abs).sum +
      ((C_mat.charpoly.roots.erase (2 * ((p : ℝ) - 1) - (r₁ : ℝ))).map abs).sum +
      ((D_mat.charpoly.roots.erase (2 * ((q : ℝ) - 1) - (r₂ : ℝ))).map abs).sum := by
  intro m n p q e₁ e₂ C_mat D_mat hmn
  have hn : 0 < n := Fintype.card_pos
  have hp : 0 < p := Fintype.card_pos
  have hq : 0 < q := Fintype.card_pos
  have h2m : 2 * m = n := (two_mul_card_edgeSet_eq_card_mul_degree hG).trans (mul_one _)
  have hm : 0 < m := by omega
  let eE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let A_mat' : Matrix (Fin m) (Fin m) ℝ := aJ • onesMatrix (Fin m) (Fin m) + aI • 1
  let B_mat : Matrix (Fin n) (Fin n) ℝ :=
    bJ • onesMatrix (Fin n) (Fin n) + bI • 1 + bA • (G.adjMatrix ℝ).reindex eV.symm eV.symm
  let M₀ : Matrix (Fin m) (Fin n) ℝ := (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm
  let M_mat : Matrix (Fin m) (Fin n) ℝ := cJ • onesMatrix (Fin m) (Fin n) + cM • M₀
  let M' : Matrix (Fin n) (Fin m) ℝ := cJ • onesMatrix (Fin n) (Fin m) + cM • M₀ᵀ
  have hM_tr : M_matᵀ = M' := by ext i j; simp [M_mat, M', onesMatrix_apply]
  obtain ⟨svd, hsvd_t, hsvd_a, hsvd_b, hsvd_σ⟩ :=
    exists_sharedSVD_of_degree_one hm hmn eE eV rfl rfl hG aJ aI bJ bI bA cJ cM ht_ne
  have hA : IsConstRowSumSymm A_mat' (aJ * (m : ℝ) + aI) := by
    simpa [A_mat'] using isConstRowSumSymm_lineGraph_combo eE hG (by omega : 1 ≤ 1) aJ aI 0
  have hB : IsConstRowSumSymm B_mat (bJ * (n : ℝ) + bI + bA) := by
    simpa [B_mat] using isConstRowSumSymm_adj_combo eV hG bJ bI bA
  have hC : IsConstRowSumSymm C_mat (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) :=
    isConstRowSumSymm_two_ones_sub_adjMatrix e₁ hG₁
  have hD : IsConstRowSumSymm D_mat (2 * ((q : ℝ) - 1) - (r₂ : ℝ)) :=
    isConstRowSumSymm_two_ones_sub_adjMatrix e₂ hG₂
  obtain ⟨cEig, dEig, hc0, hD_cp, hd0, hC_cp, hP_cp⟩ :=
    charpoly_partitionedMatrix hm hmn hq hp 1 2 3 hB hA hD hC svd
  let Q_D : ℝ[X] := ∏ j : Fin (q - 1), (Polynomial.X - Polynomial.C (cEig ⟨j.1 + 1, by omega⟩))
  let Q_C : ℝ[X] := ∏ i : Fin (p - 1), (Polynomial.X - Polynomial.C (dEig ⟨i.1 + 1, by omega⟩))
  let P_shared := sharedDoubleJoinR1Poly m n p q r₁ r₂ hmn aJ aI bJ bI bA cJ cM
  have hP_eq :
      (partitionedMatrix B_mat A_mat' D_mat C_mat M' 1 2 3).charpoly = P_shared * Q_D * Q_C := by
    rw [hP_cp]
    simp only [P_shared, sharedDoubleJoinR1Poly, hsvd_t, hsvd_a, hsvd_b, hsvd_σ, Q_D, Q_C]
    simp only [↓reduceIte]; ring
  have hP_mon : P_shared.Monic := by
    refine ((monic_partitionedQuarticPoly _ _ _ _ _ _ _ _ _ _ _ _ _).mul ?_).mul ?_
    · exact Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ monic_quad_sub_C _ _ _
    · exact Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQD_mon : Q_D.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQC_mon : Q_C.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQD_roots : Q_D.roots = D_mat.charpoly.roots.erase (2 * ((q : ℝ) - 1) - (r₂ : ℝ)) :=
    roots_tail_of_prod_X_sub_C hq _ cEig hc0 hD_cp
  have hQC_roots : Q_C.roots = C_mat.charpoly.roots.erase (2 * ((p : ℝ) - 1) - (r₁ : ℝ)) :=
    roots_tail_of_prod_X_sub_C hp _ dEig hd0 hC_cp
  let eSwap := Equiv.sumCongr (Equiv.sumComm (Fin m) (Fin n)) (Equiv.sumComm (Fin p) (Fin q))
  have hE_eq :
      distanceEnergy (doubleJoin G H₁ H₂ G₁ G₂) =
        (partitionedMatrix B_mat A_mat' D_mat C_mat M' 1 2 3).charpolyEnergy := by
    rw [distanceEnergy_eq_charpolyEnergy,
      ← Matrix.charpolyEnergy_reindex (doubleJoinEquiv eE eV e₁ e₂).symm,
      ← Matrix.charpolyEnergy_reindex eSwap]
    dsimp only [DoubleJoinR1MatEq] at hmat
    rw [hmat, reindex_partitionedMatrix_swap, hM_tr]
  rw [hE_eq, Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul
      (hP_mon.mul hQD_mon).ne_zero hQC_mon.ne_zero hP_eq,
    Matrix.sum_abs_roots_mul hP_mon.ne_zero hQD_mon.ne_zero, hQC_roots, hQD_roots]
  ring

private lemma doubleJoin_r1_left_equienergetic {V V₁ V₁' V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₁'] [DecidableEq V₁'] [Nonempty V₁']
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ : SimpleGraph G.edgeSet} {H₂ : SimpleGraph V}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₁' : SimpleGraph V₁'} [DecidableRel G₁'.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {p r₂ : ℕ} (hG : G.IsRegularOfDegree 1)
    (hp1 : Fintype.card V₁ = p) (hp1' : Fintype.card V₁' = p)
    (hG₁ : G₁.IsRegularOfDegree 2) (hG₁' : G₁'.IsRegularOfDegree 2)
    (hG₂ : G₂.IsRegularOfDegree r₂)
    (aJ aI bJ bI bA cJ cM : ℝ) (ht_ne : cJ * (Fintype.card G.edgeSet : ℝ) + cM ≠ 0)
    (hmat1 : DoubleJoinR1MatEq G H₁ H₂ G₁ G₂ aJ aI bJ bI bA cJ cM)
    (hmat2 : DoubleJoinR1MatEq G H₁ H₂ G₁' G₂ aJ aI bJ bI bA cJ cM) :
    IsDistanceEquienergetic (doubleJoin G H₁ H₂ G₁ G₂) (doubleJoin G H₁ H₂ G₁' G₂) := by
  have hmn : Fintype.card G.edgeSet ≤ Fintype.card V := by
    have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
    omega
  refine ⟨by simp [hp1, hp1'], ?_⟩
  rw [distanceEnergy_doubleJoin_r1 hG hG₁ hG₂ aJ aI bJ bI bA cJ cM ht_ne hmat1 hmn,
    distanceEnergy_doubleJoin_r1 hG hG₁' hG₂ aJ aI bJ bI bA cJ cM ht_ne hmat2 hmn,
    sum_abs_erase_two_ones_sub_of_two_regular hp1 hG₁,
    sum_abs_erase_two_ones_sub_of_two_regular hp1' hG₁', hp1, hp1']

private lemma doubleJoin_r1_right_equienergetic {V V₁ V₂ V₂' : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [Fintype V₂'] [DecidableEq V₂'] [Nonempty V₂']
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ : SimpleGraph G.edgeSet} {H₂ : SimpleGraph V}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₂' : SimpleGraph V₂'} [DecidableRel G₂'.Adj]
    {r₁ q : ℕ} (hG : G.IsRegularOfDegree 1)
    (hG₁ : G₁.IsRegularOfDegree r₁)
    (hq2 : Fintype.card V₂ = q) (hq2' : Fintype.card V₂' = q)
    (hG₂ : G₂.IsRegularOfDegree 2) (hG₂' : G₂'.IsRegularOfDegree 2)
    (aJ aI bJ bI bA cJ cM : ℝ) (ht_ne : cJ * (Fintype.card G.edgeSet : ℝ) + cM ≠ 0)
    (hmat1 : DoubleJoinR1MatEq G H₁ H₂ G₁ G₂ aJ aI bJ bI bA cJ cM)
    (hmat2 : DoubleJoinR1MatEq G H₁ H₂ G₁ G₂' aJ aI bJ bI bA cJ cM) :
    IsDistanceEquienergetic (doubleJoin G H₁ H₂ G₁ G₂) (doubleJoin G H₁ H₂ G₁ G₂') := by
  have hmn : Fintype.card G.edgeSet ≤ Fintype.card V := by
    have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
    omega
  refine ⟨by simp [hq2, hq2'], ?_⟩
  rw [distanceEnergy_doubleJoin_r1 hG hG₁ hG₂ aJ aI bJ bI bA cJ cM ht_ne hmat1 hmn,
    distanceEnergy_doubleJoin_r1 hG hG₁ hG₂' aJ aI bJ bI bA cJ cM ht_ne hmat2 hmn,
    sum_abs_erase_two_ones_sub_of_two_regular hq2 hG₂,
    sum_abs_erase_two_ones_sub_of_two_regular hq2' hG₂', hq2, hq2']

private lemma matEq_bot_bot_r1 {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    DoubleJoinR1MatEq G ⊥ ⊥ G₁ G₂ 2 (-2) 2 (-2) 0 3 (-2) := by
  have hdeg := exists_incident_edge_of_isRegularOfDegree hG (by omega)
  dsimp only [DoubleJoinR1MatEq]
  rw [reindex_distanceMatrix_doubleJoin_bot_bot hdeg,
    two_ones_sub_adjMatrix_bot (Fintype.equivFin G.edgeSet).symm 0,
    two_ones_sub_adjMatrix_bot (Fintype.equivFin V).symm 0]
  simp

private lemma matEq_compl_r1 {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hG : G.IsRegularOfDegree 1) (H : SimpleGraph G.edgeSet) [DecidableRel H.Adj]
    {aJ aI : ℝ}
    (hA : (2 : ℝ) • (onesMatrix (Fin (Fintype.card G.edgeSet)) (Fin (Fintype.card G.edgeSet)) - 1) -
        (H.adjMatrix ℝ).reindex (Fintype.equivFin G.edgeSet).symm.symm
          (Fintype.equivFin G.edgeSet).symm.symm =
      aJ • onesMatrix (Fin (Fintype.card G.edgeSet)) (Fin (Fintype.card G.edgeSet)) + aI • 1)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    DoubleJoinR1MatEq G H Gᶜ G₁ G₂ aJ aI 1 (-1) 1 2 (-1) := by
  have hdeg := exists_incident_edge_of_isRegularOfDegree hG (by omega)
  dsimp only [DoubleJoinR1MatEq]
  rw [reindex_distanceMatrix_doubleJoin_compl hcf H hdeg, hA,
    two_ones_sub_adjMatrix_compl (Fintype.equivFin V).symm]

private lemma matEq_top_left_r1 {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    (H : SimpleGraph V) [DecidableRel H.Adj] {bJ bI bA : ℝ}
    (hB : (2 : ℝ) • (onesMatrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) - 1) -
        (H.adjMatrix ℝ).reindex (Fintype.equivFin V).symm.symm
          (Fintype.equivFin V).symm.symm =
      bJ • onesMatrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) + bI • 1 +
        bA • (G.adjMatrix ℝ).reindex (Fintype.equivFin V).symm.symm
          (Fintype.equivFin V).symm.symm)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    DoubleJoinR1MatEq G ⊤ H G₁ G₂ 1 (-1) bJ bI bA 2 (-1) := by
  have hdeg := exists_incident_edge_of_isRegularOfDegree hG (by omega)
  dsimp only [DoubleJoinR1MatEq]
  rw [reindex_distanceMatrix_doubleJoin_top_left H hdeg,
    two_ones_sub_adjMatrix_top (Fintype.equivFin G.edgeSet).symm 0, hB]
  simp

private lemma matEq_top_right_r1 {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    (H : SimpleGraph G.edgeSet) [DecidableRel H.Adj] {aJ aI : ℝ}
    (hA : (2 : ℝ) • (onesMatrix (Fin (Fintype.card G.edgeSet)) (Fin (Fintype.card G.edgeSet)) - 1) -
        (H.adjMatrix ℝ).reindex (Fintype.equivFin G.edgeSet).symm.symm
          (Fintype.equivFin G.edgeSet).symm.symm =
      aJ • onesMatrix (Fin (Fintype.card G.edgeSet)) (Fin (Fintype.card G.edgeSet)) + aI • 1)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    DoubleJoinR1MatEq G H ⊤ G₁ G₂ aJ aI 1 (-1) 0 2 (-1) := by
  have hdeg := exists_incident_edge_of_isRegularOfDegree hG (by omega)
  dsimp only [DoubleJoinR1MatEq]
  rw [reindex_distanceMatrix_doubleJoin_top_right H hdeg, hA,
    two_ones_sub_adjMatrix_top (Fintype.equivFin V).symm 0]
  simp

private lemma inCycleUnionFamily_pair_nonempty {n : ℕ} {W W' : Type*} [Fintype W] [Fintype W']
    {K : SimpleGraph W} [DecidableRel K.Adj] {K' : SimpleGraph W'} [DecidableRel K'.Adj]
    (hK : InCycleUnionFamily n K) (hK' : InCycleUnionFamily n K') :
    Fintype.card W = n ∧ Nonempty W ∧ K.IsRegularOfDegree 2 ∧
    Fintype.card W' = n ∧ Nonempty W' ∧ K'.IsRegularOfDegree 2 := by
  obtain ⟨hc, hn3, hreg⟩ := inCycleUnionFamily_props hK
  obtain ⟨hc', _, hreg'⟩ := inCycleUnionFamily_props hK'
  exact ⟨hc, Fintype.card_pos_iff.mp (by omega), hreg,
    hc', Fintype.card_pos_iff.mp (by omega), hreg'⟩

/-! ### 4. Theorem 4.1 (i)–(iv): Distance equienergetic double-join families -/

/-- **Theorem 4.1(i), first family** (`Distance_spectra_of_some_double_join.tex:390-391`):
Varying `G₁, G₁' ∈ C(𝒫_p)` for fixed `r`-regular `G` (`1 ≤ r`) and `r₂`-regular `G₂` yields
connected, diameter-`3`, distance equienergetic double-join graphs
`[S(G)]^{\overline{K_m}}_{\overline{K_n}} ∨ {G₁∘, G₂•}`. -/
theorem thm4_1_i_left_distanceEquienergetic {V V₁ V₁' V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₁'] [DecidableEq V₁']
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r p r₂ : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hG₁ : InCycleUnionFamily p G₁) (hG₁' : InCycleUnionFamily p G₁')
    (hG₂ : G₂.IsRegularOfDegree r₂) :
    (doubleJoin G ⊥ ⊥ G₁ G₂).Connected ∧
    (doubleJoin G ⊥ ⊥ G₁ G₂).diam = 3 ∧
    IsDistanceEquienergetic (doubleJoin G ⊥ ⊥ G₁ G₂) (doubleJoin G ⊥ ⊥ G₁' G₂) := by
  classical
  obtain ⟨hp1, hne1, hreg1, hp1', hne1', hreg1'⟩ := inCycleUnionFamily_pair_nonempty hG₁ hG₁'
  refine ⟨doubleJoin_connected_of_regular ⊥ ⊥ G₁ G₂ hG (by omega),
    doubleJoin_diam_eq_three_of_regular ⊥ ⊥ G₁ G₂ hG (by omega), ?_⟩
  by_cases hr2 : 2 ≤ r
  · refine ⟨by simp [hp1, hp1'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_3_distanceSpectrum_bot_bot hG hr2 hreg1 hG₂,
      thm3_3_distanceSpectrum_bot_bot hG hr2 hreg1' hG₂]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg1,
      sum_abs_shifted_nonPerron_of_two_regular hreg1', hp1, hp1']
  · have hr1 : r = 1 := by omega
    subst hr1
    exact doubleJoin_r1_left_equienergetic hG hp1 hp1' hreg1 hreg1' hG₂ 2 (-2) 2 (-2) 0 3 (-2)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_bot_bot_r1 hG G₁ G₂) (matEq_bot_bot_r1 hG G₁' G₂)

/-- **Theorem 4.1(i), second family** (`Distance_spectra_of_some_double_join.tex:390-391`):
Varying `G₂, G₂' ∈ C(𝒫_q)` for fixed `r`-regular `G` (`1 ≤ r`) and `r₁`-regular `G₁` yields
distance equienergetic graphs `[S(G)]^{\overline{K_m}}_{\overline{K_n}} ∨ {G₁∘, G₂•}`. -/
theorem thm4_1_i_right_distanceEquienergetic {V V₁ V₂ V₂' : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₂'] [DecidableEq V₂']
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    {r r₁ q : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : InCycleUnionFamily q G₂) (hG₂' : InCycleUnionFamily q G₂') :
    IsDistanceEquienergetic (doubleJoin G ⊥ ⊥ G₁ G₂) (doubleJoin G ⊥ ⊥ G₁ G₂') := by
  classical
  obtain ⟨hq2, hne2, hreg2, hq2', hne2', hreg2'⟩ := inCycleUnionFamily_pair_nonempty hG₂ hG₂'
  by_cases hr2 : 2 ≤ r
  · refine ⟨by simp [hq2, hq2'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_3_distanceSpectrum_bot_bot hG hr2 hG₁ hreg2,
      thm3_3_distanceSpectrum_bot_bot hG hr2 hG₁ hreg2']
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg2,
      sum_abs_shifted_nonPerron_of_two_regular hreg2', hq2, hq2']
  · have hr1 : r = 1 := by omega
    subst hr1
    exact doubleJoin_r1_right_equienergetic hG hG₁ hq2 hq2' hreg2 hreg2' 2 (-2) 2 (-2) 0 3 (-2)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_bot_bot_r1 hG G₁ G₂) (matEq_bot_bot_r1 hG G₁ G₂')

private lemma exists_edge_svd_profile {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    {H : SimpleGraph G.edgeSet}
    (hH : H = ⊥ ∨ H = G.lineGraph ∨ H = G.lineGraphᶜ) :
    ∃ (t_deg : ℕ) (μH : Fin (Fintype.card G.edgeSet) → ℝ),
      (H = ⊥ ∧ t_deg = 0 ∧ ∀ i, μH i = 0) ∨
      (H = G.lineGraph ∧ t_deg = 2 * r - 2 ∧
        ∀ i : Fin (Fintype.card G.edgeSet),
          μH i = if h : i.1 < Fintype.card V then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2) ∨
      (H = G.lineGraphᶜ ∧ t_deg = Fintype.card G.edgeSet - 1 - (2 * r - 2) ∧
        ∀ i : Fin (Fintype.card G.edgeSet),
          μH i = if h : i.1 < Fintype.card V then
            1 - (r : ℝ) - G.adjEigenvalues ⟨i.1, h⟩ else 1) := by
  rcases hH with rfl | rfl | rfl
  · exact ⟨0, fun _ ↦ 0, Or.inl ⟨rfl, rfl, fun _ ↦ rfl⟩⟩
  · exact ⟨2 * r - 2,
      fun i ↦ if h : i.1 < Fintype.card V then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2,
      Or.inr (Or.inl ⟨rfl, rfl, fun _ ↦ rfl⟩)⟩
  · exact ⟨Fintype.card G.edgeSet - 1 - (2 * r - 2),
      fun i ↦ if h : i.1 < Fintype.card V then 1 - (r : ℝ) - G.adjEigenvalues ⟨i.1, h⟩ else 1,
      Or.inr (Or.inr ⟨rfl, rfl, fun _ ↦ rfl⟩)⟩

private lemma exists_vert_svd_profile {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    {H : SimpleGraph V}
    (hH : H = ⊥ ∨ H = ⊤ ∨ H = G ∨ H = Gᶜ) :
    ∃ (t_deg : ℕ) (μH : Fin (Fintype.card V) → ℝ),
      (H = ⊥ ∧ t_deg = 0 ∧ ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = 0) ∨
      (H = ⊤ ∧ t_deg = Fintype.card V - 1 ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = -1) ∨
      (H = G ∧ t_deg = r ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = G.adjEigenvalues i) ∨
      (H = Gᶜ ∧ t_deg = Fintype.card V - 1 - r ∧
        ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → μH i = -1 - G.adjEigenvalues i) := by
  rcases hH with rfl | rfl | hself | rfl
  · exact ⟨0, fun _ ↦ 0, Or.inl ⟨rfl, rfl, fun _ _ ↦ rfl⟩⟩
  · exact ⟨Fintype.card V - 1, fun _ ↦ -1, Or.inr (Or.inl ⟨rfl, rfl, fun _ _ ↦ rfl⟩)⟩
  · cases hself.symm
    exact ⟨r, G.adjEigenvalues, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ _ ↦ rfl⟩))⟩
  · exact ⟨Fintype.card V - 1 - r, fun i ↦ -1 - G.adjEigenvalues i,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun _ _ ↦ rfl⟩))⟩

/-- **Theorem 4.1(ii), first family** (`Distance_spectra_of_some_double_join.tex:392-393`):
For triangle-free `r`-regular `G` (`1 ≤ r`), `H ∈ {⊥, G.lineGraph, G.lineGraphᶜ}`, and
`G₁, G₁' ∈ C(𝒫_p)`, `[S(G)]^H_{\overline{G}} ∨ {G₁∘, G₂•}` and
`[S(G)]^H_{\overline{G}} ∨ {G₁'∘, G₂•}` are distance equienergetic. -/
theorem thm4_1_ii_left_distanceEquienergetic {V V₁ V₁' V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₁'] [DecidableEq V₁']
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {H : SimpleGraph G.edgeSet}
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r p r₂ : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hH : H = ⊥ ∨ H = G.lineGraph ∨ H = G.lineGraphᶜ)
    (hG₁ : InCycleUnionFamily p G₁) (hG₁' : InCycleUnionFamily p G₁')
    (hG₂ : G₂.IsRegularOfDegree r₂) :
    IsDistanceEquienergetic (doubleJoin G H Gᶜ G₁ G₂) (doubleJoin G H Gᶜ G₁' G₂) := by
  classical
  obtain ⟨hp1, hne1, hreg1, hp1', hne1', hreg1'⟩ := inCycleUnionFamily_pair_nonempty hG₁ hG₁'
  by_cases hr2 : 2 ≤ r
  · obtain ⟨t_deg, μH, hprof⟩ := exists_edge_svd_profile (G := G) (r := r) hH
    refine ⟨by simp [hp1, hp1'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_4_distanceSpectrum_compl hcf hG hr2 hreg1 hG₂ μH hprof,
      thm3_4_distanceSpectrum_compl hcf hG hr2 hreg1' hG₂ μH hprof]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg1,
      sum_abs_shifted_nonPerron_of_two_regular hreg1', hp1, hp1']
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨aJ, aI, hA⟩ := two_ones_sub_edge_r1 hG hH
    exact doubleJoin_r1_left_equienergetic hG hp1 hp1' hreg1 hreg1' hG₂ aJ aI 1 (-1) 1 2 (-1)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_compl_r1 hcf hG H hA G₁ G₂) (matEq_compl_r1 hcf hG H hA G₁' G₂)

/-- **Theorem 4.1(ii), second family** (`Distance_spectra_of_some_double_join.tex:392-393`):
Varying `G₂, G₂' ∈ C(𝒫_q)` in `[S(G)]^H_{\overline{G}} ∨ {G₁∘, G₂•}` (`1 ≤ r`) yields distance
equienergetic graphs. -/
theorem thm4_1_ii_right_distanceEquienergetic {V V₁ V₂ V₂' : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₂'] [DecidableEq V₂']
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {H : SimpleGraph G.edgeSet}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    {r r₁ q : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hH : H = ⊥ ∨ H = G.lineGraph ∨ H = G.lineGraphᶜ)
    (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : InCycleUnionFamily q G₂) (hG₂' : InCycleUnionFamily q G₂') :
    IsDistanceEquienergetic (doubleJoin G H Gᶜ G₁ G₂) (doubleJoin G H Gᶜ G₁ G₂') := by
  classical
  obtain ⟨hq2, hne2, hreg2, hq2', hne2', hreg2'⟩ := inCycleUnionFamily_pair_nonempty hG₂ hG₂'
  by_cases hr2 : 2 ≤ r
  · obtain ⟨t_deg, μH, hprof⟩ := exists_edge_svd_profile (G := G) (r := r) hH
    refine ⟨by simp [hq2, hq2'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_4_distanceSpectrum_compl hcf hG hr2 hG₁ hreg2 μH hprof,
      thm3_4_distanceSpectrum_compl hcf hG hr2 hG₁ hreg2' μH hprof]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg2,
      sum_abs_shifted_nonPerron_of_two_regular hreg2', hq2, hq2']
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨aJ, aI, hA⟩ := two_ones_sub_edge_r1 hG hH
    exact doubleJoin_r1_right_equienergetic hG hG₁ hq2 hq2' hreg2 hreg2' aJ aI 1 (-1) 1 2 (-1)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_compl_r1 hcf hG H hA G₁ G₂) (matEq_compl_r1 hcf hG H hA G₁ G₂')

/-- **Theorem 4.1(iii), first family** (`Distance_spectra_of_some_double_join.tex:394-395`):
For `r`-regular `G` (`1 ≤ r`), `H ∈ {⊥, ⊤, G, Gᶜ}`, and `G₁, G₁' ∈ C(𝒫_p)`,
`[S(G)]^{K_m}_H ∨ {G₁∘, G₂•}` and `[S(G)]^{K_m}_H ∨ {G₁'∘, G₂•}` are distance equienergetic. -/
theorem thm4_1_iii_left_distanceEquienergetic {V V₁ V₁' V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₁'] [DecidableEq V₁']
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph V}
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r p r₂ : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hH : H = ⊥ ∨ H = ⊤ ∨ H = G ∨ H = Gᶜ)
    (hG₁ : InCycleUnionFamily p G₁) (hG₁' : InCycleUnionFamily p G₁')
    (hG₂ : G₂.IsRegularOfDegree r₂) :
    IsDistanceEquienergetic (doubleJoin G ⊤ H G₁ G₂) (doubleJoin G ⊤ H G₁' G₂) := by
  classical
  obtain ⟨hp1, hne1, hreg1, hp1', hne1', hreg1'⟩ := inCycleUnionFamily_pair_nonempty hG₁ hG₁'
  by_cases hr2 : 2 ≤ r
  · obtain ⟨t_deg, μH, hprof⟩ := exists_vert_svd_profile (G := G) (r := r) hH
    refine ⟨by simp [hp1, hp1'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_5_distanceSpectrum_top_left hG hr2 hreg1 hG₂ μH hprof,
      thm3_5_distanceSpectrum_top_left hG hr2 hreg1' hG₂ μH hprof]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg1,
      sum_abs_shifted_nonPerron_of_two_regular hreg1', hp1, hp1']
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨bJ, bI, bA, hB⟩ := two_ones_sub_vert_r1 (G := G) hH
    exact doubleJoin_r1_left_equienergetic hG hp1 hp1' hreg1 hreg1' hG₂ 1 (-1) bJ bI bA 2 (-1)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_top_left_r1 hG H hB G₁ G₂) (matEq_top_left_r1 hG H hB G₁' G₂)

/-- **Theorem 4.1(iii), second family** (`Distance_spectra_of_some_double_join.tex:394-395`):
Varying `G₂, G₂' ∈ C(𝒫_q)` in `[S(G)]^{K_m}_H ∨ {G₁∘, G₂•}` (`1 ≤ r`) yields distance
equienergetic graphs. -/
theorem thm4_1_iii_right_distanceEquienergetic {V V₁ V₂ V₂' : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₂'] [DecidableEq V₂']
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph V}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    {r r₁ q : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hH : H = ⊥ ∨ H = ⊤ ∨ H = G ∨ H = Gᶜ)
    (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : InCycleUnionFamily q G₂) (hG₂' : InCycleUnionFamily q G₂') :
    IsDistanceEquienergetic (doubleJoin G ⊤ H G₁ G₂) (doubleJoin G ⊤ H G₁ G₂') := by
  classical
  obtain ⟨hq2, hne2, hreg2, hq2', hne2', hreg2'⟩ := inCycleUnionFamily_pair_nonempty hG₂ hG₂'
  by_cases hr2 : 2 ≤ r
  · obtain ⟨t_deg, μH, hprof⟩ := exists_vert_svd_profile (G := G) (r := r) hH
    refine ⟨by simp [hq2, hq2'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_5_distanceSpectrum_top_left hG hr2 hG₁ hreg2 μH hprof,
      thm3_5_distanceSpectrum_top_left hG hr2 hG₁ hreg2' μH hprof]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg2,
      sum_abs_shifted_nonPerron_of_two_regular hreg2', hq2, hq2']
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨bJ, bI, bA, hB⟩ := two_ones_sub_vert_r1 (G := G) hH
    exact doubleJoin_r1_right_equienergetic hG hG₁ hq2 hq2' hreg2 hreg2' 1 (-1) bJ bI bA 2 (-1)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_top_left_r1 hG H hB G₁ G₂) (matEq_top_left_r1 hG H hB G₁ G₂')

/-- **Theorem 4.1(iv), first family** (`Distance_spectra_of_some_double_join.tex:396-397`):
For `r`-regular `G` (`1 ≤ r`), `H ∈ {⊥, G.lineGraph, G.lineGraphᶜ}`, and `G₁, G₁' ∈ C(𝒫_p)`,
`[S(G)]^H_{K_n} ∨ {G₁∘, G₂•}` and `[S(G)]^H_{K_n} ∨ {G₁'∘, G₂•}` are distance equienergetic. -/
theorem thm4_1_iv_left_distanceEquienergetic {V V₁ V₁' V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₁'] [DecidableEq V₁']
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph G.edgeSet}
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r p r₂ : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hH : H = ⊥ ∨ H = G.lineGraph ∨ H = G.lineGraphᶜ)
    (hG₁ : InCycleUnionFamily p G₁) (hG₁' : InCycleUnionFamily p G₁')
    (hG₂ : G₂.IsRegularOfDegree r₂) :
    IsDistanceEquienergetic (doubleJoin G H ⊤ G₁ G₂) (doubleJoin G H ⊤ G₁' G₂) := by
  classical
  obtain ⟨hp1, hne1, hreg1, hp1', hne1', hreg1'⟩ := inCycleUnionFamily_pair_nonempty hG₁ hG₁'
  by_cases hr2 : 2 ≤ r
  · obtain ⟨t_deg, μH, hprof⟩ := exists_edge_svd_profile (G := G) (r := r) hH
    refine ⟨by simp [hp1, hp1'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_6_distanceSpectrum_top_right hG hr2 hreg1 hG₂ μH hprof,
      thm3_6_distanceSpectrum_top_right hG hr2 hreg1' hG₂ μH hprof]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg1,
      sum_abs_shifted_nonPerron_of_two_regular hreg1', hp1, hp1']
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨aJ, aI, hA⟩ := two_ones_sub_edge_r1 hG hH
    exact doubleJoin_r1_left_equienergetic hG hp1 hp1' hreg1 hreg1' hG₂ aJ aI 1 (-1) 0 2 (-1)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_top_right_r1 hG H hA G₁ G₂) (matEq_top_right_r1 hG H hA G₁' G₂)

/-- **Theorem 4.1(iv), second family** (`Distance_spectra_of_some_double_join.tex:396-397`):
Varying `G₂, G₂' ∈ C(𝒫_q)` in `[S(G)]^H_{K_n} ∨ {G₁∘, G₂•}` (`1 ≤ r`) yields distance equienergetic
graphs. -/
theorem thm4_1_iv_right_distanceEquienergetic {V V₁ V₂ V₂' : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₂'] [DecidableEq V₂']
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph G.edgeSet}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    {r r₁ q : ℕ} (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hH : H = ⊥ ∨ H = G.lineGraph ∨ H = G.lineGraphᶜ)
    (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : InCycleUnionFamily q G₂) (hG₂' : InCycleUnionFamily q G₂') :
    IsDistanceEquienergetic (doubleJoin G H ⊤ G₁ G₂) (doubleJoin G H ⊤ G₁ G₂') := by
  classical
  obtain ⟨hq2, hne2, hreg2, hq2', hne2', hreg2'⟩ := inCycleUnionFamily_pair_nonempty hG₂ hG₂'
  by_cases hr2 : 2 ≤ r
  · obtain ⟨t_deg, μH, hprof⟩ := exists_edge_svd_profile (G := G) (r := r) hH
    refine ⟨by simp [hq2, hq2'], ?_⟩
    rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
      thm3_6_distanceSpectrum_top_right hG hr2 hG₁ hreg2 μH hprof,
      thm3_6_distanceSpectrum_top_right hG hr2 hG₁ hreg2' μH hprof]
    simp only [Multiset.map_add, Multiset.sum_add,
      sum_abs_shifted_nonPerron_of_two_regular hreg2,
      sum_abs_shifted_nonPerron_of_two_regular hreg2', hq2, hq2']
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨aJ, aI, hA⟩ := two_ones_sub_edge_r1 hG hH
    exact doubleJoin_r1_right_equienergetic hG hG₁ hq2 hq2' hreg2 hreg2' aJ aI 1 (-1) 0 2 (-1)
      (ht_ne_of_deg_one hG (by norm_num) (by norm_num))
      (matEq_top_right_r1 hG H hA G₁ G₂) (matEq_top_right_r1 hG H hA G₁ G₂')

/-! ### 5. Joint-hypothesis non-vacuity witness (`R17`) -/

/-- Disjoint union of two `3`-cycles `C_3 ⊔ C_3` realized on `Fin 6` (`{0, 1, 2}` and
`{3, 4, 5}`). -/
def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i.1 < 3 ∧ j.1 < 3) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Computable adjacency decidability for `twoTrianglesGraph`. -/
scoped instance instDecidableRelTwoTrianglesGraphAdj :
    DecidableRel twoTrianglesGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.1 < 3 ∧ j.1 < 3) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1))))

/-- `SimpleGraph.cycleGraph 6` belongs to `C(𝒫_6)` via the trivial partition `[6]`. -/
theorem cycleGraph_six_inCycleUnionFamily :
    InCycleUnionFamily 6 (SimpleGraph.cycleGraph 6) := by
  refine ⟨[6], ⟨by decide, by decide, by decide⟩, ⟨?_⟩⟩
  refine
    { toFun := fun x ↦ ⟨⟨0, by decide⟩, ⟨x.1, x.2⟩⟩
      invFun := fun u ↦ ⟨u.2.1, by
        rcases u with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0; simpa using hy⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by
        rcases u with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0; rfl
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk, cycleUnionGraph_adj_mk]
        rfl }

/-- `twoTrianglesGraph` belongs to `C(𝒫_6)` via the partition `[3, 3]`. -/
theorem twoTrianglesGraph_inCycleUnionFamily :
    InCycleUnionFamily 6 twoTrianglesGraph := by
  refine ⟨[3, 3], ⟨by decide, by decide, by decide⟩, ⟨?_⟩⟩
  refine
    { toFun := fun x ↦
        if h : x.1 < 3 then ⟨⟨0, by decide⟩, ⟨x.1, h⟩⟩
        else ⟨⟨1, by decide⟩, ⟨x.1 - 3, by dsimp; omega⟩⟩
      invFun := fun u ↦ ⟨3 * u.1.1 + u.2.1, by
        rcases u with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
        have hi2 : i = 0 ∨ i = 1 := by dsimp at hi; omega
        rcases hi2 with rfl | rfl <;> dsimp at hy ⊢ <;> omega⟩
      left_inv := fun x ↦ by revert x; decide
      right_inv := fun u ↦ by revert u; decide
      map_rel_iff' := fun {a b} ↦ by revert a b; decide }

/-- Exact sorted adjacency eigenvalues `[2, 1, 1, -1, -1, -2]` of `SimpleGraph.cycleGraph 6`. -/
theorem cycleGraph_six_adjEigenvalues (j : Fin (Fintype.card (Fin 6))) :
    (SimpleGraph.cycleGraph 6).adjEigenvalues j =
      if (j : ℕ) = 0 then 2 else if (j : ℕ) ≤ 2 then 1 else if (j : ℕ) ≤ 4 then -1 else -2 := by
  let V_intZ : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 2, 0, 2, 0, 1;
       1, 1, 1, -1, 1, -1;
       1, -1, 1, -1, -1, 1;
       1, -2, 0, 2, 0, -1;
       1, -1, -1, -1, 1, 1;
       1, 1, -1, -1, -1, -1]
  let dZ : Fin 6 → ℤ := ![6, 12, 4, 12, 4, 6]
  let valsZ : Fin 6 → ℤ := ![2, 1, 1, -1, -1, -2]
  have hd : ∀ i : Fin 6, dZ i ≠ 0 := by decide
  have hanti : Antitone valsZ := by decide
  have horth : V_intZᵀ * V_intZ = Matrix.diagonal dZ := by decide
  have heig : (SimpleGraph.cycleGraph 6).adjMatrix ℤ * V_intZ =
      V_intZ * Matrix.diagonal valsZ := by decide
  have hvals : ∀ i : Fin 6, valsZ i =
      if i.1 = 0 then 2 else if i.1 ≤ 2 then 1 else if i.1 ≤ 4 then -1 else -2 := by decide
  rw [adjEigenvalues_eq_of_orth_cols_int (SimpleGraph.cycleGraph 6) V_intZ dZ valsZ hd hanti
    horth heig j, hvals]
  simp only [finCongr_apply, Fin.val_cast]
  split_ifs <;> norm_num

/-- Exact sorted adjacency eigenvalues `[2, 2, -1, -1, -1, -1]` of `twoTrianglesGraph`. -/
theorem twoTrianglesGraph_adjEigenvalues (j : Fin (Fintype.card (Fin 6))) :
    twoTrianglesGraph.adjEigenvalues j = if (j : ℕ) ≤ 1 then 2 else -1 := by
  let V_intZ : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 1, 1, 0, 0;
       1, 0, -1, 1, 0, 0;
       1, 0, 0, -2, 0, 0;
       0, 1, 0, 0, 1, 1;
       0, 1, 0, 0, -1, 1;
       0, 1, 0, 0, 0, -2]
  let dZ : Fin 6 → ℤ := ![3, 3, 2, 6, 2, 6]
  let valsZ : Fin 6 → ℤ := ![2, 2, -1, -1, -1, -1]
  have hd : ∀ i : Fin 6, dZ i ≠ 0 := by decide
  have hanti : Antitone valsZ := by decide
  have horth : V_intZᵀ * V_intZ = Matrix.diagonal dZ := by decide
  have heig : twoTrianglesGraph.adjMatrix ℤ * V_intZ =
      V_intZ * Matrix.diagonal valsZ := by decide
  have hvals : ∀ i : Fin 6, valsZ i = if i.1 ≤ 1 then 2 else -1 := by decide
  rw [adjEigenvalues_eq_of_orth_cols_int twoTrianglesGraph V_intZ dZ valsZ hd hanti horth
    heig j, hvals]
  simp only [finCongr_apply, Fin.val_cast]
  split_ifs <;> norm_num

/-- **Joint-hypothesis non-vacuity witness (`R17`)**:
Instantiating Theorem 4.1(i) on `G = C_4`, `G₁ = C_6 ∈ C(𝒫_6)`, `G₁' = C_3 ⊔ C_3 ∈ C(𝒫_6)`,
and `G₂ = C_3` produces two `17`-vertex connected graphs `Γ₁` and `Γ₂` of diameter `3` that are
distance equienergetic (`IsDistanceEquienergetic Γ₁ Γ₂`), yet non-cospectral
(`distanceSpectrum Γ₁ ≠ distanceSpectrum Γ₂`) and non-isomorphic (`IsEmpty (Γ₁ ≃g Γ₂)`). -/
theorem noncospectral_nonisomorphic_distanceEquienergetic_diam_three_witness :
    let G := SimpleGraph.cycleGraph 4
    let G₁ := SimpleGraph.cycleGraph 6
    let G₁' := twoTrianglesGraph
    let G₂ := SimpleGraph.cycleGraph 3
    let Γ₁ := doubleJoin G ⊥ ⊥ G₁ G₂
    let Γ₂ := doubleJoin G ⊥ ⊥ G₁' G₂
    Fintype.card ((G.edgeSet ⊕ Fin 4) ⊕ (Fin 6 ⊕ Fin 3)) = 17 ∧
    Γ₁.Connected ∧ Γ₂.Connected ∧
    Γ₁.diam = 3 ∧ Γ₂.diam = 3 ∧
    IsDistanceEquienergetic Γ₁ Γ₂ ∧
    distanceSpectrum Γ₁ ≠ distanceSpectrum Γ₂ ∧
    IsEmpty (Γ₁ ≃g Γ₂) := by
  intro G G₁ G₁' G₂ Γ₁ Γ₂
  have hG : G.IsRegularOfDegree 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  have hG₂ : G₂.IsRegularOfDegree 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  have hm : Fintype.card G.edgeSet = 4 := by
    have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
    rw [Fintype.card_fin] at h2m; omega
  obtain ⟨hconn1, hdiam1, hequi⟩ := thm4_1_i_left_distanceEquienergetic
    (G := G) (G₁ := G₁) (G₁' := G₁') (G₂ := G₂)
    hG (by omega) cycleGraph_six_inCycleUnionFamily twoTrianglesGraph_inCycleUnionFamily hG₂
  have hconn2 : Γ₂.Connected := doubleJoin_connected_of_regular ⊥ ⊥ G₁' G₂ hG (by omega)
  have hdiam2 : Γ₂.diam = 3 := doubleJoin_diam_eq_three_of_regular ⊥ ⊥ G₁' G₂ hG (by omega)
  have hne_spec : distanceSpectrum Γ₁ ≠ distanceSpectrum Γ₂ := by
    intro heq
    obtain ⟨_, _, hreg1⟩ := inCycleUnionFamily_props cycleGraph_six_inCycleUnionFamily
    obtain ⟨_, _, hreg1'⟩ := inCycleUnionFamily_props twoTrianglesGraph_inCycleUnionFamily
    have hsp1 := thm3_3_distanceSpectrum_bot_bot (G := G) (G₁ := G₁) (G₂ := G₂)
      hG (by omega) hreg1 hG₂
    have hsp2 := thm3_3_distanceSpectrum_bot_bot (G := G) (G₁ := G₁') (G₂ := G₂)
      hG (by omega) hreg1' hG₂
    dsimp only at hsp1 hsp2
    have hcomb := hsp1.symm.trans (heq.trans hsp2)
    have hc1 := Multiset.add_left_inj.mp hcomb
    have hc2 := Multiset.add_left_inj.mp hc1
    have hc3 := Multiset.add_left_inj.mp hc2
    have hc4 := Multiset.add_left_inj.mp hc3
    have hmom := congrArg (fun S : Multiset ℝ ↦ (S.map fun x ↦ (x + 2) ^ 3).sum) hc4
    simp only [Multiset.map_map, Function.comp_apply, ← Finset.sum_eq_multiset_sum] at hmom
    have hcf6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    have hcard : Fintype.card (Fin 6) - 1 = 5 := rfl
    have hL : (∑ i : Fin (Fintype.card (Fin 6) - 1),
        (-(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2) + 2) ^ 3) = 8 := by
      rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_five]
      dsimp only [G₁]
      simp only [cycleGraph_six_adjEigenvalues, Fin.val_cast]
      norm_num
    have hR : (∑ i : Fin (Fintype.card (Fin 6) - 1),
        (-(G₁'.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2) + 2) ^ 3) = -4 := by
      rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_five]
      dsimp only [G₁']
      simp only [twoTrianglesGraph_adjEigenvalues, Fin.val_cast]
      norm_num
    rw [hL, hR] at hmom
    norm_num at hmom
  refine ⟨by simp [hm], hconn1, hconn2, hdiam1, hdiam2, hequi, hne_spec, ⟨fun e ↦ ?_⟩⟩
  exact hne_spec (Iso.distanceSpectrum_eq e)

end Papers.arxiv_2209_11440
