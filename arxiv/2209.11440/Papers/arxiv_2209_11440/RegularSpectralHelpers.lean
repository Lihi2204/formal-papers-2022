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

public import Papers.arxiv_2209_11440.IncidenceLineGraph
public import Papers.arxiv_2209_11440.DoubleJoinDistances

/-!
# Spectral Helpers for Regular Graphs, Line Graphs, and Graph Complements

This module provides reusable spectral helpers connecting `IncidenceLineGraph` and
`DoubleJoinDistances` to the main double-join spectral theorems of Section 3:

1. `eq_of_antitone_of_map_univ`, `charpoly_eq_prod_of_orth_cols`, and
   `adjEigenvalues_eq_of_orth_cols`.
2. `adjEigenvalues_bot`, `adjEigenvalues_top_of_ne_zero`, and
   `adjEigenvalues_compl_of_isRegularOfDegree` (order-reversing complement eigenvalue formula).
3. `lineGraph_isRegularOfDegree` (`(2r - 2)`-regularity of `G.lineGraph`) and
   `two_mul_degree_sub_one_le_card_edgeSet`.
4. `isConstRowSumSymm_two_ones_sub_adjMatrix`, `erase_roots_charpoly_two_ones_sub_adjMatrix`,
   `isConstRowSumSymm_lineGraph_combo`, `isConstRowSumSymm_adj_combo`, and `svd_sigma_zero_sq_eq`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

private lemma orth_mul_tr_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : U * Uᵀ = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff]

private lemma orth_tr_mul_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : Uᵀ * U = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff']

/-- Two antitone tuples on `Fin k` with identical multiset images over `Finset.univ.val` are
equal. -/
theorem eq_of_antitone_of_map_univ :
    ∀ {k : ℕ} {f g : Fin k → ℝ},
      Antitone f → Antitone g →
      Finset.univ.val.map f = Finset.univ.val.map g → f = g
  | 0, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, f, g, hf, hg, hmap => by
    have hf0_mem : f 0 ∈ Finset.univ.val.map g := by
      rw [← hmap]
      exact Multiset.mem_map.mpr ⟨(0 : Fin (k + 1)), Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
    have hg0_mem : g 0 ∈ Finset.univ.val.map f := by
      rw [hmap]
      exact Multiset.mem_map.mpr ⟨(0 : Fin (k + 1)), Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
    obtain ⟨j₁, _, hj₁⟩ := Multiset.mem_map.mp hf0_mem
    obtain ⟨j₂, _, hj₂⟩ := Multiset.mem_map.mp hg0_mem
    have h0_eq : f 0 = g 0 := le_antisymm
      (hj₁.symm.trans_le (hg (Fin.zero_le j₁)))
      (hj₂.symm.trans_le (hf (Fin.zero_le j₂)))
    have hval_succ : ∀ h : Fin (k + 1) → ℝ,
        Finset.univ.val.map h = h 0 ::ₘ Finset.univ.val.map (fun i : Fin k ↦ h i.succ) := by
      intro h
      have hprod :
          ∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (h i)) =
            (Polynomial.X - Polynomial.C (h 0)) *
              ∏ i : Fin k, (Polynomial.X - Polynomial.C (h i.succ)) :=
        Fin.prod_univ_succ _
      have hm_all : (∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (h i))).Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hm_tail : (∏ i : Fin k, (Polynomial.X - Polynomial.C (h i.succ))).Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hr1 : (∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (h i))).roots =
          Finset.univ.val.map h := by
        rw [Polynomial.roots_prod _ _ hm_all.ne_zero]
        simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hr2 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (h i.succ))).roots =
          Finset.univ.val.map (fun i : Fin k ↦ h i.succ) := by
        rw [Polynomial.roots_prod _ _ hm_tail.ne_zero]
        simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rw [← hr1, hprod, Polynomial.roots_mul ((Polynomial.monic_X_sub_C _).mul hm_tail).ne_zero,
        Polynomial.roots_X_sub_C, hr2, Multiset.singleton_add]
    have htail_map :
        Finset.univ.val.map (fun i : Fin k ↦ f i.succ) =
          Finset.univ.val.map (fun i : Fin k ↦ g i.succ) := by
      rw [hval_succ f, hval_succ g, h0_eq] at hmap
      exact (Multiset.cons_inj_right (g 0)).mp hmap
    have hf_tail : Antitone (fun i : Fin k ↦ f i.succ) :=
      fun _ _ hij ↦ hf (Fin.succ_le_succ_iff.mpr hij)
    have hg_tail : Antitone (fun i : Fin k ↦ g i.succ) :=
      fun _ _ hij ↦ hg (Fin.succ_le_succ_iff.mpr hij)
    have htail_eq := eq_of_antitone_of_map_univ hf_tail hg_tail htail_map
    funext i
    cases i using Fin.cases with
    | zero => exact h0_eq
    | succ j => exact congrFun htail_eq j

/-- Characteristic polynomial factorization from an orthogonal-column eigenvector matrix `V_int`
with nonzero squared column norms `d`. -/
theorem charpoly_eq_prod_of_orth_cols {k : ℕ} (M V_int : Matrix (Fin k) (Fin k) ℝ)
    (d vals : Fin k → ℝ) (hd : ∀ j : Fin k, d j ≠ 0)
    (horth : V_intᵀ * V_int = Matrix.diagonal d)
    (heig : M * V_int = V_int * Matrix.diagonal vals) :
    M.charpoly = ∏ j : Fin k, (Polynomial.X - Polynomial.C (vals j)) := by
  let V_inv : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun j ↦ (d j)⁻¹) * V_intᵀ
  have hleft : V_inv * V_int = 1 := by
    rw [Matrix.mul_assoc, horth, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd i)]
    · simp [hij]
  have hright : V_int * V_inv = 1 := mul_eq_one_comm.mp hleft
  have hsim : V_inv * M * V_int = Matrix.diagonal vals := by
    rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  have hcp : (V_inv * M * V_int).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc V_int V_inv M, hright, Matrix.one_mul]
  rw [← hcp, hsim, Matrix.charpoly_diagonal]

/-- Exact sorted `adjEigenvalues` from an orthogonal-column eigenvector matrix `V_int` with
antitone eigenvalue tuple `vals`. -/
theorem adjEigenvalues_eq_of_orth_cols {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (V_int : Matrix (Fin k) (Fin k) ℝ) (d vals : Fin k → ℝ)
    (hd : ∀ j : Fin k, d j ≠ 0) (hanti : Antitone vals)
    (horth : V_intᵀ * V_int = Matrix.diagonal d)
    (heig : G.adjMatrix ℝ * V_int = V_int * Matrix.diagonal vals)
    (j : Fin (Fintype.card (Fin k))) :
    G.adjEigenvalues j = vals (finCongr (Fintype.card_fin k) j) := by
  have hcp := charpoly_eq_prod_of_orth_cols (G.adjMatrix ℝ) V_int d vals hd horth heig
  have hm : (∏ i : Fin k, (Polynomial.X - Polynomial.C (vals i))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hroots1 : (G.adjMatrix ℝ).charpoly.roots = Finset.univ.val.map vals := by
    rw [hcp, Polynomial.roots_prod _ _ hm.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hmap :
      Finset.univ.val.map
          (fun i : Fin k ↦ G.adjEigenvalues (finCongr (Fintype.card_fin k).symm i)) =
        Finset.univ.val.map vals := by
    rw [← hroots1, G.roots_charpoly_adjMatrix_real]
    ext z
    simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
    apply Finset.card_bij (fun i _ ↦ finCongr (Fintype.card_fin k).symm i)
    · intro i hi; simpa using hi
    · intro _ _ _ _ h; exact (finCongr _).injective h
    · intro i hi; refine ⟨finCongr (Fintype.card_fin k) i, by simpa using hi, by simp⟩
  have hG_anti :
      Antitone (fun i : Fin k ↦ G.adjEigenvalues (finCongr (Fintype.card_fin k).symm i)) :=
    fun _ _ hij ↦ G.adjEigenvalues_antitone (by simpa using hij)
  have heq := eq_of_antitone_of_map_univ hG_anti hanti hmap
  have hj := congrFun heq (finCongr (Fintype.card_fin k) j)
  simpa using hj

/-- Every real adjacency eigenvalue of `⊥` is `0`. -/
@[scoped simp]
theorem adjEigenvalues_bot {W : Type*} [Fintype W] [DecidableEq W]
    (i : Fin (Fintype.card W)) :
    (⊥ : SimpleGraph W).adjEigenvalues i = 0 := by
  exact le_antisymm
    (by simpa using adjEigenvalues_le_degree SimpleGraph.IsRegularOfDegree.bot i)
    (by simpa using neg_degree_le_adjEigenvalues SimpleGraph.IsRegularOfDegree.bot i)

/-- Every non-Perron real adjacency eigenvalue (`(i : ℕ) ≠ 0`) of `⊤` equals `-1`. -/
theorem adjEigenvalues_top_of_ne_zero {W : Type*} [Fintype W] [DecidableEq W]
    (i : Fin (Fintype.card W)) (hi : (i : ℕ) ≠ 0) :
    (⊤ : SimpleGraph W).adjEigenvalues i = -1 := by
  let k := Fintype.card W
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  have hneW : Nonempty W := Fintype.card_pos_iff.mp hk
  let eW : Fin k ≃ W := (Fintype.equivFin W).symm
  have hreg : (⊤ : SimpleGraph W).IsRegularOfDegree (k - 1) :=
    SimpleGraph.IsRegularOfDegree.top
  obtain ⟨P, hP_orth, hP_col0, htop_eq⟩ :=
    exists_sorted_orthogonal_eigenbasis_regular hk eW rfl hreg
  have hJ_P : onesMatrix (Fin k) (Fin k) = P * ((k : ℝ) • firstCornerMatrix k k) * Pᵀ := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hones : onesVec (Fin k) = Real.sqrt k • fun x ↦ P x ⟨0, hk⟩ := by
      rw [hP_col0, smul_smul, mul_one_div_cancel hsk_ne, one_smul]
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, firstCornerMatrix_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp only [and_self, ↓reduceIte, onesMatrix_apply]
        have hx := congrFun hones x
        have hy := congrFun hones y
        simp only [onesVec_apply, Pi.smul_apply, smul_eq_mul] at hx hy
        have hsk2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
        calc
          (1 : ℝ) = (Real.sqrt k * P x ⟨0, hk⟩) * (Real.sqrt k * P y ⟨0, hk⟩) := by
            rw [← hx, ← hy, mul_one]
          _ = P x ⟨0, hk⟩ * ((Real.sqrt k * Real.sqrt k) * P y ⟨0, hk⟩) := by ring
          _ = P x ⟨0, hk⟩ * (k : ℝ) * P y ⟨0, hk⟩ := by rw [hsk2]; ring
      · intro a _ ha
        have ha0 : (a : ℕ) ≠ 0 := fun h ↦ ha (Fin.ext h)
        simp [ha0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      have h0 : ∑ a : Fin k,
          (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then P x a * (k : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [hb0]
      rw [h0, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have htop_mat :
      ((⊤ : SimpleGraph W).adjMatrix ℝ).reindex eW.symm eW.symm =
        onesMatrix (Fin k) (Fin k) - 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, eW.injective.ne hab]
  let vals : Fin k → ℝ := fun j ↦ if (j : ℕ) = 0 then (k : ℝ) - 1 else -1
  have hdiag_eq :
      Matrix.diagonal (fun j : Fin k ↦ (⊤ : SimpleGraph W).adjEigenvalues j) =
        Matrix.diagonal vals := by
    have h1 :
        P * Matrix.diagonal (fun j : Fin k ↦ (⊤ : SimpleGraph W).adjEigenvalues j) * Pᵀ =
          P * Matrix.diagonal vals * Pᵀ := by
      have hLHS :
          ((⊤ : SimpleGraph W).adjMatrix ℝ).reindex eW.symm eW.symm =
            P * Matrix.diagonal (fun j : Fin k ↦ (⊤ : SimpleGraph W).adjEigenvalues j) * Pᵀ := by
        simpa using htop_eq
      rw [← hLHS, htop_mat, hJ_P]
      have hI : (1 : Matrix (Fin k) (Fin k) ℝ) = P * 1 * Pᵀ := by
        rw [Matrix.mul_one, orth_mul_tr_spec hP_orth]
      conv_lhs => rw [hI]
      have hsub : ((k : ℝ) • firstCornerMatrix k k - 1 : Matrix (Fin k) (Fin k) ℝ) =
          Matrix.diagonal vals := by
        ext a b
        by_cases hab : a = b
        · subst hab
          by_cases ha0 : (a : ℕ) = 0
          · simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, ha0,
              and_self, ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, vals, smul_eq_mul,
              mul_one]
          · simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, ha0,
              false_and, ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, vals, smul_eq_mul,
              mul_zero, zero_sub]
        · have hnot0 : ¬((a : ℕ) = 0 ∧ (b : ℕ) = 0) :=
            fun ⟨h1, h2⟩ ↦ hab (Fin.ext (h1.trans h2.symm))
          simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, hnot0,
            ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, hab, smul_eq_mul, mul_zero,
            sub_zero]
      rw [← hsub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    calc
      Matrix.diagonal (fun j : Fin k ↦ (⊤ : SimpleGraph W).adjEigenvalues j)
          = (Pᵀ * P) * Matrix.diagonal (fun j : Fin k ↦ (⊤ : SimpleGraph W).adjEigenvalues j) *
              (Pᵀ * P) := by rw [orth_tr_mul_spec hP_orth, Matrix.one_mul, Matrix.mul_one]
      _ = Pᵀ * (P * Matrix.diagonal (fun j : Fin k ↦ (⊤ : SimpleGraph W).adjEigenvalues j) * Pᵀ) *
            P := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (P * Matrix.diagonal vals * Pᵀ) * P := by rw [h1]
      _ = (Pᵀ * P) * Matrix.diagonal vals * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal vals := by rw [orth_tr_mul_spec hP_orth, Matrix.one_mul, Matrix.mul_one]
  have hi_diag := congrFun (congrFun hdiag_eq i) i
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hi_diag
  simpa only [vals, hi, ↓reduceIte] using hi_diag

/-- For any nonempty `t`-regular graph `K` on `W`, the sorted non-Perron adjacency eigenvalues of
the complement `Kᶜ` reverse order: `(Kᶜ).adjEigenvalues i = -1 - K.adjEigenvalues ⟨|W| - i, _⟩`
for `(i : ℕ) ≠ 0`. -/
theorem adjEigenvalues_compl_of_isRegularOfDegree {W : Type*} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] {t : ℕ} (hK : K.IsRegularOfDegree t)
    (i : Fin (Fintype.card W)) (hi : (i : ℕ) ≠ 0) :
    (Kᶜ).adjEigenvalues i = -1 - K.adjEigenvalues ⟨Fintype.card W - i.1, by omega⟩ := by
  let M := Fintype.card W
  have hM : 0 < M := Nat.zero_lt_of_lt i.2
  have hneW : Nonempty W := Fintype.card_pos_iff.mp hM
  let eW : Fin M ≃ W := (Fintype.equivFin W).symm
  obtain ⟨P, hP_orth, hP_col0, hK_eq⟩ :=
    exists_sorted_orthogonal_eigenbasis_regular hM eW rfl hK
  have hJ_P : onesMatrix (Fin M) (Fin M) = P * ((M : ℝ) • firstCornerMatrix M M) * Pᵀ := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hones : onesVec (Fin M) = Real.sqrt M • fun x ↦ P x ⟨0, hM⟩ := by
      rw [hP_col0, smul_smul, mul_one_div_cancel hsM_ne, one_smul]
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, firstCornerMatrix_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · rw [Finset.sum_eq_single ⟨0, hM⟩]
      · simp only [and_self, ↓reduceIte, onesMatrix_apply]
        have hx := congrFun hones x
        have hy := congrFun hones y
        simp only [onesVec_apply, Pi.smul_apply, smul_eq_mul] at hx hy
        have hsM2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_pos.le
        calc
          (1 : ℝ) = (Real.sqrt M * P x ⟨0, hM⟩) * (Real.sqrt M * P y ⟨0, hM⟩) := by
            rw [← hx, ← hy, mul_one]
          _ = P x ⟨0, hM⟩ * ((Real.sqrt M * Real.sqrt M) * P y ⟨0, hM⟩) := by ring
          _ = P x ⟨0, hM⟩ * (M : ℝ) * P y ⟨0, hM⟩ := by rw [hsM2]; ring
      · intro a _ ha
        have ha0 : (a : ℕ) ≠ 0 := fun h ↦ ha (Fin.ext h)
        simp [ha0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      have h0 : ∑ a : Fin M,
          (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then P x a * (M : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [hb0]
      rw [h0, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have ht_le : t + 1 ≤ M := degree_succ_le_card_of_regular hK
  let μ_raw : Fin M → ℝ := fun j ↦
    if (j : ℕ) = 0 then ((M - 1 - t : ℕ) : ℝ) else -1 - K.adjEigenvalues j
  have hKc_mat :
      ((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm = P * Matrix.diagonal μ_raw * Pᵀ := by
    have h1 :
        ((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm =
          onesMatrix (Fin M) (Fin M) - 1 - (K.adjMatrix ℝ).reindex eW.symm eW.symm := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · have hne : eW a ≠ eW b := eW.injective.ne hab
        by_cases hadj : K.Adj (eW a) (eW b) <;> simp [hab, hne, hadj, SimpleGraph.compl_adj]
    have hK0 : K.adjEigenvalues ⟨0, hM⟩ = (t : ℝ) := adjEigenvalues_zero_eq_degree hK
    have hI : (1 : Matrix (Fin M) (Fin M) ℝ) = P * 1 * Pᵀ := by
      rw [Matrix.mul_one, orth_mul_tr_spec hP_orth]
    have hK_eq' :
        (K.adjMatrix ℝ).reindex eW.symm eW.symm = P * Matrix.diagonal K.adjEigenvalues * Pᵀ := by
      simpa using hK_eq
    have hcomb :
        ((M : ℝ) • firstCornerMatrix M M - 1 - Matrix.diagonal K.adjEigenvalues :
            Matrix (Fin M) (Fin M) ℝ) = Matrix.diagonal μ_raw := by
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : (a : ℕ) = 0
        · have ha_eq : a = ⟨0, hM⟩ := Fin.ext ha0
          simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, and_self,
            ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, μ_raw, smul_eq_mul, mul_one,
            ha_eq, hK0]
          have hcast : ((M - 1 - t : ℕ) : ℝ) = (M : ℝ) - 1 - (t : ℝ) := by
            have h1' : 1 ≤ M := by omega
            have ht' : t ≤ M - 1 := by omega
            rw [Nat.cast_sub ht', Nat.cast_sub h1', Nat.cast_one]
          linarith
        · simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, ha0, false_and,
            ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, μ_raw, smul_eq_mul, mul_zero,
            zero_sub]
      · have hnot0 : ¬((a : ℕ) = 0 ∧ (b : ℕ) = 0) :=
          fun ⟨h1, h2⟩ ↦ hab (Fin.ext (h1.trans h2.symm))
        simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, hnot0,
          ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, hab, smul_eq_mul, mul_zero, sub_zero]
    rw [h1, hJ_P, hK_eq']
    conv_lhs => enter [1, 2]; rw [hI]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, hcomb]
  have hKc_cp : (Kᶜ.adjMatrix ℝ).charpoly =
      ∏ j : Fin M, (Polynomial.X - Polynomial.C (μ_raw j)) := by
    have h1 : (((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm).charpoly =
        (Kᶜ.adjMatrix ℝ).charpoly := Matrix.charpoly_reindex _ _
    have hconj : Pᵀ * ((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm * P = Matrix.diagonal μ_raw := by
      calc
        Pᵀ * ((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm * P
            = (Pᵀ * P) * Matrix.diagonal μ_raw * (Pᵀ * P) := by
              rw [hKc_mat]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal μ_raw := by
              rw [orth_tr_mul_spec hP_orth, Matrix.one_mul, Matrix.mul_one]
    have h2 : (Pᵀ * ((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm * P).charpoly =
        (((Kᶜ).adjMatrix ℝ).reindex eW.symm eW.symm).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc P Pᵀ, orth_mul_tr_spec hP_orth,
        Matrix.one_mul]
    rw [← h1, ← h2, hconj, Matrix.charpoly_diagonal]
  let revPerm : Equiv.Perm (Fin M) :=
    { toFun := fun j ↦ if hj : (j : ℕ) = 0 then ⟨0, hM⟩ else ⟨M - j.1, by omega⟩
      invFun := fun j ↦ if hj : (j : ℕ) = 0 then ⟨0, hM⟩ else ⟨M - j.1, by omega⟩
      left_inv := fun j ↦ by
        by_cases hj : (j : ℕ) = 0
        · exact Fin.ext (by simp [hj])
        · have hne : M - j.1 ≠ 0 := by omega
          ext; simp [hj, hne]; omega
      right_inv := fun j ↦ by
        by_cases hj : (j : ℕ) = 0
        · exact Fin.ext (by simp [hj])
        · have hne : M - j.1 ≠ 0 := by omega
          ext; simp [hj, hne]; omega }
  let μ_sorted : Fin M → ℝ := fun j ↦ μ_raw (revPerm j)
  have hmap_eq : Finset.univ.val.map (Kᶜ).adjEigenvalues = Finset.univ.val.map μ_sorted := by
    have hm1 : (∏ j : Fin M, (Polynomial.X - Polynomial.C (μ_raw j))).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hr1 : (Kᶜ.adjMatrix ℝ).charpoly.roots = Finset.univ.val.map μ_raw := by
      rw [hKc_cp, Polynomial.roots_prod _ _ hm1.ne_zero]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [← (Kᶜ).roots_charpoly_adjMatrix_real, hr1]
    ext z
    simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
    apply Finset.card_bij (fun j _ ↦ revPerm.symm j)
    · intro j hj; simpa [μ_sorted] using hj
    · intro _ _ _ _ h; exact revPerm.symm.injective h
    · intro j hj; refine ⟨revPerm j, by simpa [μ_sorted] using hj, revPerm.symm_apply_apply j⟩
  have hKc_reg : (Kᶜ).IsRegularOfDegree (M - 1 - t) := hK.compl
  have hrev0 : ∀ a : Fin M, (a : ℕ) = 0 → revPerm a = ⟨0, hM⟩ := by
    intro a ha0
    exact Fin.ext (by
      change (if hj : (a : ℕ) = 0 then (⟨0, hM⟩ : Fin M) else ⟨M - a.1, _⟩).1 = 0
      simp only [ha0, ↓reduceDIte])
  have hrev_ne : ∀ a : Fin M, (ha0 : (a : ℕ) ≠ 0) →
      revPerm a = ⟨M - a.1, Nat.sub_lt hM (Nat.pos_of_ne_zero ha0)⟩ := by
    intro a ha0
    exact Fin.ext (by
      change (if hj : (a : ℕ) = 0 then (⟨0, hM⟩ : Fin M) else ⟨M - a.1, _⟩).1 = M - a.1
      simp only [ha0, ↓reduceDIte])
  have hμ_val0 : ∀ a : Fin M, (a : ℕ) = 0 → μ_sorted a = ((M - 1 - t : ℕ) : ℝ) := by
    intro a ha0
    simp only [μ_sorted, hrev0 a ha0, μ_raw, ↓reduceIte]
  have hμ_val_ne : ∀ a : Fin M, (ha0 : (a : ℕ) ≠ 0) →
      μ_sorted a = -1 - K.adjEigenvalues ⟨M - a.1, Nat.sub_lt hM (Nat.pos_of_ne_zero ha0)⟩ := by
    intro a ha0
    have hne_a : M - a.1 ≠ 0 := Nat.sub_ne_zero_of_lt a.2
    simp only [μ_sorted, hrev_ne a ha0, μ_raw, hne_a, ↓reduceIte]
  have hμ_anti : Antitone μ_sorted := by
    intro a b hab
    by_cases ha0 : (a : ℕ) = 0
    · by_cases hb0 : (b : ℕ) = 0
      · have hab_eq : a = b := Fin.ext (ha0.trans hb0.symm)
        rw [hab_eq]
      · rw [hμ_val0 a ha0]
        have hmem : μ_sorted b ∈ Finset.univ.val.map (Kᶜ).adjEigenvalues := by
          rw [hmap_eq]
          exact Multiset.mem_map.mpr ⟨b, Finset.mem_def.mp (Finset.mem_univ b), rfl⟩
        obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
        rw [← hk]
        exact adjEigenvalues_le_degree hKc_reg k
    · have hb0 : (b : ℕ) ≠ 0 :=
        Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) (Fin.le_def.mp hab))
      rw [hμ_val_ne a ha0, hμ_val_ne b hb0]
      have hle_idx :
          (⟨M - b.1, Nat.sub_lt hM (Nat.pos_of_ne_zero hb0)⟩ : Fin M) ≤
            ⟨M - a.1, Nat.sub_lt hM (Nat.pos_of_ne_zero ha0)⟩ :=
        Fin.le_def.mpr (Nat.sub_le_sub_left (Fin.le_def.mp hab) M)
      linarith [K.adjEigenvalues_antitone hle_idx]
  have heq := eq_of_antitone_of_map_univ (Kᶜ).adjEigenvalues_antitone hμ_anti hmap_eq
  have hi_eq := congrFun heq i
  rw [hμ_val_ne i hi] at hi_eq
  exact hi_eq

/-- For any nonempty `r`-regular graph `G` with `2 ≤ r`, `2 * r - 1 ≤ Fintype.card G.edgeSet`. -/
theorem two_mul_degree_sub_one_le_card_edgeSet {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    2 * r - 1 ≤ Fintype.card G.edgeSet := by
  have hn : r + 1 ≤ Fintype.card V := degree_succ_le_card_of_regular hG
  have h2m : 2 * Fintype.card G.edgeSet = Fintype.card V * r :=
    two_mul_card_edgeSet_eq_card_mul_degree hG
  have hle_z : 2 * (r : ℤ) - 1 ≤ (Fintype.card G.edgeSet : ℤ) := by
    have hr_z : (2 : ℤ) ≤ r := Nat.cast_le.mpr hr
    have hn_z : (r : ℤ) + 1 ≤ Fintype.card V := by exact_mod_cast hn
    have h2m_z : 2 * (Fintype.card G.edgeSet : ℤ) = Fintype.card V * r := by exact_mod_cast h2m
    nlinarith
  omega

/-- Every edge of an `r`-regular graph (`1 ≤ r`) has degree `2 * r - 2` in `G.lineGraph`. -/
theorem lineGraph_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    G.lineGraph.IsRegularOfDegree (2 * r - 2) := by
  intro e
  have hMMt := congrFun (edgeVertexIncMatrix_mul_transpose G |>.symm ▸
    rfl : (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1) *ᵥ onesVec G.edgeSet =
      (edgeVertexIncMatrix G ℝ * (edgeVertexIncMatrix G ℝ)ᵀ) *ᵥ onesVec G.edgeSet) e
  have hRHS :
      ((edgeVertexIncMatrix G ℝ * (edgeVertexIncMatrix G ℝ)ᵀ) *ᵥ onesVec G.edgeSet) e =
        2 * (r : ℝ) := by
    rw [← Matrix.mulVec_mulVec, transpose_edgeVertexIncMatrix_mulVec_ones_of_regular hG,
      Matrix.mulVec_smul, edgeVertexIncMatrix_mulVec_ones]
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    ring
  have hLHS :
      ((G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1) *ᵥ onesVec G.edgeSet) e =
        (G.lineGraph.degree e : ℝ) + 2 := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    congr 1
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, onesVec_apply, mul_one]
    rw [← Finset.sum_filter]
    have hfilt :
        Finset.univ.filter (fun f ↦ G.lineGraph.Adj e f) = G.lineGraph.neighborFinset e := by
      ext f; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, G.lineGraph.card_neighborFinset_eq_degree]
  have hdeg_r : (G.lineGraph.degree e : ℝ) = ((2 * r - 2 : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 * r := by omega
    rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact_mod_cast hdeg_r

/-- `2(J_k - I_k) - A(K)` belongs to `𝒮_k(2(k - 1) - r_K)` for any `r_K`-regular graph `K`. -/
theorem isConstRowSumSymm_two_ones_sub_adjMatrix {W : Type*} [Fintype W]
    {K : SimpleGraph W} [DecidableRel K.Adj] {k r_K : ℕ} (eK : Fin k ≃ W)
    (hK : K.IsRegularOfDegree r_K) :
    IsConstRowSumSymm
      ((2 : ℝ) • (onesMatrix (Fin k) (Fin k) - 1) - (K.adjMatrix ℝ).reindex eK.symm eK.symm)
      (2 * ((k : ℝ) - 1) - (r_K : ℝ)) := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply,
        Matrix.one_apply, hij, hji, ↓reduceIte, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, K.adj_comm]
  · ext i
    have hrow :
        ((K.adjMatrix ℝ).reindex eK.symm eK.symm *ᵥ onesVec (Fin k)) i = (r_K : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, onesVec_apply, mul_one]
      rw [Equiv.sum_comp eK (fun w ↦ K.adjMatrix ℝ (eK i) w)]
      simp only [SimpleGraph.adjMatrix_apply]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun w ↦ K.Adj (eK i) w) = K.neighborFinset (eK i) := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, K.card_neighborFinset_eq_degree,
        hK.degree_eq (eK i)]
    have hJ : (onesMatrix (Fin k) (Fin k) *ᵥ onesVec (Fin k)) i = (k : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, hJ, hrow, onesVec_apply, smul_eq_mul, mul_one]

private lemma erase_roots_prod_X_sub_C {r : ℕ} (hr : 0 < r) (g : Fin r → ℝ) :
    (∏ i : Fin r, (Polynomial.X - Polynomial.C (g i))).roots.erase (g ⟨0, hr⟩) =
      Finset.univ.val.map fun i : Fin (r - 1) ↦ g ⟨i.1 + 1, by omega⟩ := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Fin.prod_univ_succ]
  have hmon : (∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmul_ne : ((Polynomial.X - Polynomial.C (g 0)) *
      ∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ))) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).mul hmon).ne_zero
  rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C,
    Polynomial.roots_prod _ _ hmon.ne_zero]
  simp only [Fin.zero_eta, Multiset.singleton_add, Multiset.erase_cons_head,
    Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rfl

/-- Erasing the Perron row-sum `2(k - 1) - r_K` from the spectrum of `2(J_k - I_k) - A(K)` yields
`-(λ_i(K) + 2)` for `i = 2, …, k`. -/
theorem erase_roots_charpoly_two_ones_sub_adjMatrix {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {K : SimpleGraph W} [DecidableRel K.Adj] {r_K : ℕ}
    (hK : K.IsRegularOfDegree r_K) :
    let k := Fintype.card W
    let eK : Fin k ≃ W := (Fintype.equivFin W).symm
    let M_K := (2 : ℝ) • (onesMatrix (Fin k) (Fin k) - 1) - (K.adjMatrix ℝ).reindex eK.symm eK.symm
    M_K.charpoly.roots.erase (2 * ((k : ℝ) - 1) - (r_K : ℝ)) =
      Finset.univ.val.map fun i : Fin (Fintype.card W - 1) ↦
        -(K.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2) := by
  intro k eK M_K
  have hk : 0 < k := Fintype.card_pos
  obtain ⟨P, hP_orth, hP_col0, hK_eq⟩ :=
    exists_sorted_orthogonal_eigenbasis_regular hk eK rfl hK
  have hJ_P : onesMatrix (Fin k) (Fin k) = P * ((k : ℝ) • firstCornerMatrix k k) * Pᵀ := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hones : onesVec (Fin k) = Real.sqrt k • fun x ↦ P x ⟨0, hk⟩ := by
      rw [hP_col0, smul_smul, mul_one_div_cancel hsk_ne, one_smul]
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, firstCornerMatrix_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp only [and_self, ↓reduceIte, onesMatrix_apply]
        have hx := congrFun hones x
        have hy := congrFun hones y
        simp only [onesVec_apply, Pi.smul_apply, smul_eq_mul] at hx hy
        have hsk2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
        calc
          (1 : ℝ) = (Real.sqrt k * P x ⟨0, hk⟩) * (Real.sqrt k * P y ⟨0, hk⟩) := by
            rw [← hx, ← hy, mul_one]
          _ = P x ⟨0, hk⟩ * ((Real.sqrt k * Real.sqrt k) * P y ⟨0, hk⟩) := by ring
          _ = P x ⟨0, hk⟩ * (k : ℝ) * P y ⟨0, hk⟩ := by rw [hsk2]; ring
      · intro a _ ha
        have ha0 : (a : ℕ) ≠ 0 := fun h ↦ ha (Fin.ext h)
        simp [ha0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      have h0 : ∑ a : Fin k,
          (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then P x a * (k : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [hb0]
      rw [h0, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let cEig : Fin k → ℝ := fun j ↦
    if (j : ℕ) = 0 then 2 * ((k : ℝ) - 1) - (r_K : ℝ) else -(K.adjEigenvalues j + 2)
  have hMK_eq : M_K = P * Matrix.diagonal cEig * Pᵀ := by
    have hK0 : K.adjEigenvalues ⟨0, hk⟩ = (r_K : ℝ) := adjEigenvalues_zero_eq_degree hK
    have hI : (1 : Matrix (Fin k) (Fin k) ℝ) = P * 1 * Pᵀ := by
      rw [Matrix.mul_one, orth_mul_tr_spec hP_orth]
    have hK_eq' :
        (K.adjMatrix ℝ).reindex eK.symm eK.symm = P * Matrix.diagonal K.adjEigenvalues * Pᵀ := by
      simpa using hK_eq
    have hcomb :
        ((2 : ℝ) • ((k : ℝ) • firstCornerMatrix k k - 1) - Matrix.diagonal K.adjEigenvalues :
            Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal cEig := by
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : (a : ℕ) = 0
        · have ha_eq : a = ⟨0, hk⟩ := Fin.ext ha0
          simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, and_self,
            ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, cEig, smul_eq_mul, mul_one,
            ha_eq, hK0]
        · simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, ha0, false_and,
            ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, cEig, smul_eq_mul]
          ring
      · have hnot0 : ¬((a : ℕ) = 0 ∧ (b : ℕ) = 0) :=
          fun ⟨h1, h2⟩ ↦ hab (Fin.ext (h1.trans h2.symm))
        simp only [Matrix.sub_apply, Matrix.smul_apply, firstCornerMatrix_apply, hnot0,
          ↓reduceIte, Matrix.one_apply, Matrix.diagonal_apply, hab, smul_eq_mul, mul_zero, sub_zero]
    dsimp only [M_K]
    rw [hJ_P, hK_eq']
    conv_lhs => enter [1, 2, 2]; rw [hI]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub, hcomb]
  have hcp : M_K.charpoly = ∏ j : Fin k, (Polynomial.X - Polynomial.C (cEig j)) := by
    have hconj : Pᵀ * M_K * P = Matrix.diagonal cEig := by
      calc
        Pᵀ * M_K * P = (Pᵀ * P) * Matrix.diagonal cEig * (Pᵀ * P) := by
          rw [hMK_eq]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal cEig := by
          rw [orth_tr_mul_spec hP_orth, Matrix.one_mul, Matrix.mul_one]
    have h1 : (Pᵀ * M_K * P).charpoly = M_K.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc P Pᵀ M_K, orth_mul_tr_spec hP_orth,
        Matrix.one_mul]
    rw [← h1, hconj, Matrix.charpoly_diagonal]
  have hc0 : cEig ⟨0, hk⟩ = 2 * ((k : ℝ) - 1) - (r_K : ℝ) := by simp [cEig]
  rw [hcp, ← hc0, erase_roots_prod_X_sub_C hk cEig]
  rfl

/-- `aJ • J_m + aI • I_m + aL • A(L(G))` belongs to `𝒮_m(aJ * m + aI + aL * (2r - 2))`. -/
theorem isConstRowSumSymm_lineGraph_combo {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m r : ℕ} (eE : Fin m ≃ G.edgeSet)
    (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r) (aJ aI aL : ℝ) :
    IsConstRowSumSymm
      (aJ • onesMatrix (Fin m) (Fin m) + aI • 1 +
        aL • (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm)
      (aJ * (m : ℝ) + aI + aL * (2 * (r : ℝ) - 2)) := by
  have hL_reg := lineGraph_isRegularOfDegree hG hr
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
        Matrix.one_apply, hij, hji, ↓reduceIte, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, G.lineGraph.adj_comm]
  · ext i
    have hL_row :
        ((G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm *ᵥ onesVec (Fin m)) i =
          2 * (r : ℝ) - 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, onesVec_apply, mul_one]
      rw [Equiv.sum_comp eE (fun f ↦ G.lineGraph.adjMatrix ℝ (eE i) f)]
      simp only [SimpleGraph.adjMatrix_apply]
      rw [← Finset.sum_filter]
      have hfilt :
          Finset.univ.filter (fun f ↦ G.lineGraph.Adj (eE i) f) =
            G.lineGraph.neighborFinset (eE i) := by
        ext f; simp [SimpleGraph.mem_neighborFinset]
      have h2 : 2 ≤ 2 * r := by omega
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
        G.lineGraph.card_neighborFinset_eq_degree, hL_reg.degree_eq (eE i),
        Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
    have hJ : (onesMatrix (Fin m) (Fin m) *ᵥ onesVec (Fin m)) i = (m : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, hJ, hL_row, onesVec_apply, smul_eq_mul, mul_one]

/-- `bJ • J_n + bI • I_n + bA • A(G)` belongs to `𝒮_n(bJ * n + bI + bA * r)`. -/
theorem isConstRowSumSymm_adj_combo {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n r : ℕ} (eV : Fin n ≃ V)
    (hG : G.IsRegularOfDegree r) (bJ bI bA : ℝ) :
    IsConstRowSumSymm
      (bJ • onesMatrix (Fin n) (Fin n) + bI • 1 +
        bA • (G.adjMatrix ℝ).reindex eV.symm eV.symm)
      (bJ * (n : ℝ) + bI + bA * (r : ℝ)) := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
        Matrix.one_apply, hij, hji, ↓reduceIte, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]
  · ext i
    have hA_row :
        ((G.adjMatrix ℝ).reindex eV.symm eV.symm *ᵥ onesVec (Fin n)) i = (r : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, onesVec_apply, mul_one]
      rw [Equiv.sum_comp eV (fun w ↦ G.adjMatrix ℝ (eV i) w)]
      simp only [SimpleGraph.adjMatrix_apply]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun w ↦ G.Adj (eV i) w) = G.neighborFinset (eV i) := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree,
        hG.degree_eq (eV i)]
    have hJ : (onesMatrix (Fin n) (Fin n) *ᵥ onesVec (Fin n)) i = (n : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, hJ, hA_row, onesVec_apply, smul_eq_mul, mul_one]

/-- Leading singular value identity `m₁ ^ 2 = t ^ 2 * m / n` (`L148`) for any
`SharedSVDDecomposition`. -/
theorem svd_sigma_zero_sq_eq {m n : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ} (svd : SharedSVDDecomposition hn A B M) :
    svd.σ ⟨0, hn⟩ ^ 2 = svd.t ^ 2 * (m : ℝ) / (n : ℝ) := by
  have hm : 0 < m := lt_of_lt_of_le hn hmn
  let zM : Fin m := ⟨0, hm⟩
  let zN : Fin n := ⟨0, hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hVtV : svd.Vᵀ * svd.V = 1 := orth_tr_mul_spec svd.v_orth
  have hMY0 : M *ᵥ (fun r ↦ svd.V r zN) = svd.σ zN • fun r ↦ svd.U r zM := by
    have hM_eq : M *ᵥ (fun r ↦ svd.V r zN) =
        (svd.U * rectDiag m n svd.σ * svd.Vᵀ) *ᵥ (fun r ↦ svd.V r zN) :=
      congrArg (fun X ↦ X *ᵥ fun r ↦ svd.V r zN) svd.svd_eq
    rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hVtY0 : svd.Vᵀ *ᵥ (fun r ↦ svd.V r zN) = fun j ↦ if j = zN then 1 else 0 := by
      ext j
      have h1 := congrFun (congrFun hVtV j) zN
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
        dotProduct] using h1
    rw [hVtY0]
    have hrect : rectDiag m n svd.σ *ᵥ (fun j ↦ if j = zN then 1 else 0) =
        fun i ↦ if i = zM then svd.σ zN else 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single zN]
      · simp [rectDiag_apply, zM, zN, Fin.ext_iff]
      · intro j _ hj_ne; simp [hj_ne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ zN))
    rw [hrect]
    ext r
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_comm (svd.σ zN)]
  have hMY0' : M *ᵥ (fun r ↦ svd.V r zN) = (svd.t / Real.sqrt n) • onesVec (Fin m) := by
    rw [svd.first_col_v, Matrix.mulVec_smul, svd.mul_ones, smul_smul, one_div_mul_eq_div]
  have hX0_smul : svd.σ zN • (fun r ↦ svd.U r zM) = (svd.t / Real.sqrt n) • onesVec (Fin m) :=
    hMY0.symm.trans hMY0'
  have hσ0_ne : svd.σ zN ≠ 0 := svd.sigma_zero_ne
  have hX0 : (fun r ↦ svd.U r zM) = (svd.t / (svd.σ zN * Real.sqrt n)) • onesVec (Fin m) := by
    ext r
    have hr := congrFun hX0_smul r
    simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
    calc
      svd.U r zM = (svd.σ zN * svd.U r zM) / svd.σ zN :=
        (mul_div_cancel_left₀ _ hσ0_ne).symm
      _ = (svd.t / Real.sqrt n * onesVec (Fin m) r) / svd.σ zN := by rw [hr]
      _ = svd.t / (svd.σ zN * Real.sqrt n) * onesVec (Fin m) r := by ring
  have hUtU : svd.Uᵀ * svd.U = 1 := orth_tr_mul_spec svd.u_orth
  have hX0_norm : (fun r ↦ svd.U r zM) ⬝ᵥ (fun r ↦ svd.U r zM) = 1 := by
    have h1 := congrFun (congrFun hUtU zM) zM
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      dotProduct] using h1
  rw [hX0] at hX0_norm
  simp only [dotProduct, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hX0_norm
  have hden_sq : (svd.σ zN * Real.sqrt n) ^ 2 = svd.σ zN ^ 2 * n := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have hden_ne : svd.σ zN ^ 2 * (n : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ0_ne) hn_pos.ne'
  have h2 : (m : ℝ) * svd.t ^ 2 / (svd.σ zN ^ 2 * n) = 1 := by
    calc
      (m : ℝ) * svd.t ^ 2 / (svd.σ zN ^ 2 * n)
          = (m : ℝ) * (svd.t / (svd.σ zN * Real.sqrt n) *
              (svd.t / (svd.σ zN * Real.sqrt n))) := by rw [← hden_sq]; ring
      _ = 1 := hX0_norm
  rw [div_eq_iff hden_ne] at h2
  field_simp [hn_pos.ne']
  linarith

end Papers.arxiv_2209_11440
