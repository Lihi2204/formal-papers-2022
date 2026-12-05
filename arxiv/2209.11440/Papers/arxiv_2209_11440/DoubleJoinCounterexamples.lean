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

public import Papers.arxiv_2209_11440.DoubleJoinSpectra

/-!
# Shared-Carrier Disproofs of Literal Compiled-Source Claims in Section 3

This module provides machine-checked shared-carrier counterexamples (`R15`/`R18`) under the §1
standing connectedness assumptions for all six Section-3 discrepancies and sharpness conditions in
Rakshith B. R. and B. J. Manjunatha (`arXiv:2209.11440v1`,
`Distance_spectra_of_some_double_join.tex`), complementing `not_lemma3_1b_literal_zero_padding` in
`IncidenceLineGraph.lean`:

1. `not_thm3_3_literal_missing_two_factor` (`L249`): Theorem 3.3 item 3 omits the factor of `2`
   in `-2 ± 2 √(λ_i(G) + r)` (refuted on `G = K_4`, `G₁ = G₂ = K_1`).
2. `not_thm3_3_without_two_le_degree` (`L87, 112, 242`): Dropping `2 ≤ r` violates `m ≥ n` and
   makes the eigenvalue count mismatch even when `G`, `G₁`, `G₂`, and the double join are all
   connected of diameter `3` (refuted on `G = K_2`, `G₁ = G₂ = K_1`).
3. `not_thm3_4_literal_lk_placeholder` (`L284`): Theorem 3.4 item 3 prints unbound scratch symbols
   `l - k - 3` instead of `λ_i(G) - μ_i(H) - 3` (refuted universally for ALL `l, k : ℝ` on
   `G = K_{3, 3}`).
4. `not_thm3_4_sorted_compl_lineGraph` (`L278, 282, 284`): Theorem 3.4 with `H = G.lineGraphᶜ`
   fails under non-increasing eigenvalue indexing `H.adjEigenvalues` (refuted on `G = K_{3, 3}`).
5. `not_thm3_5_sorted_compl_self` (`L314, 320`): Theorem 3.5 with `H = Gᶜ` fails under
   non-increasing eigenvalue indexing `H.adjEigenvalues` when `G` has asymmetric non-Perron
   spectrum (refuted on the triangular prism `G = K_3 □ K_2`).
6. `not_thm3_6_sorted_compl_lineGraph` (`L350, 354, 356`): Theorem 3.6 with `H = G.lineGraphᶜ`
   fails under non-increasing eigenvalue indexing `H.adjEigenvalues` (refuted on `G = K_4`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

/-! ### 1. Integer orthogonal-column spectral bridge and moment helpers -/

/-- Exact sorted `adjEigenvalues` from an integer orthogonal-column eigenvector matrix `V_intZ`. -/
theorem adjEigenvalues_eq_of_orth_cols_int {k : ℕ} (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (V_intZ : Matrix (Fin k) (Fin k) ℤ) (dZ valsZ : Fin k → ℤ)
    (hd : ∀ j : Fin k, dZ j ≠ 0) (hanti : Antitone valsZ)
    (horth : V_intZᵀ * V_intZ = Matrix.diagonal dZ)
    (heig : G.adjMatrix ℤ * V_intZ = V_intZ * Matrix.diagonal valsZ)
    (j : Fin (Fintype.card (Fin k))) :
    G.adjEigenvalues j = (valsZ (finCongr (Fintype.card_fin k) j) : ℝ) := by
  let V_R : Matrix (Fin k) (Fin k) ℝ := V_intZ.map (Int.castRingHom ℝ)
  let d_R : Fin k → ℝ := fun i ↦ (dZ i : ℝ)
  let vals_R : Fin k → ℝ := fun i ↦ (valsZ i : ℝ)
  have hd_R : ∀ i : Fin k, d_R i ≠ 0 := fun i ↦ Int.cast_ne_zero.mpr (hd i)
  have hanti_R : Antitone vals_R := fun _ _ hab ↦ Int.cast_le.mpr (hanti hab)
  have horth_R : V_Rᵀ * V_R = Matrix.diagonal d_R := by
    have h1 : V_Rᵀ * V_R = (V_intZᵀ * V_intZ).map (Int.castRingHom ℝ) := by
      ext a b
      simp [V_R, Matrix.mul_apply]
    rw [h1, horth]
    ext a b
    by_cases hab : a = b <;> simp [hab, d_R]
  have heig_R : G.adjMatrix ℝ * V_R = V_R * Matrix.diagonal vals_R := by
    have hG_R : G.adjMatrix ℝ = (G.adjMatrix ℤ).map (Int.castRingHom ℝ) := by
      ext a b
      by_cases h : G.Adj a b <;> simp [h]
    have h1 : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) * V_R =
        (G.adjMatrix ℤ * V_intZ).map (Int.castRingHom ℝ) := by
      ext a b
      simp [V_R, Matrix.mul_apply]
    have h2 : V_R * Matrix.diagonal vals_R =
        (V_intZ * Matrix.diagonal valsZ).map (Int.castRingHom ℝ) := by
      ext a b
      simp only [V_R, vals_R, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
        Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxb : x = b <;> simp [hxb]
    rw [hG_R, h1, heig, h2]
  exact adjEigenvalues_eq_of_orth_cols G V_R d_R vals_R hd_R hanti_R horth_R heig_R j

private lemma sum_shift_sq_pair (c d : ℝ) (hd : 0 ≤ d) :
    ((({-2 + c * Real.sqrt d, -2 - c * Real.sqrt d} : Multiset ℝ).map
      fun x ↦ (x + 2) ^ 2).sum) = 2 * c ^ 2 * d := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  linear_combination 2 * c ^ 2 * hsq

private lemma sum_linear_quad_pair (s r : ℝ) :
    ({(s + r) / 2, (s - r) / 2} : Multiset ℝ).sum = s := by
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  ring

private lemma sum_cube_quad_pair (s d : ℝ) (hd : 0 ≤ d) :
    ((({(s + Real.sqrt d) / 2, (s - Real.sqrt d) / 2} : Multiset ℝ).map
      fun x ↦ x ^ 3).sum) = (s ^ 3 + 3 * s * d) / 4 := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  linear_combination (3 * s / 4) * hsq

private lemma sum_bind_univ_eq {k : ℕ} (f : Fin k → Multiset ℝ) :
    ((Finset.univ : Finset (Fin k)).val.bind f).sum = ∑ i : Fin k, (f i).sum := by
  simp [Multiset.sum_bind, Finset.sum_eq_multiset_sum]

private lemma sum_map_bind_univ_eq {k : ℕ} (f : Fin k → Multiset ℝ) (g : ℝ → ℝ) :
    (((Finset.univ : Finset (Fin k)).val.bind f).map g).sum =
      ∑ i : Fin k, ((f i).map g).sum := by
  simp [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]

private lemma sum_map_map_univ_eq {k : ℕ} (f : Fin k → ℝ) (g : ℝ → ℝ) :
    (((Finset.univ : Finset (Fin k)).val.map f).map g).sum = ∑ i : Fin k, g (f i) := by
  simp only [Multiset.map_map, Function.comp_apply, ← Finset.sum_eq_multiset_sum]

private lemma top_connected (V : Type*) [Nonempty V] : (⊤ : SimpleGraph V).Connected := by
  classical
  exact ⟨fun u v ↦ if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u
    else SimpleGraph.Adj.reachable huv⟩

private lemma bot_subsingleton_connected (V : Type*) [Nonempty V] [Subsingleton V] :
    (⊥ : SimpleGraph V).Connected :=
  ⟨fun u v ↦ (Subsingleton.elim u v) ▸ SimpleGraph.Reachable.refl u⟩

/-! ### 2. Concrete regular witness graphs `K_{3, 3}` and `K_3 □ K_2` and their spectra -/

/-- The complete bipartite graph `K_{3, 3}` on `Fin 6` (`{0, 1, 2}` vs `{3, 4, 5}`). -/
def k33Graph : SimpleGraph (Fin 6) where
  Adj i j := (i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Computable adjacency decidability for `k33Graph`. -/
scoped instance instDecidableRelK33GraphAdj : DecidableRel k33Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3)))

/-- `k33Graph` is `3`-regular. -/
theorem k33Graph_isRegularOfDegree : k33Graph.IsRegularOfDegree 3 := by
  intro v
  rw [← k33Graph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private lemma k33Graph_connected : k33Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases hu : u.1 < 3 <;> by_cases hv : v.1 < 3
  · exact (SimpleGraph.Adj.reachable (show k33Graph.Adj u 3 from Or.inl ⟨hu, by decide⟩)).trans
      (SimpleGraph.Adj.reachable (show k33Graph.Adj 3 v from Or.inr ⟨by decide, hv⟩))
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨hu, by omega⟩)
  · exact SimpleGraph.Adj.reachable (Or.inr ⟨by omega, hv⟩)
  · exact (SimpleGraph.Adj.reachable
        (show k33Graph.Adj u 0 from Or.inr ⟨by omega, by decide⟩)).trans
      (SimpleGraph.Adj.reachable (show k33Graph.Adj 0 v from Or.inl ⟨by decide, by omega⟩))

/-- `k33Graph` is triangle-free (`CliqueFree 3`). -/
theorem k33Graph_cliqueFree_three : k33Graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 : k33Graph.Adj u v := hs.isClique (by simp) (by simp) huv
  have h2 : k33Graph.Adj u w := hs.isClique (by simp) (by simp) huw
  have h3 : k33Graph.Adj v w := hs.isClique (by simp) (by simp) hvw
  dsimp [k33Graph] at h1 h2 h3
  omega

/-- `k33Graph` has `9` edges. -/
theorem card_k33Graph_edgeSet : Fintype.card k33Graph.edgeSet = 9 := by
  have h := two_mul_card_edgeSet_eq_card_mul_degree k33Graph_isRegularOfDegree
  rw [Fintype.card_fin] at h
  omega

/-- Exact sorted adjacency eigenvalues `[3, 0, 0, 0, 0, -3]` of `k33Graph`. -/
theorem k33Graph_adjEigenvalues (j : Fin (Fintype.card (Fin 6))) :
    k33Graph.adjEigenvalues j =
      if (j : ℕ) = 0 then 3 else if (j : ℕ) ≤ 4 then 0 else -3 := by
  let V_intZ : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 1, 1, 0, 0, 1;
       1, -1, 1, 0, 0, 1;
       1, 0, -2, 0, 0, 1;
       1, 0, 0, 1, 1, -1;
       1, 0, 0, -1, 1, -1;
       1, 0, 0, 0, -2, -1]
  let dZ : Fin 6 → ℤ := ![6, 2, 6, 2, 6, 6]
  let valsZ : Fin 6 → ℤ := ![3, 0, 0, 0, 0, -3]
  have hd : ∀ i : Fin 6, dZ i ≠ 0 := by decide
  have hanti : Antitone valsZ := by decide
  have horth : V_intZᵀ * V_intZ = Matrix.diagonal dZ := by decide
  have heig : k33Graph.adjMatrix ℤ * V_intZ = V_intZ * Matrix.diagonal valsZ := by decide
  have hvals : ∀ i : Fin 6, valsZ i =
      if i.1 = 0 then 3 else if i.1 ≤ 4 then 0 else -3 := by decide
  rw [adjEigenvalues_eq_of_orth_cols_int k33Graph V_intZ dZ valsZ hd hanti horth heig j, hvals]
  simp only [finCongr_apply, Fin.val_cast]
  split_ifs <;> norm_num

/-- The `3`-regular triangular prism graph `K_3 □ K_2` on `Fin 6` (with asymmetric non-Perron
spectrum `[1, 0, 0, -2, -2]`). -/
def prismGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i.1 < 3 ∧ j.1 < 3) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1) ∨
    i.1 + 3 = j.1 ∨ j.1 + 3 = i.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Computable adjacency decidability for `prismGraph`. -/
scoped instance instDecidableRelPrismGraphAdj : DecidableRel prismGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.1 < 3 ∧ j.1 < 3) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1) ∨
    i.1 + 3 = j.1 ∨ j.1 + 3 = i.1)))

/-- `prismGraph` is `3`-regular. -/
theorem prismGraph_isRegularOfDegree : prismGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← prismGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private lemma prismGraph_connected : prismGraph.Connected := by
  have h0 : ∀ v : Fin 6, prismGraph.Reachable 0 v := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      exact SimpleGraph.Reachable.refl 0
    · by_cases hv3 : v.1 < 3
      · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv0, Or.inl ⟨by decide, hv3⟩⟩
      · by_cases hveq3 : v = 3
        · subst hveq3
          exact SimpleGraph.Adj.reachable ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩
        · have h03 : prismGraph.Adj 0 3 := ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩
          have h3v : prismGraph.Adj 3 v := ⟨Ne.symm hveq3, Or.inr (Or.inl ⟨by decide, by omega⟩)⟩
          exact (SimpleGraph.Adj.reachable h03).trans (SimpleGraph.Adj.reachable h3v)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Exact sorted adjacency eigenvalues `[3, 1, 0, 0, -2, -2]` of `prismGraph`. -/
theorem prismGraph_adjEigenvalues (j : Fin (Fintype.card (Fin 6))) :
    prismGraph.adjEigenvalues j =
      if (j : ℕ) = 0 then 3 else if (j : ℕ) = 1 then 1 else if (j : ℕ) ≤ 3 then 0 else -2 := by
  let V_intZ : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 1, 1, 1, 1, 1;
       1, 1, -1, 1, -1, 1;
       1, 1, 0, -2, 0, -2;
       1, -1, 1, 1, -1, -1;
       1, -1, -1, 1, 1, -1;
       1, -1, 0, -2, 0, 2]
  let dZ : Fin 6 → ℤ := ![6, 6, 4, 12, 4, 12]
  let valsZ : Fin 6 → ℤ := ![3, 1, 0, 0, -2, -2]
  have hd : ∀ i : Fin 6, dZ i ≠ 0 := by decide
  have hanti : Antitone valsZ := by decide
  have horth : V_intZᵀ * V_intZ = Matrix.diagonal dZ := by decide
  have heig : prismGraph.adjMatrix ℤ * V_intZ = V_intZ * Matrix.diagonal valsZ := by decide
  have hvals : ∀ i : Fin 6, valsZ i =
      if i.1 = 0 then 3 else if i.1 = 1 then 1 else if i.1 ≤ 3 then 0 else -2 := by decide
  rw [adjEigenvalues_eq_of_orth_cols_int prismGraph V_intZ dZ valsZ hd hanti horth heig j, hvals]
  simp only [finCongr_apply, Fin.val_cast]
  split_ifs <;> norm_num

/-! ### 3. Six shared-carrier disproofs of literal Section-3 claims -/

/-- **Shared-carrier disproof of literal Theorem 3.3**
(`Distance_spectra_of_some_double_join.tex:249`):
The literal item-3 formula `-2 ± √(λ_i(G) + r)` (omitting the factor of `2`) is false, refuted on
`G = K_4`, `G₁ = K_1`, `G₂ = K_1`. -/
theorem not_thm3_3_literal_missing_two_factor :
    ¬(∀ (V V₁ V₂ : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
        [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
        (r r₁ r₂ : ℕ),
        G.Connected → G₁.Connected → G₂.Connected →
        (doubleJoin G ⊥ ⊥ G₁ G₂).Connected →
        G.IsRegularOfDegree r → 2 ≤ r →
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
        let m := Fintype.card G.edgeSet
        let n := Fintype.card V
        let p := Fintype.card V₁
        let q := Fintype.card V₂
        distanceSpectrum (doubleJoin G ⊥ ⊥ G₁ G₂) =
          ((Finset.univ.val.map fun i : Fin (p - 1) ↦
              -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
            (Finset.univ.val.map fun j : Fin (q - 1) ↦
              -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
          Multiset.replicate (m - n) (-2 : ℝ) +
          (Finset.univ.val.bind fun i : Fin (n - 1) ↦
            let idx : Fin n := ⟨i.1 + 1, by omega⟩
            {-2 + Real.sqrt (G.adjEigenvalues idx + (r : ℝ)),
             -2 - Real.sqrt (G.adjEigenvalues idx + (r : ℝ))}) +
          (thm3_3QuotientMatrix m n p q r r₁ r₂).charpoly.roots) := by
  intro hlit
  have hcf4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  let G : SimpleGraph (Fin 4) := ⊤
  let G₁ : SimpleGraph (Fin 1) := ⊥
  have hG : G.IsRegularOfDegree 3 := SimpleGraph.IsRegularOfDegree.top
  have hG₁ : G₁.IsRegularOfDegree 0 := SimpleGraph.IsRegularOfDegree.bot
  have hG_conn : G.Connected := top_connected (Fin 4)
  have hG₁_conn : G₁.Connected := bot_subsingleton_connected (Fin 1)
  have hDJ_conn : (doubleJoin G ⊥ ⊥ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular ⊥ ⊥ G₁ G₁ hG (by omega)
  have htrue := thm3_3_distanceSpectrum_bot_bot (G := G) (G₁ := G₁) (G₂ := G₁) hG (by omega)
    hG₁ hG₁
  have hfalse := hlit (Fin 4) (Fin 1) (Fin 1) G G₁ G₁ 3 0 0 hG_conn hG₁_conn hG₁_conn hDJ_conn
    hG (by omega) hG₁ hG₁
  dsimp only at htrue hfalse
  have hcomb := htrue.symm.trans hfalse
  have hmid := Multiset.add_right_inj.mp (Multiset.add_left_inj.mp hcomb)
  have hmom := congrArg (fun S : Multiset ℝ ↦ (S.map fun x ↦ (x + 2) ^ 2).sum) hmid
  rw [sum_map_bind_univ_eq, sum_map_bind_univ_eq] at hmom
  have heig : ∀ i : Fin (Fintype.card (Fin 4) - 1),
      G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((3 : ℕ) : ℝ) = 2 := by
    intro i
    have hne : (⟨i.1 + 1, by omega⟩ : Fin (Fintype.card (Fin 4))).1 ≠ 0 := by dsimp; omega
    rw [adjEigenvalues_top_of_ne_zero _ hne]
    norm_num
  have h1 : ∀ i : Fin (Fintype.card (Fin 4) - 1),
      ((({-2 + 2 * Real.sqrt (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((3 : ℕ) : ℝ)),
          -2 - 2 * Real.sqrt (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((3 : ℕ) : ℝ))} :
        Multiset ℝ).map fun x ↦ (x + 2) ^ 2).sum) = 16 := by
    intro i
    rw [heig i, sum_shift_sq_pair 2 2 (by norm_num)]
    norm_num
  have h2 : ∀ i : Fin (Fintype.card (Fin 4) - 1),
      ((({-2 + Real.sqrt (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((3 : ℕ) : ℝ)),
          -2 - Real.sqrt (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((3 : ℕ) : ℝ))} :
        Multiset ℝ).map fun x ↦ (x + 2) ^ 2).sum) = 4 := by
    intro i
    have h := sum_shift_sq_pair 1 2 (by norm_num)
    rw [one_mul, one_pow, mul_one] at h
    rw [heig i, h]
    norm_num
  simp_rw [h1, h2] at hmom
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmom
  norm_num at hmom

/-- **Shared-carrier disproof of Theorem 3.3 without `2 ≤ r`
(`Distance_spectra_of_some_double_join.tex:87, 112, 242-255`)**:
Dropping `2 ≤ r` violates `m ≥ n` (`Definition 2.1`) and breaks the eigenvalue count even when
`G`, `G₁`, `G₂`, and the resulting double join are all connected of diameter `3`: for `G = K_2`
(`⊤ : SimpleGraph (Fin 2)`, `1`-regular, `n = 2, m = 1`) and `G₁ = G₂ = K_1`
(`⊥ : SimpleGraph (Fin 1)`), `doubleJoin G ⊥ ⊥ G₁ G₂` is connected of diameter `3` and order `5`
(at most `5` eigenvalues), whereas Theorem 3.3's RHS produces `6` eigenvalues (`2` copies of `-2`
from item 3 plus `4` distinct real roots of `thm3_3QuotientMatrix 1 2 1 1 1 0 0`). -/
theorem not_thm3_3_without_two_le_degree :
    ¬(∀ (V V₁ V₂ : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
        [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
        (r r₁ r₂ : ℕ),
        G.Connected → G₁.Connected → G₂.Connected →
        (doubleJoin G ⊥ ⊥ G₁ G₂).Connected →
        (doubleJoin G ⊥ ⊥ G₁ G₂).diam = 3 →
        G.IsRegularOfDegree r → 1 ≤ r →
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
        let m := Fintype.card G.edgeSet
        let n := Fintype.card V
        let p := Fintype.card V₁
        let q := Fintype.card V₂
        distanceSpectrum (doubleJoin G ⊥ ⊥ G₁ G₂) =
          ((Finset.univ.val.map fun i : Fin (p - 1) ↦
              -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
            (Finset.univ.val.map fun j : Fin (q - 1) ↦
              -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
          Multiset.replicate (m - n) (-2 : ℝ) +
          (Finset.univ.val.bind fun i : Fin (n - 1) ↦
            let idx : Fin n := ⟨i.1 + 1, by omega⟩
            {-2 + 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ)),
             -2 - 2 * Real.sqrt (G.adjEigenvalues idx + (r : ℝ))}) +
          (thm3_3QuotientMatrix m n p q r r₁ r₂).charpoly.roots) := by
  intro hbad
  let G : SimpleGraph (Fin 2) := ⊤
  let G₁ : SimpleGraph (Fin 1) := ⊥
  have hG : G.IsRegularOfDegree 1 := SimpleGraph.IsRegularOfDegree.top
  have hG₁ : G₁.IsRegularOfDegree 0 := SimpleGraph.IsRegularOfDegree.bot
  have hG_conn : G.Connected := top_connected (Fin 2)
  have hG₁_conn : G₁.Connected := bot_subsingleton_connected (Fin 1)
  have hDJ_conn : (doubleJoin G ⊥ ⊥ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular ⊥ ⊥ G₁ G₁ hG (by omega)
  have hDJ_diam : (doubleJoin G ⊥ ⊥ G₁ G₁).diam = 3 :=
    doubleJoin_diam_eq_three_of_regular ⊥ ⊥ G₁ G₁ hG (by omega)
  have hm1 : Fintype.card G.edgeSet = 1 := by
    have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
    rw [Fintype.card_fin] at h2m
    omega
  have hspec := hbad (Fin 2) (Fin 1) (Fin 1) G G₁ G₁ 1 0 0 hG_conn hG₁_conn hG₁_conn
    hDJ_conn hDJ_diam hG (by omega) hG₁ hG₁
  dsimp only at hspec
  have hle5 : Multiset.card (distanceSpectrum (doubleJoin G ⊥ ⊥ G₁ G₁)) ≤ 5 := by
    rw [distanceSpectrum_def]
    refine (Polynomial.card_roots' _).trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      hm1, Fintype.card_fin, Fintype.card_fin]
  have hspec_card := congrArg Multiset.card hspec
  have hpair (x y : ℝ) : Multiset.card ({x, y} : Multiset ℝ) = 2 := rfl
  have hquad2 :
      Multiset.card (Finset.univ.val.bind fun i : Fin (Fintype.card (Fin 2) - 1) ↦
        ({-2 + 2 * Real.sqrt (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((1 : ℕ) : ℝ)),
          -2 - 2 * Real.sqrt (G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + ((1 : ℕ) : ℝ))} :
          Multiset ℝ)) = 2 := by
    rw [Multiset.card_bind, Function.comp_def]
    simp_rw [hpair]
    simp only [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.sum_replicate, smul_eq_mul]
  let Q := thm3_3QuotientMatrix 1 2 1 1 1 0 0
  let qPoly := partitionedQuarticPoly 0 2 0 0 1 2 1 1 1 2 3 2 (Real.sqrt 2)
  have hQ_eq : Q = partitionedQuotientMatrix 0 2 0 0 1 2 1 1 1 2 3 2 := by
    rw [partitionedQuotientMatrix_def]
    change !![(2 * (((1 : ℕ) : ℝ) - 1)), (3 * ((2 : ℕ) : ℝ) - 4), ((1 : ℕ) : ℝ),
        (2 * ((1 : ℕ) : ℝ));
      (3 * ((1 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ)), (2 * (((2 : ℕ) : ℝ) - 1)),
        (2 * ((1 : ℕ) : ℝ)), ((1 : ℕ) : ℝ);
      ((1 : ℕ) : ℝ), (2 * ((2 : ℕ) : ℝ)), (2 * (((1 : ℕ) : ℝ) - 1) - ((0 : ℕ) : ℝ)),
        (3 * ((1 : ℕ) : ℝ));
      (2 * ((1 : ℕ) : ℝ)), ((2 : ℕ) : ℝ), (3 * ((1 : ℕ) : ℝ)),
        (2 * (((1 : ℕ) : ℝ) - 1) - ((0 : ℕ) : ℝ))] = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Nat.cast_ofNat] <;> norm_num
  have hcp : Q.charpoly = qPoly := by
    rw [hQ_eq]
    exact charpoly_partitionedQuotientMatrix_eq_quarticPoly 0 2 0 0 (by omega) 1 2 3 2
      (Real.sqrt 2) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hq_ne : qPoly ≠ 0 := (monic_partitionedQuarticPoly _ _ _ _ _ _ _ _ _ _ _ _ _).ne_zero
  have hev : ∀ x : ℝ, qPoly.eval x = x ^ 4 - 2 * x ^ 3 - 26 * x ^ 2 - 24 * x := by
    intro x
    dsimp only [qPoly]
    rw [partitionedQuarticPoly_def]
    dsimp only
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Nat.cast_ofNat]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsq2]
    ring
  have hmem_of_eval : ∀ r : ℝ, qPoly.eval r = 0 → r ∈ Q.charpoly.roots := fun r hr ↦ by
    rw [hcp, Polynomial.mem_roots hq_ne]
    exact hr
  obtain ⟨r₀, hr₀_mem, hr₀_ev⟩ := intermediate_value_Ioo' (show (-4 : ℝ) ≤ -2 by norm_num)
    qPoly.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (qPoly.eval (-2)) (qPoly.eval (-4)) from
      ⟨by rw [hev]; norm_num, by rw [hev]; norm_num⟩)
  obtain ⟨r₁, hr₁_mem, hr₁_ev⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ -1 by norm_num)
    qPoly.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (qPoly.eval (-2)) (qPoly.eval (-1)) from
      ⟨by rw [hev]; norm_num, by rw [hev]; norm_num⟩)
  obtain ⟨r₃, hr₃_mem, hr₃_ev⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 7 by norm_num)
    qPoly.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (qPoly.eval 1) (qPoly.eval 7) from
      ⟨by rw [hev]; norm_num, by rw [hev]; norm_num⟩)
  have hr₀_lt : r₀ < -2 := hr₀_mem.2
  have hr₁_gt : -2 < r₁ := hr₁_mem.1
  have hr₁_lt : r₁ < -1 := hr₁_mem.2
  have hr₃_gt : 1 < r₃ := hr₃_mem.1
  have hr01 : r₀ ≠ r₁ := by linarith
  have hr02 : r₀ ≠ 0 := by linarith
  have hr03 : r₀ ≠ r₃ := by linarith
  have hr12 : r₁ ≠ 0 := by linarith
  have hr13 : r₁ ≠ r₃ := by linarith
  have hr23 : (0 : ℝ) ≠ r₃ := by linarith
  have h4_le : 4 ≤ Multiset.card Q.charpoly.roots := by
    have hsub : ({r₀, r₁, 0, r₃} : Finset ℝ) ⊆ Q.charpoly.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmem_of_eval _ hr₀_ev
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmem_of_eval _ hr₁_ev
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmem_of_eval 0 (by rw [hev]; norm_num)
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact hmem_of_eval _ hr₃_ev
    have hcard4 : ({r₀, r₁, 0, r₃} : Finset ℝ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hr01, hr02, hr03]),
        Finset.card_insert_of_notMem (by simp [hr12, hr13]),
        Finset.card_insert_of_notMem (by simp [hr23]), Finset.card_singleton]
    calc
      4 = ({r₀, r₁, 0, r₃} : Finset ℝ).card := hcard4.symm
      _ ≤ Q.charpoly.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card Q.charpoly.roots := Multiset.toFinset_card_le Q.charpoly.roots
  have hQ_eq' :
      thm3_3QuotientMatrix (Fintype.card G.edgeSet) (Fintype.card (Fin 2)) (Fintype.card (Fin 1))
        (Fintype.card (Fin 1)) 1 0 0 = Q := by
    rw [hm1, Fintype.card_fin, Fintype.card_fin]
  rw [Multiset.card_add, Multiset.card_add, hquad2, hQ_eq'] at hspec_card
  omega

/-- **Shared-carrier disproof of literal Theorem 3.4 `l - k - 3` placeholder
(`Distance_spectra_of_some_double_join.tex:284`)**:
For **every** choice of constants `l, k : ℝ` (including the proof constants `l = 3, k = 2` from
`L299`), replacing `λ_i(G) - μ_i(H) - 3` by `l - k - 3` in Theorem 3.4 item 3 is false, refuted on
`G = k33Graph` across `H = ⊥` and `H = k33Graph.lineGraph`. -/
theorem not_thm3_4_literal_lk_placeholder (l k : ℝ) :
    ¬(∀ (V V₁ V₂ : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
        [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (H : SimpleGraph G.edgeSet) [DecidableRel H.Adj]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
        (r r₁ r₂ t_deg : ℕ),
        G.Connected → G₁.Connected → G₂.Connected →
        (doubleJoin G H Gᶜ G₁ G₂).Connected →
        G.CliqueFree 3 → (hG : G.IsRegularOfDegree r) → (hr : 2 ≤ r) →
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
        H.IsRegularOfDegree t_deg →
        (H = ⊥ ∨ H = G.lineGraph) →
        let m := Fintype.card G.edgeSet
        let n := Fintype.card V
        let p := Fintype.card V₁
        let q := Fintype.card V₂
        have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
        distanceSpectrum (doubleJoin G H Gᶜ G₁ G₂) =
          ((Finset.univ.val.map fun i : Fin (p - 1) ↦
              -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
            (Finset.univ.val.map fun j : Fin (q - 1) ↦
              -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
          (Finset.univ.val.map fun idx : Fin (m - n) ↦
            -(2 + H.adjEigenvalues ⟨n + idx.1, by omega⟩)) +
          (Finset.univ.val.bind fun i : Fin (n - 1) ↦
            let idxV : Fin n := ⟨i.1 + 1, by omega⟩
            let idxE : Fin m := ⟨i.1 + 1, by omega⟩
            {((l - k - 3) +
                Real.sqrt ((G.adjEigenvalues idxV + H.adjEigenvalues idxE) ^ 2 +
                  2 * H.adjEigenvalues idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
             ((l - k - 3) -
                Real.sqrt ((G.adjEigenvalues idxV + H.adjEigenvalues idxE) ^ 2 +
                  2 * H.adjEigenvalues idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) +
          (thm3_4QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots) := by
  intro hlit
  have hcf6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hm9 : Fintype.card k33Graph.edgeSet = 9 := card_k33Graph_edgeSet
  let G₁ : SimpleGraph (Fin 1) := ⊥
  have hG₁ : G₁.IsRegularOfDegree 0 := SimpleGraph.IsRegularOfDegree.bot
  have hG₁_conn : G₁.Connected :=
    ⟨fun u v ↦ (Subsingleton.elim u v) ▸ SimpleGraph.Reachable.refl u⟩
  -- Instantiate 1: H = ⊥ (t_deg = 0)
  have hDJ1_conn : (doubleJoin k33Graph ⊥ k33Graphᶜ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular ⊥ k33Graphᶜ G₁ G₁ k33Graph_isRegularOfDegree (by omega)
  have htrue1 := thm3_4_distanceSpectrum_compl_of_bot_or_lineGraph
    (G := k33Graph) (H := ⊥) (G₁ := G₁) (G₂ := G₁)
    k33Graph_cliqueFree_three k33Graph_isRegularOfDegree (by omega) hG₁ hG₁
    SimpleGraph.IsRegularOfDegree.bot (Or.inl rfl)
  have hfalse1 := hlit (Fin 6) (Fin 1) (Fin 1) k33Graph ⊥ G₁ G₁ 3 0 0 0
    k33Graph_connected hG₁_conn hG₁_conn hDJ1_conn
    k33Graph_cliqueFree_three k33Graph_isRegularOfDegree (by omega) hG₁ hG₁
    SimpleGraph.IsRegularOfDegree.bot (Or.inl rfl)
  dsimp only at htrue1 hfalse1
  have hmid1 := Multiset.add_right_inj.mp (Multiset.add_left_inj.mp
    (htrue1.symm.trans hfalse1))
  have hsum1 := congrArg Multiset.sum hmid1
  rw [sum_bind_univ_eq, sum_bind_univ_eq] at hsum1
  simp only [sum_linear_quad_pair, adjEigenvalues_bot, sub_zero] at hsum1
  -- Instantiate 2: H = k33Graph.lineGraph (t_deg = 4)
  have hL_reg : k33Graph.lineGraph.IsRegularOfDegree 4 :=
    lineGraph_isRegularOfDegree k33Graph_isRegularOfDegree (by omega)
  have hDJ2_conn : (doubleJoin k33Graph k33Graph.lineGraph k33Graphᶜ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular k33Graph.lineGraph k33Graphᶜ G₁ G₁
      k33Graph_isRegularOfDegree (by omega)
  have htrue2 := thm3_4_distanceSpectrum_compl_of_bot_or_lineGraph
    (G := k33Graph) (H := k33Graph.lineGraph) (G₁ := G₁) (G₂ := G₁)
    k33Graph_cliqueFree_three k33Graph_isRegularOfDegree (by omega) hG₁ hG₁
    hL_reg (Or.inr rfl)
  have hfalse2 := hlit (Fin 6) (Fin 1) (Fin 1) k33Graph k33Graph.lineGraph G₁ G₁ 3 0 0 4
    k33Graph_connected hG₁_conn hG₁_conn hDJ2_conn
    k33Graph_cliqueFree_three k33Graph_isRegularOfDegree (by omega) hG₁ hG₁
    hL_reg (Or.inr rfl)
  dsimp only at htrue2 hfalse2
  have hmid2 := Multiset.add_right_inj.mp (Multiset.add_left_inj.mp
    (htrue2.symm.trans hfalse2))
  have hsum2 := congrArg Multiset.sum hmid2
  rw [sum_bind_univ_eq, sum_bind_univ_eq] at hsum2
  simp only [sum_linear_quad_pair] at hsum2
  -- Evaluate both finite sums of 5 elements
  have heval1 : (∑ i : Fin (Fintype.card (Fin 6) - 1),
      (k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ - 3)) = -18 := by
    have hcard : Fintype.card (Fin 6) - 1 = 5 := rfl
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_five]
    simp only [k33Graph_adjEigenvalues, Fin.val_cast]
    norm_num
  have heval2 : (∑ i : Fin (Fintype.card (Fin 6) - 1),
      (k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
        k33Graph.lineGraph.adjEigenvalues ⟨i.1 + 1, by omega⟩ - 3)) = -20 := by
    have hlg : ∀ i : Fin (Fintype.card (Fin 6) - 1),
        k33Graph.lineGraph.adjEigenvalues ⟨i.1 + 1, by omega⟩ =
          k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1 := by
      intro i
      rw [adjEigenvalues_lineGraph_of_isRegularOfDegree k33Graph_isRegularOfDegree (by omega)]
      have hlt : i.1 + 1 < Fintype.card (Fin 6) := by omega
      simp only [hlt, ↓reduceDIte]
      norm_num
      ring
    simp_rw [hlg]
    have hconst : ∀ i : Fin (Fintype.card (Fin 6) - 1),
        k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
          (k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) - 3 = -4 := fun _ ↦ by ring
    simp_rw [hconst]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hrhs : (∑ _i : Fin (Fintype.card (Fin 6) - 1), (l - k - 3)) = 5 * (l - k - 3) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [heval1, hrhs] at hsum1
  rw [heval2, hrhs] at hsum2
  linarith

/-- **Shared-carrier disproof of sorted `H.adjEigenvalues` in Theorem 3.4 for `H = G.lineGraphᶜ`
(`Distance_spectra_of_some_double_join.tex:278, 282, 284`)**:
Under non-increasing eigenvalue indexing `H.adjEigenvalues`, Theorem 3.4 fails for
`H = G.lineGraphᶜ`, refuted on `G = k33Graph`, `G₁ = K_1`, `G₂ = K_1` (`-212 ≠ -320` on the sum of
cubes of items 2 and 3). -/
theorem not_thm3_4_sorted_compl_lineGraph :
    ¬(∀ (V V₁ V₂ : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
        [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (H : SimpleGraph G.edgeSet) [DecidableRel H.Adj]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
        (r r₁ r₂ t_deg : ℕ),
        G.Connected → G₁.Connected → G₂.Connected →
        (doubleJoin G H Gᶜ G₁ G₂).Connected →
        G.CliqueFree 3 → (hG : G.IsRegularOfDegree r) → (hr : 2 ≤ r) →
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
        H.IsRegularOfDegree t_deg →
        H = G.lineGraphᶜ →
        let m := Fintype.card G.edgeSet
        let n := Fintype.card V
        let p := Fintype.card V₁
        let q := Fintype.card V₂
        have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
        distanceSpectrum (doubleJoin G H Gᶜ G₁ G₂) =
          ((Finset.univ.val.map fun i : Fin (p - 1) ↦
              -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
            (Finset.univ.val.map fun j : Fin (q - 1) ↦
              -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
          (Finset.univ.val.map fun idx : Fin (m - n) ↦
            -(2 + H.adjEigenvalues ⟨n + idx.1, by omega⟩)) +
          (Finset.univ.val.bind fun i : Fin (n - 1) ↦
            let idxV : Fin n := ⟨i.1 + 1, by omega⟩
            let idxE : Fin m := ⟨i.1 + 1, by omega⟩
            {((G.adjEigenvalues idxV - H.adjEigenvalues idxE - 3) +
                Real.sqrt ((G.adjEigenvalues idxV + H.adjEigenvalues idxE) ^ 2 +
                  2 * H.adjEigenvalues idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2,
             ((G.adjEigenvalues idxV - H.adjEigenvalues idxE - 3) -
                Real.sqrt ((G.adjEigenvalues idxV + H.adjEigenvalues idxE) ^ 2 +
                  2 * H.adjEigenvalues idxE + 6 * G.adjEigenvalues idxV + 4 * (r : ℝ) + 1)) / 2}) +
          (thm3_4QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots) := by
  intro hlit
  have hcf6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hm9 : Fintype.card k33Graph.edgeSet = 9 := card_k33Graph_edgeSet
  let G₁ : SimpleGraph (Fin 1) := ⊥
  have hG₁ : G₁.IsRegularOfDegree 0 := SimpleGraph.IsRegularOfDegree.bot
  have hG₁_conn : G₁.Connected :=
    ⟨fun u v ↦ (Subsingleton.elim u v) ▸ SimpleGraph.Reachable.refl u⟩
  have hDJ_conn : (doubleJoin k33Graph k33Graph.lineGraphᶜ k33Graphᶜ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular k33Graph.lineGraphᶜ k33Graphᶜ G₁ G₁
      k33Graph_isRegularOfDegree (by omega)
  have hL_reg : k33Graph.lineGraph.IsRegularOfDegree 4 :=
    lineGraph_isRegularOfDegree k33Graph_isRegularOfDegree (by omega)
  have hHc_reg : (k33Graph.lineGraphᶜ).IsRegularOfDegree 4 := by
    simpa [hm9] using hL_reg.compl
  let μH : Fin (Fintype.card k33Graph.edgeSet) → ℝ := fun i ↦
    if h : i.1 < Fintype.card (Fin 6) then
      1 - (3 : ℝ) - k33Graph.adjEigenvalues ⟨i.1, h⟩
    else 1
  have htrue := thm3_4_distanceSpectrum_compl (G := k33Graph) (H := k33Graph.lineGraphᶜ)
    (G₁ := G₁) (G₂ := G₁) (r := 3) (r₁ := 0) (r₂ := 0) (t_deg := 4)
    k33Graph_cliqueFree_three k33Graph_isRegularOfDegree (by omega) hG₁ hG₁ μH
    (Or.inr (Or.inr ⟨rfl, by omega, fun _ ↦ rfl⟩))
  have hfalse := hlit (Fin 6) (Fin 1) (Fin 1) k33Graph (k33Graph.lineGraphᶜ) G₁ G₁ 3 0 0 4
    k33Graph_connected hG₁_conn hG₁_conn hDJ_conn
    k33Graph_cliqueFree_three k33Graph_isRegularOfDegree (by omega) hG₁ hG₁ hHc_reg rfl
  dsimp only at htrue hfalse
  have hcomb := Multiset.add_left_inj.mp (htrue.symm.trans hfalse)
  rw [add_assoc (_ + _) _ _, add_assoc (_ + _) _ _] at hcomb
  have hmid := Multiset.add_right_inj.mp hcomb
  have hmom := congrArg (fun S : Multiset ℝ ↦ (S.map fun x ↦ x ^ 3).sum) hmid
  simp only [Multiset.map_add, Multiset.sum_add, sum_map_map_univ_eq, sum_map_bind_univ_eq] at hmom
  have hHc_eig : ∀ (k : ℕ) (hk : k < Fintype.card k33Graph.edgeSet), k ≠ 0 →
      (k33Graph.lineGraphᶜ).adjEigenvalues ⟨k, hk⟩ = if k ≤ 4 then 1 else -2 := by
    intro k hk hne
    rw [adjEigenvalues_compl_of_isRegularOfDegree hL_reg ⟨k, hk⟩ hne,
      adjEigenvalues_lineGraph_of_isRegularOfDegree k33Graph_isRegularOfDegree (by omega)]
    by_cases hk3 : k ≤ 3
    · have hk4 : k ≤ 4 := by omega
      have hnot : ¬(Fintype.card k33Graph.edgeSet - k < Fintype.card (Fin 6)) := by omega
      simp only [hk4, ↓reduceIte, hnot, ↓reduceDIte]
      norm_num
    · by_cases hk4 : k = 4
      · subst hk4
        have hlt : Fintype.card k33Graph.edgeSet - 4 < Fintype.card (Fin 6) := by omega
        have hne0 : Fintype.card k33Graph.edgeSet - 4 ≠ 0 := by omega
        have hnot4 : ¬(Fintype.card k33Graph.edgeSet - 4 ≤ 4) := by omega
        simp only [le_refl, ↓reduceIte, hlt, ↓reduceDIte, k33Graph_adjEigenvalues, hne0, hnot4]
        norm_num
      · have hnot_le4 : ¬(k ≤ 4) := by omega
        have hlt : Fintype.card k33Graph.edgeSet - k < Fintype.card (Fin 6) := by omega
        have hne0 : Fintype.card k33Graph.edgeSet - k ≠ 0 := by omega
        have hle4 : Fintype.card k33Graph.edgeSet - k ≤ 4 := by omega
        simp only [hnot_le4, ↓reduceIte, hlt, ↓reduceDIte, k33Graph_adjEigenvalues, hne0, hle4]
        norm_num
  have hE_true : (∑ idx : Fin (Fintype.card k33Graph.edgeSet - Fintype.card (Fin 6)),
      (-(2 + μH ⟨Fintype.card (Fin 6) + idx.1, by omega⟩)) ^ 3) = -81 := by
    have hc : ∀ idx : Fin (Fintype.card k33Graph.edgeSet - Fintype.card (Fin 6)),
        (-(2 + μH ⟨Fintype.card (Fin 6) + idx.1, by omega⟩)) ^ 3 = -27 := by
      intro idx
      have hnot : ¬(Fintype.card (Fin 6) + idx.1 < Fintype.card (Fin 6)) := by omega
      dsimp only [μH]
      simp only [hnot, ↓reduceDIte]
      norm_num
    simp_rw [hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm9, hcf6, nsmul_eq_mul]
    norm_num
  have hE_sort : (∑ idx : Fin (Fintype.card k33Graph.edgeSet - Fintype.card (Fin 6)),
      (-(2 + (k33Graph.lineGraphᶜ).adjEigenvalues
        ⟨Fintype.card (Fin 6) + idx.1, by omega⟩)) ^ 3) = 0 := by
    have hc : ∀ idx : Fin (Fintype.card k33Graph.edgeSet - Fintype.card (Fin 6)),
        (-(2 + (k33Graph.lineGraphᶜ).adjEigenvalues
          ⟨Fintype.card (Fin 6) + idx.1, by omega⟩)) ^ 3 = 0 := by
      intro idx
      have hne : Fintype.card (Fin 6) + idx.1 ≠ 0 := by omega
      have hgt : ¬(Fintype.card (Fin 6) + idx.1 ≤ 4) := by omega
      rw [hHc_eig _ _ hne]
      simp only [hgt, ↓reduceIte]
      norm_num
    simp_rw [hc]
    simp only [Finset.sum_const_zero]
  have hQ_true : (∑ i : Fin (Fintype.card (Fin 6) - 1),
      ((({((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
              μH ⟨i.1 + 1, by omega⟩ - 3) +
            Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                μH ⟨i.1 + 1, by omega⟩) ^ 2 +
              2 * μH ⟨i.1 + 1, by omega⟩ +
              6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2,
          ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
              μH ⟨i.1 + 1, by omega⟩ - 3) -
            Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                μH ⟨i.1 + 1, by omega⟩) ^ 2 +
              2 * μH ⟨i.1 + 1, by omega⟩ +
              6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2} :
        Multiset ℝ).map fun x ↦ x ^ 3).sum)) = -131 := by
    have hterm : ∀ i : Fin (Fintype.card (Fin 6) - 1),
        ((({((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
                μH ⟨i.1 + 1, by omega⟩ - 3) +
              Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                  μH ⟨i.1 + 1, by omega⟩) ^ 2 +
                2 * μH ⟨i.1 + 1, by omega⟩ +
                6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2,
            ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
                μH ⟨i.1 + 1, by omega⟩ - 3) -
              Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                  μH ⟨i.1 + 1, by omega⟩) ^ 2 +
                2 * μH ⟨i.1 + 1, by omega⟩ +
                6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2} :
          Multiset ℝ).map fun x ↦ x ^ 3).sum) = if i.1 < 4 then -10 else -91 := by
      intro i
      have hlt6 : i.1 + 1 < Fintype.card (Fin 6) := by omega
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hμ_i : μH ⟨i.1 + 1, by omega⟩ =
          1 - 3 - k33Graph.adjEigenvalues ⟨i.1 + 1, hlt6⟩ := by
        dsimp only [μH]
        simp only [hlt6, ↓reduceDIte]
      rw [hμ_i]
      simp only [k33Graph_adjEigenvalues, hne0, ↓reduceIte]
      by_cases hi4 : i.1 < 4
      · have hle4 : i.1 + 1 ≤ 4 := by omega
        simp only [hi4, hle4, ↓reduceIte]
        rw [sum_cube_quad_pair _ _ (by norm_num)]
        norm_num
      · have hnot4 : ¬(i.1 + 1 ≤ 4) := by omega
        simp only [hi4, hnot4, ↓reduceIte]
        rw [sum_cube_quad_pair _ _ (by norm_num)]
        norm_num
    simp_rw [hterm]
    have hcard : Fintype.card (Fin 6) - 1 = 5 := rfl
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_five]
    simp only [Fin.val_cast]
    norm_num
  have hQ_sort : (∑ i : Fin (Fintype.card (Fin 6) - 1),
      ((({((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
              (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ - 3) +
            Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) ^ 2 +
              2 * (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ +
              6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2,
          ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
              (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ - 3) -
            Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) ^ 2 +
              2 * (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ +
              6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2} :
        Multiset ℝ).map fun x ↦ x ^ 3).sum)) = -320 := by
    have hterm : ∀ i : Fin (Fintype.card (Fin 6) - 1),
        ((({((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
                (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ - 3) +
              Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                  (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) ^ 2 +
                2 * (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2,
            ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ -
                (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ - 3) -
              Real.sqrt ((k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                  (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) ^ 2 +
                2 * (k33Graph.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ +
                6 * k33Graph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ) + 1)) / 2} :
          Multiset ℝ).map fun x ↦ x ^ 3).sum) = -64 := by
      intro i
      have hne0 : i.1 + 1 ≠ 0 := by omega
      rw [hHc_eig (i.1 + 1) (by omega) hne0]
      simp only [k33Graph_adjEigenvalues, hne0, ↓reduceIte]
      by_cases hle4 : i.1 + 1 ≤ 4
      · simp only [hle4, ↓reduceIte]
        rw [sum_cube_quad_pair _ _ (by norm_num)]
        norm_num
      · simp only [hle4, ↓reduceIte]
        rw [sum_cube_quad_pair _ _ (by norm_num)]
        norm_num
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hE_true, hQ_true, hE_sort, hQ_sort] at hmom
  norm_num at hmom

/-- **Shared-carrier disproof of sorted `H.adjEigenvalues` in Theorem 3.5 for `H = Gᶜ`
(`Distance_spectra_of_some_double_join.tex:314, 320`)**:
Under non-increasing eigenvalue indexing `H.adjEigenvalues`, Theorem 3.5 fails for `H = Gᶜ` when
`G` has asymmetric non-Perron spectrum, refuted on `G = prismGraph`, `G₁ = K_1`, `G₂ = K_1`
(`-133 ≠ -172` on the sum of cubes of item 3). -/
theorem not_thm3_5_sorted_compl_self :
    ¬(∀ (V V₁ V₂ : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
        [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (H : SimpleGraph V) [DecidableRel H.Adj]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
        (r r₁ r₂ t_deg : ℕ),
        G.Connected → G₁.Connected → G₂.Connected →
        (doubleJoin G ⊤ H G₁ G₂).Connected →
        G.IsRegularOfDegree r → 2 ≤ r →
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
        H.IsRegularOfDegree t_deg →
        H = Gᶜ →
        let m := Fintype.card G.edgeSet
        let n := Fintype.card V
        let p := Fintype.card V₁
        let q := Fintype.card V₂
        distanceSpectrum (doubleJoin G ⊤ H G₁ G₂) =
          ((Finset.univ.val.map fun i : Fin (p - 1) ↦
              -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
            (Finset.univ.val.map fun j : Fin (q - 1) ↦
              -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
          Multiset.replicate (m - n) (-1 : ℝ) +
          (Finset.univ.val.bind fun i : Fin (n - 1) ↦
            let idx : Fin n := ⟨i.1 + 1, by omega⟩
            {((-3 - H.adjEigenvalues idx) +
                Real.sqrt ((H.adjEigenvalues idx + 1) ^ 2 +
                  4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2,
             ((-3 - H.adjEigenvalues idx) -
                Real.sqrt ((H.adjEigenvalues idx + 1) ^ 2 +
                  4 * G.adjEigenvalues idx + 4 * (r : ℝ))) / 2}) +
          (thm3_5QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots) := by
  intro hlit
  have hcf6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  let G₁ : SimpleGraph (Fin 1) := ⊥
  have hG₁ : G₁.IsRegularOfDegree 0 := SimpleGraph.IsRegularOfDegree.bot
  have hG₁_conn : G₁.Connected :=
    ⟨fun u v ↦ (Subsingleton.elim u v) ▸ SimpleGraph.Reachable.refl u⟩
  have hDJ_conn : (doubleJoin prismGraph ⊤ prismGraphᶜ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular ⊤ prismGraphᶜ G₁ G₁ prismGraph_isRegularOfDegree (by omega)
  have hHc_reg : (prismGraphᶜ).IsRegularOfDegree 2 := by
    simpa using prismGraph_isRegularOfDegree.compl
  let μH : Fin (Fintype.card (Fin 6)) → ℝ := fun i ↦ -1 - prismGraph.adjEigenvalues i
  have htrue := thm3_5_distanceSpectrum_top_left (G := prismGraph) (H := prismGraphᶜ)
    (G₁ := G₁) (G₂ := G₁) (r := 3) (r₁ := 0) (r₂ := 0) (t_deg := 2)
    prismGraph_isRegularOfDegree (by omega) hG₁ hG₁ μH
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun _ _ ↦ rfl⟩)))
  have hfalse := hlit (Fin 6) (Fin 1) (Fin 1) prismGraph (prismGraphᶜ) G₁ G₁ 3 0 0 2
    prismGraph_connected hG₁_conn hG₁_conn hDJ_conn
    prismGraph_isRegularOfDegree (by omega) hG₁ hG₁ hHc_reg rfl
  dsimp only at htrue hfalse
  have hmid := Multiset.add_right_inj.mp (Multiset.add_left_inj.mp
    (htrue.symm.trans hfalse))
  have hmom := congrArg (fun S : Multiset ℝ ↦ (S.map fun x ↦ x ^ 3).sum) hmid
  rw [sum_map_bind_univ_eq, sum_map_bind_univ_eq] at hmom
  have hQ_true : (∑ i : Fin (Fintype.card (Fin 6) - 1),
      ((({((-3 - μH ⟨i.1 + 1, by omega⟩) +
            Real.sqrt ((μH ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * prismGraph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2,
          ((-3 - μH ⟨i.1 + 1, by omega⟩) -
            Real.sqrt ((μH ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * prismGraph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2} :
        Multiset ℝ).map fun x ↦ x ^ 3).sum)) = -133 := by
    have hcard : Fintype.card (Fin 6) - 1 = 5 := rfl
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_five]
    dsimp only [μH]
    simp only [prismGraph_adjEigenvalues, Fin.val_cast]
    repeat rw [sum_cube_quad_pair _ _ (by norm_num)]
    norm_num
  have hQ_sort : (∑ i : Fin (Fintype.card (Fin 6) - 1),
      ((({((-3 - (prismGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) +
            Real.sqrt (((prismGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * prismGraph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2,
          ((-3 - (prismGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) -
            Real.sqrt (((prismGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * prismGraph.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2} :
        Multiset ℝ).map fun x ↦ x ^ 3).sum)) = -172 := by
    have hcompl : ∀ i : Fin (Fintype.card (Fin 6) - 1),
        (prismGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ =
          -1 - prismGraph.adjEigenvalues ⟨Fintype.card (Fin 6) - (i.1 + 1), by omega⟩ := fun i ↦
      adjEigenvalues_compl_of_isRegularOfDegree prismGraph_isRegularOfDegree
        ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
    simp_rw [hcompl]
    have hcard : Fintype.card (Fin 6) - 1 = 5 := rfl
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_five]
    simp only [prismGraph_adjEigenvalues, hcf6, Fin.val_cast]
    repeat rw [sum_cube_quad_pair _ _ (by norm_num)]
    norm_num
  rw [hQ_true, hQ_sort] at hmom
  norm_num at hmom

/-- **Shared-carrier disproof of sorted `H.adjEigenvalues` in Theorem 3.6 for `H = G.lineGraphᶜ`
(`Distance_spectra_of_some_double_join.tex:350, 354, 356`)**:
Under non-increasing eigenvalue indexing `H.adjEigenvalues`, Theorem 3.6 fails for
`H = G.lineGraphᶜ`, refuted on `G = K_4`, `G₁ = K_1`, `G₂ = K_1` (`-96 ≠ -120` on the sum of cubes
of items 2 and 3). -/
theorem not_thm3_6_sorted_compl_lineGraph :
    ¬(∀ (V V₁ V₂ : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
        [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (H : SimpleGraph G.edgeSet) [DecidableRel H.Adj]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
        (r r₁ r₂ t_deg : ℕ),
        G.Connected → G₁.Connected → G₂.Connected →
        (doubleJoin G H ⊤ G₁ G₂).Connected →
        (hG : G.IsRegularOfDegree r) → (hr : 2 ≤ r) →
        G₁.IsRegularOfDegree r₁ → G₂.IsRegularOfDegree r₂ →
        H.IsRegularOfDegree t_deg →
        H = G.lineGraphᶜ →
        let m := Fintype.card G.edgeSet
        let n := Fintype.card V
        let p := Fintype.card V₁
        let q := Fintype.card V₂
        have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
        distanceSpectrum (doubleJoin G H ⊤ G₁ G₂) =
          ((Finset.univ.val.map fun i : Fin (p - 1) ↦
              -(G₁.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 2)) +
            (Finset.univ.val.map fun j : Fin (q - 1) ↦
              -(G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩ + 2))) +
          (Finset.univ.val.map fun idx : Fin (m - n) ↦
            -(2 + H.adjEigenvalues ⟨n + idx.1, by omega⟩)) +
          (Finset.univ.val.bind fun i : Fin (n - 1) ↦
            let idxV : Fin n := ⟨i.1 + 1, by omega⟩
            let idxE : Fin m := ⟨i.1 + 1, by omega⟩
            {((-3 - H.adjEigenvalues idxE) +
                Real.sqrt ((H.adjEigenvalues idxE + 1) ^ 2 +
                  4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2,
             ((-3 - H.adjEigenvalues idxE) -
                Real.sqrt ((H.adjEigenvalues idxE + 1) ^ 2 +
                  4 * G.adjEigenvalues idxV + 4 * (r : ℝ))) / 2}) +
          (thm3_6QuotientMatrix m n p q r r₁ r₂ t_deg).charpoly.roots) := by
  intro hlit
  have hcf4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  let G : SimpleGraph (Fin 4) := ⊤
  let G₁ : SimpleGraph (Fin 1) := ⊥
  have hG : G.IsRegularOfDegree 3 := SimpleGraph.IsRegularOfDegree.top
  have hG₁ : G₁.IsRegularOfDegree 0 := SimpleGraph.IsRegularOfDegree.bot
  have hG_conn : G.Connected := top_connected (Fin 4)
  have hG₁_conn : G₁.Connected := bot_subsingleton_connected (Fin 1)
  have hDJ_conn : (doubleJoin G G.lineGraphᶜ ⊤ G₁ G₁).Connected :=
    doubleJoin_connected_of_regular G.lineGraphᶜ ⊤ G₁ G₁ hG (by omega)
  have hm6 : Fintype.card G.edgeSet = 6 := by
    have h := two_mul_card_edgeSet_eq_card_mul_degree hG
    rw [hcf4] at h; omega
  have hL_reg : G.lineGraph.IsRegularOfDegree 4 :=
    lineGraph_isRegularOfDegree hG (by omega)
  have hHc_reg : (G.lineGraphᶜ).IsRegularOfDegree 1 := by
    simpa [hm6] using hL_reg.compl
  let μH : Fin (Fintype.card G.edgeSet) → ℝ := fun i ↦
    if h : i.1 < Fintype.card (Fin 4) then 1 - (3 : ℝ) - G.adjEigenvalues ⟨i.1, h⟩ else 1
  have htrue := thm3_6_distanceSpectrum_top_right (G := G) (H := G.lineGraphᶜ)
    (G₁ := G₁) (G₂ := G₁) (r := 3) (r₁ := 0) (r₂ := 0) (t_deg := 1)
    hG (by omega) hG₁ hG₁ μH (Or.inr (Or.inr ⟨rfl, by omega, fun _ ↦ rfl⟩))
  have hfalse := hlit (Fin 4) (Fin 1) (Fin 1) G (G.lineGraphᶜ) G₁ G₁ 3 0 0 1
    hG_conn hG₁_conn hG₁_conn hDJ_conn
    hG (by omega) hG₁ hG₁ hHc_reg rfl
  dsimp only at htrue hfalse
  have hcomb := Multiset.add_left_inj.mp (htrue.symm.trans hfalse)
  rw [add_assoc (_ + _) _ _, add_assoc (_ + _) _ _] at hcomb
  have hmid := Multiset.add_right_inj.mp hcomb
  have hmom := congrArg (fun S : Multiset ℝ ↦ (S.map fun x ↦ x ^ 3).sum) hmid
  simp only [Multiset.map_add, Multiset.sum_add, sum_map_map_univ_eq, sum_map_bind_univ_eq] at hmom
  have hHc_eig : ∀ (k : ℕ) (hk : k < Fintype.card G.edgeSet), k ≠ 0 →
      (G.lineGraphᶜ).adjEigenvalues ⟨k, hk⟩ = if k ≤ 2 then 1 else -1 := by
    intro k hk hne
    rw [adjEigenvalues_compl_of_isRegularOfDegree hL_reg ⟨k, hk⟩ hne,
      adjEigenvalues_lineGraph_of_isRegularOfDegree hG (by omega)]
    by_cases hk2 : k ≤ 2
    · have hnot : ¬(Fintype.card G.edgeSet - k < Fintype.card (Fin 4)) := by omega
      simp only [hk2, ↓reduceIte, hnot, ↓reduceDIte]
      norm_num
    · have hlt : Fintype.card G.edgeSet - k < Fintype.card (Fin 4) := by omega
      have hne' : (⟨Fintype.card G.edgeSet - k, hlt⟩ : Fin (Fintype.card (Fin 4))).1 ≠ 0 := by
        dsimp; omega
      simp only [hk2, ↓reduceIte, hlt, ↓reduceDIte]
      rw [adjEigenvalues_top_of_ne_zero _ hne']
      norm_num
  have hE_true : (∑ idx : Fin (Fintype.card G.edgeSet - Fintype.card (Fin 4)),
      (-(2 + μH ⟨Fintype.card (Fin 4) + idx.1, by omega⟩)) ^ 3) = -54 := by
    have hc : ∀ idx : Fin (Fintype.card G.edgeSet - Fintype.card (Fin 4)),
        (-(2 + μH ⟨Fintype.card (Fin 4) + idx.1, by omega⟩)) ^ 3 = -27 := by
      intro idx
      have hnot : ¬(Fintype.card (Fin 4) + idx.1 < Fintype.card (Fin 4)) := by omega
      dsimp only [μH]
      simp only [hnot, ↓reduceDIte]
      norm_num
    simp_rw [hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm6, hcf4, nsmul_eq_mul]
    norm_num
  have hE_sort : (∑ idx : Fin (Fintype.card G.edgeSet - Fintype.card (Fin 4)),
      (-(2 + (G.lineGraphᶜ).adjEigenvalues
        ⟨Fintype.card (Fin 4) + idx.1, by omega⟩)) ^ 3) = -2 := by
    have hc : ∀ idx : Fin (Fintype.card G.edgeSet - Fintype.card (Fin 4)),
        (-(2 + (G.lineGraphᶜ).adjEigenvalues
          ⟨Fintype.card (Fin 4) + idx.1, by omega⟩)) ^ 3 = -1 := by
      intro idx
      have hne : Fintype.card (Fin 4) + idx.1 ≠ 0 := by omega
      have hgt : ¬(Fintype.card (Fin 4) + idx.1 ≤ 2) := by omega
      rw [hHc_eig _ _ hne]
      simp only [hgt, ↓reduceIte]
      norm_num
    simp_rw [hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm6, hcf4, nsmul_eq_mul]
    norm_num
  have hQ_true : (∑ i : Fin (Fintype.card (Fin 4) - 1),
      ((({((-3 - μH ⟨i.1 + 1, by omega⟩) +
            Real.sqrt ((μH ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2,
          ((-3 - μH ⟨i.1 + 1, by omega⟩) -
            Real.sqrt ((μH ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2} :
        Multiset ℝ).map fun x ↦ x ^ 3).sum)) = -42 := by
    have hc : ∀ i : Fin (Fintype.card (Fin 4) - 1),
        ((({((-3 - μH ⟨i.1 + 1, by omega⟩) +
              Real.sqrt ((μH ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
                4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2,
            ((-3 - μH ⟨i.1 + 1, by omega⟩) -
              Real.sqrt ((μH ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
                4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2} :
          Multiset ℝ).map fun x ↦ x ^ 3).sum) = -14 := by
      intro i
      have hlt4 : i.1 + 1 < Fintype.card (Fin 4) := by omega
      have hne : (⟨i.1 + 1, hlt4⟩ : Fin (Fintype.card (Fin 4))).1 ≠ 0 := by dsimp; omega
      have hμ_i : μH ⟨i.1 + 1, by omega⟩ = -1 := by
        dsimp only [μH]
        simp only [hlt4, ↓reduceDIte]
        rw [adjEigenvalues_top_of_ne_zero _ hne]
        norm_num
      rw [hμ_i, adjEigenvalues_top_of_ne_zero _ hne, sum_cube_quad_pair _ _ (by norm_num)]
      norm_num
    simp_rw [hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hQ_sort : (∑ i : Fin (Fintype.card (Fin 4) - 1),
      ((({((-3 - (G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) +
            Real.sqrt (((G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2,
          ((-3 - (G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) -
            Real.sqrt (((G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
              4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2} :
        Multiset ℝ).map fun x ↦ x ^ 3).sum)) = -118 := by
    have hc : ∀ i : Fin (Fintype.card (Fin 4) - 1),
        ((({((-3 - (G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) +
              Real.sqrt (((G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
                4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2,
            ((-3 - (G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩) -
              Real.sqrt (((G.lineGraphᶜ).adjEigenvalues ⟨i.1 + 1, by omega⟩ + 1) ^ 2 +
                4 * G.adjEigenvalues ⟨i.1 + 1, by omega⟩ + 4 * ((3 : ℕ) : ℝ))) / 2} :
          Multiset ℝ).map fun x ↦ x ^ 3).sum) = if i.1 ≤ 1 then -52 else -14 := by
      intro i
      have hlt4 : i.1 + 1 < Fintype.card (Fin 4) := by omega
      have hne : (⟨i.1 + 1, hlt4⟩ : Fin (Fintype.card (Fin 4))).1 ≠ 0 := by dsimp; omega
      rw [hHc_eig (i.1 + 1) (by omega) (by omega), adjEigenvalues_top_of_ne_zero _ hne]
      by_cases hi1 : i.1 ≤ 1
      · have hle2 : i.1 + 1 ≤ 2 := by omega
        simp only [hi1, hle2, ↓reduceIte]
        rw [sum_cube_quad_pair _ _ (by norm_num)]; norm_num
      · have hnot2 : ¬(i.1 + 1 ≤ 2) := by omega
        simp only [hi1, hnot2, ↓reduceIte]
        rw [sum_cube_quad_pair _ _ (by norm_num)]; norm_num
    simp_rw [hc]
    have hcard : Fintype.card (Fin 4) - 1 = 3 := rfl
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_three]
    simp only [Fin.val_cast]
    norm_num
  rw [hE_true, hQ_true, hE_sort, hQ_sort] at hmom
  norm_num at hmom

end Papers.arxiv_2209_11440
