module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha,
   "Reciprocal distance energy of complete multipartite graphs", arXiv:2204.09872 (v1),
   https://arxiv.org/abs/2204.09872v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09872.EdgeDeletionSpectrum

/-!
# Edge-Deletion Reciprocal Distance Energy of Complete Bipartite and Tripartite Graphs

Formalization under standard Lean axioms of the edge-deletion energy comparison theorems on
$K_{q,q}$ and $K_{p,q,r}$ from Section 4 of Rakshith B. R. and B. J. Manjunatha, *Reciprocal
distance energy of complete multipartite graphs*, `arXiv:2204.09872v1`.

## Main declarations

- **Reciprocal distance energy change of $K_{q,q}$ under edge deletion**:
  `reciprocalDistanceSpectralRadius_completeBipartite_self`,
  `reciprocalDistanceEnergy_completeBipartite_self`,
  `reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_two`,
  `reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_of_three_le`,
  `reciprocalDistanceEnergy_completeBipartite_deleteEdge_lt`,
  `reciprocalDistanceEnergy_completeBipartite_lt_deleteEdge`.
- **Edge-deletion energy non-increase of complete tripartite graphs $K_{p,q,r}$ and benchmarks**:
  `threePartSizes`, `completeTripartiteGraph`, `completeTripartiteGraph_def`,
  `completeTripartiteGraph_adj`, `connected_completeTripartiteGraph_deleteEdge`,
  `reciprocalDistanceEnergy_completeTripartite_deleteEdge_eq_two_mul_max`,
  `reciprocalDistanceEnergy_completeTripartite_deleteEdge_le`,
  `benchmark_completeBipartite_seven_deleteEdge`,
  `benchmark_completeBipartite_eight_deleteEdge`,
  `benchmark_completeTripartite_two_two_two_deleteEdge`.

## Source correspondence

- Section 4 bipartite energy theorem: `reciprocalDistanceEnergy_completeBipartite_self`,
  `reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_two`,
  `reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_of_three_le`,
  `reciprocalDistanceEnergy_completeBipartite_deleteEdge_lt`,
  `reciprocalDistanceEnergy_completeBipartite_lt_deleteEdge`.
- Section 4 tripartite energy theorem: `completeTripartiteGraph`,
  `connected_completeTripartiteGraph_deleteEdge`,
  `reciprocalDistanceEnergy_completeTripartite_deleteEdge_eq_two_mul_max`,
  `reciprocalDistanceEnergy_completeTripartite_deleteEdge_le`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_09872

/-! ### 1. Edge-Deletion Reciprocal Distance Energy Change of $K_{q,q}$ -/

section EquipartiteBipartiteEnergy

private def twoPartSizes (m n : ℕ) : Fin 2 → ℕ
  | 0 => m
  | 1 => n

private def completeBipartiteIsoMultipartiteFin (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g
      SimpleGraph.completeMultipartiteGraphFin (twoPartSizes m n) where
  toEquiv :=
    { toFun := fun u ↦ match u with
        | Sum.inl i => ⟨0, i⟩
        | Sum.inr j => ⟨1, j⟩
      invFun := fun ⟨k, x⟩ ↦
        match k, x with
        | 0, i => Sum.inl i
        | 1, j => Sum.inr j
      left_inv := fun u ↦ by rcases u with i | j <;> rfl
      right_inv := fun ⟨k, x⟩ ↦ by fin_cases k <;> rfl }
  map_rel_iff' {u v} := by
    rcases u with i | j <;> rcases v with i' | j' <;> simp

/-- For $1 \le q$, the reciprocal distance spectral radius of $K_{q,q}$ is $(3 q - 1) / 2$. -/
theorem reciprocalDistanceSpectralRadius_completeBipartite_self {q : ℕ} (hq : 1 ≤ q) :
    reciprocalDistanceSpectralRadius (completeBipartiteGraph (Fin q) (Fin q)) =
      (3 * (q : ℝ) - 1) / 2 := by
  let G := completeBipartiteGraph (Fin q) (Fin q)
  let iso := completeBipartiteIsoMultipartiteFin q q
  have hne : Nonempty (Fin q ⊕ Fin q) := ⟨Sum.inl ⟨0, hq⟩⟩
  have hp : ∀ i : Fin 2, 1 ≤ twoPartSizes q q i := fun i ↦ by
    fin_cases i <;> exact hq
  have hrow : (reciprocalDistanceMatrix G).HasConstRowSum ((3 * (q : ℝ) - 1) / 2) := by
    intro u
    have hdist_same_l : ∀ i i' : Fin q, i ≠ i' → G.dist (Sum.inl i) (Sum.inl i') = 2 := by
      intro i i' hne_i
      have hne_m : iso (Sum.inl i) ≠ iso (Sum.inl i') :=
        iso.injective.ne (Sum.inl_injective.ne hne_i)
      rw [← iso.dist_eq, dist_completeMultipartiteGraphFin (by omega) (twoPartSizes q q) hp hne_m]
      rfl
    have hdist_same_r : ∀ j j' : Fin q, j ≠ j' → G.dist (Sum.inr j) (Sum.inr j') = 2 := by
      intro j j' hne_j
      have hne_m : iso (Sum.inr j) ≠ iso (Sum.inr j') :=
        iso.injective.ne (Sum.inr_injective.ne hne_j)
      rw [← iso.dist_eq, dist_completeMultipartiteGraphFin (by omega) (twoPartSizes q q) hp hne_m]
      rfl
    rw [Fintype.sum_sum_type]
    rcases u with i | j
    · have hs1 : ∑ i' : Fin q, reciprocalDistanceMatrix G (Sum.inl i) (Sum.inl i') =
          ((q : ℝ) - 1) / 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          reciprocalDistanceMatrix_self, zero_add]
        have hcongr : ∑ i' ∈ Finset.univ.erase i,
            reciprocalDistanceMatrix G (Sum.inl i) (Sum.inl i') =
            ∑ _i' ∈ Finset.univ.erase i, (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hne_i : i ≠ i' := Ne.symm (Finset.mem_erase.mp hi').1
          rw [reciprocalDistanceMatrix_of_ne G (Sum.inl_injective.ne hne_i),
            hdist_same_l i i' hne_i]
          norm_num
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
        ring
      have hs2 : ∑ j' : Fin q, reciprocalDistanceMatrix G (Sum.inl i) (Sum.inr j') = (q : ℝ) := by
        have hcongr : ∀ j' : Fin q, reciprocalDistanceMatrix G (Sum.inl i) (Sum.inr j') = 1 :=
          fun j' ↦ reciprocalDistanceMatrix_of_adj G (by simp [G])
        simp_rw [hcongr]
        simp
      rw [hs1, hs2]; ring
    · have hs1 : ∑ i' : Fin q, reciprocalDistanceMatrix G (Sum.inr j) (Sum.inl i') = (q : ℝ) := by
        have hcongr : ∀ i' : Fin q, reciprocalDistanceMatrix G (Sum.inr j) (Sum.inl i') = 1 :=
          fun i' ↦ reciprocalDistanceMatrix_of_adj G (by simp [G])
        simp_rw [hcongr]
        simp
      have hs2 : ∑ j' : Fin q, reciprocalDistanceMatrix G (Sum.inr j) (Sum.inr j') =
          ((q : ℝ) - 1) / 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          reciprocalDistanceMatrix_self, zero_add]
        have hcongr : ∑ j' ∈ Finset.univ.erase j,
            reciprocalDistanceMatrix G (Sum.inr j) (Sum.inr j') =
            ∑ _j' ∈ Finset.univ.erase j, (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun j' hj' ↦ ?_
          have hne_j : j ≠ j' := Ne.symm (Finset.mem_erase.mp hj').1
          rw [reciprocalDistanceMatrix_of_ne G (Sum.inr_injective.ne hne_j),
            hdist_same_r j j' hne_j]
          norm_num
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
        ring
      rw [hs1, hs2]; ring
  rw [reciprocalDistanceSpectralRadius_def,
    ← (isSymm_reciprocalDistanceMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
      (reciprocalDistanceMatrix_nonneg G)]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (reciprocalDistanceMatrix_nonneg G)
    (fun _ ↦ zero_lt_one) hrow.mulVec_one

/-- For $1 \le q$, the reciprocal distance energy of $K_{q,q}$ equals $3 q - 1$. -/
theorem reciprocalDistanceEnergy_completeBipartite_self {q : ℕ} (hq : 1 ≤ q) :
    reciprocalDistanceEnergy (completeBipartiteGraph (Fin q) (Fin q)) =
      3 * (q : ℝ) - 1 := by
  have hp : ∀ i : Fin 2, 1 ≤ twoPartSizes q q i := fun i ↦ by fin_cases i <;> exact hq
  rw [reciprocalDistanceEnergy_eq_two_mul_max_of_iso_completeMultipartite (by omega)
      (twoPartSizes q q) hp (completeBipartiteIsoMultipartiteFin q q),
    reciprocalDistanceSpectralRadius_completeBipartite_self hq]
  ring

private lemma reciprocalDistanceEnergy_eq_sum_abs_charpoly_roots {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    reciprocalDistanceEnergy G = ((reciprocalDistanceMatrix G).charpoly.roots.map abs).sum := by
  let hH := isHermitian_reciprocalDistanceMatrix G
  rw [reciprocalDistanceEnergy_def, hH.traceNorm_eq_sum_abs_eigenvalues,
    hH.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

private noncomputable def eqBipRoot₁ (q : ℕ) : ℝ :=
  3 / 4 * (q : ℝ) - 5 / 6 + Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12

private noncomputable def eqBipRoot₂ (q : ℕ) : ℝ :=
  3 / 4 * (q : ℝ) - 5 / 6 - Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12

private noncomputable def eqBipRoot₃ (q : ℕ) : ℝ :=
  -(1 / 4) * (q : ℝ) - 1 / 6 + Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12

private noncomputable def eqBipRoot₄ (q : ℕ) : ℝ :=
  -(1 / 4) * (q : ℝ) - 1 / 6 - Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12

private lemma prod_quadratics_expand (a s₁ p₁ s₂ p₂ : ℝ) :
    Polynomial.C a *
        (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C p₁) *
        (Polynomial.X ^ 2 - Polynomial.C s₂ * Polynomial.X + Polynomial.C p₂) =
      Polynomial.C a * Polynomial.X ^ 4 +
        Polynomial.C (-a * (s₁ + s₂)) * Polynomial.X ^ 3 +
        Polynomial.C (a * (p₁ + p₂ + s₁ * s₂)) * Polynomial.X ^ 2 +
        Polynomial.C (-a * (s₁ * p₂ + s₂ * p₁)) * Polynomial.X +
        Polynomial.C (a * (p₁ * p₂)) := by
  simp only [map_add, map_mul, map_neg]
  ring

private lemma quartic_eq_of_coeffs {a₄ a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ : ℝ}
    (h₄ : a₄ = b₄) (h₃ : a₃ = b₃) (h₂ : a₂ = b₂) (h₁ : a₁ = b₁) (h₀ : a₀ = b₀) :
    Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ =
      Polynomial.C b₄ * Polynomial.X ^ 4 + Polynomial.C b₃ * Polynomial.X ^ 3 +
        Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
  rw [h₄, h₃, h₂, h₁, h₀]

private lemma bipartiteMinusEdgePoly_eq_prod_four_roots {q : ℕ} (hq : 2 ≤ q) :
    bipartiteMinusEdgePoly q q =
      Polynomial.C 144 *
        (Polynomial.X - Polynomial.C (eqBipRoot₁ q)) *
        (Polynomial.X - Polynomial.C (eqBipRoot₂ q)) *
        (Polynomial.X - Polynomial.C (eqBipRoot₃ q)) *
        (Polynomial.X - Polynomial.C (eqBipRoot₄ q)) := by
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd1 : 0 ≤ 81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128 := by nlinarith
  have hd2 : 0 ≤ 9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32 := by nlinarith
  let s₁ : ℝ := 3 / 2 * (q : ℝ) - 5 / 3
  let p₁ : ℝ := (-21 * (q : ℝ) + 19) / 12
  let s₂ : ℝ := -(1 / 2) * (q : ℝ) - 1 / 3
  let p₂ : ℝ := (-(q : ℝ) + 3) / 12
  have hsum12 : eqBipRoot₁ q + eqBipRoot₂ q = s₁ := by
    dsimp [eqBipRoot₁, eqBipRoot₂, s₁]; ring
  have hprod12 : eqBipRoot₁ q * eqBipRoot₂ q = p₁ := by
    dsimp [eqBipRoot₁, eqBipRoot₂, p₁]
    have hsq := Real.sq_sqrt hd1
    nlinarith
  have hsum34 : eqBipRoot₃ q + eqBipRoot₄ q = s₂ := by
    dsimp [eqBipRoot₃, eqBipRoot₄, s₂]; ring
  have hprod34 : eqBipRoot₃ q * eqBipRoot₄ q = p₂ := by
    dsimp [eqBipRoot₃, eqBipRoot₄, p₂]
    have hsq := Real.sq_sqrt hd2
    nlinarith
  have hq12 : (Polynomial.X - Polynomial.C (eqBipRoot₁ q)) *
      (Polynomial.X - Polynomial.C (eqBipRoot₂ q)) =
      Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C p₁ := by
    rw [← hsum12, ← hprod12]
    simp only [map_add, map_mul]
    ring
  have hq34 : (Polynomial.X - Polynomial.C (eqBipRoot₃ q)) *
      (Polynomial.X - Polynomial.C (eqBipRoot₄ q)) =
      Polynomial.X ^ 2 - Polynomial.C s₂ * Polynomial.X + Polynomial.C p₂ := by
    rw [← hsum34, ← hprod34]
    simp only [map_add, map_mul]
    ring
  have hassoc :
      Polynomial.C 144 *
        (Polynomial.X - Polynomial.C (eqBipRoot₁ q)) *
        (Polynomial.X - Polynomial.C (eqBipRoot₂ q)) *
        (Polynomial.X - Polynomial.C (eqBipRoot₃ q)) *
        (Polynomial.X - Polynomial.C (eqBipRoot₄ q)) =
      Polynomial.C 144 *
        ((Polynomial.X - Polynomial.C (eqBipRoot₁ q)) *
          (Polynomial.X - Polynomial.C (eqBipRoot₂ q))) *
        ((Polynomial.X - Polynomial.C (eqBipRoot₃ q)) *
          (Polynomial.X - Polynomial.C (eqBipRoot₄ q))) := by ring
  rw [hassoc, hq12, hq34, prod_quadratics_expand, bipartiteMinusEdgePoly_def]
  exact quartic_eq_of_coeffs rfl (by dsimp [s₁, s₂]; ring) (by dsimp [s₁, s₂, p₁, p₂]; ring)
    (by dsimp [s₁, s₂, p₁, p₂]; ring) (by dsimp [p₁, p₂]; ring)

private lemma roots_bipartiteMinusEdgePoly_diag {q : ℕ} (hq : 2 ≤ q) :
    (bipartiteMinusEdgePoly q q).roots =
      {eqBipRoot₁ q, eqBipRoot₂ q, eqBipRoot₃ q, eqBipRoot₄ q} := by
  rw [bipartiteMinusEdgePoly_eq_prod_four_roots hq]
  have h144 : (Polynomial.C (144 : ℝ)) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
  have h1 : Polynomial.X - Polynomial.C (eqBipRoot₁ q) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : Polynomial.X - Polynomial.C (eqBipRoot₂ q) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h3 : Polynomial.X - Polynomial.C (eqBipRoot₃ q) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : Polynomial.X - Polynomial.C (eqBipRoot₄ q) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h144 h1) h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h144 h1) h2) h3),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h144 h1) h2),
    Polynomial.roots_mul (mul_ne_zero h144 h1),
    Polynomial.roots_C, zero_add,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma eqBipRoot_signs {q : ℕ} (hq : 2 ≤ q) :
    0 < eqBipRoot₁ q ∧ eqBipRoot₂ q < 0 ∧ eqBipRoot₄ q < 0 ∧
      (q = 2 → eqBipRoot₃ q < 0) ∧ (3 ≤ q → 0 ≤ eqBipRoot₃ q) := by
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd1_pos : 0 < 81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128 := by nlinarith
  have hd2_pos : 0 < 9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32 := by nlinarith
  have h1 : 0 < eqBipRoot₁ q := by
    dsimp [eqBipRoot₁]
    have hsqrt : 0 < Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) :=
      Real.sqrt_pos.mpr hd1_pos
    linarith
  have hprod12 : eqBipRoot₁ q * eqBipRoot₂ q = (-21 * (q : ℝ) + 19) / 12 := by
    dsimp [eqBipRoot₁, eqBipRoot₂]
    have hsq := Real.sq_sqrt hd1_pos.le
    nlinarith
  have h2 : eqBipRoot₂ q < 0 := by
    have hp_neg : eqBipRoot₁ q * eqBipRoot₂ q < 0 := by linarith
    nlinarith
  have h4 : eqBipRoot₄ q < 0 := by
    dsimp [eqBipRoot₄]
    have hsqrt : 0 < Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) :=
      Real.sqrt_pos.mpr hd2_pos
    linarith
  have hprod34 : eqBipRoot₃ q * eqBipRoot₄ q = (-(q : ℝ) + 3) / 12 := by
    dsimp [eqBipRoot₃, eqBipRoot₄]
    have hsq := Real.sq_sqrt hd2_pos.le
    nlinarith
  refine ⟨h1, h2, h4, fun hq2 ↦ ?_, fun hq3 ↦ ?_⟩
  · subst hq2
    norm_num at hprod34
    nlinarith
  · have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hp_nonpos : eqBipRoot₃ q * eqBipRoot₄ q ≤ 0 := by linarith
    nlinarith

/-- Explicit reciprocal distance energy of $K_{2,2} \setminus \{e\}$: for any edge $e$ of
$K_{2,2}$, $\mathcal{E}_{RD}(K_{2,2} \setminus \{e\}) = \frac{4}{3} + \frac{\sqrt{85}}{3}$. -/
theorem reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_two
    {e : Sym2 (Fin 2 ⊕ Fin 2)}
    (he : e ∈ (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet) :
    reciprocalDistanceEnergy
        ((completeBipartiteGraph (Fin 2) (Fin 2)).deleteEdges {e}) =
      4 / 3 + Real.sqrt 85 / 3 := by
  obtain ⟨h1, h2, h4, h3_two, _⟩ := eqBipRoot_signs (q := 2) le_rfl
  have h3 := h3_two rfl
  rw [reciprocalDistanceEnergy_eq_sum_abs_charpoly_roots,
    (roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge
      le_rfl le_rfl he).1,
    roots_bipartiteMinusEdgePoly_diag le_rfl]
  rw [show (2 + 2 - 4 : ℕ) = 0 by decide, Multiset.replicate_zero, zero_add]
  have hsum_abs :
      (Multiset.map abs {eqBipRoot₁ 2, eqBipRoot₂ 2, eqBipRoot₃ 2, eqBipRoot₄ 2}).sum =
        |eqBipRoot₁ 2| + |eqBipRoot₂ 2| + |eqBipRoot₃ 2| + |eqBipRoot₄ 2| := by
    change (Multiset.map abs (eqBipRoot₁ 2 ::ₘ eqBipRoot₂ 2 ::ₘ eqBipRoot₃ 2 ::ₘ
      eqBipRoot₄ 2 ::ₘ 0)).sum = _
    simp [add_assoc]
  rw [hsum_abs, abs_of_pos h1, abs_of_neg h2, abs_of_neg h3, abs_of_neg h4]
  dsimp [eqBipRoot₁, eqBipRoot₂, eqBipRoot₃, eqBipRoot₄]
  have h340 : Real.sqrt (81 * (2 : ℝ) ^ 2 + 72 * 2 - 128) = 2 * Real.sqrt 85 := by
    rw [show (81 * (2 : ℝ) ^ 2 + 72 * 2 - 128 : ℝ) = (2 : ℝ) ^ 2 * 85 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h340]
  ring

/-- Explicit reciprocal distance energy of $K_{q,q} \setminus \{e\}$ for $q \ge 3$:
$$\mathcal{E}_{RD}(K_{q,q} \setminus \{e\}) =
  2 \left(\frac{1}{2} q - 1 + \frac{\sqrt{81 q^2 + 72 q - 128}}{12} +
    \frac{\sqrt{9 q^2 + 24 q - 32}}{12}\right).$$ -/
theorem reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_of_three_le {q : ℕ}
    (hq : 3 ≤ q) {e : Sym2 (Fin q ⊕ Fin q)}
    (he : e ∈ (completeBipartiteGraph (Fin q) (Fin q)).edgeSet) :
    reciprocalDistanceEnergy
        ((completeBipartiteGraph (Fin q) (Fin q)).deleteEdges {e}) =
      2 * ((1 / 2 : ℝ) * (q : ℝ) - 1 +
        Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12 +
        Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12) := by
  have hq2 : 2 ≤ q := by omega
  obtain ⟨h1, h2, h4, _, h3_ge⟩ := eqBipRoot_signs hq2
  have h3 := h3_ge hq
  rw [reciprocalDistanceEnergy_eq_sum_abs_charpoly_roots,
    (roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge hq2 hq2 he).1,
    roots_bipartiteMinusEdgePoly_diag hq2, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.sum_replicate]
  have hsum_abs :
      (Multiset.map abs {eqBipRoot₁ q, eqBipRoot₂ q, eqBipRoot₃ q, eqBipRoot₄ q}).sum =
        |eqBipRoot₁ q| + |eqBipRoot₂ q| + |eqBipRoot₃ q| + |eqBipRoot₄ q| := by
    change (Multiset.map abs (eqBipRoot₁ q ::ₘ eqBipRoot₂ q ::ₘ eqBipRoot₃ q ::ₘ
      eqBipRoot₄ q ::ₘ 0)).sum = _
    simp [add_assoc]
  rw [hsum_abs, abs_of_pos h1, abs_of_neg h2, abs_of_nonneg h3, abs_of_neg h4, nsmul_eq_mul,
    show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num,
    show ((q + q - 4 : ℕ) : ℝ) = 2 * (q : ℝ) - 4 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
  dsimp [eqBipRoot₁, eqBipRoot₂, eqBipRoot₃, eqBipRoot₄]
  ring

/-- **Edge-deletion decrease of reciprocal distance energy on $K_{q,q}$ for $2 \le q \le 7$**:
deleting any edge $e$ from $K_{q,q}$ strictly decreases its reciprocal distance energy whenever
$2 \le q \le 7$. -/
theorem reciprocalDistanceEnergy_completeBipartite_deleteEdge_lt {q : ℕ}
    (hq2 : 2 ≤ q) (hq7 : q ≤ 7) {e : Sym2 (Fin q ⊕ Fin q)}
    (he : e ∈ (completeBipartiteGraph (Fin q) (Fin q)).edgeSet) :
    reciprocalDistanceEnergy
        ((completeBipartiteGraph (Fin q) (Fin q)).deleteEdges {e}) <
      reciprocalDistanceEnergy (completeBipartiteGraph (Fin q) (Fin q)) := by
  rw [reciprocalDistanceEnergy_completeBipartite_self (by omega)]
  rcases eq_or_lt_of_le hq2 with rfl | hq3
  · rw [reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_two he]
    have h85 : Real.sqrt 85 < 11 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num
    linarith
  · rw [reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_of_three_le hq3 he]
    let X : ℝ := Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12
    let Y : ℝ := Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12
    have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hd1 : 0 < 81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128 := by nlinarith
    have hd2 : 0 < 9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32 := by nlinarith
    have hX_pos : 0 < X := div_pos (Real.sqrt_pos.mpr hd1) (by norm_num)
    have hY_pos : 0 < Y := div_pos (Real.sqrt_pos.mpr hd2) (by norm_num)
    have hX_sq : X ^ 2 = (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 144 := by
      rw [show X = Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12 from rfl,
        div_pow, Real.sq_sqrt hd1.le]; norm_num
    have hY_sq : Y ^ 2 = (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 144 := by
      rw [show Y = Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12 from rfl,
        div_pow, Real.sq_sqrt hd2.le]; norm_num
    let Z : ℝ := ((q : ℝ) + 1 / 2) ^ 2 - (X ^ 2 + Y ^ 2)
    have hZ_pos : 0 < Z := by
      dsimp [Z]; rw [hX_sq, hY_sq]; nlinarith
    have hcubic : (2 * X * Y) ^ 2 - Z ^ 2 =
        1 / 4 * (q : ℝ) ^ 3 - 73 / 48 * (q : ℝ) ^ 2 - 35 / 18 * (q : ℝ) - 17 / 16 := by
      dsimp [Z]
      have h4 : (2 * X * Y) ^ 2 = 4 * X ^ 2 * Y ^ 2 := by ring
      rw [h4, hX_sq, hY_sq]
      ring
    have hcubic_neg :
        1 / 4 * (q : ℝ) ^ 3 - 73 / 48 * (q : ℝ) ^ 2 - 35 / 18 * (q : ℝ) - 17 / 16 < 0 := by
      interval_cases q <;> norm_num
    have h2XY_lt_Z : 2 * X * Y < Z := by
      have hsq_lt : (2 * X * Y) ^ 2 < Z ^ 2 := by linarith
      nlinarith
    have hXY_sq : (X + Y) ^ 2 < ((q : ℝ) + 1 / 2) ^ 2 := by
      dsimp [Z] at h2XY_lt_Z
      nlinarith
    have hXY_lt : X + Y < (q : ℝ) + 1 / 2 := by
      nlinarith
    change 2 * ((1 / 2 : ℝ) * (q : ℝ) - 1 + X + Y) < 3 * (q : ℝ) - 1
    linarith

/-- **Edge-deletion increase of reciprocal distance energy on $K_{q,q}$ for $q \ge 8$**:
deleting any edge $e$ from $K_{q,q}$ strictly increases its reciprocal distance energy whenever
$8 \le q$. -/
theorem reciprocalDistanceEnergy_completeBipartite_lt_deleteEdge {q : ℕ}
    (hq8 : 8 ≤ q) {e : Sym2 (Fin q ⊕ Fin q)}
    (he : e ∈ (completeBipartiteGraph (Fin q) (Fin q)).edgeSet) :
    reciprocalDistanceEnergy (completeBipartiteGraph (Fin q) (Fin q)) <
      reciprocalDistanceEnergy
        ((completeBipartiteGraph (Fin q) (Fin q)).deleteEdges {e}) := by
  rw [reciprocalDistanceEnergy_completeBipartite_self (by omega),
    reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_of_three_le (by omega) he]
  let X : ℝ := Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12
  let Y : ℝ := Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12
  have hq' : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq8
  have hd1 : 0 < 81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128 := by nlinarith
  have hd2 : 0 < 9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32 := by nlinarith
  have hX_pos : 0 < X := div_pos (Real.sqrt_pos.mpr hd1) (by norm_num)
  have hY_pos : 0 < Y := div_pos (Real.sqrt_pos.mpr hd2) (by norm_num)
  have hX_sq : X ^ 2 = (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 144 := by
    rw [show X = Real.sqrt (81 * (q : ℝ) ^ 2 + 72 * (q : ℝ) - 128) / 12 from rfl,
      div_pow, Real.sq_sqrt hd1.le]; norm_num
  have hY_sq : Y ^ 2 = (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 144 := by
    rw [show Y = Real.sqrt (9 * (q : ℝ) ^ 2 + 24 * (q : ℝ) - 32) / 12 from rfl,
      div_pow, Real.sq_sqrt hd2.le]; norm_num
  let Z : ℝ := ((q : ℝ) + 1 / 2) ^ 2 - (X ^ 2 + Y ^ 2)
  have hZ_pos : 0 < Z := by
    dsimp [Z]; rw [hX_sq, hY_sq]; nlinarith
  have hcubic : (2 * X * Y) ^ 2 - Z ^ 2 =
      1 / 4 * ((q : ℝ) - 8) ^ 3 + 215 / 48 * ((q : ℝ) - 8) ^ 2 +
        391 / 18 * ((q : ℝ) - 8) + 2023 / 144 := by
    dsimp [Z]
    have h4 : (2 * X * Y) ^ 2 = 4 * X ^ 2 * Y ^ 2 := by ring
    rw [h4, hX_sq, hY_sq]
    ring
  have hcubic_pos : 0 < (2 * X * Y) ^ 2 - Z ^ 2 := by
    rw [hcubic]
    have hd : 0 ≤ (q : ℝ) - 8 := by linarith
    positivity
  have hZ_lt_2XY : Z < 2 * X * Y := by
    have hprod_pos : 0 < 2 * X * Y := by positivity
    have hdiff_mul : 0 < (2 * X * Y - Z) * (2 * X * Y + Z) := by
      linarith [show (2 * X * Y - Z) * (2 * X * Y + Z) = (2 * X * Y) ^ 2 - Z ^ 2 from by ring]
    rcases mul_pos_iff.mp hdiff_mul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · linarith
    · exfalso; linarith
  have hXY_sq : ((q : ℝ) + 1 / 2) ^ 2 < (X + Y) ^ 2 := by
    dsimp [Z] at hZ_lt_2XY
    linarith [show (X + Y) ^ 2 = X ^ 2 + Y ^ 2 + 2 * X * Y from by ring]
  have hXY_gt : (q : ℝ) + 1 / 2 < X + Y := by
    have hsum_pos : 0 < X + Y := by positivity
    have hq_pos : 0 < (q : ℝ) + 1 / 2 := by positivity
    have hdiff_mul : 0 < (X + Y - ((q : ℝ) + 1 / 2)) * (X + Y + ((q : ℝ) + 1 / 2)) := by
      linarith [show (X + Y - ((q : ℝ) + 1 / 2)) * (X + Y + ((q : ℝ) + 1 / 2)) =
        (X + Y) ^ 2 - ((q : ℝ) + 1 / 2) ^ 2 from by ring]
    rcases mul_pos_iff.mp hdiff_mul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · linarith
    · exfalso; linarith
  change 3 * (q : ℝ) - 1 < 2 * ((1 / 2 : ℝ) * (q : ℝ) - 1 + X + Y)
  linarith

end EquipartiteBipartiteEnergy

/-! ### 2. Edge-Deletion Energy Non-Increase of Complete Tripartite Graphs and Benchmarks -/

section TripartiteEdgeDeletion

/-- Part-size vector for the complete tripartite graph $K_{p,q,r}$. -/
@[expose, nolint defsWithUnderscore] def threePartSizes (p q r : ℕ) : Fin 3 → ℕ
  | 0 => p
  | 1 => q
  | 2 => r

/-- The complete tripartite graph $K_{p,q,r}$ on three parts of sizes $p$, $q$, and $r$. -/
@[nolint defsWithUnderscore]
def completeTripartiteGraph (p q r : ℕ) :
    SimpleGraph (Σ i : Fin 3, Fin (threePartSizes p q r i)) :=
  SimpleGraph.completeMultipartiteGraphFin (threePartSizes p q r)

/-- Definitional expansion of `completeTripartiteGraph`. -/
theorem completeTripartiteGraph_def (p q r : ℕ) :
    completeTripartiteGraph p q r =
      SimpleGraph.completeMultipartiteGraphFin (threePartSizes p q r) :=
  by rfl

@[simp, grind =]
theorem completeTripartiteGraph_adj {p q r : ℕ}
    {u v : Σ i : Fin 3, Fin (threePartSizes p q r i)} :
    (completeTripartiteGraph p q r).Adj u v ↔ u.1 ≠ v.1 :=
  by exact Iff.rfl

private lemma exists_third_fin3 (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

private lemma exists_common_neighbor_completeTripartite_deleteEdge {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {u₀ v₀ : Σ i : Fin 3, Fin (threePartSizes p q r i)} (hadj₀ : u₀.1 ≠ v₀.1)
    {x y : Σ i : Fin 3, Fin (threePartSizes p q r i)}
    (hnadj : ¬((completeTripartiteGraph p q r).deleteEdges {s(u₀, v₀)}).Adj x y) :
    let G' := (completeTripartiteGraph p q r).deleteEdges {s(u₀, v₀)}
    ∃ w, G'.Adj x w ∧ G'.Adj w y := by
  intro G'
  have hsz : ∀ i : Fin 3, 1 ≤ threePartSizes p q r i := fun i ↦ by
    fin_cases i <;> simp [threePartSizes, hp, hq, hr]
  obtain ⟨k₀, hk_u, hk_v⟩ := exists_third_fin3 u₀.1 v₀.1
  have hsymm_not : ∀ {a b : Σ i : Fin 3, Fin (threePartSizes p q r i)},
      a.1 ≠ b.1 → a.1 = k₀ ∨ b.1 = k₀ → s(a, b) ≠ s(u₀, v₀) := by
    intro a b _ hmem hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmem with hk | hk
    · exact hk_u hk.symm
    · exact hk_v hk.symm
    · exact hk_v hk.symm
    · exact hk_u hk.symm
  have hcase : x.1 = y.1 ∨ s(x, y) = s(u₀, v₀) := by
    simp only [SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj,
      not_and, not_not] at hnadj
    by_cases h1 : x.1 = y.1
    · exact Or.inl h1
    · exact Or.inr (hnadj h1)
  rcases hcase with hsame | hedge
  · by_cases hxk : x.1 = k₀
    · have hxu_ne : x.1 ≠ u₀.1 := fun h ↦ hk_u (hxk.symm.trans h)
      have hyu_ne : y.1 ≠ u₀.1 := fun h ↦ hk_u (hxk.symm.trans (hsame.trans h))
      have hx_not_v : x ≠ v₀ := fun h ↦ hk_v (hxk.symm.trans (congrArg Sigma.fst h))
      have hy_not_v : y ≠ v₀ :=
        fun h ↦ hk_v (hxk.symm.trans (hsame.trans (congrArg Sigma.fst h)))
      have h1 : G'.Adj x u₀ := by
        simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj]
        refine ⟨hxu_ne, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hadj₀ (congrArg Sigma.fst h2)
        · exact hx_not_v h1
      have h2 : G'.Adj u₀ y := by
        simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj]
        refine ⟨hyu_ne.symm, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hy_not_v h2
        · exact hadj₀ (congrArg Sigma.fst h1)
      exact ⟨u₀, h1, h2⟩
    · let w : Σ i : Fin 3, Fin (threePartSizes p q r i) := ⟨k₀, ⟨0, hsz k₀⟩⟩
      have hw_fst : w.1 = k₀ := rfl
      have h1 : G'.Adj x w := by
        simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj]
        exact ⟨hxk, hsymm_not hxk (Or.inr hw_fst)⟩
      have h2 : G'.Adj w y := by
        simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj]
        have hyk : y.1 ≠ k₀ := fun h ↦ hxk (hsame.trans h)
        exact ⟨hyk.symm, hsymm_not hyk.symm (Or.inl hw_fst)⟩
      exact ⟨w, h1, h2⟩
  · let w : Σ i : Fin 3, Fin (threePartSizes p q r i) := ⟨k₀, ⟨0, hsz k₀⟩⟩
    have hw_fst : w.1 = k₀ := rfl
    have hxy_in : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀) := Sym2.eq_iff.mp hedge
    have hxk : x.1 ≠ k₀ := by
      rcases hxy_in with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hk_u.symm; exact hk_v.symm]
    have hyk : y.1 ≠ k₀ := by
      rcases hxy_in with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hk_v.symm; exact hk_u.symm]
    have h1 : G'.Adj x w := by
      simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj]
      exact ⟨hxk, hsymm_not hxk (Or.inr hw_fst)⟩
    have h2 : G'.Adj w y := by
      simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj]
      exact ⟨hyk.symm, hsymm_not hyk.symm (Or.inl hw_fst)⟩
    exact ⟨w, h1, h2⟩

private lemma reachable_and_dist_completeTripartite_deleteEdge {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {u₀ v₀ : Σ i : Fin 3, Fin (threePartSizes p q r i)} (hadj₀ : u₀.1 ≠ v₀.1) :
    let G' := (completeTripartiteGraph p q r).deleteEdges {s(u₀, v₀)}
    G'.Connected ∧
      ∀ x y, reciprocalDistanceMatrix G' x y =
        @ite ℝ (x = y) (Classical.propDecidable _) 0
          (@ite ℝ (G'.Adj x y) (Classical.propDecidable _) 1 (1 / 2)) := by
  classical
  intro G'
  have hconn : G'.Connected := by
    have : Nonempty (Σ i : Fin 3, Fin (threePartSizes p q r i)) := ⟨⟨0, ⟨0, hp⟩⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl x
    · by_cases hadj : G'.Adj x y
      · exact hadj.reachable
      · obtain ⟨w, h1, h2⟩ :=
          exists_common_neighbor_completeTripartite_deleteEdge hp hq hr hadj₀ hadj
        exact h1.reachable.trans h2.reachable
  refine ⟨hconn, fun x y ↦ ?_⟩
  rw [reciprocalDistanceMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · split_ifs with hadj_xy
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_xy]; norm_num
    · obtain ⟨w, h1, h2⟩ :=
        exists_common_neighbor_completeTripartite_deleteEdge hp hq hr hadj₀ hadj_xy
      have hpos : 0 < G'.dist x y := hconn.pos_dist_of_ne hxy
      have hne1 : G'.dist x y ≠ 1 := fun h ↦ hadj_xy (SimpleGraph.dist_eq_one_iff_adj.mp h)
      have hle2 : G'.dist x y ≤ 2 :=
        SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
      have hd2 : G'.dist x y = 2 := by omega
      rw [hd2]; norm_num

/-- Deleting any edge from $K_{p,q,r}$ ($p, q, r \ge 1$) yields a connected graph. -/
theorem connected_completeTripartiteGraph_deleteEdge {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {e : Sym2 (Σ i : Fin 3, Fin (threePartSizes p q r i))}
    (he : e ∈ (completeTripartiteGraph p q r).edgeSet) :
    ((completeTripartiteGraph p q r).deleteEdges {e}).Connected := by
  induction e using Sym2.ind with | _ u₀ v₀ =>
  rw [SimpleGraph.mem_edgeSet, completeTripartiteGraph_adj] at he
  exact (reachable_and_dist_completeTripartite_deleteEdge hp hq hr he).1

private lemma quadForm_completeTripartite_deleteEdge_nonpos_of_sum_zero {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {u₀ v₀ : Σ i : Fin 3, Fin (threePartSizes p q r i)} (hadj₀ : u₀.1 ≠ v₀.1)
    {z : (Σ i : Fin 3, Fin (threePartSizes p q r i)) → ℝ} (hz : ∑ v, z v = 0) :
    dotProduct z
        (reciprocalDistanceMatrix
          ((completeTripartiteGraph p q r).deleteEdges {s(u₀, v₀)}) *ᵥ z) ≤ 0 := by
  classical
  let V := Σ i : Fin 3, Fin (threePartSizes p q r i)
  let G' := (completeTripartiteGraph p q r).deleteEdges {s(u₀, v₀)}
  have hdist := (reachable_and_dist_completeTripartite_deleteEdge hp hq hr hadj₀).2
  have huv_ne : u₀ ≠ v₀ := fun h ↦ hadj₀ (congrArg Sigma.fst h)
  have hentry : ∀ x y : V,
      reciprocalDistanceMatrix G' x y =
        1 - (if x.1 = y.1 then (1 / 2 : ℝ) else 0) -
          (if (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) then (1 / 2 : ℝ) else 0) -
          (if x = y ∧ x ≠ u₀ ∧ x ≠ v₀ then (1 / 2 : ℝ) else 0) := by
    intro x y
    rw [hdist x y]
    by_cases hxy : x = y
    · subst hxy
      by_cases hmem : x = u₀ ∨ x = v₀
      · rcases hmem with rfl | rfl
        · simp [huv_ne]; norm_num
        · simp [huv_ne.symm]; norm_num
      · push Not at hmem
        simp [hmem.1, hmem.2]
        norm_num
    · by_cases hfst : x.1 = y.1
      · have hnot : ¬((x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀)) := by
          rintro ⟨hx | hx, hy | hy⟩
          · exact hxy (hx.trans hy.symm)
          · exact hadj₀ (by rw [← hx, ← hy]; exact hfst)
          · exact hadj₀ (by rw [← hy, ← hx]; exact hfst.symm)
          · exact hxy (hx.trans hy.symm)
        have hnadj : ¬G'.Adj x y := by simp [G', hfst]
        split_ifs <;> simp_all; norm_num
      · by_cases hedge : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)
        · have hmem : (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) := by
            rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hnadj : ¬G'.Adj x y := by
            simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
              not_and, not_not]
            exact fun _ ↦ hedge
          split_ifs <;> simp_all; norm_num
        · have hnot : ¬((x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀)) := by
            rintro ⟨rfl | rfl, rfl | rfl⟩
            · exact hxy rfl
            · exact hedge (Or.inl ⟨rfl, rfl⟩)
            · exact hedge (Or.inr ⟨rfl, rfl⟩)
            · exact hxy rfl
          have hadj : G'.Adj x y := by
            simp only [G', SimpleGraph.deleteEdges_adj, completeTripartiteGraph_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]
            exact ⟨hfst, hedge⟩
          split_ifs <;> simp_all
  have hid :
      dotProduct z (reciprocalDistanceMatrix G' *ᵥ z) =
        (∑ v : V, z v) ^ 2 -
          (1 / 2 : ℝ) * ∑ i : Fin 3, (∑ a : Fin (threePartSizes p q r i), z ⟨i, a⟩) ^ 2 -
          (1 / 2 : ℝ) * (z u₀ + z v₀) ^ 2 -
          (1 / 2 : ℝ) * ∑ v : V, if v ≠ u₀ ∧ v ≠ v₀ then z v ^ 2 else 0 := by
    have hterm :
        dotProduct z (reciprocalDistanceMatrix G' *ᵥ z) =
          (∑ x : V, ∑ y : V, z x * z y) -
            (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if x.1 = y.1 then z x * z y else 0) -
            (1 / 2 : ℝ) *
              (∑ x : V, ∑ y : V,
                if (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) then z x * z y else 0) -
            (1 / 2 : ℝ) *
              (∑ x : V, ∑ y : V,
                if x = y ∧ x ≠ u₀ ∧ x ≠ v₀ then z x * z y else 0) := by
      have hcongr : ∀ x y : V,
          z x * (reciprocalDistanceMatrix G' x y * z y) =
            z x * z y - (1 / 2 : ℝ) * (if x.1 = y.1 then z x * z y else 0) -
              (1 / 2 : ℝ) * (if (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) then z x * z y else 0) -
              (1 / 2 : ℝ) * (if x = y ∧ x ≠ u₀ ∧ x ≠ v₀ then z x * z y else 0) := fun x y ↦ by
        rw [hentry x y]
        split_ifs <;> ring
      calc dotProduct z (reciprocalDistanceMatrix G' *ᵥ z)
          = ∑ x : V, ∑ y : V, z x * (reciprocalDistanceMatrix G' x y * z y) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
        _ = ∑ x : V, ∑ y : V,
              (z x * z y - (1 / 2 : ℝ) * (if x.1 = y.1 then z x * z y else 0) -
                (1 / 2 : ℝ) *
                  (if (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) then z x * z y else 0) -
                (1 / 2 : ℝ) * (if x = y ∧ x ≠ u₀ ∧ x ≠ v₀ then z x * z y else 0)) :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hcongr x y
        _ = _ := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ x : V, ∑ y : V, z x * z y = (∑ v : V, z v) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
    have h2 : (∑ x : V, ∑ y : V, if x.1 = y.1 then z x * z y else 0) =
        ∑ i : Fin 3, (∑ a : Fin (threePartSizes p q r i), z ⟨i, a⟩) ^ 2 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_sigma, Finset.mul_sum]
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hji)))
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      refine Finset.sum_congr rfl fun b _ ↦ by simp
    have h3 : (∑ x : V, ∑ y : V,
        if (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) then z x * z y else 0) =
        (z u₀ + z v₀) ^ 2 := by
      have hsplit : ∀ x y : V,
          (if (x = u₀ ∨ x = v₀) ∧ (y = u₀ ∨ y = v₀) then z x * z y else 0) =
            (if x = u₀ ∨ x = v₀ then z x else 0) * (if y = u₀ ∨ y = v₀ then z y else 0) := by
        intro x y; split_ifs <;> simp_all
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
      congr 1
      have hpair : ∑ x : V, (if x = u₀ ∨ x = v₀ then z x else 0) =
          ∑ x ∈ ({u₀, v₀} : Finset V), z x := by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
      rw [hpair, Finset.sum_pair huv_ne]
    have h4 : (∑ x : V, ∑ y : V, if x = y ∧ x ≠ u₀ ∧ x ≠ v₀ then z x * z y else 0) =
        ∑ x : V, if x ≠ u₀ ∧ x ≠ v₀ then z x ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ≠ u₀ ∧ x ≠ v₀
      · simp [hx, sq]
      · simp [hx]
    rw [hterm, h1, h2, h3, h4]
  rw [hid, hz, zero_pow two_ne_zero]
  have hs1 : 0 ≤ ∑ i : Fin 3, (∑ a : Fin (threePartSizes p q r i), z ⟨i, a⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ (z u₀ + z v₀) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ ∑ v : V, if v ≠ u₀ ∧ v ≠ v₀ then z v ^ 2 else 0 :=
    Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  linarith

/-- For any edge $e$ of $K_{p,q,r}$ ($p, q, r \ge 1$), the edge-deleted graph
$G' = K_{p,q,r} \setminus \{e\}$ has at most one positive reciprocal distance eigenvalue, so
$\mathcal{E}_{RD}(G') = 2 \lambda_1(RD(G'))$. -/
theorem reciprocalDistanceEnergy_completeTripartite_deleteEdge_eq_two_mul_max {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {e : Sym2 (Σ i : Fin 3, Fin (threePartSizes p q r i))}
    (he : e ∈ (completeTripartiteGraph p q r).edgeSet) :
    reciprocalDistanceEnergy ((completeTripartiteGraph p q r).deleteEdges {e}) =
      2 * reciprocalDistanceSpectralRadius ((completeTripartiteGraph p q r).deleteEdges {e}) := by
  classical
  induction e using Sym2.ind with | _ u₀ v₀ =>
  rw [SimpleGraph.mem_edgeSet, completeTripartiteGraph_adj] at he
  let V := Σ i : Fin 3, Fin (threePartSizes p q r i)
  let G' := (completeTripartiteGraph p q r).deleteEdges {s(u₀, v₀)}
  let hH := isHermitian_reciprocalDistanceMatrix G'
  let T := Matrix.toEuclideanLin (reciprocalDistanceMatrix G')
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  have hne : Nonempty V := ⟨⟨0, ⟨0, hp⟩⟩⟩
  have heig_nonpos : ∀ l : Fin (Fintype.card V), 1 ≤ l.val → hH.eigenvalues₀ l ≤ 0 := by
    intro l hl
    obtain ⟨U, hU_dim, hU⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hfin l
    let W := Matrix.onesOrthogonal ℝ V
    have hW_dim : Module.finrank ℝ W = Fintype.card V - 1 := Matrix.finrank_onesOrthogonal
    have hinf : U ⊓ W ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by
      rw [hU_dim, hW_dim, hfin]
      have _ := l.isLt
      omega)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    let x : EuclideanSpace ℝ V := ‖z‖⁻¹ • z
    have hx_unit : ‖x‖ = 1 := by
      change ‖(‖z‖⁻¹ : ℝ) • z‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hzn]
    have hx_le : hT.eigenvalues hfin l ≤ RCLike.re (inner ℝ (T x) x) :=
      hU x (U.smul_mem _ hzU) hx_unit
    have hxW : ∑ v : V, x.ofLp v = 0 :=
      (Matrix.mem_onesOrthogonal_iff x).mp (W.smul_mem _ hzW)
    have hinner_eq : RCLike.re (inner ℝ (T x) x) =
        dotProduct x.ofLp (reciprocalDistanceMatrix G' *ᵥ x.ofLp) := by
      change inner ℝ (T x) x = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    have hquad_le := quadForm_completeTripartite_deleteEdge_nonpos_of_sum_zero hp hq hr he hxW
    exact hx_le.trans (hinner_eq ▸ hquad_le)
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hsum_all : ∑ l : Fin (Fintype.card V), hH.eigenvalues₀ l = 0 := by
    let ev := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have htr : ∑ v : V, hH.eigenvalues v = (reciprocalDistanceMatrix G').trace := by
      simpa using hH.trace_eq_sum_eigenvalues.symm
    have hcongr : ∑ l : Fin (Fintype.card V), hH.eigenvalues (ev l) =
        ∑ v : V, hH.eigenvalues v := ev.sum_comp hH.eigenvalues
    rw [← hcongr, trace_reciprocalDistanceMatrix] at htr
    simpa [Matrix.IsHermitian.eigenvalues₀, ev] using htr
  have hsplit : hH.eigenvalues₀ i₀ + ∑ l ∈ Finset.univ.erase i₀, hH.eigenvalues₀ l = 0 := by
    rwa [Finset.add_sum_erase Finset.univ hH.eigenvalues₀ (Finset.mem_univ i₀)]
  have hrest_nonpos : ∑ l ∈ Finset.univ.erase i₀, hH.eigenvalues₀ l ≤ 0 := by
    refine Finset.sum_nonpos fun l hl ↦ heig_nonpos l ?_
    have hne_i₀ : l ≠ i₀ := (Finset.mem_erase.mp hl).1
    by_contra hlt
    exact hne_i₀ (Fin.ext (by dsimp [i₀]; omega))
  have hi₀_nonneg : 0 ≤ hH.eigenvalues₀ i₀ := by linarith
  have hrest_abs : ∑ l ∈ Finset.univ.erase i₀, |hH.eigenvalues₀ l| = hH.eigenvalues₀ i₀ := by
    have hcongr : ∑ l ∈ Finset.univ.erase i₀, |hH.eigenvalues₀ l| =
        ∑ l ∈ Finset.univ.erase i₀, -hH.eigenvalues₀ l := by
      refine Finset.sum_congr rfl fun l hl ↦ abs_of_nonpos (heig_nonpos l ?_)
      have hne_i₀ : l ≠ i₀ := (Finset.mem_erase.mp hl).1
      by_contra hlt
      exact hne_i₀ (Fin.ext (by dsimp [i₀]; omega))
    rw [hcongr, Finset.sum_neg_distrib]
    linarith
  change reciprocalDistanceEnergy G' = 2 * reciprocalDistanceSpectralRadius G'
  rw [reciprocalDistanceEnergy_eq_sum_abs_eigenvalues₀,
    ← Finset.add_sum_erase Finset.univ (fun l ↦ |hH.eigenvalues₀ l|) (Finset.mem_univ i₀),
    abs_of_nonneg hi₀_nonneg, hrest_abs,
    reciprocalDistanceSpectralRadius_eq_eigenvalues₀_zero]
  change hH.eigenvalues₀ i₀ + hH.eigenvalues₀ i₀ = 2 * hH.eigenvalues₀ i₀
  ring

/-- **Edge-deletion non-increase of reciprocal distance energy on complete tripartite graphs**:
for all $p, q, r \ge 1$ and every edge $e$ of $K_{p,q,r}$,
$$\mathcal{E}_{RD}(K_{p,q,r} \setminus \{e\}) \le \mathcal{E}_{RD}(K_{p,q,r}).$$ -/
theorem reciprocalDistanceEnergy_completeTripartite_deleteEdge_le {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {e : Sym2 (Σ i : Fin 3, Fin (threePartSizes p q r i))}
    (he : e ∈ (completeTripartiteGraph p q r).edgeSet) :
    reciprocalDistanceEnergy ((completeTripartiteGraph p q r).deleteEdges {e}) ≤
      reciprocalDistanceEnergy (completeTripartiteGraph p q r) := by
  classical
  induction e using Sym2.ind with | _ u₀ v₀ =>
  have he' : s(u₀, v₀) ∈ (completeTripartiteGraph p q r).edgeSet := he
  rw [SimpleGraph.mem_edgeSet, completeTripartiteGraph_adj] at he
  let G := completeTripartiteGraph p q r
  let G' := G.deleteEdges {s(u₀, v₀)}
  have hp_all : ∀ i : Fin 3, 1 ≤ threePartSizes p q r i := fun i ↦ by
    fin_cases i <;> simp [threePartSizes, hp, hq, hr]
  have hdist_G' := (reachable_and_dist_completeTripartite_deleteEdge hp hq hr he).2
  have hle_entry : ∀ x y, reciprocalDistanceMatrix G' x y ≤ reciprocalDistanceMatrix G x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hdist_G' x y]
      split_ifs with hadj
      · have hadjG : G.Adj x y := SimpleGraph.deleteEdges_le {s(u₀, v₀)} hadj
        rw [reciprocalDistanceMatrix_of_adj G hadjG]
      · rw [reciprocalDistanceMatrix_of_ne G hxy,
          show G.dist x y = if x.1 = y.1 then 2 else 1 from
            dist_completeMultipartiteGraphFin (by omega) (threePartSizes p q r) hp_all hxy]
        split_ifs <;> norm_num
  have hsr_le : reciprocalDistanceSpectralRadius G' ≤ reciprocalDistanceSpectralRadius G := by
    rw [reciprocalDistanceSpectralRadius_def, reciprocalDistanceSpectralRadius_def]
    exact maxEigenvalue_mono_of_nonneg (isSymm_reciprocalDistanceMatrix G')
      (isSymm_reciprocalDistanceMatrix G) (reciprocalDistanceMatrix_nonneg G') hle_entry
  have hE_G' := reciprocalDistanceEnergy_completeTripartite_deleteEdge_eq_two_mul_max hp hq hr he'
  have hE_G : reciprocalDistanceEnergy G = 2 * reciprocalDistanceSpectralRadius G :=
    reciprocalDistanceEnergy_completeMultipartiteGraphFin (by omega) (threePartSizes p q r) hp_all
  change reciprocalDistanceEnergy G' ≤ reciprocalDistanceEnergy G
  rw [hE_G', hE_G]
  linarith

/-- Non-vacuity benchmark at $q = 7$: deleting an edge from $K_{7,7}$ strictly decreases its
reciprocal distance energy below $20$. -/
theorem benchmark_completeBipartite_seven_deleteEdge :
    let G := completeBipartiteGraph (Fin 7) (Fin 7)
    let e : Sym2 (Fin 7 ⊕ Fin 7) := s(Sum.inl 0, Sum.inr 0)
    e ∈ G.edgeSet ∧
      reciprocalDistanceEnergy G = 20 ∧
      reciprocalDistanceEnergy (G.deleteEdges {e}) < 20 := by
  intro G e
  have he : e ∈ G.edgeSet := by simp [G, e]
  have hE : reciprocalDistanceEnergy G = 20 := by
    rw [reciprocalDistanceEnergy_completeBipartite_self (q := 7) (by omega)]
    norm_num
  refine ⟨he, hE, ?_⟩
  rw [← hE]
  exact reciprocalDistanceEnergy_completeBipartite_deleteEdge_lt (by omega) (by omega) he

/-- Non-vacuity benchmark at $q = 8$: deleting an edge from $K_{8,8}$ strictly increases its
reciprocal distance energy above $23$. -/
theorem benchmark_completeBipartite_eight_deleteEdge :
    let G := completeBipartiteGraph (Fin 8) (Fin 8)
    let e : Sym2 (Fin 8 ⊕ Fin 8) := s(Sum.inl 0, Sum.inr 0)
    e ∈ G.edgeSet ∧
      reciprocalDistanceEnergy G = 23 ∧
      23 < reciprocalDistanceEnergy (G.deleteEdges {e}) := by
  intro G e
  have he : e ∈ G.edgeSet := by simp [G, e]
  have hE : reciprocalDistanceEnergy G = 23 := by
    rw [reciprocalDistanceEnergy_completeBipartite_self (q := 8) (by omega)]
    norm_num
  refine ⟨he, hE, ?_⟩
  rw [← hE]
  exact reciprocalDistanceEnergy_completeBipartite_lt_deleteEdge (by omega) he

/-- Non-vacuity benchmark on $K_{2,2,2} \setminus \{e\}$: the edge-deleted graph is connected and
its reciprocal distance energy is at most $\mathcal{E}_{RD}(K_{2,2,2}) = 9$. -/
theorem benchmark_completeTripartite_two_two_two_deleteEdge :
    let G := completeTripartiteGraph 2 2 2
    let e : Sym2 (Σ i : Fin 3, Fin (threePartSizes 2 2 2 i)) :=
      s(⟨0, (0 : Fin 2)⟩, ⟨1, (0 : Fin 2)⟩)
    e ∈ G.edgeSet ∧
      (G.deleteEdges {e}).Connected ∧
      reciprocalDistanceEnergy G = 9 ∧
      reciprocalDistanceEnergy (G.deleteEdges {e}) ≤ 9 := by
  intro G e
  have he : e ∈ G.edgeSet := by simp [G, e]
  have hp : ∀ i : Fin 3, 1 ≤ threePartSizes 2 2 2 i := fun i ↦ by
    fin_cases i <;> decide
  have hrow : (reciprocalDistanceMatrix G).HasConstRowSum (9 / 2 : ℝ) := by
    intro ⟨i, a⟩
    rw [Fintype.sum_sigma]
    have hsame : ∑ b : Fin (threePartSizes 2 2 2 i), reciprocalDistanceMatrix G ⟨i, a⟩ ⟨i, b⟩ =
        (1 / 2 : ℝ) := by
      have hid := Finset.add_sum_erase Finset.univ
        (fun b : Fin (threePartSizes 2 2 2 i) ↦ reciprocalDistanceMatrix G ⟨i, a⟩ ⟨i, b⟩)
        (Finset.mem_univ a)
      rw [← hid, reciprocalDistanceMatrix_self, zero_add]
      have hcongr : ∑ b ∈ Finset.univ.erase a,
          reciprocalDistanceMatrix G ⟨i, a⟩ ⟨i, b⟩ =
          ∑ _b ∈ Finset.univ.erase a, (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
        have hne : (⟨i, a⟩ : Σ j : Fin 3, Fin (threePartSizes 2 2 2 j)) ≠ ⟨i, b⟩ :=
          fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2)
        rw [reciprocalDistanceMatrix_of_ne G hne,
          show G.dist ⟨i, a⟩ ⟨i, b⟩ = 2 from by
            simpa [G, completeTripartiteGraph] using
              dist_completeMultipartiteGraphFin (by omega) (threePartSizes 2 2 2) hp hne]
        norm_num
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      have hi2 : threePartSizes 2 2 2 i = 2 := by fin_cases i <;> rfl
      rw [hi2]
      norm_num
    have hdiff : ∀ j : Fin 3, j ≠ i →
        ∑ b : Fin (threePartSizes 2 2 2 j), reciprocalDistanceMatrix G ⟨i, a⟩ ⟨j, b⟩ = 2 := by
      intro j hji
      have hcongr : ∀ b : Fin (threePartSizes 2 2 2 j),
          reciprocalDistanceMatrix G ⟨i, a⟩ ⟨j, b⟩ = 1 := fun b ↦
        reciprocalDistanceMatrix_of_adj G (by simp [G, hji.symm])
      simp_rw [hcongr]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hj2 : threePartSizes 2 2 2 j = 2 := by fin_cases j <;> rfl
      rw [hj2]
      norm_num
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hsame]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        ∑ b : Fin (threePartSizes 2 2 2 j), reciprocalDistanceMatrix G ⟨i, a⟩ ⟨j, b⟩ =
        ∑ _j ∈ Finset.univ.erase i, (2 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ hdiff j (Finset.mem_erase.mp hj).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
    norm_num
  have hne : Nonempty (Σ i : Fin 3, Fin (threePartSizes 2 2 2 i)) := ⟨⟨0, (0 : Fin 2)⟩⟩
  have hsr : reciprocalDistanceSpectralRadius G = 9 / 2 := by
    rw [reciprocalDistanceSpectralRadius_def,
      ← (isSymm_reciprocalDistanceMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
        (reciprocalDistanceMatrix_nonneg G)]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (reciprocalDistanceMatrix_nonneg G)
      (fun _ ↦ zero_lt_one) hrow.mulVec_one
  have hE : reciprocalDistanceEnergy G = 9 := by
    change reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin
      (threePartSizes 2 2 2)) = 9
    rw [reciprocalDistanceEnergy_completeMultipartiteGraphFin (by omega)
      (threePartSizes 2 2 2) hp]
    change 2 * reciprocalDistanceSpectralRadius G = 9
    rw [hsr]
    ring
  refine ⟨he, connected_completeTripartiteGraph_deleteEdge (by omega) (by omega) (by omega) he,
    hE, ?_⟩
  rw [← hE]
  exact reciprocalDistanceEnergy_completeTripartite_deleteEdge_le
    (by omega) (by omega) (by omega) he

end TripartiteEdgeDeletion

end Papers.arxiv_2204_09872
