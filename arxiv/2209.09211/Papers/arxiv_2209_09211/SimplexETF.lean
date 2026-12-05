module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.Defs

/-!
# Sphere-Inscribed Simplex ETFs and Neural Collapse Structure (`arXiv:2209.09211v2`)

This module proves properties and existence of sphere-inscribed simplex equiangular tight frames
(ETFs) together with the structural equivalence characterizing Neural Collapse (`NC1`–`NC3`) on
`UFMManifold d K n = OB(d, K) × OB(d, K * n)`.

## Main declarations

- `Papers.arxiv_2209_09211.formsSphereSimplexETF_hasConstantCoherence`: constant pairwise
  coherence `(K - 1)⁻¹` of a sphere-inscribed `K`-simplex ETF.
- `Papers.arxiv_2209_09211.formsSphereSimplexETF_sum_frameCol_eq_zero`: zero-sum property of
  columns of a sphere-inscribed `K`-simplex ETF.
- `Papers.arxiv_2209_09211.formsSphereSimplexETF_iff_isRegularSimplexETF`: equivalence with
  `Matrix.IsRegularSimplexETF` at maximal codimension `K = d + 1`.
- `Papers.arxiv_2209_09211.exists_formsSphereSimplexETF`: explicit construction of a
  sphere-inscribed `K`-simplex ETF for `2 ≤ K ≤ d`.
- `Papers.arxiv_2209_09211.satisfiesNeuralCollapse_iff_replicateColumns_and_etf`: structural
  equivalence `SatisfiesNeuralCollapse W H ↔ H = replicateColumns n W ∧ FormsSphereSimplexETF W`.
- `Papers.arxiv_2209_09211.exists_satisfiesNeuralCollapse_ufmManifold`: existence witness of a
  Neural Collapse configuration on `UFMManifold d K n` for `2 ≤ K ≤ d` and `1 ≤ n`.

## Source correspondence

- `Sections_revised_main/results.tex`, lines 13–29 (`\label{thm:ce optim}`):
  `satisfiesNeuralCollapse_iff_replicateColumns_and_etf`,
  `exists_satisfiesNeuralCollapse_ufmManifold`.
- `Sections_revised_main/appendix.tex`, lines 258–272 (`\label{app:thm global}`):
  `formsSphereSimplexETF_hasConstantCoherence`, `formsSphereSimplexETF_sum_frameCol_eq_zero`,
  `formsSphereSimplexETF_iff_isRegularSimplexETF`, `exists_formsSphereSimplexETF`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open scoped BigOperators InnerProductSpace Matrix

private theorem inner_frameCol_real {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    ⟪Matrix.frameCol A j, Matrix.frameCol B k⟫_ℝ = (Aᵀ * B) j k := by
  simp [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]

private theorem inner_frameCol_of_gram_eq_simplexETFGram {d K : ℕ}
    {Φ : Matrix (Fin d) (Fin K) ℝ} (hGram : Φᵀ * Φ = simplexETFGram K)
    {j k : Fin K} (hjk : j ≠ k) :
    ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ = -((K : ℝ) - 1)⁻¹ := by
  rw [inner_frameCol_real, hGram, simplexETFGram_apply_of_ne hjk]

private theorem isOblique_of_gram_eq_simplexETFGram {d K : ℕ} (hK : 2 ≤ K)
    {Φ : Matrix (Fin d) (Fin K) ℝ} (hGram : Φᵀ * Φ = simplexETFGram K) :
    Matrix.IsOblique Φ := by
  rw [Matrix.isOblique_iff_diag_transpose_mul_self, hGram]
  ext k
  exact simplexETFGram_apply_self hK k

/-- The columns of a sphere-inscribed `K`-simplex ETF have constant pairwise coherence
`(K - 1)⁻¹`. -/
theorem formsSphereSimplexETF_hasConstantCoherence {d K : ℕ} {Φ : Matrix (Fin d) (Fin K) ℝ}
    (hK : 2 ≤ K) (hΦ : FormsSphereSimplexETF Φ) :
    InnerProductSpace.HasConstantCoherence ℝ (Matrix.frameCol Φ) (((K : ℝ) - 1)⁻¹) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : 0 ≤ ((K : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [formsSphereSimplexETF_iff] at hΦ
  rw [InnerProductSpace.hasConstantCoherence_iff]
  refine ⟨hK1, fun i j hij ↦ ?_⟩
  rw [inner_frameCol_of_gram_eq_simplexETFGram hΦ.1 hij, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hK1]

/-- The columns of any sphere-inscribed `K`-simplex ETF sum to zero. -/
theorem formsSphereSimplexETF_sum_frameCol_eq_zero {d K : ℕ} {Φ : Matrix (Fin d) (Fin K) ℝ}
    (hK : 2 ≤ K) (hΦ : FormsSphereSimplexETF Φ) :
    ∑ k : Fin K, Matrix.frameCol Φ k = 0 := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [formsSphereSimplexETF_iff] at hΦ
  apply inner_self_eq_zero (𝕜 := ℝ).mp
  rw [sum_inner, Finset.sum_eq_zero]
  intro j _
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiag : ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ j⟫_ℝ = 1 := by
    rw [inner_frameCol_real, hΦ.1, simplexETFGram_apply_self hK]
  have hoff :
      ∑ k ∈ Finset.univ.erase j, ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ =
        (((Finset.univ : Finset (Fin K)).erase j).card : ℝ) * (-((K : ℝ) - 1)⁻¹) := by
    rw [Finset.sum_congr rfl fun k hk ↦
      inner_frameCol_of_gram_eq_simplexETFGram hΦ.1 (Finset.ne_of_mem_erase hk).symm]
    simp
  have hcard : (((Finset.univ : Finset (Fin K)).erase j).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [hdiag, hoff, hcard]
  field_simp [hK1_ne]
  ring

/-- At maximal codimension `K = d + 1`, `FormsSphereSimplexETF Φ` is equivalent to
`Matrix.IsRegularSimplexETF Φ (K / (K - 1)) 1 ((K - 1)⁻¹)`. -/
theorem formsSphereSimplexETF_iff_isRegularSimplexETF {d K : ℕ} {Φ : Matrix (Fin d) (Fin K) ℝ}
    (hKd : K = d + 1) (hd : 1 ≤ d) :
    FormsSphereSimplexETF Φ ↔
      Matrix.IsRegularSimplexETF Φ ((K : ℝ) / ((K : ℝ) - 1)) 1 (((K : ℝ) - 1)⁻¹) := by
  have hK : 2 ≤ K := by omega
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hK1_eq : (K : ℝ) - 1 = (d : ℝ) := by rw [hKd, Nat.cast_add, Nat.cast_one]; ring
  have hK1_pos : 0 < (K : ℝ) - 1 := by linarith
  have hA_pos : 0 < (K : ℝ) / ((K : ℝ) - 1) := div_pos (by positivity) hK1_pos
  constructor
  · intro hΦ
    have hsum := formsSphereSimplexETF_sum_frameCol_eq_zero hK hΦ
    rw [formsSphereSimplexETF_iff] at hΦ
    let A : ℝ := (K : ℝ) / ((K : ℝ) - 1)
    have hmul_gram : Φ * (Φᵀ * Φ) = A • Φ := by
      ext r k
      rw [hΦ.1, simplexETFGram_def, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.smul_apply]
      have hrow : ∑ j : Fin K, Φ r j = 0 := by
        simpa [Matrix.frameCol_apply] using congrArg (fun v ↦ v r) hsum
      have hcalc :
          ∑ j : Fin K,
              Φ r j *
                (((K : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) -
                  (Matrix.allOnesMatrix (Fin K) (Fin K) : Matrix (Fin K) (Fin K) ℝ)) j k) =
            (K : ℝ) * Φ r k - ∑ j : Fin K, Φ r j := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.allOnesMatrix_apply, smul_eq_mul]
        calc
          ∑ j : Fin K, Φ r j * ((K : ℝ) * (if j = k then (1 : ℝ) else 0) - 1)
            = ∑ j : Fin K,
                ((K : ℝ) * (if j = k then Φ r j else 0) - Φ r j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hjk : j = k
                  · simp [hjk]; ring
                  · simp [hjk]
          _ = (K : ℝ) * Φ r k - ∑ j : Fin K, Φ r j := by
                simp [Finset.sum_sub_distrib]
      rw [hcalc, hrow, sub_zero]
      simp [A, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm]
    have htight : Φ * Φᴴ = A • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      let S : Matrix (Fin d) (Fin d) ℝ := Φ * Φᵀ
      let P : Matrix (Fin d) (Fin d) ℝ := S - A • (1 : Matrix (Fin d) (Fin d) ℝ)
      have hSS : S * S = A • S := by
        calc
          S * S = Φ * (Φᵀ * Φ) * Φᵀ := by simp [S, Matrix.mul_assoc]
          _ = (A • Φ) * Φᵀ := by rw [hmul_gram]
          _ = A • S := by simp [S]
      have hPT : Pᵀ = P := by
        simp [P, S, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
      have hPP : Pᵀ * P = (A * A) • (1 : Matrix (Fin d) (Fin d) ℝ) - A • S := by
        rw [hPT]
        calc
          (S - A • (1 : Matrix (Fin d) (Fin d) ℝ)) *
              (S - A • (1 : Matrix (Fin d) (Fin d) ℝ))
            = S * S - S * (A • (1 : Matrix (Fin d) (Fin d) ℝ)) -
                (A • (1 : Matrix (Fin d) (Fin d) ℝ)) * S +
                (A • (1 : Matrix (Fin d) (Fin d) ℝ)) *
                  (A • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
                simp only [sub_mul, mul_sub]; abel
          _ = A • S - A • S - A • S + (A * A) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
                simp only [hSS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
                  smul_smul]
          _ = (A * A) • (1 : Matrix (Fin d) (Fin d) ℝ) - A • S := by abel
      have htrS : S.trace = (K : ℝ) := by
        calc
          S.trace = (Φᵀ * Φ).trace := Matrix.trace_mul_comm Φ Φᵀ
          _ = (simplexETFGram K).trace := by rw [hΦ.1]
          _ = ∑ k : Fin K, simplexETFGram K k k := rfl
          _ = (K : ℝ) := by simp [simplexETFGram_apply_self hK]
      have hAd : A * (d : ℝ) = (K : ℝ) := by
        simp [A, hK1_eq, div_mul_cancel₀ _ hd_pos.ne']
      have htrPP : (Pᵀ * P).trace = 0 := by
        rw [hPP, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_one, Fintype.card_fin, htrS]
        simp only [smul_eq_mul]
        calc
          (A * A) * (d : ℝ) - A * (K : ℝ) = A * (A * (d : ℝ) - (K : ℝ)) := by ring
          _ = 0 := by rw [hAd, sub_self, mul_zero]
      have hP0 : P = 0 := by
        have hsum0 : ∑ r : Fin d, ∑ s : Fin d, P s r * P s r = 0 := by
          simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using htrPP
        have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
          Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (P s r)).mp hsum0
        ext s r
        have hsr := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
          mul_self_nonneg (P s' r)).mp (hrow0 r (Finset.mem_univ r)) s (Finset.mem_univ s)
        exact mul_self_eq_zero.mp hsr
      exact sub_eq_zero.mp hP0
    rw [Matrix.isRegularSimplexETF_iff, Matrix.isSimplexETF_iff, Matrix.isETF_iff,
      Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
    have hcoh := formsSphereSimplexETF_hasConstantCoherence hK (formsSphereSimplexETF_iff.mpr hΦ)
    rw [InnerProductSpace.hasConstantCoherence_iff] at hcoh
    refine ⟨⟨⟨⟨hA_pos, ?_⟩, ⟨zero_lt_one, hcoh.1, ?_, hcoh.2⟩⟩, ?_⟩, ?_⟩
    · simpa [A] using htight
    · intro j; rw [Matrix.isOblique_iff.mp hΦ.2 j, one_pow]
    · simp [hKd]
    · intro j k hjk; simpa using inner_frameCol_of_gram_eq_simplexETFGram hΦ.1 hjk
  · intro hReg
    have hEq := hReg.isSimplexETF.isETF.isEquiangular
    have hGram : Φᵀ * Φ = simplexETFGram K := by
      ext j k
      rw [← inner_frameCol_real]
      by_cases hjk : j = k
      · subst hjk
        rw [real_inner_self_eq_norm_sq, hEq.norm_frameCol_sq j, simplexETFGram_apply_self hK]
      · rw [hReg.inner_frameCol_of_ne hjk, simplexETFGram_apply_of_ne hjk]
        simp
    exact formsSphereSimplexETF_iff.mpr ⟨hGram, isOblique_of_gram_eq_simplexETFGram hK hGram⟩

private def canonicalSphereSimplexETF (d K : ℕ) : Matrix (Fin d) (Fin K) ℝ :=
  Matrix.of fun r k ↦
    if r.1 < K then
      Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if r.1 = k.1 then (1 : ℝ) else 0) - (K : ℝ)⁻¹)
    else 0

/-- A sphere-inscribed `K`-simplex ETF in `ℝ^{d × K}` exists whenever `2 ≤ K` and `K ≤ d`. -/
theorem exists_formsSphereSimplexETF {d K : ℕ} (hK : 2 ≤ K) (hd : K ≤ d) :
    ∃ Φ : Matrix (Fin d) (Fin K) ℝ, FormsSphereSimplexETF Φ := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hK1_pos : 0 < (K : ℝ) - 1 := by linarith
  let Φ := canonicalSphereSimplexETF d K
  have hGram : Φᵀ * Φ = simplexETFGram K := by
    ext j k
    rw [Matrix.mul_apply]
    let s : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb hd)
    have hsub : ∑ r : Fin d, Φᵀ j r * Φ r k = ∑ r ∈ s, Φᵀ j r * Φ r k := by
      refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
      intro r _ hrs
      have hnotlt : ¬ r.1 < K := fun hrlt ↦
        hrs (Finset.mem_map.mpr ⟨⟨r.1, hrlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [Φ, canonicalSphereSimplexETF, hnotlt]
    rw [hsub, Finset.sum_map]
    let c : ℝ := Real.sqrt ((K : ℝ) / ((K : ℝ) - 1))
    have hc_sq : c * c = (K : ℝ) / ((K : ℝ) - 1) :=
      Real.mul_self_sqrt (div_nonneg hK_pos.le hK1_pos.le)
    have hterm :
        ∀ i : Fin K,
          Φᵀ j (Fin.castLEEmb hd i) * Φ (Fin.castLEEmb hd i) k =
            (c * c) *
              (((if i = j then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
                ((if i = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹)) := by
      intro i
      have hi_lt : i.1 < K := i.2
      have hij_iff : (i.1 = j.1) ↔ i = j := Fin.ext_iff.symm
      have hik_iff : (i.1 = k.1) ↔ i = k := Fin.ext_iff.symm
      change (if i.1 < K then c * ((if i.1 = j.1 then (1 : ℝ) else 0) - (K : ℝ)⁻¹) else 0) *
        (if i.1 < K then c * ((if i.1 = k.1 then (1 : ℝ) else 0) - (K : ℝ)⁻¹) else 0) = _
      simp only [hi_lt, ↓reduceIte, hij_iff, hik_iff]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hc_sq]
    have hinner :
        ∑ i : Fin K,
            ((if i = j then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
              ((if i = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
          (if j = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹ := by
      have hexpand :
          ∀ i : Fin K,
            ((if i = j then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
                ((if i = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
              (if i = j then if j = k then (1 : ℝ) else 0 else 0) -
                (K : ℝ)⁻¹ * (if i = j then (1 : ℝ) else 0) -
                (K : ℝ)⁻¹ * (if i = k then (1 : ℝ) else 0) +
                (K : ℝ)⁻¹ * (K : ℝ)⁻¹ := by
        intro i
        by_cases hij : i = j <;> by_cases hik : i = k
        · subst hij hik; simp; ring
        · subst hij; simp [hik]; ring
        · subst hik; simp [hij]; ring
        · simp [hij, hik]
      rw [Finset.sum_congr rfl fun i _ ↦ hexpand i]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_pos.ne']
      ring
    rw [hinner]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, simplexETFGram_apply_self hK]
      field_simp [hK_pos.ne', hK1_pos.ne']
    · simp only [hjk, ↓reduceIte, simplexETFGram_apply_of_ne hjk]
      field_simp [hK_pos.ne', hK1_pos.ne']
      ring
  exact ⟨Φ, formsSphereSimplexETF_iff.mpr ⟨hGram, isOblique_of_gram_eq_simplexETFGram hK hGram⟩⟩

/-- Structural characterization of Neural Collapse: `(W, H)` satisfies `NC1`–`NC3` if and only if
`H = replicateColumns n W` and `W` forms a sphere-inscribed simplex ETF. -/
theorem satisfiesNeuralCollapse_iff_replicateColumns_and_etf {d K n : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ} :
    SatisfiesNeuralCollapse W H ↔ H = replicateColumns n W ∧ FormsSphereSimplexETF W := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [satisfiesNeuralCollapse_iff]
  constructor
  · rintro ⟨hNC1, hNC2, hNC3⟩
    rw [variabilityCollapse_iff] at hNC1
    rw [convergenceToSimplexETF_iff] at hNC2
    rw [convergenceToSelfDuality_iff] at hNC3
    have hmean_eq : classMeanMatrix H = W := by
      ext r k
      simpa [classMeanMatrix_def, Matrix.frameCol_apply] using
        (congrArg (fun v ↦ v r) (hNC3 k)).symm
    refine ⟨?_, hmean_eq ▸ hNC2⟩
    ext r idx
    have hidx := congrArg (fun v ↦ v r)
      ((hNC1 (sampleClass idx) (sampleWithin idx)).trans (hNC3 (sampleClass idx)).symm)
    simpa [Matrix.frameCol_apply] using hidx
  · rintro ⟨rfl, hETF⟩
    have hmean : ∀ k : Fin K, classMean (replicateColumns n W) k = Matrix.frameCol W k := by
      intro k
      rw [classMean_def]
      simp only [frameCol_replicateColumns, sampleClass_sampleIdx, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ n (Matrix.frameCol W k), smul_smul, inv_mul_cancel₀ hn_ne,
        one_smul]
    have hmean_mat : classMeanMatrix (replicateColumns n W) = W := by
      ext r k
      simpa [classMeanMatrix_def, Matrix.frameCol_apply] using congrArg (fun v ↦ v r) (hmean k)
    refine ⟨variabilityCollapse_iff.mpr ?_, convergenceToSimplexETF_iff.mpr ?_,
      convergenceToSelfDuality_iff.mpr ?_⟩
    · intro k i; rw [hmean k, frameCol_replicateColumns, sampleClass_sampleIdx]
    · rwa [hmean_mat]
    · intro k; exact (hmean k).symm

/-- Existence of a point on `UFMManifold d K n` satisfying Neural Collapse when `2 ≤ K ≤ d` and
`1 ≤ n`. -/
theorem exists_satisfiesNeuralCollapse_ufmManifold {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hd : K ≤ d) :
    ∃ p : UFMManifold d K n, SatisfiesNeuralCollapse (pointMatrix p.1) (pointMatrix p.2) := by
  obtain ⟨Φ, hΦ⟩ := exists_formsSphereSimplexETF hK hd
  have hOb : Matrix.IsOblique Φ := (formsSphereSimplexETF_iff.mp hΦ).2
  refine ⟨(mkObliquePoint Φ hOb,
    mkObliquePoint (replicateColumns n Φ) (replicateColumns_isOblique hOb)), ?_⟩
  rw [pointMatrix_mkObliquePoint, pointMatrix_mkObliquePoint,
    satisfiesNeuralCollapse_iff_replicateColumns_and_etf hn]
  exact ⟨rfl, hΦ⟩

end Papers.arxiv_2209_09211

end
