module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalPrivacy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Local Error Specialization to I.I.D. Uniform Sequences (Corollary 1)

Formalization of Corollary 1 from `arXiv:2202.01806v2` (Section IV.A): explicit formulas for
block probabilities, overlap mismatch probability, and the error probabilities of `localMech1` and
`localMech2` under the i.i.d. uniform prior `prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)`.

## Main declarations

- `blockProb_uniformProd`, `condBlockProb_uniformProd_of_disjoint`,
  `minCondBlockProb_uniformProd_of_disjoint`, `overlapMismatchProb_uniformProd`: explicit uniform
  prior evaluations.
- `localErrorProb_localMech1_uniformProd_le_half`,
  `localErrorProb_localMech2_uniformProd_le_half`,
  `localErrorProb_localMech1_uniformProd_gt_half`,
  `localErrorProb_localMech2_uniformProd_gt_half`: exact uniform error probabilities.
- `corollary1_uniformProd_lt_half`, `corollary1_uniformProd_le_half_of_three_le_card`,
  `corollary1_uniformProd_gt_half`: Corollary 1 (`main.tex:371-373`).

## Source correspondence

- `main.tex`: Corollary 1 (`main.tex:371-373`).

## Formalization Notes

- Corollary 1 (`main.tex:371-373`) states $\min\{P_{e,1}, P_{e,2}\} = 0$ for $\mathcal{E} \le 0.5$,
  which fails when $|\mathcal{X}| = 2$ and $|\mathcal{L} \cap \mathcal{S}| = 1$
  ($\mathcal{E} = 1/2$, $\min = \lambda > 0$); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Corollary 1: Specialization to I.I.D. Uniform Sequences -/

section Corollary1Uniform

variable {N : ℕ} {𝒳 : Type*}

private lemma toReal_uniformProd_apply [Fintype 𝒳] [Nonempty 𝒳] (x : Fin N → 𝒳) :
    (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳) x).toReal =
      ((Fintype.card 𝒳 : ℝ) ^ N)⁻¹ := by
  rw [toReal_prodPMF_apply]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

private noncomputable def coordSwapEquiv [DecidableEq 𝒳] (I : Finset (Fin N)) (u₁ u₂ : I → 𝒳) :
    (Fin N → 𝒳) ≃ (Fin N → 𝒳) where
  toFun x i := if h : i ∈ I then Equiv.swap (u₁ ⟨i, h⟩) (u₂ ⟨i, h⟩) (x i) else x i
  invFun x i := if h : i ∈ I then Equiv.swap (u₁ ⟨i, h⟩) (u₂ ⟨i, h⟩) (x i) else x i
  left_inv x := by
    ext i; dsimp; split_ifs with h
    · simp [Equiv.swap_apply_self]
    · rfl
  right_inv x := by
    ext i; dsimp; split_ifs with h
    · simp [Equiv.swap_apply_self]
    · rfl

private lemma restrict_coordSwapEquiv_self [DecidableEq 𝒳] (I : Finset (Fin N))
    (u₁ u₂ : I → 𝒳) (x : Fin N → 𝒳) :
    I.restrict (coordSwapEquiv I u₁ u₂ x) = u₂ ↔ I.restrict x = u₁ := by
  constructor
  · intro h
    ext ⟨i, hi⟩
    have h' := congrFun h ⟨i, hi⟩
    simp only [Finset.restrict_def, coordSwapEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte] at h'
    exact (Equiv.swap _ _).injective
      (h'.trans (Equiv.swap_apply_left (u₁ ⟨i, hi⟩) (u₂ ⟨i, hi⟩)).symm)
  · intro h
    ext ⟨i, hi⟩
    have h' := congrFun h ⟨i, hi⟩
    simp only [Finset.restrict_def] at h'
    simp only [Finset.restrict_def, coordSwapEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, h']
    exact Equiv.swap_apply_left (u₁ ⟨i, hi⟩) (u₂ ⟨i, hi⟩)

private lemma restrict_coordSwapEquiv_disjoint [DecidableEq 𝒳] {I J : Finset (Fin N)}
    (hIJ : Disjoint I J) (u₁ u₂ : I → 𝒳) (x : Fin N → 𝒳) :
    J.restrict (coordSwapEquiv I u₁ u₂ x) = J.restrict x := by
  ext ⟨j, hj⟩
  have hjI : j ∉ I := Finset.disjoint_right.mp hIJ hj
  simp [coordSwapEquiv, hjI]

/-- Under the i.i.d. uniform prior `prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)`, every
block assignment `u : I → 𝒳` has probability `(|𝒳| ^ I.card)⁻¹`. -/
theorem blockProb_uniformProd [Fintype 𝒳] [Nonempty 𝒳] (I : Finset (Fin N)) (u : I → 𝒳) :
    blockProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) I u =
      ((Fintype.card 𝒳 : ℝ) ^ I.card)⁻¹ := by
  classical
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  have hconst : ∀ u₁ u₂ : I → 𝒳, blockProb P I u₁ = blockProb P I u₂ := fun u₁ u₂ ↦ by
    simp_rw [blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top],
      ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
    conv_rhs => rw [← (coordSwapEquiv I u₁ u₂).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq := restrict_coordSwapEquiv_self I u₁ u₂ x
    by_cases hx : u₁ = I.restrict x
    · have hx2 : u₂ = I.restrict (coordSwapEquiv I u₁ u₂ x) := (heq.mpr hx.symm).symm
      split_ifs
      rw [toReal_uniformProd_apply, toReal_uniformProd_apply]
    · have hx2 : u₂ ≠ I.restrict (coordSwapEquiv I u₁ u₂ x) :=
        fun h ↦ hx (heq.mp h.symm).symm
      split_ifs
      rfl
  have hsum := sum_blockProb P I
  have hsum2 : ∑ _ : I → 𝒳, blockProb P I u = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun u' _ ↦ hconst u u'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul,
    Nat.cast_pow] at hsum2
  exact eq_inv_of_mul_eq_one_right hsum2

/-- Under the i.i.d. uniform prior, disjoint coordinate blocks `I` and `J` satisfy
`condBlockProb P I J u w = (|𝒳| ^ I.card)⁻¹`. -/
theorem condBlockProb_uniformProd_of_disjoint [Fintype 𝒳] [Nonempty 𝒳] {I J : Finset (Fin N)}
    (hIJ : Disjoint I J) (u : I → 𝒳) (w : J → 𝒳) :
    condBlockProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) I J u w =
      ((Fintype.card 𝒳 : ℝ) ^ I.card)⁻¹ := by
  classical
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  have hj_const : ∀ u₁ u₂ : I → 𝒳,
      (jointMarginalPMF P I J (u₁, w)).toReal = (jointMarginalPMF P I J (u₂, w)).toReal :=
    fun u₁ u₂ ↦ by
      rw [jointMarginalPMF_def, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ by
          split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top],
        ENNReal.toReal_sum fun x _ ↦ by
          split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
      conv_rhs => rw [← (coordSwapEquiv I u₁ u₂).sum_comp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have heq1 := restrict_coordSwapEquiv_self I u₁ u₂ x
      have heq2 := restrict_coordSwapEquiv_disjoint hIJ u₁ u₂ x
      by_cases hx : (u₁, w) = (I.restrict x, J.restrict x)
      · have h1 : I.restrict x = u₁ := (Prod.mk.inj hx).1.symm
        have h2 : J.restrict x = w := (Prod.mk.inj hx).2.symm
        have hx2 : (u₂, w) = (I.restrict (coordSwapEquiv I u₁ u₂ x),
            J.restrict (coordSwapEquiv I u₁ u₂ x)) :=
          Prod.ext (heq1.mpr h1).symm (heq2.symm ▸ h2.symm)
        split_ifs
        rw [toReal_uniformProd_apply, toReal_uniformProd_apply]
      · have hx2 : (u₂, w) ≠ (I.restrict (coordSwapEquiv I u₁ u₂ x),
            J.restrict (coordSwapEquiv I u₁ u₂ x)) := fun h ↦
          hx (Prod.ext (heq1.mp (Prod.mk.inj h).1.symm).symm (heq2 ▸ (Prod.mk.inj h).2))
        split_ifs
        rfl
  have hsum : ∑ u' : I → 𝒳, (jointMarginalPMF P I J (u', w)).toReal = blockProb P J w := by
    rw [blockProb_def, ← show (jointMarginalPMF P I J).map Prod.snd = marginalPMF P J by
        rw [jointMarginalPMF_def, marginalPMF_def, PMF.map_comp]; rfl,
      PMF.map_snd_apply_fintype,
      ENNReal.toReal_sum fun u' _ ↦ (jointMarginalPMF P I J).apply_ne_top (u', w)]
  have hsum2 : (Fintype.card 𝒳 : ℝ) ^ I.card * (jointMarginalPMF P I J (u, w)).toReal =
      blockProb P J w := by
    rw [← hsum, ← Finset.sum_congr rfl (fun u' _ ↦ hj_const u u'), Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
  have hpow_ne : (Fintype.card 𝒳 : ℝ) ^ I.card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hJ_pos : 0 < blockProb P J w := by
    rw [blockProb_uniformProd]
    exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  rw [condBlockProb_def, show (jointMarginalPMF P I J (u, w)).toReal =
      blockProb P J w / (Fintype.card 𝒳 : ℝ) ^ I.card by
    exact (eq_div_iff hpow_ne).mpr
      ((mul_comm ((jointMarginalPMF P I J (u, w)).toReal) ((Fintype.card 𝒳 : ℝ) ^ I.card)).trans
        hsum2)]
  field_simp [hJ_pos.ne']

/-- Under the i.i.d. uniform prior, disjoint coordinate blocks `I` and `J` satisfy
`minCondBlockProb P I J u = (|𝒳| ^ I.card)⁻¹`. -/
theorem minCondBlockProb_uniformProd_of_disjoint [Fintype 𝒳] [Nonempty 𝒳] {I J : Finset (Fin N)}
    (hIJ : Disjoint I J) (u : I → 𝒳) :
    minCondBlockProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) I J u =
      ((Fintype.card 𝒳 : ℝ) ^ I.card)⁻¹ := by
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  rw [minCondBlockProb_def]
  exact le_antisymm
    (by
      obtain ⟨w, hw⟩ := supportFinset_nonempty P J
      exact (Finset.inf'_le _ hw).trans (condBlockProb_uniformProd_of_disjoint hIJ u w).le)
    (Finset.le_inf' _ _ fun w _ ↦ (condBlockProb_uniformProd_of_disjoint hIJ u w).ge)

/-- Under the i.i.d. uniform prior, the overlap mismatch probability is
`1 - (|𝒳| ^ (L ∩ S).card)⁻¹`. -/
theorem overlapMismatchProb_uniformProd [Fintype 𝒳] [Nonempty 𝒳] (L S : Finset (Fin N))
    (v : L → 𝒳) :
    overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v =
      1 - ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ := by
  rw [overlapMismatchProb_def, blockProb_uniformProd]

private lemma inv_card_pow_L_eq_mul [Fintype 𝒳] (L S : Finset (Fin N)) :
    ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹ =
      ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹ *
        ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ := by
  have hcard : (nonSensitiveQueryLocs L S).card + (overlapLocs L S).card = L.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_nonSensitiveQueryLocs_overlapLocs L S),
      nonSensitiveQueryLocs_union_overlapLocs]
  rw [← mul_inv, ← pow_add, hcard]

private lemma sum_erase_minCondBlockProb_uniformProd [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳))
          (nonSensitiveQueryLocs L S) S u =
      1 - ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹ := by
  have hterm : ∀ u : nonSensitiveQueryLocs L S → 𝒳,
      minCondBlockProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳))
          (nonSensitiveQueryLocs L S) S u =
        ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹ := fun u ↦
    minCondBlockProb_uniformProd_of_disjoint (disjoint_nonSensitiveQueryLocs_right L S) u
  simp_rw [hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (restrictRefNonSensitive L S v)),
    Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul]
  have hpos : 1 ≤ Fintype.card 𝒳 ^ (nonSensitiveQueryLocs L S).card :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hne : (Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_mul, mul_inv_cancel₀ hne, one_mul]

/-- Exact error probability of `localMech1` under the i.i.d. uniform prior when `E ≤ 1 / 2`. -/
theorem localErrorProb_localMech1_uniformProd_le_half [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v ≤ 1 / 2) :
    localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech1 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) =
      ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹ *
        overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v := by
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  rw [localErrorProb_localMech1_le_half P L S v hE, blockProb_uniformProd,
    minCondBlockProb_uniformProd_of_disjoint (disjoint_nonSensitiveQueryLocs_right L S),
    inv_card_pow_L_eq_mul L S, overlapMismatchProb_uniformProd]
  ring

/-- Exact error probability of `localMech2` under the i.i.d. uniform prior when `E ≤ 1 / 2`. -/
theorem localErrorProb_localMech2_uniformProd_le_half [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v ≤ 1 / 2) :
    localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech2 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) =
      ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹ *
        overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v := by
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  rw [localErrorProb_localMech2_le_half P L S v hE, blockProb_uniformProd,
    sum_erase_minCondBlockProb_uniformProd, inv_card_pow_L_eq_mul L S,
    overlapMismatchProb_uniformProd]
  ring

/-- Exact error probability of `localMech1` under the i.i.d. uniform prior when `1 / 2 < E`. -/
theorem localErrorProb_localMech1_uniformProd_gt_half [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      1 / 2 < overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) :
    localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech1 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) =
      ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹ := by
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  rw [localErrorProb_localMech1_gt_half P L S v hE, blockProb_uniformProd]

/-- Exact error probability of `localMech2` under the i.i.d. uniform prior when `1 / 2 < E`. -/
theorem localErrorProb_localMech2_uniformProd_gt_half [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      1 / 2 < overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) :
    localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech2 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) =
      ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹ := by
  set P := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  rw [localErrorProb_localMech2_gt_half P L S v hE, blockProb_uniformProd,
    sum_erase_minCondBlockProb_uniformProd,
    minCondBlockProb_uniformProd_of_disjoint (disjoint_nonSensitiveQueryLocs_right L S),
    overlapMismatchProb_uniformProd, inv_card_pow_L_eq_mul L S]
  ring

private lemma overlapMismatchProb_eq_zero_of_lt_half [Fintype 𝒳] [Nonempty 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v < 1 / 2) :
    overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v = 0 := by
  rw [overlapMismatchProb_uniformProd] at hE ⊢
  have hgt : (1 / 2 : ℝ) < ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ := by linarith
  have hpos : (0 : ℝ) < (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hlt2 : (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card < 2 := by
    rw [← inv_lt_inv₀ (by norm_num) hpos]
    linarith
  have hlt_nat : Fintype.card 𝒳 ^ (overlapLocs L S).card < 2 := by exact_mod_cast hlt2
  have hpow1 : Fintype.card 𝒳 ^ (overlapLocs L S).card = 1 := by
    have hge1 : 1 ≤ Fintype.card 𝒳 ^ (overlapLocs L S).card :=
      Nat.one_le_pow _ _ Fintype.card_pos
    omega
  have hpow1_r : (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card = 1 := by exact_mod_cast hpow1
  rw [hpow1_r, inv_one, sub_self]

/-- Under the i.i.d. uniform prior, strict overlap mismatch probability $\mathcal{E} < 1/2$
implies $\min\{P_{e,1}, P_{e,2}\} = 0$. -/
theorem corollary1_uniformProd_lt_half [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v < 1 / 2) :
    min (localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech1 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v))
      (localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech2 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v)) = 0 := by
  have hE0 := overlapMismatchProb_eq_zero_of_lt_half L S v hE
  rw [localErrorProb_localMech1_uniformProd_le_half L S v hE.le,
    localErrorProb_localMech2_uniformProd_le_half L S v hE.le, hE0, mul_zero, min_self]

/-- Under the i.i.d. uniform prior over an alphabet of size at least $3$ (such as `GenomicBase`),
$\mathcal{E} \le 1/2$ implies $\min\{P_{e,1}, P_{e,2}\} = 0$. -/
theorem corollary1_uniformProd_le_half_of_three_le_card [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (hcard : 3 ≤ Fintype.card 𝒳) (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v ≤ 1 / 2) :
    min (localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech1 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v))
      (localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech2 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v)) = 0 := by
  have hElt : overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v <
      1 / 2 := by
    rw [overlapMismatchProb_uniformProd] at hE ⊢
    by_cases hk : (overlapLocs L S).card = 0
    · simp [hk]
    · have hge3 : 3 ≤ Fintype.card 𝒳 ^ (overlapLocs L S).card :=
        le_trans hcard (Nat.le_self_pow hk _)
      have hge3_r : (3 : ℝ) ≤ (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card := by
        exact_mod_cast hge3
      have hinv : ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hge3_r
      linarith
  exact corollary1_uniformProd_lt_half L S v hElt

/-- Under the i.i.d. uniform prior, $\mathcal{E} > 1/2$ implies
$\min\{P_{e,1}, P_{e,2}\} = (|\mathcal{X}|^{|\mathcal{L}|})^{-1}$. -/
theorem corollary1_uniformProd_gt_half [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE :
      1 / 2 < overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) :
    min (localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech1 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v))
      (localErrorProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (localMech2 (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v)) =
      ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹ := by
  rw [localErrorProb_localMech1_uniformProd_gt_half L S v hE,
    localErrorProb_localMech2_uniformProd_gt_half L S v hE, min_self]

end Corollary1Uniform

end Papers.arxiv_2202_01806
end
end
