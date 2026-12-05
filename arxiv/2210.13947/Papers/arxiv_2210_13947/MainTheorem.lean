module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2210_13947.LineDeformation
public import Papers.arxiv_2210_13947.SeriesEval
public import Papers.arxiv_2210_13947.SocleReconstruction

/-!
# Main Theorem: Explicit Power-Series Equations for the 27 Lines of a Smooth Cubic Surface

Unconditional formalization under standard Lean axioms of Theorem 1 (`\label{main}`, equations
`\eqref{CarolinePilar2022}`--`\eqref{TheLastMistake2017}`) and its proof in Section 2
(`main.tex`, lines 350--395 and 447--486):

- **Formal power-series main theorem (`theorem_main_formal`)**: over every field `K` receiving a
  ring homomorphism `φ : SeriesRing →+* K` (in particular `FractionRing SeriesRing`), the formal
  period matrix `φ.mapMatrix (periodSeriesMatrix k)` unconditionally has rank `2`, its two Cramer
  `2 × 2`-minor vectors `cramerVec₁ k` and `cramerVec₂ k` are linearly independent and span its
  kernel, and `cubicSeriesPoly` vanishes identically along `cramerLineParam k`.
- **Analytic neighborhood (`exists_open_nhd_main`)**: there exists an open neighborhood `U` of
  `0` inside `Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus` on which all `27` key `2 × 2` period
  determinants `cEval k 0 k.nCoord 0 k.nCoord t` are nonvanishing and all `27` lines
  `permutedCarolinePilarLocus k t` are pairwise distinct.
- **Unconditional complex-analytic main theorem (`theorem_main_analytic`)**: on any open
  neighborhood `U ⊆ Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus` where all `27` key minors are
  nonvanishing (furnished with pairwise distinctness on `U` by `exists_open_nhd_main`), for every
  `t ∈ U` and every one of the `27` indices `k : FermatLineIndex`:
  1. `periodEvalMatrix k t` and `griffithsPeriodMatrix k t` unconditionally have rank `2`;
  2. `permutedCarolinePilarEq₁ k t` and `permutedCarolinePilarEq₂ k t` are `ℂ`-linearly
     independent and cut out a projective line `permutedCarolinePilarLocus k t ⊆ cubicSurface t`
     (agreeing literally with `\eqref{CarolinePilar2022}` when `k.partition = .oneTwoThree`);
  3. at `t = 0`, the `27` loci specialize to the `27` pairwise distinct Fermat lines `fermatLine k`.
- **Unconditional socle-2 reconstruction (`periodEvalFunctional`,
  `socle_reconstruction_of_periodEvalMatrix`)**: the concrete convergent period functional
  `periodEvalFunctional k t` has Gram matrix `griffithsPeriodMatrix k t`, vanishes unconditionally
  on `linePeriodKernel (cubicFamilyPoly t) ... (permutedCarolinePilarLocus k t)`, is a nonzero
  scalar multiple of `canonicalLinePeriodFunctional`, and unconditionally satisfies
  `Ideal.span {permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t, g₁, g₂} =`
  `periodSocleIdeal (periodEvalFunctional k t)`.
- **Erratum 3 (`erratum_periodMatrix_scalar_discrepancy`)**: compiling verification that the
  scalar prefactor `(2 π i / 9) ζ₁ ζ₂` displayed for `A(0)` on line 450 differs from the
  normalization `-(2 π i / 6)` in `\eqref{15.12.16}` while preserving the kernel.

## Main declarations

- **Period matrices and `t = 0` rank / Erratum 3**:
  `Papers.«arxiv-2210.13947».periodEvalMatrix`,
  `Papers.«arxiv-2210.13947».griffithsPeriodMatrix`,
  `Papers.«arxiv-2210.13947».fermatLinePeriodMatrixLit`,
  `Papers.«arxiv-2210.13947».rank_periodEvalMatrix_zero`,
  `Papers.«arxiv-2210.13947».rank_griffithsPeriodMatrix_zero`,
  `Papers.«arxiv-2210.13947».erratum_periodMatrix_scalar_discrepancy`.
- **Unconditional formal and analytic main theorem**:
  `Papers.«arxiv-2210.13947».rank_mapMatrix_periodSeriesMatrix`,
  `Papers.«arxiv-2210.13947».theorem_main_formal`,
  `Papers.«arxiv-2210.13947».rank_periodEvalMatrix_of_mem_ball`,
  `Papers.«arxiv-2210.13947».permutedCarolinePilarLocus_subset_cubicSurface`,
  `Papers.«arxiv-2210.13947».exists_open_nhd_main`,
  `Papers.«arxiv-2210.13947».theorem_main_analytic`,
  `Papers.«arxiv-2210.13947».periodEvalFunctional`,
  `Papers.«arxiv-2210.13947».periodGramMatrix_periodEvalFunctional`,
  `Papers.«arxiv-2210.13947».jacobianPieceTwo_le_ker_periodEvalFunctional`,
  `Papers.«arxiv-2210.13947».linePeriodKernel_le_ker_periodEvalFunctional`,
  `Papers.«arxiv-2210.13947».socle_reconstruction_of_periodEvalMatrix`.

## Source correspondence

In `main.tex`:

- Theorem `\label{main}` (lines 350--395) and Section 2 proof (lines 447--486):
  `theorem_main_formal`, `exists_open_nhd_main`, `theorem_main_analytic`,
  `periodEvalFunctional`, `socle_reconstruction_of_periodEvalMatrix`.
- Displayed `A(0)` matrix (lines 450--457) and `\eqref{15.12.16}` (lines 473--484):
  `periodEvalMatrix`, `griffithsPeriodMatrix`, `rank_periodEvalMatrix_zero`,
  `fermatLinePeriodMatrixLit`, `erratum_periodMatrix_scalar_discrepancy`.

## Formalization notes

See `README.md#formalization-notes` for Erratum 1 (`FermatSeries.lean`), Erratum 2
(`FermatSeries.lean`), and Erratum 3 (`erratum_periodMatrix_scalar_discrepancy` below).
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Part 1: Evaluated Period Matrices, `t = 0` Rank, and Erratum 3 -/

section PeriodMatrices

/-- The `4 × 4` evaluated period series matrix `(p_{ij}(k, t))_{0 ≤ i, j ≤ 3}` over `ℂ`. -/
noncomputable def periodEvalMatrix (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ pEval k i j t

/-- Definitional unfolding of `periodEvalMatrix`. -/
theorem periodEvalMatrix_def (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    periodEvalMatrix k t = Matrix.of fun i j ↦ pEval k i j t := rfl

/-- Entrywise evaluation of `periodEvalMatrix k t`. -/
@[simp, grind =]
theorem periodEvalMatrix_apply (k : FermatLineIndex) (t : CubicExponent → ℂ) (i j : Fin 4) :
    periodEvalMatrix k t i j = pEval k i j t := rfl

/-- `periodEvalMatrix k t` is symmetric (`Aᵀ = A`). -/
theorem periodEvalMatrix_transpose (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    (periodEvalMatrix k t)ᵀ = periodEvalMatrix k t := by
  ext i j; simp [pEval_symm]

/-- The Griffiths period matrix `A(t) = -(2 π i / 6) · (p_{ij}(k, t))_{0 ≤ i, j ≤ 3}`. -/
noncomputable def griffithsPeriodMatrix (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (-(2 * Real.pi * Complex.I / 6)) • periodEvalMatrix k t

/-- Definitional unfolding of `griffithsPeriodMatrix`. -/
theorem griffithsPeriodMatrix_def (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    griffithsPeriodMatrix k t = (-(2 * Real.pi * Complex.I / 6)) • periodEvalMatrix k t := rfl

private lemma griffithsPeriodScale_ne_zero : -(2 * Real.pi * Complex.I / 6) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma rank_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.rank (c • A) = Matrix.rank A := by
  have hmul : (c • A).mulVecLin = c • A.mulVecLin := by ext v i; simp
  change Module.finrank ℂ (LinearMap.range (c • A).mulVecLin) =
    Module.finrank ℂ (LinearMap.range A.mulVecLin)
  rw [hmul]
  have hrng : LinearMap.range (c • A.mulVecLin) = LinearMap.range A.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by rwa [map_smul]⟩,
      fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by rw [map_smul, ← smul_assoc, smul_eq_mul,
        mul_inv_cancel₀ hc, one_smul, hx]⟩⟩
  rw [hrng]

private lemma ker_mulVecLin_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.ker (c • A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [Matrix.smul_mulVec, h]⟩
  have hi := congrFun h i
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

private lemma nodup_index_coords (k : FermatLineIndex) :
    [0, k.nCoord, k.mCoord, k.lCoord].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨k.nCoord_ne_zero.symm, k.mCoord_ne_zero.symm, k.lCoord_ne_zero.symm⟩,
    ⟨k.mCoord_ne_nCoord.symm, k.nCoord_ne_lCoord⟩, k.mCoord_ne_lCoord⟩

/-- Literal `A(0)` period matrix displayed in Section 2 of the source paper (with scalar
prefactor `(2 π i / 9)` instead of the `-(2 π i / 6)` period normalization). -/
noncomputable def fermatLinePeriodMatrixLit (k : FermatLineIndex) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * Real.pi * Complex.I / 9) • periodEvalMatrix k 0

/-- **Erratum 3**: for every `k : FermatLineIndex` with `k.partition = .oneTwoThree`, the literal
matrix `fermatLinePeriodMatrixLit k` (`(2 π i / 9) • periodEvalMatrix k 0`) and
`griffithsPeriodMatrix k 0` (`-(2 π i / 6) • periodEvalMatrix k 0`) differ in entry `(1, 3)` (and
hence as matrices), yet share the exact same kernel because both scalar prefactors are nonzero. -/
theorem erratum_periodMatrix_scalar_discrepancy (k : FermatLineIndex)
    (hk : k.partition = .oneTwoThree) :
    fermatLinePeriodMatrixLit k ≠ griffithsPeriodMatrix k 0 ∧
      LinearMap.ker (fermatLinePeriodMatrixLit k).mulVecLin =
        LinearMap.ker (griffithsPeriodMatrix k 0).mulVecLin := by
  have hm : k.mCoord = 1 := by simp [FermatLineIndex.mCoord_def, hk]
  have hn : k.nCoord = 2 := by simp [FermatLineIndex.nCoord_def, hk]
  have hl : k.lCoord = 3 := by simp [FermatLineIndex.lCoord_def, hk]
  have hp13 : periodEvalMatrix k 0 1 3 = k.ζ₁C * k.ζ₂C := by
    rw [periodEvalMatrix_apply, pEval_zero]; simp [hm, hn, hl]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 1 3) heq
    simp only [fermatLinePeriodMatrixLit, griffithsPeriodMatrix_def, Matrix.smul_apply,
      smul_eq_mul, hp13] at h13
    have hdiff : (5 * (Real.pi * Complex.I) / 9) * (k.ζ₁C * k.ζ₂C) = 0 := by
      linear_combination h13
    have hpi : (5 : ℂ) * (Real.pi * Complex.I) / 9 ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact mul_ne_zero hpi (mul_ne_zero k.ζ₁C_ne_zero k.ζ₂C_ne_zero) hdiff
  · have h9 : (2 * (Real.pi : ℂ) * Complex.I / 9) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [fermatLinePeriodMatrixLit, griffithsPeriodMatrix_def,
      ker_mulVecLin_smul_of_ne_zero h9, ker_mulVecLin_smul_of_ne_zero griffithsPeriodScale_ne_zero]

end PeriodMatrices

/-! ### Part 2: Unconditional Formal Power-Series Main Theorem -/

section FormalMainTheorem

private lemma mapMatrix_minorTwoByTwo {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin 4) (Fin 4) R) (i₁ i₂ j₁ j₂ : Fin 4) :
    (φ.mapMatrix A).minorTwoByTwo i₁ i₂ j₁ j₂ = φ (A.minorTwoByTwo i₁ i₂ j₁ j₂) := by
  simp [Matrix.minorTwoByTwo_def]

private lemma mapMatrix_minorKernelVecFst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₂ : Fin 4) :
    (fun j ↦ φ (A.minorKernelVecFst r₀ r₁ r₂ j)) =
      (φ.mapMatrix A).minorKernelVecFst r₀ r₁ r₂ := by
  ext j; simp only [Matrix.minorKernelVecFst_def, mapMatrix_minorTwoByTwo]; split_ifs <;> simp

private lemma mapMatrix_minorKernelVecSnd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₃ : Fin 4) :
    (fun j ↦ φ (A.minorKernelVecSnd r₀ r₁ r₃ j)) =
      (φ.mapMatrix A).minorKernelVecSnd r₀ r₁ r₃ := by
  ext j; simp only [Matrix.minorKernelVecSnd_def, mapMatrix_minorTwoByTwo]; split_ifs <;> simp

private lemma rank_eq_two_of_cramer_ker {K : Type*} [Field K] (k : FermatLineIndex)
    (A : Matrix (Fin 4) (Fin 4) K) (hm_ne : A.minorTwoByTwo 0 k.nCoord 0 k.nCoord ≠ 0)
    (hk1 : A.mulVec (A.minorKernelVecFst 0 k.nCoord k.mCoord) = 0)
    (hk2 : A.mulVec (A.minorKernelVecSnd 0 k.nCoord k.lCoord) = 0) :
    Matrix.rank A = 2 := by
  have hli : LinearIndependent K
      ![A.minorKernelVecFst 0 k.nCoord k.mCoord, A.minorKernelVecSnd 0 k.nCoord k.lCoord] :=
    Matrix.linearIndependent_minorKernelVec (nodup_index_coords k) hm_ne
  have hker_ge : 2 ≤ Module.finrank K (LinearMap.ker A.mulVecLin) := by
    have hsp : Submodule.span K (Set.range
        ![A.minorKernelVecFst 0 k.nCoord k.mCoord, A.minorKernelVecSnd 0 k.nCoord k.lCoord]) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i <;> [exact hk1; exact hk2]
    have hfr := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hfr
    have hle := Submodule.finrank_mono hsp
    omega
  have hrk_le : Matrix.rank A ≤ 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at hr
    change Module.finrank K (LinearMap.range A.mulVecLin) ≤ 2
    omega
  have hrk_ge : 2 ≤ Matrix.rank A := by
    have hrow_li : LinearIndependent K ![A.row 0, A.row k.nCoord] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := congrFun hc 0; have hn := congrFun hc k.nCoord
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply] at h0 hn
      have hmul0 : c 0 * A.minorTwoByTwo 0 k.nCoord 0 k.nCoord = 0 := by
        rw [Matrix.minorTwoByTwo_def]; linear_combination A k.nCoord k.nCoord * h0 -
          A k.nCoord 0 * hn
      have hmul1 : c 1 * A.minorTwoByTwo 0 k.nCoord 0 k.nCoord = 0 := by
        rw [Matrix.minorTwoByTwo_def]; linear_combination A 0 0 * hn - A 0 k.nCoord * h0
      have hc0 := (mul_eq_zero.mp hmul0).resolve_right hm_ne
      have hc1 := (mul_eq_zero.mp hmul1).resolve_right hm_ne
      intro i; fin_cases i <;> assumption
    rw [A.rank_eq_finrank_span_row, ← Fintype.card_fin 2, ← finrank_span_eq_card hrow_li]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩; fin_cases i <;> exact Submodule.subset_span (by simp)
  omega

/-- Over any field `K` receiving a ring homomorphism `φ : SeriesRing →+* K`, the mapped formal
period matrix `φ.mapMatrix (periodSeriesMatrix k)` unconditionally has rank `2`. -/
theorem rank_mapMatrix_periodSeriesMatrix (k : FermatLineIndex) {K : Type*} [Field K]
    (φ : SeriesRing →+* K) :
    Matrix.rank (φ.mapMatrix (periodSeriesMatrix k)) = 2 := by
  have hm_ne : (φ.mapMatrix (periodSeriesMatrix k)).minorTwoByTwo 0 k.nCoord 0 k.nCoord ≠ 0 := by
    rw [mapMatrix_minorTwoByTwo]; exact ((isUnit_cSeries_key k).map φ).ne_zero
  have hmul_map (v : Fin 4 → SeriesRing) (hv : (periodSeriesMatrix k).mulVec v = 0) :
      (φ.mapMatrix (periodSeriesMatrix k)).mulVec (fun j ↦ φ (v j)) = 0 := by
    ext i
    have hi := congrArg φ (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at hi ⊢
    exact hi
  refine rank_eq_two_of_cramer_ker k (φ.mapMatrix (periodSeriesMatrix k)) hm_ne ?_ ?_
  · rw [← mapMatrix_minorKernelVecFst]
    exact hmul_map (cramerVec₁ k) (periodSeriesMatrix_mulVec_cramerVec₁ k)
  · rw [← mapMatrix_minorKernelVecSnd]
    exact hmul_map (cramerVec₂ k) (periodSeriesMatrix_mulVec_cramerVec₂ k)

/-- **Unconditional Formal Power-Series Main Theorem**: over any field `K`
receiving `φ : SeriesRing →+* K` (in particular `FractionRing SeriesRing`), for every one of the
`27` indices `k : FermatLineIndex`:
1. `φ.mapMatrix (periodSeriesMatrix k)` has rank `2`;
2. its two Cramer minor vectors `cramerVec₁ k` and `cramerVec₂ k` are `K`-linearly independent
   and span `ker (φ.mapMatrix (periodSeriesMatrix k)).mulVecLin`;
3. the universal cubic polynomial `cubicSeriesPoly` vanishes identically along the formal Cramer
   line parametrization `cramerLineParam k`. -/
theorem theorem_main_formal (k : FermatLineIndex) {K : Type*} [Field K]
    (φ : SeriesRing →+* K) :
    let v₁ : Fin 4 → K := fun j ↦ φ (cramerVec₁ k j)
    let v₂ : Fin 4 → K := fun j ↦ φ (cramerVec₂ k j)
    Matrix.rank (φ.mapMatrix (periodSeriesMatrix k)) = 2 ∧
      LinearIndependent K ![v₁, v₂] ∧
      Submodule.span K {v₁, v₂} =
        LinearMap.ker (φ.mapMatrix (periodSeriesMatrix k)).mulVecLin ∧
      MvPolynomial.aeval (cramerLineParam k) cubicSeriesPoly = 0 := by
  intro v₁ v₂
  have hrank := rank_mapMatrix_periodSeriesMatrix k φ
  have hm_ne : (φ.mapMatrix (periodSeriesMatrix k)).minorTwoByTwo 0 k.nCoord 0 k.nCoord ≠ 0 := by
    rw [mapMatrix_minorTwoByTwo]; exact ((isUnit_cSeries_key k).map φ).ne_zero
  have hv₁ : v₁ = (φ.mapMatrix (periodSeriesMatrix k)).minorKernelVecFst 0 k.nCoord k.mCoord :=
    mapMatrix_minorKernelVecFst φ (periodSeriesMatrix k) 0 k.nCoord k.mCoord
  have hv₂ : v₂ = (φ.mapMatrix (periodSeriesMatrix k)).minorKernelVecSnd 0 k.nCoord k.lCoord :=
    mapMatrix_minorKernelVecSnd φ (periodSeriesMatrix k) 0 k.nCoord k.lCoord
  rw [hv₁, hv₂]
  exact ⟨hrank, Matrix.linearIndependent_minorKernelVec (nodup_index_coords k) hm_ne,
    Matrix.span_minorKernelVec_eq_ker_mulVecLin (nodup_index_coords k) hrank hm_ne,
    aeval_cramerLineParam_cubicSeriesPoly k⟩

end FormalMainTheorem

/-! ### Part 3: Unconditional Complex-Analytic Evaluation and Main Theorem -/

section AnalyticMainTheorem

private lemma isAbsSummableAt_cramerVec₁ (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (j : Fin 4) : IsAbsSummableAt t (cramerVec₁ k j) := by
  rw [cramerVec₁_def, Matrix.minorKernelVecFst_def]; dsimp only
  split_ifs
  · exact isAbsSummableAt_cSeries k _ _ _ _ ht
  · exact isAbsSummableAt_cSeries k _ _ _ _ ht
  · exact (isAbsSummableAt_cSeries k _ _ _ _ ht).neg
  · exact isAbsSummableAt_zero t

private lemma isAbsSummableAt_cramerVec₂ (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (j : Fin 4) : IsAbsSummableAt t (cramerVec₂ k j) := by
  rw [cramerVec₂_def, Matrix.minorKernelVecSnd_def]; dsimp only
  split_ifs
  · exact isAbsSummableAt_cSeries k _ _ _ _ ht
  · exact (isAbsSummableAt_cSeries k _ _ _ _ ht).neg
  · exact isAbsSummableAt_cSeries k _ _ _ _ ht
  · exact isAbsSummableAt_zero t

private lemma seriesEval_cramerVec₁ (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (j : Fin 4) :
    seriesEval t (cramerVec₁ k j) =
      (periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord j := by
  rw [cramerVec₁_def, Matrix.minorKernelVecFst_def, Matrix.minorKernelVecFst_def]; dsimp only
  split_ifs <;>
    simp [Matrix.minorTwoByTwo_def, ← cSeries_def, ← cEval_def, seriesEval_neg,
      seriesEval_cSeries _ _ _ _ _ ht]

private lemma seriesEval_cramerVec₂ (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (j : Fin 4) :
    seriesEval t (cramerVec₂ k j) =
      (periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord j := by
  rw [cramerVec₂_def, Matrix.minorKernelVecSnd_def, Matrix.minorKernelVecSnd_def]; dsimp only
  split_ifs <;>
    simp [Matrix.minorTwoByTwo_def, ← cSeries_def, ← cEval_def, seriesEval_neg,
      seriesEval_cSeries _ _ _ _ _ ht]

/-- On `Metric.ball 0 (1 / 20)`, the first evaluated Cramer vector lies unconditionally in
`ker (periodEvalMatrix k t).mulVecLin`. -/
theorem periodEvalMatrix_mulVec_minorKernelVecFst (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) :
    (periodEvalMatrix k t).mulVec
      ((periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord) = 0 := by
  ext i
  have h0 := congrArg (seriesEval t) (congrFun (periodSeriesMatrix_mulVec_cramerVec₁ k) i)
  rw [Pi.zero_apply, seriesEval_zero] at h0
  rw [Pi.zero_apply, ← h0]
  change ∑ j : Fin 4, pEval k i j t *
      (periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord j =
    seriesEval t (∑ j : Fin 4, pSeries k i j * cramerVec₁ k j)
  rw [seriesEval_sum Finset.univ
    (f := fun j ↦ pSeries k i j * cramerVec₁ k j)
    (fun j _ ↦ (isAbsSummableAt_pSeries k i j ht).mul (isAbsSummableAt_cramerVec₁ k ht j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seriesEval_mul (isAbsSummableAt_pSeries k i j ht) (isAbsSummableAt_cramerVec₁ k ht j),
    seriesEval_pSeries, seriesEval_cramerVec₁ k ht]

/-- On `Metric.ball 0 (1 / 20)`, the second evaluated Cramer vector lies unconditionally in
`ker (periodEvalMatrix k t).mulVecLin`. -/
theorem periodEvalMatrix_mulVec_minorKernelVecSnd (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) :
    (periodEvalMatrix k t).mulVec
      ((periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord) = 0 := by
  ext i
  have h0 := congrArg (seriesEval t) (congrFun (periodSeriesMatrix_mulVec_cramerVec₂ k) i)
  rw [Pi.zero_apply, seriesEval_zero] at h0
  rw [Pi.zero_apply, ← h0]
  change ∑ j : Fin 4, pEval k i j t *
      (periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord j =
    seriesEval t (∑ j : Fin 4, pSeries k i j * cramerVec₂ k j)
  rw [seriesEval_sum Finset.univ
    (f := fun j ↦ pSeries k i j * cramerVec₂ k j)
    (fun j _ ↦ (isAbsSummableAt_pSeries k i j ht).mul (isAbsSummableAt_cramerVec₂ k ht j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seriesEval_mul (isAbsSummableAt_pSeries k i j ht) (isAbsSummableAt_cramerVec₂ k ht j),
    seriesEval_pSeries, seriesEval_cramerVec₂ k ht]

/-- Wherever `t ∈ Metric.ball 0 (1 / 20)` and `cEval k 0 k.nCoord 0 k.nCoord t ≠ 0`,
`periodEvalMatrix k t` unconditionally has rank `2`. -/
theorem rank_periodEvalMatrix_of_mem_ball (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (hc : cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) :
    Matrix.rank (periodEvalMatrix k t) = 2 :=
  rank_eq_two_of_cramer_ker k (periodEvalMatrix k t) hc
    (periodEvalMatrix_mulVec_minorKernelVecFst k ht)
    (periodEvalMatrix_mulVec_minorKernelVecSnd k ht)

/-- At the Fermat point `t = 0`, `periodEvalMatrix k 0` has rank `2` for all `27` indices `k`. -/
theorem rank_periodEvalMatrix_zero (k : FermatLineIndex) :
    Matrix.rank (periodEvalMatrix k 0) = 2 :=
  rank_periodEvalMatrix_of_mem_ball k (Metric.mem_ball_self (by norm_num))
    (cEval_zero_key_ne_zero k)

/-- At the Fermat point `t = 0`, `griffithsPeriodMatrix k 0` has rank `2` for all `27`
indices `k`. -/
theorem rank_griffithsPeriodMatrix_zero (k : FermatLineIndex) :
    Matrix.rank (griffithsPeriodMatrix k 0) = 2 := by
  rw [griffithsPeriodMatrix_def, rank_smul_of_ne_zero griffithsPeriodScale_ne_zero,
    rank_periodEvalMatrix_zero]

private lemma polyAbsSummableAt_cramerLineParam (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (s : Fin 4) :
    PolyAbsSummableAt t (cramerLineParam k s) := by
  rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
  · rw [cramerLineParam_zero]
    exact polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 0)
  · rw [cramerLineParam_mCoord]
    exact polyAbsSummableAt_add
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 0))
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1))
  · rw [cramerLineParam_nCoord]
    exact polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 1)
  · rw [cramerLineParam_lCoord]
    exact polyAbsSummableAt_add
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht).neg)
        (polyAbsSummableAt_X t 0))
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1))

private lemma carolinePilarLiteralEq₁_eq (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    carolinePilarLiteralEq₁ k t =
      MvPolynomial.C (cEval k 0 2 1 2 t) * MvPolynomial.X 0 -
        MvPolynomial.C (cEval k 0 2 0 2 t) * MvPolynomial.X 1 +
        MvPolynomial.C (cEval k 0 2 0 1 t) * MvPolynomial.X 2 := rfl

private lemma carolinePilarLiteralEq₂_eq (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    carolinePilarLiteralEq₂ k t =
      MvPolynomial.C (cEval k 0 2 2 3 t) * MvPolynomial.X 0 -
        MvPolynomial.C (cEval k 0 2 0 3 t) * MvPolynomial.X 2 +
        MvPolynomial.C (cEval k 0 2 0 2 t) * MvPolynomial.X 3 := rfl

private lemma permutedCarolinePilarEq₁_eq (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    permutedCarolinePilarEq₁ k t =
      MvPolynomial.C (cEval k 0 k.nCoord k.mCoord k.nCoord t) * MvPolynomial.X 0 -
        MvPolynomial.C (cEval k 0 k.nCoord 0 k.nCoord t) * MvPolynomial.X k.mCoord +
        MvPolynomial.C (cEval k 0 k.nCoord 0 k.mCoord t) * MvPolynomial.X k.nCoord := rfl

private lemma permutedCarolinePilarEq₂_eq (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    permutedCarolinePilarEq₂ k t =
      MvPolynomial.C (cEval k 0 k.nCoord k.nCoord k.lCoord t) * MvPolynomial.X 0 -
        MvPolynomial.C (cEval k 0 k.nCoord 0 k.lCoord t) * MvPolynomial.X k.nCoord +
        MvPolynomial.C (cEval k 0 k.nCoord 0 k.nCoord t) * MvPolynomial.X k.lCoord := rfl

private lemma permutedCarolinePilarLocus_eq (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    permutedCarolinePilarLocus k t =
      Projectivization.zeroLocus ![permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t] :=
  rfl

private lemma polySeriesEval_cramerLineParam_eval (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (v : Fin 4 → ℂ)
    (h1 : MvPolynomial.eval v (permutedCarolinePilarEq₁ k t) = 0)
    (h2 : MvPolynomial.eval v (permutedCarolinePilarEq₂ k t) = 0) (s : Fin 4) :
    MvPolynomial.eval ![v 0, v k.nCoord] (polySeriesEval t (cramerLineParam k s)) =
      cEval k 0 k.nCoord 0 k.nCoord t * v s := by
  have he1 : cEval k 0 k.nCoord k.mCoord k.nCoord t * v 0 -
      cEval k 0 k.nCoord 0 k.nCoord t * v k.mCoord +
      cEval k 0 k.nCoord 0 k.mCoord t * v k.nCoord = 0 := by
    simpa [permutedCarolinePilarEq₁_eq] using h1
  have he2 : cEval k 0 k.nCoord k.nCoord k.lCoord t * v 0 -
      cEval k 0 k.nCoord 0 k.lCoord t * v k.nCoord +
      cEval k 0 k.nCoord 0 k.nCoord t * v k.lCoord = 0 := by
    simpa [permutedCarolinePilarEq₂_eq] using h2
  rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
  · rw [cramerLineParam_zero,
      polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 0),
      polySeriesEval_C, polySeriesEval_X, seriesEval_cSeries _ _ _ _ _ ht]
    simp
  · rw [cramerLineParam_mCoord,
      polySeriesEval_add
        (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
          (polyAbsSummableAt_X t 0))
        (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
          (polyAbsSummableAt_X t 1)),
      polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 0),
      polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1),
      polySeriesEval_C, polySeriesEval_C, polySeriesEval_X, polySeriesEval_X,
      seriesEval_cSeries _ _ _ _ _ ht, seriesEval_cSeries _ _ _ _ _ ht]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination he1
  · rw [cramerLineParam_nCoord,
      polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1),
      polySeriesEval_C, polySeriesEval_X, seriesEval_cSeries _ _ _ _ _ ht]
    simp
  · rw [cramerLineParam_lCoord,
      polySeriesEval_add
        (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht).neg)
          (polyAbsSummableAt_X t 0))
        (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
          (polyAbsSummableAt_X t 1)),
      polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht).neg)
        (polyAbsSummableAt_X t 0),
      polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1),
      polySeriesEval_C, polySeriesEval_C, polySeriesEval_X, polySeriesEval_X, seriesEval_neg,
      seriesEval_cSeries _ _ _ _ _ ht, seriesEval_cSeries _ _ _ _ _ ht]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -he2

private lemma isHomogeneous_C_mul_X_main (c : ℂ) (i : Fin 4) :
    (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul (MvPolynomial.isHomogeneous_X ℂ i)

/-- `permutedCarolinePilarEq₁ k t` is homogeneous of degree `1`. -/
theorem isHomogeneous_permutedCarolinePilarEq₁ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    (permutedCarolinePilarEq₁ k t).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X_main _ 0).sub
    (isHomogeneous_C_mul_X_main _ k.mCoord)).add (isHomogeneous_C_mul_X_main _ k.nCoord)

/-- `permutedCarolinePilarEq₂ k t` is homogeneous of degree `1`. -/
theorem isHomogeneous_permutedCarolinePilarEq₂ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    (permutedCarolinePilarEq₂ k t).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X_main _ 0).sub
    (isHomogeneous_C_mul_X_main _ k.nCoord)).add (isHomogeneous_C_mul_X_main _ k.lCoord)

/-- **Unconditional Line Containment on the Ball**: for every `t ∈ Metric.ball 0 (1 / 20)` with
`cEval k 0 k.nCoord 0 k.nCoord t ≠ 0`, the projective line `permutedCarolinePilarLocus k t` lies
inside `cubicSurface t`. -/
theorem permutedCarolinePilarLocus_subset_cubicSurface (k : FermatLineIndex)
    {t : CubicExponent → ℂ} (ht : t ∈ Metric.ball 0 (1 / 20))
    (hc : cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) :
    permutedCarolinePilarLocus k t ⊆ cubicSurface t := by
  have hhom : ∀ i : Fin 2,
      (![permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t] i).IsHomogeneous 1 :=
    fun i ↦ by
      fin_cases i
      · exact isHomogeneous_permutedCarolinePilarEq₁ k t
      · exact isHomogeneous_permutedCarolinePilarEq₂ k t
  have hcomp_zero :
      MvPolynomial.aeval (fun s ↦ polySeriesEval t (cramerLineParam k s)) (cubicFamilyPoly t) =
        0 := by
    rw [← polySeriesEval_cubicSeriesPoly t,
      ← polySeriesEval_aeval t (cramerLineParam k) (polyAbsSummableAt_cramerLineParam k ht)
        cubicSeriesPoly (polyAbsSummableAt_cubicSeriesPoly t),
      aeval_cramerLineParam_cubicSeriesPoly k, polySeriesEval_zero]
  intro p hp
  rw [← p.mk_rep] at hp ⊢
  have hall := (Projectivization.mk_mem_zeroLocus_iff hhom p.rep p.rep_ne_zero).mp hp
  have h1 : MvPolynomial.eval p.rep (permutedCarolinePilarEq₁ k t) = 0 := hall 0
  have h2 : MvPolynomial.eval p.rep (permutedCarolinePilarEq₂ k t) = 0 := hall 1
  rw [mk_mem_cubicSurface_iff]
  have hcomp_eval :
      (MvPolynomial.aeval ![p.rep 0, p.rep k.nCoord]).comp
        (MvPolynomial.aeval (fun s ↦ polySeriesEval t (cramerLineParam k s))) =
      MvPolynomial.aeval (cEval k 0 k.nCoord 0 k.nCoord t • p.rep) := by
    apply MvPolynomial.algHom_ext; intro s
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval]
    exact polySeriesEval_cramerLineParam_eval k ht p.rep h1 h2 s
  have hev0 := congrArg
    (fun φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ ↦ φ (cubicFamilyPoly t)) hcomp_eval
  simp only [AlgHom.comp_apply, hcomp_zero, map_zero, MvPolynomial.aeval_eq_eval] at hev0
  rw [(isHomogeneous_cubicFamilyPoly t).eval_smul] at hev0
  exact (mul_eq_zero.mp hev0.symm).resolve_left (pow_ne_zero 3 hc)

/-- Whenever the key `2 × 2` period determinant `cEval k 0 k.nCoord 0 k.nCoord t` is nonzero, the
two permuted linear forms `permutedCarolinePilarEq₁ k t` and `permutedCarolinePilarEq₂ k t` are
`ℂ`-linearly independent. -/
theorem linearIndependent_permutedCarolinePilarEq {k : FermatLineIndex}
    {t : CubicExponent → ℂ} (hc : cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) :
    LinearIndependent ℂ ![permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t] := by
  rw [Fintype.linearIndependent_iff]; intro c hc_sum
  have hm := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff (Finsupp.single k.mCoord 1)) hc_sum
  have hl := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff (Finsupp.single k.lCoord 1)) hc_sum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    MvPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    permutedCarolinePilarEq₁_eq, permutedCarolinePilarEq₂_eq, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_single_X, k.mCoord_ne_zero.symm, k.mCoord_ne_nCoord.symm,
    k.mCoord_ne_lCoord.symm, k.lCoord_ne_zero.symm, k.mCoord_ne_lCoord, k.nCoord_ne_lCoord,
    and_false, and_true, ↓reduceIte, mul_zero, mul_one, zero_sub, add_zero, sub_zero, zero_add]
    at hm hl
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hm).resolve_right (neg_ne_zero.mpr hc)
  have hc1 : c 1 = 0 := (mul_eq_zero.mp hl).resolve_right hc
  intro i; fin_cases i <;> assumption

private lemma sum_minorKernelVecFst_eq_permutedEq₁ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    (∑ j : Fin 4,
      MvPolynomial.C ((periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord j) *
        MvPolynomial.X j) = permutedCarolinePilarEq₁ k t := by
  rw [permutedCarolinePilarEq₁_eq, ← Fintype.sum_equiv k.perm
    (fun u ↦ MvPolynomial.C ((periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord
      (k.perm u)) * MvPolynomial.X (k.perm u))
    (fun j ↦ MvPolynomial.C ((periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord j) *
      MvPolynomial.X j)
    (fun _ ↦ rfl), Fin.sum_univ_four]
  simp only [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
    FermatLineIndex.perm_three, Matrix.minorKernelVecFst_fst,
    Matrix.minorKernelVecFst_thd _ k.mCoord_ne_zero.symm k.mCoord_ne_nCoord.symm,
    Matrix.minorKernelVecFst_snd _ k.nCoord_ne_zero.symm,
    Matrix.minorKernelVecFst_of_ne _ k.lCoord_ne_zero k.nCoord_ne_lCoord.symm
      k.mCoord_ne_lCoord.symm,
    Matrix.minorTwoByTwo_def, periodEvalMatrix_apply, ← cEval_def, map_zero, zero_mul, add_zero,
    map_neg, neg_mul]
  ring

private lemma sum_minorKernelVecSnd_eq_permutedEq₂ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    (∑ j : Fin 4,
      MvPolynomial.C ((periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord j) *
        MvPolynomial.X j) = permutedCarolinePilarEq₂ k t := by
  rw [permutedCarolinePilarEq₂_eq, ← Fintype.sum_equiv k.perm
    (fun u ↦ MvPolynomial.C ((periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord
      (k.perm u)) * MvPolynomial.X (k.perm u))
    (fun j ↦ MvPolynomial.C ((periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord j) *
      MvPolynomial.X j)
    (fun _ ↦ rfl), Fin.sum_univ_four]
  simp only [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
    FermatLineIndex.perm_three, Matrix.minorKernelVecSnd_eq_neg_minorKernelVecFst, Pi.neg_apply,
    Matrix.minorKernelVecFst_fst,
    Matrix.minorKernelVecFst_of_ne _ k.mCoord_ne_zero k.mCoord_ne_nCoord k.mCoord_ne_lCoord,
    Matrix.minorKernelVecFst_snd _ k.nCoord_ne_zero.symm,
    Matrix.minorKernelVecFst_thd _ k.lCoord_ne_zero.symm k.nCoord_ne_lCoord,
    Matrix.minorTwoByTwo_swap_col (periodEvalMatrix k t) 0 k.nCoord k.nCoord k.lCoord,
    Matrix.minorTwoByTwo_def, periodEvalMatrix_apply, ← cEval_def, neg_zero, map_zero, zero_mul,
    add_zero, neg_neg, map_neg, neg_mul]
  ring

private noncomputable def linePoint (k : FermatLineIndex) (t : CubicExponent → ℂ) (a b : ℂ) :
    Fin 4 → ℂ :=
  fun s ↦ MvPolynomial.eval ![a, b] (polySeriesEval t (cramerLineParam k s))

private lemma linePoint_zero (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (a b : ℂ) :
    linePoint k t a b 0 = cEval k 0 k.nCoord 0 k.nCoord t * a := by
  rw [linePoint, cramerLineParam_zero,
    polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 0),
    polySeriesEval_C, polySeriesEval_X, seriesEval_cSeries _ _ _ _ _ ht]
  simp

private lemma linePoint_mCoord (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (a b : ℂ) :
    linePoint k t a b k.mCoord =
      cEval k 0 k.nCoord k.mCoord k.nCoord t * a + cEval k 0 k.nCoord 0 k.mCoord t * b := by
  rw [linePoint, cramerLineParam_mCoord,
    polySeriesEval_add
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 0))
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1)),
    polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 0),
    polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 1),
    polySeriesEval_C, polySeriesEval_C, polySeriesEval_X, polySeriesEval_X,
    seriesEval_cSeries _ _ _ _ _ ht, seriesEval_cSeries _ _ _ _ _ ht]
  simp

private lemma linePoint_nCoord (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (a b : ℂ) :
    linePoint k t a b k.nCoord = cEval k 0 k.nCoord 0 k.nCoord t * b := by
  rw [linePoint, cramerLineParam_nCoord,
    polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 1),
    polySeriesEval_C, polySeriesEval_X, seriesEval_cSeries _ _ _ _ _ ht]
  simp

private lemma linePoint_lCoord (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) (a b : ℂ) :
    linePoint k t a b k.lCoord =
      -cEval k 0 k.nCoord k.nCoord k.lCoord t * a + cEval k 0 k.nCoord 0 k.lCoord t * b := by
  rw [linePoint, cramerLineParam_lCoord,
    polySeriesEval_add
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht).neg)
        (polyAbsSummableAt_X t 0))
      (polyAbsSummableAt_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
        (polyAbsSummableAt_X t 1)),
    polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht).neg)
      (polyAbsSummableAt_X t 0),
    polySeriesEval_mul (polyAbsSummableAt_C (isAbsSummableAt_cSeries k _ _ _ _ ht))
      (polyAbsSummableAt_X t 1),
    polySeriesEval_C, polySeriesEval_C, polySeriesEval_X, polySeriesEval_X, seriesEval_neg,
    seriesEval_cSeries _ _ _ _ _ ht, seriesEval_cSeries _ _ _ _ _ ht]
  simp

private lemma linePoint_mem_permutedLocus (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) {a b : ℂ} (hv : linePoint k t a b ≠ 0) :
    Projectivization.mk ℂ (linePoint k t a b) hv ∈ permutedCarolinePilarLocus k t := by
  have hhom : ∀ i : Fin 2,
      (![permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t] i).IsHomogeneous 1 :=
    fun i ↦ by
      fin_cases i
      · exact isHomogeneous_permutedCarolinePilarEq₁ k t
      · exact isHomogeneous_permutedCarolinePilarEq₂ k t
  rw [permutedCarolinePilarLocus_eq, Projectivization.mk_mem_zeroLocus_iff hhom, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, permutedCarolinePilarEq₁_eq,
    permutedCarolinePilarEq₂_eq, map_add, map_sub, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, linePoint_zero k ht, linePoint_mCoord k ht, linePoint_nCoord k ht,
    linePoint_lCoord k ht]
  constructor <;> ring

private lemma continuousOn_linePoint_coord (k : FermatLineIndex) (a b : ℂ) (s : Fin 4) :
    ContinuousOn (fun t ↦ linePoint k t a b s) (Metric.ball 0 (1 / 20)) := by
  have hcont (i₁ i₂ j₁ j₂ : Fin 4) :
      ContinuousOn (cEval k i₁ i₂ j₁ j₂) (Metric.ball 0 (1 / 20)) :=
    (analyticOnNhd_cEval k i₁ i₂ j₁ j₂).continuousOn
  rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
  · refine ContinuousOn.congr ((hcont _ _ _ _).mul continuousOn_const) fun t ht ↦
      linePoint_zero k ht a b
  · refine ContinuousOn.congr (((hcont _ _ _ _).mul continuousOn_const).add
      ((hcont _ _ _ _).mul continuousOn_const)) fun t ht ↦ linePoint_mCoord k ht a b
  · refine ContinuousOn.congr ((hcont _ _ _ _).mul continuousOn_const) fun t ht ↦
      linePoint_nCoord k ht a b
  · refine ContinuousOn.congr ((((hcont _ _ _ _).neg).mul continuousOn_const).add
      ((hcont _ _ _ _).mul continuousOn_const)) fun t ht ↦ linePoint_lCoord k ht a b

private lemma continuousOn_eval_permutedEq (k₁ k₂ : FermatLineIndex) (a b : ℂ) :
    ContinuousOn (fun t ↦ MvPolynomial.eval (linePoint k₁ t a b) (permutedCarolinePilarEq₁ k₂ t))
        (Metric.ball 0 (1 / 20)) ∧
      ContinuousOn (fun t ↦ MvPolynomial.eval (linePoint k₁ t a b) (permutedCarolinePilarEq₂ k₂ t))
        (Metric.ball 0 (1 / 20)) := by
  have hc := fun i₁ i₂ j₁ j₂ ↦ (analyticOnNhd_cEval k₂ i₁ i₂ j₁ j₂).continuousOn
  have hp := fun s ↦ continuousOn_linePoint_coord k₁ a b s
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousOn (fun t ↦
        cEval k₂ 0 k₂.nCoord k₂.mCoord k₂.nCoord t * linePoint k₁ t a b 0 -
          cEval k₂ 0 k₂.nCoord 0 k₂.nCoord t * linePoint k₁ t a b k₂.mCoord +
          cEval k₂ 0 k₂.nCoord 0 k₂.mCoord t * linePoint k₁ t a b k₂.nCoord)
        (Metric.ball 0 (1 / 20)) :=
      (((hc _ _ _ _).mul (hp 0)).sub ((hc _ _ _ _).mul (hp k₂.mCoord))).add
        ((hc _ _ _ _).mul (hp k₂.nCoord))
    exact h1.congr fun t _ ↦ by simp [permutedCarolinePilarEq₁_eq]
  · have h2 : ContinuousOn (fun t ↦
        cEval k₂ 0 k₂.nCoord k₂.nCoord k₂.lCoord t * linePoint k₁ t a b 0 -
          cEval k₂ 0 k₂.nCoord 0 k₂.lCoord t * linePoint k₁ t a b k₂.nCoord +
          cEval k₂ 0 k₂.nCoord 0 k₂.nCoord t * linePoint k₁ t a b k₂.lCoord)
        (Metric.ball 0 (1 / 20)) :=
      (((hc _ _ _ _).mul (hp 0)).sub ((hc _ _ _ _).mul (hp k₂.nCoord))).add
        ((hc _ _ _ _).mul (hp k₂.lCoord))
    exact h2.congr fun t _ ↦ by simp [permutedCarolinePilarEq₂_eq]

private lemma eq_of_fermatLine_subset {k₁ k₂ : FermatLineIndex}
    (hsub : fermatLine k₁ ⊆ fermatLine k₂) : k₁ = k₂ := by
  have hk2_mem : ∀ v : Fin 4 → ℂ,
      (v 0 = k₁.ζ₁C * v k₁.mCoord ∧ v k₁.nCoord = k₁.ζ₂C * v k₁.lCoord) →
      v 0 = k₂.ζ₁C * v k₂.mCoord ∧ v k₂.nCoord = k₂.ζ₂C * v k₂.lCoord := fun v hv ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (mk_mem_fermatLine_iff k₂ v hv0).mp (hsub ((mk_mem_fermatLine_iff k₁ v hv0).mpr hv))
  let u : Fin 4 → ℂ := k₁.ζ₁C • Pi.single 0 1 + Pi.single k₁.mCoord 1
  have hu0 : u 0 = k₁.ζ₁C := by simp [u, Pi.single_eq_of_ne k₁.mCoord_ne_zero.symm]
  have hum : u k₁.mCoord = 1 := by simp [u, Pi.single_eq_of_ne k₁.mCoord_ne_zero]
  have hun : u k₁.nCoord = 0 := by
    simp [u, Pi.single_eq_of_ne k₁.nCoord_ne_zero, Pi.single_eq_of_ne k₁.mCoord_ne_nCoord.symm]
  have hul : u k₁.lCoord = 0 := by
    simp [u, Pi.single_eq_of_ne k₁.lCoord_ne_zero, Pi.single_eq_of_ne k₁.mCoord_ne_lCoord.symm]
  have hu_mem := hk2_mem u ⟨by rw [hu0, hum, mul_one], by rw [hun, hul, mul_zero]⟩
  have hm_eq : k₁.mCoord = k₂.mCoord := by
    by_contra hmne
    have h0 : u k₂.mCoord = 0 := by
      simp [u, Pi.single_eq_of_ne k₂.mCoord_ne_zero, Pi.single_eq_of_ne (Ne.symm hmne)]
    rw [hu0, h0, mul_zero] at hu_mem
    exact k₁.ζ₁C_ne_zero hu_mem.1
  have hpart : k₁.partition = k₂.partition :=
    FermatLinePartition.mCoord_injective (by simpa [FermatLineIndex.mCoord_def] using hm_eq)
  have hζ₁ : k₁.ζ₁C = k₂.ζ₁C := by
    have h1' : u k₂.mCoord = 1 := by rw [← hm_eq, hum]
    simpa [hu0, h1'] using hu_mem.1
  let w : Fin 4 → ℂ := k₁.ζ₂C • Pi.single k₁.nCoord 1 + Pi.single k₁.lCoord 1
  have hw0 : w 0 = 0 := by
    simp [w, Pi.single_eq_of_ne k₁.nCoord_ne_zero.symm, Pi.single_eq_of_ne k₁.lCoord_ne_zero.symm]
  have hwm : w k₁.mCoord = 0 := by
    simp [w, Pi.single_eq_of_ne k₁.mCoord_ne_nCoord, Pi.single_eq_of_ne k₁.mCoord_ne_lCoord]
  have hwn : w k₁.nCoord = k₁.ζ₂C := by simp [w, Pi.single_eq_of_ne k₁.nCoord_ne_lCoord]
  have hwl : w k₁.lCoord = 1 := by simp [w, Pi.single_eq_of_ne k₁.nCoord_ne_lCoord.symm]
  have hw_mem := hk2_mem w ⟨by rw [hw0, hwm, mul_zero], by rw [hwn, hwl, mul_one]⟩
  have hζ₂ : k₁.ζ₂C = k₂.ζ₂C := by
    have hn_eq : k₁.nCoord = k₂.nCoord := by simp [FermatLineIndex.nCoord_def, hpart]
    have hl_eq : k₁.lCoord = k₂.lCoord := by simp [FermatLineIndex.lCoord_def, hpart]
    have hwn' : w k₂.nCoord = k₁.ζ₂C := by rw [← hn_eq, hwn]
    have hwl' : w k₂.lCoord = 1 := by rw [← hl_eq, hwl]
    simpa [hwn', hwl'] using hw_mem.2
  exact FermatLineIndex.ext hpart
    (injective_cubeRootNegOne (cyclotomic6ToComplex.injective hζ₁))
    (injective_cubeRootNegOne (cyclotomic6ToComplex.injective hζ₂))

private lemma exists_distinguishing_open (k₁ k₂ : FermatLineIndex) (hne : k₁ ≠ k₂) :
    ∃ W : Set (CubicExponent → ℂ),
      0 ∈ W ∧ IsOpen W ∧ W ⊆ Metric.ball 0 (1 / 20) ∧
        ∀ t ∈ W, cEval k₁ 0 k₁.nCoord 0 k₁.nCoord t ≠ 0 →
          permutedCarolinePilarLocus k₁ t ≠ permutedCarolinePilarLocus k₂ t := by
  have hmem0 : (0 : CubicExponent → ℂ) ∈ Metric.ball 0 (1 / 20) :=
    Metric.mem_ball_self (by norm_num)
  have hex_ab : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      (MvPolynomial.eval (linePoint k₁ 0 a b) (permutedCarolinePilarEq₁ k₂ 0) ≠ 0 ∨
        MvPolynomial.eval (linePoint k₁ 0 a b) (permutedCarolinePilarEq₂ k₂ 0) ≠ 0) := by
    by_contra hall; push Not at hall
    apply hne
    apply eq_of_fermatLine_subset
    rw [← permutedCarolinePilarLocus_zero_eq_fermatLine,
      ← permutedCarolinePilarLocus_zero_eq_fermatLine]
    have hhom₁ : ∀ i : Fin 2,
        (![permutedCarolinePilarEq₁ k₁ 0, permutedCarolinePilarEq₂ k₁ 0] i).IsHomogeneous 1 :=
      fun i ↦ by
        fin_cases i
        · exact isHomogeneous_permutedCarolinePilarEq₁ k₁ 0
        · exact isHomogeneous_permutedCarolinePilarEq₂ k₁ 0
    have hhom₂ : ∀ i : Fin 2,
        (![permutedCarolinePilarEq₁ k₂ 0, permutedCarolinePilarEq₂ k₂ 0] i).IsHomogeneous 1 :=
      fun i ↦ by
        fin_cases i
        · exact isHomogeneous_permutedCarolinePilarEq₁ k₂ 0
        · exact isHomogeneous_permutedCarolinePilarEq₂ k₂ 0
    intro p hp
    rw [← p.mk_rep] at hp ⊢
    have hmem1 := (Projectivization.mk_mem_zeroLocus_iff hhom₁ p.rep p.rep_ne_zero).mp hp
    have h1 : MvPolynomial.eval p.rep (permutedCarolinePilarEq₁ k₁ 0) = 0 := hmem1 0
    have h2 : MvPolynomial.eval p.rep (permutedCarolinePilarEq₂ k₁ 0) = 0 := hmem1 1
    have hlp : linePoint k₁ 0 (p.rep 0) (p.rep k₁.nCoord) =
        cEval k₁ 0 k₁.nCoord 0 k₁.nCoord 0 • p.rep :=
      funext fun s ↦ polySeriesEval_cramerLineParam_eval k₁ hmem0 p.rep h1 h2 s
    have hab : p.rep 0 ≠ 0 ∨ p.rep k₁.nCoord ≠ 0 := by
      by_contra h0; push Not at h0
      have hlp0 : linePoint k₁ 0 (p.rep 0) (p.rep k₁.nCoord) = 0 := by
        ext s; rcases fin4_coords_cases k₁ s with rfl | rfl | rfl | rfl
        · simp [linePoint_zero k₁ hmem0, h0.1]
        · simp [linePoint_mCoord k₁ hmem0, h0.1, h0.2]
        · simp [linePoint_nCoord k₁ hmem0, h0.2]
        · simp [linePoint_lCoord k₁ hmem0, h0.1, h0.2]
      rw [hlp0] at hlp
      exact p.rep_ne_zero ((smul_eq_zero.mp hlp.symm).resolve_left (cEval_zero_key_ne_zero k₁))
    obtain ⟨heq1, heq2⟩ := hall (p.rep 0) (p.rep k₁.nCoord) hab
    rw [hlp, (isHomogeneous_permutedCarolinePilarEq₁ k₂ 0).eval_smul, pow_one] at heq1
    rw [hlp, (isHomogeneous_permutedCarolinePilarEq₂ k₂ 0).eval_smul, pow_one] at heq2
    rw [permutedCarolinePilarLocus_eq, Projectivization.mk_mem_zeroLocus_iff hhom₂,
      Fin.forall_fin_two]
    exact ⟨(mul_eq_zero.mp heq1).resolve_left (cEval_zero_key_ne_zero k₁),
      (mul_eq_zero.mp heq2).resolve_left (cEval_zero_key_ne_zero k₁)⟩
  obtain ⟨a, b, hab, hev_ne⟩ := hex_ab
  let f₁ : (CubicExponent → ℂ) → ℂ :=
    fun t ↦ MvPolynomial.eval (linePoint k₁ t a b) (permutedCarolinePilarEq₁ k₂ t)
  let f₂ : (CubicExponent → ℂ) → ℂ :=
    fun t ↦ MvPolynomial.eval (linePoint k₁ t a b) (permutedCarolinePilarEq₂ k₂ t)
  have hf_cont := continuousOn_eval_permutedEq k₁ k₂ a b
  let W : Set (CubicExponent → ℂ) :=
    Metric.ball 0 (1 / 20) ∩ (f₁ ⁻¹' ({0}ᶜ) ∪ f₂ ⁻¹' ({0}ᶜ))
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; intro t ht
    refine Filter.inter_mem (Metric.isOpen_ball.mem_nhds ht.1) ?_
    rcases ht.2 with h1 | h2
    · exact Filter.mem_of_superset
        ((hf_cont.1.continuousAt (Metric.isOpen_ball.mem_nhds ht.1)).preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds h1)) Set.subset_union_left
    · exact Filter.mem_of_superset
        ((hf_cont.2.continuousAt (Metric.isOpen_ball.mem_nhds ht.1)).preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds h2)) Set.subset_union_right
  refine ⟨W, ⟨hmem0, hev_ne⟩, hW_open, Set.inter_subset_left, fun t ht hc1 heq ↦ ?_⟩
  have hlp_ne : linePoint k₁ t a b ≠ 0 := fun h0 ↦
    hab.elim
      (fun ha ↦ mul_ne_zero hc1 ha (by simpa [linePoint_zero k₁ ht.1] using congrFun h0 0))
      (fun hb ↦ mul_ne_zero hc1 hb
        (by simpa [linePoint_nCoord k₁ ht.1] using congrFun h0 k₁.nCoord))
  have hmem₂ :
      Projectivization.mk ℂ (linePoint k₁ t a b) hlp_ne ∈ permutedCarolinePilarLocus k₂ t :=
    heq ▸ linePoint_mem_permutedLocus k₁ ht.1 hlp_ne
  have hhom₂ : ∀ i : Fin 2,
      (![permutedCarolinePilarEq₁ k₂ t, permutedCarolinePilarEq₂ k₂ t] i).IsHomogeneous 1 :=
    fun i ↦ by
      fin_cases i
      · exact isHomogeneous_permutedCarolinePilarEq₁ k₂ t
      · exact isHomogeneous_permutedCarolinePilarEq₂ k₂ t
  have hall₂ := (Projectivization.mk_mem_zeroLocus_iff hhom₂ _ hlp_ne).mp hmem₂
  exact ht.2.elim (fun h ↦ h (hall₂ 0)) (fun h ↦ h (hall₂ 1))

/-- Existence of an open neighborhood `U` of `t = 0` inside
`Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus` on which all `27` key `2 × 2` period determinants
`cEval k 0 k.nCoord 0 k.nCoord t` are nonvanishing and all `27` projective lines
`permutedCarolinePilarLocus k t` are pairwise distinct. -/
theorem exists_open_nhd_main :
    ∃ U : Set (CubicExponent → ℂ),
      0 ∈ U ∧ IsOpen U ∧ U ⊆ Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus ∧
        (∀ k : FermatLineIndex, ∀ t ∈ U, cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) ∧
        ∀ t ∈ U, Function.Injective (fun k : FermatLineIndex ↦ permutedCarolinePilarLocus k t) := by
  let Wc (k : FermatLineIndex) : Set (CubicExponent → ℂ) :=
    Metric.ball 0 (1 / 20) ∩ (cEval k 0 k.nCoord 0 k.nCoord) ⁻¹' ({0}ᶜ)
  have hWc_open (k : FermatLineIndex) : IsOpen (Wc k) := by
    rw [isOpen_iff_mem_nhds]; intro t ht
    have hcont : ContinuousAt (cEval k 0 k.nCoord 0 k.nCoord) t :=
      (analyticOnNhd_cEval k 0 k.nCoord 0 k.nCoord).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds ht.1)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds ht.1)
      (hcont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds ht.2))
  let Wp (p : { p : FermatLineIndex × FermatLineIndex // p.1 ≠ p.2 }) : Set (CubicExponent → ℂ) :=
    (exists_distinguishing_open p.1.1 p.1.2 p.2).choose
  have hWp (p : { p : FermatLineIndex × FermatLineIndex // p.1 ≠ p.2 }) :=
    (exists_distinguishing_open p.1.1 p.1.2 p.2).choose_spec
  let U : Set (CubicExponent → ℂ) :=
    (Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus) ∩ (⋂ k : FermatLineIndex, Wc k) ∩ (⋂ p, Wp p)
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨Metric.mem_ball_self (by norm_num), zero_mem_cubicSmoothLocus⟩, ?_⟩, ?_⟩
    · exact Set.mem_iInter.mpr fun k ↦
        ⟨Metric.mem_ball_self (by norm_num), cEval_zero_key_ne_zero k⟩
    · exact Set.mem_iInter.mpr fun p ↦ (hWp p).1
  · exact ((Metric.isOpen_ball.inter isOpen_cubicSmoothLocus).inter
      (isOpen_iInter_of_finite hWc_open)).inter (isOpen_iInter_of_finite fun p ↦ (hWp p).2.1)
  · exact Set.inter_subset_left.trans Set.inter_subset_left
  · intro k t ht; exact (Set.mem_iInter.mp ht.1.2 k).2
  · intro t ht k₁ k₂ heq; by_contra hne
    exact (hWp ⟨(k₁, k₂), hne⟩).2.2.2 t (Set.mem_iInter.mp ht.2 ⟨(k₁, k₂), hne⟩)
      (Set.mem_iInter.mp ht.1.2 k₁).2 heq

/-- **Unconditional Complex-Analytic Main Theorem**: on any open neighborhood
`U ⊆ Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus` where all `27` key determinants
`cEval k 0 k.nCoord 0 k.nCoord t` are nonvanishing (such a `U` containing `0` with pairwise
distinct lines is furnished by `exists_open_nhd_main`), for every `t ∈ U` and every one of the
`27` indices `k : FermatLineIndex`:
1. `periodEvalMatrix k t` and `griffithsPeriodMatrix k t` have rank `2`;
2. `permutedCarolinePilarEq₁ k t` and `permutedCarolinePilarEq₂ k t` are `ℂ`-linearly independent
   (agreeing literally with the unpermuted system when `k.partition = .oneTwoThree`) and cut out
   a projective line `permutedCarolinePilarLocus k t ⊆ cubicSurface t`;
3. `permutedCarolinePilarLocus k 0 = fermatLine k` for all `27` lines, which are pairwise distinct.
-/
theorem theorem_main_analytic {U : Set (CubicExponent → ℂ)}
    (hU_sub : U ⊆ Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus)
    (hc_ne : ∀ k : FermatLineIndex, ∀ t ∈ U, cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) :
    (∀ t ∈ U, ∀ k : FermatLineIndex,
      Matrix.rank (periodEvalMatrix k t) = 2 ∧
      Matrix.rank (griffithsPeriodMatrix k t) = 2 ∧
      LinearIndependent ℂ ![permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t] ∧
      (k.partition = .oneTwoThree →
        permutedCarolinePilarEq₁ k t = carolinePilarLiteralEq₁ k t ∧
        permutedCarolinePilarEq₂ k t = carolinePilarLiteralEq₂ k t) ∧
      permutedCarolinePilarLocus k t ⊆ cubicSurface t) ∧
    (Function.Injective (fun k : FermatLineIndex ↦ permutedCarolinePilarLocus k 0) ∧
      ∀ k : FermatLineIndex, permutedCarolinePilarLocus k 0 = fermatLine k) := by
  refine ⟨fun t ht k ↦ ?_, fun k₁ k₂ heq ↦ ?_, permutedCarolinePilarLocus_zero_eq_fermatLine⟩
  · have hr := rank_periodEvalMatrix_of_mem_ball k (hU_sub ht).1 (hc_ne k t ht)
    refine ⟨hr, ?_, linearIndependent_permutedCarolinePilarEq (hc_ne k t ht), fun hk ↦ ?_,
      permutedCarolinePilarLocus_subset_cubicSurface k (hU_sub ht).1 (hc_ne k t ht)⟩
    · rw [griffithsPeriodMatrix_def, rank_smul_of_ne_zero griffithsPeriodScale_ne_zero, hr]
    · have hm : k.mCoord = 1 := by simp [FermatLineIndex.mCoord_def, hk]
      have hn : k.nCoord = 2 := by simp [FermatLineIndex.nCoord_def, hk]
      have hl : k.lCoord = 3 := by simp [FermatLineIndex.lCoord_def, hk]
      simp [permutedCarolinePilarEq₁_eq, permutedCarolinePilarEq₂_eq,
        carolinePilarLiteralEq₁_eq, carolinePilarLiteralEq₂_eq, hm, hn, hl]
  · dsimp only at heq
    rw [permutedCarolinePilarLocus_zero_eq_fermatLine,
      permutedCarolinePilarLocus_zero_eq_fermatLine] at heq
    exact injective_fermatLine heq

/-- The concrete convergent Griffiths period functional on `MvPolynomial.homogeneousSubmodule
(Fin 4) ℂ 2` attached to `k : FermatLineIndex` and `t : CubicExponent → ℂ`, sending each quadratic
monomial `X i * X j` to `-(2 π i / 6) * pEval k i j t`. -/
noncomputable def periodEvalFunctional (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ where
  toFun P :=
    -(2 * Real.pi * Complex.I / 6) *
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i ≤ ·),
        P.1.coeff (Finsupp.single i 1 + Finsupp.single j 1) * pEval k i j t
  map_add' P Q := by
    simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c P := by
    simp only [SetLike.val_smul, MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma single_add_single_eq_iff (a b i j : Fin 4) (hij : i ≤ j) :
    Finsupp.single a (1 : ℕ) + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      i = min a b ∧ j = max a b := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · have hsum : ∀ x : Fin 4,
        (if a = x then 1 else 0) + (if b = x then 1 else 0) =
          (if i = x then 1 else 0) + (if j = x then 1 else 0) := fun x ↦ by
      simpa [Finsupp.add_apply, Finsupp.single_apply] using DFunLike.congr_fun h x
    have h1 := hsum a; have h2 := hsum b; have h3 := hsum i; have h4 := hsum j
    by_cases hab : a = b
    · subst hab
      have hia : i = a := by by_contra hne; simp at h3; split_ifs at h3 <;> omega
      have hja : j = a := by by_contra hne; simp at h4; split_ifs at h4 <;> omega
      simp [hia, hja]
    · have ha : a = i ∨ a = j := by
        by_contra hne; push Not at hne
        simp [hne.1.symm, hne.2.symm] at h1
      have hb : b = i ∨ b = j := by
        by_contra hne; push Not at hne
        simp [hne.1.symm, hne.2.symm] at h2
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨(min_eq_left hij).symm, (max_eq_right hij).symm⟩
      · exact ⟨(min_eq_right hij).symm, (max_eq_left hij).symm⟩
      · exact absurd rfl hab
  · subst hi hj
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba, add_comm]

/-- Evaluating `periodEvalFunctional k t` on `X a * X b` recovers the `(a, b)` entry of
`griffithsPeriodMatrix k t`. -/
@[simp, grind =]
theorem periodEvalFunctional_X_mul_X (k : FermatLineIndex) (t : CubicExponent → ℂ) (a b : Fin 4) :
    periodEvalFunctional k t ⟨MvPolynomial.X a * MvPolynomial.X b,
      (MvPolynomial.isHomogeneous_X ℂ a).mul (MvPolynomial.isHomogeneous_X ℂ b)⟩ =
      -(2 * Real.pi * Complex.I / 6) * pEval k a b t := by
  have hX : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  change -(2 * Real.pi * Complex.I / 6) * _ = _
  congr 1
  simp_rw [hX, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (min a b)]
  · rw [Finset.sum_eq_single (max a b)]
    · have hle : min a b ≤ max a b := min_le_max
      have heq : Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
          Finsupp.single (min a b) 1 + Finsupp.single (max a b) 1 :=
        (single_add_single_eq_iff a b (min a b) (max a b) hle).mpr ⟨rfl, rfl⟩
      rw [ite_eq_left heq, one_mul]
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab]
      · rw [min_eq_right hba, max_eq_left hba, pEval_symm]
    · intro j hj hne
      have hle : min a b ≤ j := (Finset.mem_filter.mp hj).2
      have hnot : ¬ (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
          Finsupp.single (min a b) 1 + Finsupp.single j 1) := fun h ↦
        hne ((single_add_single_eq_iff a b (min a b) j hle).mp h).2
      rw [ite_eq_right hnot, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_le_max⟩) hnot
  · intro i _ hne
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : i ≤ j := (Finset.mem_filter.mp hj).2
    have hnot : ¬ (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
        Finsupp.single i 1 + Finsupp.single j 1) := fun h ↦
      hne ((single_add_single_eq_iff a b i j hle).mp h).1
    rw [ite_eq_right hnot, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The quadratic Gram matrix of `periodEvalFunctional k t` is `griffithsPeriodMatrix k t`. -/
@[simp, grind =]
theorem periodGramMatrix_periodEvalFunctional (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    periodGramMatrix (periodEvalFunctional k t) = griffithsPeriodMatrix k t := by
  ext i j
  simp [periodGramMatrix_apply, griffithsPeriodMatrix_def, periodEvalFunctional_X_mul_X]

private lemma polyAbsSummableAt_pderiv (t : CubicExponent → ℂ) (s : Fin 4)
    {P : MvPolynomial (Fin 4) SeriesRing} (hP : PolyAbsSummableAt t P) :
    PolyAbsSummableAt t (MvPolynomial.pderiv s P) := by
  classical
  have hnat (n : ℕ) : IsAbsSummableAt t (n : SeriesRing) := by
    rw [← map_natCast MvPowerSeries.C n]; exact isAbsSummableAt_C t n
  rw [P.as_sum, map_sum]
  simp_rw [MvPolynomial.pderiv_monomial]
  exact polyAbsSummableAt_sum P.support fun m _ ↦
    polyAbsSummableAt_monomial _ ((hP m).mul (hnat (m s)))

/-- On `Metric.ball 0 (1 / 20)`, the concrete period functional `periodEvalFunctional k t`
vanishes unconditionally on `jacobianPieceTwo (cubicFamilyPoly t) ...` (Griffiths–Dwork
integration-by-parts). -/
theorem jacobianPieceTwo_le_ker_periodEvalFunctional (k : FermatLineIndex)
    {t : CubicExponent → ℂ} (ht : t ∈ Metric.ball 0 (1 / 20)) :
    jacobianPieceTwo (cubicFamilyPoly t) (isHomogeneous_cubicFamilyPoly t) ≤
      LinearMap.ker (periodEvalFunctional k t) := by
  rw [jacobianPieceTwo_def, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  let c : ℂ := -(2 * Real.pi * Complex.I / 6)
  have hc : c ≠ 0 := griffithsPeriodScale_ne_zero
  let Λ₀ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ :=
    c⁻¹ • periodEvalFunctional k t
  have hΛ₀ : ∀ i j : Fin 4,
      Λ₀ ⟨MvPolynomial.X i * MvPolynomial.X j,
        (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)⟩ =
        pEval k i j t := fun i j ↦ by
    simp only [Λ₀, LinearMap.smul_apply, smul_eq_mul, periodEvalFunctional_X_mul_X, c]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hhom_cs : cubicSeriesPoly.IsHomogeneous 3 := by
    rw [cubicSeriesPoly_def]; exact isHomogeneous_cubicFamilyPoly _
  have hhom_pd : (MvPolynomial.pderiv s cubicSeriesPoly).IsHomogeneous 2 := hhom_cs.pderiv
  have hps : PolyAbsSummableAt t (MvPolynomial.pderiv s cubicSeriesPoly) :=
    polyAbsSummableAt_pderiv t s (polyAbsSummableAt_cubicSeriesPoly t)
  have hev := seriesEval_periodFunctional_of_isHomogeneous_two k ht Λ₀ hΛ₀ hhom_pd hps
  rw [periodFunctional_pderiv_cubicSeries k s, seriesEval_zero] at hev
  have hsub : (⟨polySeriesEval t (MvPolynomial.pderiv s cubicSeriesPoly),
      polySeriesEval_isHomogeneous t _ hhom_pd⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) =
      ⟨MvPolynomial.pderiv s (cubicFamilyPoly t), (isHomogeneous_cubicFamilyPoly t).pderiv⟩ := by
    apply Subtype.ext
    dsimp only
    rw [polySeriesEval_pderiv t s cubicSeriesPoly (polyAbsSummableAt_cubicSeriesPoly t),
      polySeriesEval_cubicSeriesPoly t]
  rw [hsub] at hev
  change periodEvalFunctional k t _ = 0
  have hinv : c⁻¹ * periodEvalFunctional k t
      ⟨MvPolynomial.pderiv s (cubicFamilyPoly t), (isHomogeneous_cubicFamilyPoly t).pderiv⟩ = 0 :=
    hev.symm
  exact (mul_eq_zero.mp hinv).resolve_left (inv_ne_zero hc)

/-- On `Metric.ball 0 (1 / 20)` wherever `cEval k 0 k.nCoord 0 k.nCoord t ≠ 0`, the concrete
period functional `periodEvalFunctional k t` vanishes unconditionally on the full
Griffiths–Jacobian line-period kernel
`linePeriodKernel (cubicFamilyPoly t) ... (permutedCarolinePilarLocus k t)`. -/
theorem linePeriodKernel_le_ker_periodEvalFunctional (k : FermatLineIndex)
    {t : CubicExponent → ℂ} (ht_ball : t ∈ Metric.ball 0 (1 / 20))
    (hc : cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) :
    linePeriodKernel (cubicFamilyPoly t) (isHomogeneous_cubicFamilyPoly t)
      (permutedCarolinePilarLocus k t) ≤ LinearMap.ker (periodEvalFunctional k t) := by
  rw [linePeriodKernel_def, sup_le_iff]
  refine ⟨jacobianPieceTwo_le_ker_periodEvalFunctional k ht_ball, fun P hP ↦ ?_⟩
  have hf₁ := isHomogeneous_permutedCarolinePilarEq₁ k t
  have hf₂ := isHomogeneous_permutedCarolinePilarEq₂ k t
  have hfli := linearIndependent_permutedCarolinePilarEq hc
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hPeq⟩ :=
    (mem_lineVanishingPieceTwo_iff_exists_linear_split hf₁ hf₂ hfli P).mp hP
  have hrank_A : Matrix.rank (periodEvalMatrix k t) = 2 :=
    rank_periodEvalMatrix_of_mem_ball k ht_ball hc
  have hker_eq : LinearMap.ker (periodGramMatrix (periodEvalFunctional k t)).mulVecLin =
      LinearMap.ker (periodEvalMatrix k t).mulVecLin := by
    rw [periodGramMatrix_periodEvalFunctional, griffithsPeriodMatrix_def,
      ker_mulVecLin_smul_of_ne_zero griffithsPeriodScale_ne_zero]
  have hcv₁ : MvPolynomial.coeffVec (permutedCarolinePilarEq₁ k t) =
      (periodEvalMatrix k t).minorKernelVecFst 0 k.nCoord k.mCoord := by
    rw [← sum_minorKernelVecFst_eq_permutedEq₁, MvPolynomial.coeffVec_linearForm]
  have hcv₂ : MvPolynomial.coeffVec (permutedCarolinePilarEq₂ k t) =
      (periodEvalMatrix k t).minorKernelVecSnd 0 k.nCoord k.lCoord := by
    rw [← sum_minorKernelVecSnd_eq_permutedEq₂, MvPolynomial.coeffVec_linearForm]
  have hker_span : LinearMap.ker (periodGramMatrix (periodEvalFunctional k t)).mulVecLin =
      Submodule.span ℂ {MvPolynomial.coeffVec (permutedCarolinePilarEq₁ k t),
        MvPolynomial.coeffVec (permutedCarolinePilarEq₂ k t)} := by
    rw [hker_eq, hcv₁, hcv₂]
    exact (Matrix.span_minorKernelVec_eq_ker_mulVecLin (nodup_index_coords k) hrank_A hc).symm
  have hvan_of_mem {f : MvPolynomial (Fin 4) ℂ} (hf : f.IsHomogeneous 1)
      (hker : MvPolynomial.coeffVec f ∈
        LinearMap.ker (periodGramMatrix (periodEvalFunctional k t)).mulVecLin)
      {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q.IsHomogeneous 1) :
      periodEvalFunctional k t ⟨f * Q, hf.mul hQ⟩ = 0 := by
    have hsoc := (MvPolynomial.mem_ker_mulVecLin_quadraticGramMatrix_iff (periodEvalFunctional k t)
      (MvPolynomial.coeffVec f)).mp hker
    rw [MvPolynomial.linearForm_coeffVec hf] at hsoc
    have h0 := (MvPolynomial.mem_gradedSocleIdeal_iff_of_homogeneous (periodEvalFunctional k t)
      (by decide : 1 ≤ 2) hf).mp hsoc Q hQ
    have heq : (⟨f * Q, hf.mul hQ⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) =
        ⟨Q * f, hQ.mul hf⟩ := Subtype.ext (mul_comm f Q)
    rw [heq]; exact h0
  have hPsub : P = ⟨permutedCarolinePilarEq₁ k t * Q₁, hf₁.mul hQ₁⟩ +
      ⟨permutedCarolinePilarEq₂ k t * Q₂, hf₂.mul hQ₂⟩ := Subtype.ext hPeq
  change periodEvalFunctional k t P = 0
  rw [hPsub, map_add,
    hvan_of_mem hf₁ (hker_span ▸ Submodule.subset_span (by simp)) hQ₁,
    hvan_of_mem hf₂ (hker_span ▸ Submodule.subset_span (by simp)) hQ₂, add_zero]

/-- **Unconditional Socle-2 Reconstruction Compatibility**: for every `t ∈ Metric.ball 0 (1 / 20)`
with `t ∈ cubicSmoothLocus` and `cEval k 0 k.nCoord 0 k.nCoord t ≠ 0`, the concrete convergent
period functional `periodEvalFunctional k t` is nonzero, has Gram matrix `griffithsPeriodMatrix k t`
of rank `2`, vanishes unconditionally on `linePeriodKernel (cubicFamilyPoly t) ...
(permutedCarolinePilarLocus k t)`, is a nonzero scalar multiple of `canonicalLinePeriodFunctional`,
recovers the line equations as `LinearMap.ker (griffithsPeriodMatrix k t).mulVecLin`, and
unconditionally satisfies `Ideal.span {permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t,
g₁, g₂} = periodSocleIdeal (periodEvalFunctional k t)` for the quadric splitting
`cubicFamilyPoly t = permutedCarolinePilarEq₁ k t * g₁ + permutedCarolinePilarEq₂ k t * g₂`. -/
theorem socle_reconstruction_of_periodEvalMatrix (k : FermatLineIndex) {t : CubicExponent → ℂ}
    (ht_ball : t ∈ Metric.ball 0 (1 / 20)) (ht_smooth : t ∈ cubicSmoothLocus)
    (hc : cEval k 0 k.nCoord 0 k.nCoord t ≠ 0) :
    let Λ := periodEvalFunctional k t
    let hf₁ := isHomogeneous_permutedCarolinePilarEq₁ k t
    let hf₂ := isHomogeneous_permutedCarolinePilarEq₂ k t
    let hfli := linearIndependent_permutedCarolinePilarEq hc
    let hsub := permutedCarolinePilarLocus_subset_cubicSurface k ht_ball hc
    periodGramMatrix Λ = griffithsPeriodMatrix k t ∧
      Λ ≠ 0 ∧
      linePeriodKernel (cubicFamilyPoly t) (isHomogeneous_cubicFamilyPoly t)
        (permutedCarolinePilarLocus k t) ≤ LinearMap.ker Λ ∧
      (∃ c : ℂ, c ≠ 0 ∧ Λ = c • canonicalLinePeriodFunctional ht_smooth hf₁ hf₂ hfli hsub) ∧
      Matrix.rank (griffithsPeriodMatrix k t) = 2 ∧
      LinearMap.ker (griffithsPeriodMatrix k t).mulVecLin =
        Submodule.span ℂ {MvPolynomial.coeffVec (permutedCarolinePilarEq₁ k t),
          MvPolynomial.coeffVec (permutedCarolinePilarEq₂ k t)} ∧
      ∃ g₁ g₂ : MvPolynomial (Fin 4) ℂ,
        g₁.IsHomogeneous 2 ∧ g₂.IsHomogeneous 2 ∧
        cubicFamilyPoly t =
          permutedCarolinePilarEq₁ k t * g₁ + permutedCarolinePilarEq₂ k t * g₂ ∧
        Ideal.span {permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t, g₁, g₂} =
          periodSocleIdeal Λ := by
  intro Λ hf₁ hf₂ hfli hsub
  have hgram : periodGramMatrix Λ = griffithsPeriodMatrix k t :=
    periodGramMatrix_periodEvalFunctional k t
  have hrank_A : Matrix.rank (periodEvalMatrix k t) = 2 :=
    rank_periodEvalMatrix_of_mem_ball k ht_ball hc
  have hrank_G : Matrix.rank (griffithsPeriodMatrix k t) = 2 := by
    rw [griffithsPeriodMatrix_def, rank_smul_of_ne_zero griffithsPeriodScale_ne_zero, hrank_A]
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by
    have hM0 : griffithsPeriodMatrix k t = 0 := by rw [← hgram]; ext i j; simp [h0]
    rw [hM0, Matrix.rank_zero] at hrank_G; omega
  have hker_le : linePeriodKernel (cubicFamilyPoly t) (isHomogeneous_cubicFamilyPoly t)
      (permutedCarolinePilarLocus k t) ≤ LinearMap.ker Λ :=
    linePeriodKernel_le_ker_periodEvalFunctional k ht_ball hc
  have hprop := proposition_18102022 ht_smooth hf₁ hf₂ hfli hsub
  obtain ⟨g₁, g₂, hg₁, hg₂, hsplit, hideal₀⟩ := hprop.2.2.2.1
  obtain ⟨hsmul, hideal_eq, _, hker_span⟩ := hprop.2.2.2.2 Λ hΛ_ne hker_le
  exact ⟨hgram, hΛ_ne, hker_le, hsmul, hrank_G, hgram ▸ hker_span,
    ⟨g₁, g₂, hg₁, hg₂, hsplit, hideal₀.trans hideal_eq.symm⟩⟩

end AnalyticMainTheorem

end Papers.arxiv_2210_13947
