module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01301.UnilateralOrbits
public import Papers.arxiv_2203_01301.ModelSpaceToeplitz
public import Papers.arxiv_2203_01301.MatrixCoronaFrame
public import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezGeometry
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Subsection 2.2: Minimum Cardinality of Unilateral Orbits (`UnilateralFrameNumber`)

Formalization of Subsection 2.2 (lines 696–925 of `main.tex`) of
*Frames of iterations and vector-valued model spaces* by Carlos Cabrelli, Ursula Molter, and
Daniel Suárez (`arXiv:2203.01301v3`):
1. Similarity invariance of unilateral and bilateral frame numbers (`*_conj*`) and the model-space
   characterization `hasUnilateralOrbitFrameOfCard_iff_exists_compressedVecShift_conj`.
2. Example 2.11 (`exx3`, rank-1 operators `rankOneCLM`) across all three regimes of
   `⟪g, f⟫_ℂ`.
3. Gelfand evaluation on $\mathcal{M}(H^\infty)$, Equation `(2.8)` (`maxcoro`), and Remark 2.12
   (`unilateralFrameNumberNat_vecCompressedShift_eq_of_tendsto_zero`, `*_zero`, `*_finHardyShift`).
4. Conjecture 2.13 (`unifn`, `framechu`): `matrixKerDim_conjTranspose`, the unconditional lower
   bound `sSup_matrixKerDim_le_unilateralFrameNumberNat`, and reduction to inner matrices
   (`char_pos_block_extension`).
5. Example 2.14 (`unilateralFrameNumberConjectureFor_of_isInterpolatingBlaschkeElement_det`):
   Conjecture 2.13 when $\det \Theta$ is an interpolating Blaschke product.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Topology Matrix
open scoped ENNReal ComplexConjugate Matrix

/-! ### Section 1: Frame Numbers, Similarity Invariance & Model-Space Characterization -/

/-- Conjugation of unilateral orbits: $T$ admits a frame of $k$ unilateral orbits iff
$V^{-1} T V$ does (lines 701–715 of `arXiv:2203.01301v3`). -/
theorem hasUnilateralOrbitFrameOfCard_conj_iff
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) (k : ℕ) :
    HasUnilateralOrbitFrameOfCard
        (V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap) k ↔
      HasUnilateralOrbitFrameOfCard T k := by
  rw [hasUnilateralOrbitFrameOfCard_iff, hasUnilateralOrbitFrameOfCard_iff]
  refine ⟨fun ⟨f₀, A, B, hf₀⟩ ↦ ⟨fun j ↦ V (f₀ j), ?_⟩,
    fun ⟨f, A, B, hf⟩ ↦ ⟨fun j ↦ V.symm (f j), ?_⟩⟩
  · rw [unilateralOrbit_isHilbertFrame_conj_iff V T (fun j ↦ V (f₀ j))]
    have hsymm : (fun j : Fin k ↦ V.symm (V (f₀ j))) = f₀ := funext fun j ↦ V.symm_apply_apply _
    rw [hsymm]; exact ⟨A, B, hf₀⟩
  · exact (unilateralOrbit_isHilbertFrame_conj_iff V T f).mp ⟨A, B, hf⟩

/-- Similarity invariance of $\vartheta_+(T)$ (lines 704–715 of `arXiv:2203.01301v3`). -/
theorem unilateralFrameNumberNat_conj
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) :
    unilateralFrameNumberNat (V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap) =
      unilateralFrameNumberNat T := by
  rw [unilateralFrameNumberNat_def, unilateralFrameNumberNat_def]
  congr 1; ext k; exact hasUnilateralOrbitFrameOfCard_conj_iff V T k

private lemma conj_continuousLinearEquiv_pow_apply'
    {H₀ H : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) (n : ℕ) (x : H₀) :
    ((V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap) ^ n) x =
      V.symm ((T ^ n) (V x)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      V.apply_symm_apply, pow_succ', mul_apply_eq_comp]

private lemma clmZPow_conj_apply
    {H₀ H : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : H₀ ≃L[ℂ] H) (T : H ≃L[ℂ] H) (n : ℤ) (x : H₀) :
    clmZPow ((V.trans T).trans V.symm) n x = V.symm (clmZPow T n (V x)) := by
  cases n with
  | ofNat m =>
    rw [clmZPow_ofNat, clmZPow_ofNat]
    exact conj_continuousLinearEquiv_pow_apply' V (T : H →L[ℂ] H) m x
  | negSucc m =>
    rw [clmZPow_negSucc, clmZPow_negSucc]
    exact conj_continuousLinearEquiv_pow_apply' V (T.symm : H →L[ℂ] H) (m + 1) x

/-- Similarity invariance of bilateral orbit frames (lines 708–709 of `arXiv:2203.01301v3`). -/
theorem bilateralOrbit_isHilbertFrame_conj_iff
    {H₀ H J : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H ≃L[ℂ] H) (f : J → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (bilateralOrbit T f) A B) ↔
      (∃ A B : ℝ, IsHilbertFrame ℂ
        (bilateralOrbit ((V.trans T).trans V.symm) (fun j ↦ V.symm (f j))) A B) := by
  rw [isHilbertFrame_iff_synthesis_surjective, isHilbertFrame_iff_synthesis_surjective]
  have horbit :
      bilateralOrbit ((V.trans T).trans V.symm) (fun j ↦ V.symm (f j)) =
        fun p : ℤ × J ↦ V.symm (bilateralOrbit T f p) := by
    ext ⟨n, j⟩
    rw [bilateralOrbit_apply, clmZPow_conj_apply, V.apply_symm_apply, bilateralOrbit_apply]
  rw [horbit]
  refine ⟨fun ⟨hsum, hsurj⟩ ↦ ⟨fun c ↦ ?_, fun y ↦ ?_⟩,
    fun ⟨hsum, hsurj⟩ ↦ ⟨fun c ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hsum c; exact ⟨V.symm x, by simpa using hx.mapL (V.symm : H →L[ℂ] H₀)⟩
  · obtain ⟨c, hc⟩ := hsurj (V y)
    exact ⟨c, by simpa [V.symm_apply_apply] using hc.mapL (V.symm : H →L[ℂ] H₀)⟩
  · obtain ⟨y, hy⟩ := hsum c
    exact ⟨V y, by simpa [V.apply_symm_apply] using hy.mapL (V : H₀ →L[ℂ] H)⟩
  · obtain ⟨c, hc⟩ := hsurj (V.symm x)
    exact ⟨c, by simpa [V.apply_symm_apply] using hc.mapL (V : H₀ →L[ℂ] H)⟩

/-- Conjugation of bilateral orbits of cardinality $k$ (lines 708–709). -/
theorem hasBilateralOrbitFrameOfCard_conj_iff
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H ≃L[ℂ] H) (k : ℕ) :
    HasBilateralOrbitFrameOfCard ((V.trans T).trans V.symm) k ↔
      HasBilateralOrbitFrameOfCard T k := by
  rw [hasBilateralOrbitFrameOfCard_iff, hasBilateralOrbitFrameOfCard_iff]
  refine ⟨fun ⟨f₀, A, B, hf₀⟩ ↦ ⟨fun j ↦ V (f₀ j), ?_⟩,
    fun ⟨f, A, B, hf⟩ ↦ ⟨fun j ↦ V.symm (f j), ?_⟩⟩
  · rw [bilateralOrbit_isHilbertFrame_conj_iff V T (fun j ↦ V (f₀ j))]
    have hsymm : (fun j : Fin k ↦ V.symm (V (f₀ j))) = f₀ := funext fun j ↦ V.symm_apply_apply _
    rw [hsymm]; exact ⟨A, B, hf₀⟩
  · exact (bilateralOrbit_isHilbertFrame_conj_iff V T f).mp ⟨A, B, hf⟩

/-- Similarity invariance of $\vartheta_-(T)$ (lines 708–709 of `arXiv:2203.01301v3`). -/
theorem bilateralFrameNumberNat_conj
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H ≃L[ℂ] H) :
    bilateralFrameNumberNat ((V.trans T).trans V.symm) = bilateralFrameNumberNat T := by
  rw [bilateralFrameNumberNat_def, bilateralFrameNumberNat_def]
  congr 1; ext k; exact hasBilateralOrbitFrameOfCard_conj_iff V T k

/-- **Observation (lines 713–715 of `arXiv:2203.01301v3`)**: by Theorem 2.1 (`thebeginnig`),
$T \in \mathcal{L}(H)$ admits a frame of $m$ unilateral orbits iff $T$ is similar to a compressed
shift $S_E$ on an $S$-coinvariant subspace $E \subset (H^2)^m$. -/
theorem hasUnilateralOrbitFrameOfCard_iff_exists_compressedVecShift_conj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (m : ℕ) :
    HasUnilateralOrbitFrameOfCard T m ↔
      ∃ (E : Submodule ℂ (FinHardySpace m)) (hE : IsVecShiftCoinvariant E) (V : E ≃L[ℂ] H),
        have : CompleteSpace E := hE.isClosed.completeSpace_coe
        V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap = compressedVecShift E := by
  rw [hasUnilateralOrbitFrameOfCard_iff]
  refine ⟨fun ⟨f, A, B, hf⟩ ↦ ?_, fun ⟨E, hE, V, hconj⟩ ↦ ?_⟩
  · obtain ⟨E, hE, V, hconj, _⟩ := (unilateralOrbit_isHilbertFrame_iff T f).mp ⟨A, B, hf⟩
    exact ⟨E, hE, V, hconj⟩
  · have : CompleteSpace E := hE.isClosed.completeSpace_coe
    let f : Fin m → H := fun j ↦ V (E.orthogonalProjectionOnto (vecHardyStdBasis j))
    obtain ⟨A, B, hf⟩ := (unilateralOrbit_isHilbertFrame_iff T f).mpr
      ⟨E, hE, V, hconj, fun _ ↦ rfl⟩
    exact ⟨f, A, B, hf⟩

/-! ### Section 2: Example 2.11 (`exx3`, Rank-1 Operators, lines 721–742) -/

/-- The rank-1 bounded linear operator $T x = \langle g, x \rangle_{\mathbb{C}} f$ (Example 2.11,
lines 723–724 of `arXiv:2203.01301v3`). -/
noncomputable def rankOneCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g : H) : H →L[ℂ] H := (innerSL ℂ g).smulRight f

@[simp] theorem rankOneCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g x : H) : rankOneCLM f g x = ⟪g, x⟫_ℂ • f := by rfl

/-- Iterates of a rank-1 operator (line 726): $T^{n+1} x = (\langle g, x \rangle
\langle g, f \rangle^n) f$. -/
theorem rankOneCLM_pow_succ_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g x : H) (n : ℕ) :
    (rankOneCLM f g ^ (n + 1)) x = (⟪g, x⟫_ℂ * ⟪g, f⟫_ℂ ^ n) • f := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, mul_one, rankOneCLM_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, rankOneCLM_apply, inner_smul_right, mul_assoc, ← pow_succ]

/-- Formula for $T^n x$ when $n \ge 1$ (line 726 of `arXiv:2203.01301v3`). -/
theorem rankOneCLM_pow_apply_of_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g x : H) {n : ℕ} (hn : 1 ≤ n) :
    (rankOneCLM f g ^ n) x = (⟪g, x⟫_ℂ * ⟪g, f⟫_ℂ ^ (n - 1)) • f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel, rankOneCLM_pow_succ_apply]

theorem norm_inner_rankOneCLM_pow_succ_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f g x h : H) (n : ℕ) :
    ‖⟪(rankOneCLM f g ^ (n + 1)) x, h⟫_ℂ‖ ^ 2 =
      ‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 * (‖⟪g, f⟫_ℂ‖ ^ 2) ^ n := by
  rw [rankOneCLM_pow_succ_apply, inner_smul_left, norm_mul, RCLike.norm_conj,
    norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; ring

/-- Partial sum formula for the orbit of a rank-1 operator (lines 729–730). -/
theorem sum_range_norm_inner_rankOneCLM_pow_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f g x h : H) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ‖⟪(rankOneCLM f g ^ n) x, h⟫_ℂ‖ ^ 2 =
      ‖⟪x, h⟫_ℂ‖ ^ 2 +
        ‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 * ∑ k ∈ Finset.range N, (‖⟪g, f⟫_ℂ‖ ^ 2) ^ k := by
  rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, add_comm]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ norm_inner_rankOneCLM_pow_succ_sq f g x h k

/-- Infinite series formula for the orbit of a rank-1 operator when $\|\langle g, f \rangle\| < 1$
(lines 729–730 of `arXiv:2203.01301v3`). -/
theorem tsum_norm_inner_rankOneCLM_pow_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f g : H} (hfg : ‖⟪g, f⟫_ℂ‖ < 1) (x h : H) :
    Summable (fun n : ℕ ↦ ‖⟪(rankOneCLM f g ^ n) x, h⟫_ℂ‖ ^ 2) ∧
      (∑' n : ℕ, ‖⟪(rankOneCLM f g ^ n) x, h⟫_ℂ‖ ^ 2) =
        ‖⟪x, h⟫_ℂ‖ ^ 2 + ‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹ := by
  have hgeom : HasSum (fun k : ℕ ↦ (‖⟪g, f⟫_ℂ‖ ^ 2) ^ k) (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg ⟪g, f⟫_ℂ])
  have hshift : HasSum (fun k : ℕ ↦ ‖⟪(rankOneCLM f g ^ (k + 1)) x, h⟫_ℂ‖ ^ 2)
      (‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹) := by
    simp_rw [norm_inner_rankOneCLM_pow_succ_sq]
    exact hgeom.mul_left (‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2)
  have hall : HasSum (fun n : ℕ ↦ ‖⟪(rankOneCLM f g ^ n) x, h⟫_ℂ‖ ^ 2)
      (‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹ + ‖⟪x, h⟫_ℂ‖ ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]; simpa [Finset.sum_range_one] using hshift
  exact ⟨hall.summable, by rw [hall.tsum_eq, add_comm]⟩

private lemma summable_and_tsum_fst_le_tsum_prod {J : Type*} {φ : ℕ × J → ℝ}
    (hφ : ∀ p, 0 ≤ φ p) (hsum : Summable φ) (j₀ : J) :
    Summable (fun n : ℕ ↦ φ (n, j₀)) ∧ (∑' n : ℕ, φ (n, j₀)) ≤ ∑' p : ℕ × J, φ p := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n, j₀)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have h1 : Summable (φ ∘ fun n : ℕ ↦ (n, j₀)) := hsum.comp_injective hinj
  refine ⟨h1, h1.tsum_le_of_sum_le fun s ↦ ?_⟩
  exact (Finset.sum_map s ⟨fun n : ℕ ↦ (n, j₀), hinj⟩ φ).symm.trans_le
    (hsum.sum_le_tsum _ fun p _ ↦ hφ p)

/-- **Example 2.11 (`exx3`, Bessel equivalence when $\|\langle g, f \rangle\| < 1$)**: for
$T x = \langle g, x \rangle f$ with $\|\langle g, f \rangle\| < 1$, $\{T^n x_j\}$ is a Bessel
family iff $\{x_j\}$ is a Bessel family. -/
theorem unilateralOrbit_rankOneCLM_isBesselFamily_iff_of_norm_inner_lt_one
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : ‖⟪g, f⟫_ℂ‖ < 1) (x : J → H) :
    (∃ B : ℝ, IsBesselFamily ℂ (unilateralOrbit (rankOneCLM f g) x) B) ↔
      (∃ B : ℝ, IsBesselFamily ℂ x B) := by
  constructor
  · rintro ⟨B, hB⟩; rw [isBesselFamily_iff] at hB
    refine ⟨B, isBesselFamily_iff.mpr ⟨hB.1, fun h ↦ ?_⟩⟩
    obtain ⟨hsum, hbound⟩ := hB.2 h
    have hprod := (summable_prod_of_nonneg
      (f := fun p : ℕ × J ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2)
      (fun _ ↦ sq_nonneg _)).mp hsum
    refine ⟨by simpa [unilateralOrbit_apply] using hprod.1 0, ?_⟩
    calc (∑' j : J, ‖⟪x j, h⟫_ℂ‖ ^ 2)
        = ∑' j : J, ‖⟪unilateralOrbit (rankOneCLM f g) x (0, j), h⟫_ℂ‖ ^ 2 := by
          simp [unilateralOrbit_apply]
      _ ≤ ∑' n : ℕ, ∑' j : J, ‖⟪unilateralOrbit (rankOneCLM f g) x (n, j), h⟫_ℂ‖ ^ 2 :=
          hprod.2.le_tsum 0 (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      _ = ∑' p : ℕ × J, ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2 :=
          (hsum.tsum_prod' hprod.1).symm
      _ ≤ B * ‖h‖ ^ 2 := hbound
  · rintro ⟨B, hB⟩; rw [isBesselFamily_iff] at hB
    have h1_sub_pos : 0 < 1 - ‖⟪g, f⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪g, f⟫_ℂ]
    let C : ℝ := 1 + ‖g‖ ^ 2 * ‖f‖ ^ 2 * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹
    refine ⟨B * C, isBesselFamily_iff.mpr ⟨mul_nonneg hB.1 (by dsimp [C]; positivity), fun h ↦ ?_⟩⟩
    obtain ⟨hsum_h, hbound_h⟩ := hB.2 h; obtain ⟨hsum_g, hbound_g⟩ := hB.2 g
    have hsum_gx : Summable (fun j : J ↦ ‖⟪g, x j⟫_ℂ‖ ^ 2) :=
      hsum_g.congr fun j ↦ by rw [← inner_conj_symm (x j) g, RCLike.norm_conj]
    have htsum_gx : (∑' j : J, ‖⟪g, x j⟫_ℂ‖ ^ 2) ≤ B * ‖g‖ ^ 2 :=
      (le_of_eq (tsum_congr fun j ↦ by
        rw [← inner_conj_symm (x j) g, RCLike.norm_conj])).trans hbound_g
    let φ : ℕ × J → ℝ := fun p ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2
    have hsum_n : ∀ j : J, Summable (fun n : ℕ ↦ φ (n, j)) := fun j ↦ by
      dsimp [φ]; simp_rw [unilateralOrbit_apply]
      exact (tsum_norm_inner_rankOneCLM_pow_sq hfg (x j) h).1
    have htsum_n : ∀ j : J, (∑' n : ℕ, φ (n, j)) = ‖⟪x j, h⟫_ℂ‖ ^ 2 +
        ‖⟪g, x j⟫_ℂ‖ ^ 2 * (‖⟪f, h⟫_ℂ‖ ^ 2 * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹) := fun j ↦ by
      dsimp [φ]; simp_rw [unilateralOrbit_apply, ← mul_assoc]
      exact (tsum_norm_inner_rankOneCLM_pow_sq hfg (x j) h).2
    have hsum_tot_j : Summable (fun j : J ↦ ∑' n : ℕ, φ (n, j)) := by
      simp_rw [htsum_n]; exact hsum_h.add (hsum_gx.mul_right _)
    have hsum_comm : Summable (φ ∘ Equiv.prodComm J ℕ) :=
      (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨hsum_n, hsum_tot_j⟩
    refine ⟨(Equiv.prodComm J ℕ).summable_iff.mp hsum_comm, ?_⟩
    have hprod_eq : (∑' p : ℕ × J, φ p) = ∑' j : J, ∑' n : ℕ, φ (n, j) := by
      rw [← (Equiv.prodComm J ℕ).tsum_eq φ]; exact hsum_comm.tsum_prod' hsum_n
    have hfh : ‖⟪f, h⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖h‖ ^ 2 := by
      rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm f h)
    change (∑' p : ℕ × J, φ p) ≤ _
    rw [hprod_eq]; simp_rw [htsum_n]; rw [hsum_h.tsum_add (hsum_gx.mul_right _), tsum_mul_right]
    calc (∑' j : J, ‖⟪x j, h⟫_ℂ‖ ^ 2) +
          (∑' j : J, ‖⟪g, x j⟫_ℂ‖ ^ 2) * (‖⟪f, h⟫_ℂ‖ ^ 2 * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹)
        ≤ B * ‖h‖ ^ 2 + (B * ‖g‖ ^ 2) * ((‖f‖ ^ 2 * ‖h‖ ^ 2) * (1 - ‖⟪g, f⟫_ℂ‖ ^ 2)⁻¹) :=
          add_le_add hbound_h (mul_le_mul htsum_gx
            (mul_le_mul_of_nonneg_right hfh (inv_nonneg.mpr h1_sub_pos.le))
            (by positivity) (mul_nonneg hB.1 (sq_nonneg ‖g‖)))
      _ = B * C * ‖h‖ ^ 2 := by dsimp [C]; ring

/-- **Example 2.11 (`exx3`, Case 3 and Case 1 frame persistence, lines 733–740)**: if
$\|\langle g, f \rangle\| < 1$ and $\{x_j\}$ is an $(A, B)$-frame, then $\{T^n x_j\}$ is a frame
with lower bound $A$. -/
theorem isHilbertFrame_unilateralOrbit_rankOneCLM_of_norm_inner_lt_one
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : ‖⟪g, f⟫_ℂ‖ < 1) {x : J → H} {A B : ℝ}
    (hx : IsHilbertFrame ℂ x A B) :
    ∃ B' : ℝ, IsHilbertFrame ℂ (unilateralOrbit (rankOneCLM f g) x) A B' := by
  obtain ⟨B₀, hB₀⟩ := (unilateralOrbit_rankOneCLM_isBesselFamily_iff_of_norm_inner_lt_one hfg x).mpr
    ⟨B, hx.isBesselFamily⟩
  rw [isHilbertFrame_iff] at hx; rw [isBesselFamily_iff] at hB₀
  refine ⟨max A B₀, isHilbertFrame_iff.mpr ⟨hx.1, le_max_left A B₀, fun h ↦ ?_⟩⟩
  obtain ⟨hsum, hupper⟩ := hB₀.2 h
  have hprod := (summable_prod_of_nonneg
    (f := fun p : ℕ × J ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mp hsum
  refine ⟨hsum, ?_, hupper.trans (mul_le_mul_of_nonneg_right (le_max_right A B₀) (sq_nonneg _))⟩
  calc A * ‖h‖ ^ 2
      ≤ ∑' j : J, ‖⟪x j, h⟫_ℂ‖ ^ 2 := (hx.2.2 h).2.1
    _ = ∑' j : J, ‖⟪unilateralOrbit (rankOneCLM f g) x (0, j), h⟫_ℂ‖ ^ 2 := by
        simp [unilateralOrbit_apply]
    _ ≤ ∑' n : ℕ, ∑' j : J, ‖⟪unilateralOrbit (rankOneCLM f g) x (n, j), h⟫_ℂ‖ ^ 2 :=
        hprod.2.le_tsum 0 (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    _ = ∑' p : ℕ × J, ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2 :=
        (hsum.tsum_prod' hprod.1).symm

/-- **Example 2.11 (`exx3`, line 740)**: when $\|\langle g, f \rangle\| < 1$, if $H$ admits a frame
of cardinality $k$, then `HasUnilateralOrbitFrameOfCard (rankOneCLM f g) k`. -/
theorem hasUnilateralOrbitFrameOfCard_rankOneCLM_of_norm_inner_lt_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : ‖⟪g, f⟫_ℂ‖ < 1) {k : ℕ}
    (hframe : ∃ (x : Fin k → H) (A B : ℝ), IsHilbertFrame ℂ x A B) :
    HasUnilateralOrbitFrameOfCard (rankOneCLM f g) k := by
  rcases hframe with ⟨x, A, B, hx⟩
  obtain ⟨B', hB'⟩ := isHilbertFrame_unilateralOrbit_rankOneCLM_of_norm_inner_lt_one hfg hx
  exact hasUnilateralOrbitFrameOfCard_iff.mpr ⟨x, A, B', hB'⟩

/-- **Example 2.11 (`exx3`, Case 1 with $x_j \perp g$, lines 733–734)**: when $x_j \perp g$ for all
$j \in J$, $\{T^n x_j\}$ is an $(A, B)$-Hilbert frame iff $\{x_j\}$ is an $(A, B)$-Hilbert frame. -/
theorem unilateralOrbit_rankOneCLM_isHilbertFrame_iff_of_forall_inner_eq_zero
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g : H) {x : J → H} (horth : ∀ j : J, ⟪g, x j⟫_ℂ = 0) (A B : ℝ) :
    IsHilbertFrame ℂ (unilateralOrbit (rankOneCLM f g) x) A B ↔ IsHilbertFrame ℂ x A B := by
  rw [isHilbertFrame_iff, isHilbertFrame_iff]
  have hterm : ∀ {n : ℕ}, n ≠ 0 → ∀ (j : J) (h : H),
      ‖⟪unilateralOrbit (rankOneCLM f g) x (n, j), h⟫_ℂ‖ ^ 2 = 0 := by
    rintro (_ | k) hn j h
    · exact False.elim (hn rfl)
    · simp [unilateralOrbit_apply, rankOneCLM_pow_succ_apply, horth j]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun h ↦ ?_
  have h1 : ∀ n : ℕ,
      Summable (fun j : J ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x (n, j), h⟫_ℂ‖ ^ 2) ↔
        (n = 0 → Summable (fun j : J ↦ ‖⟪x j, h⟫_ℂ‖ ^ 2)) := fun n ↦ by
    cases n with
    | zero => simp [unilateralOrbit_apply]
    | succ k => simp_rw [hterm (Nat.succ_ne_zero k)]; simp [summable_zero]
  have hsum_iff :
      Summable (fun p : ℕ × J ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) ↔
        Summable (fun j : J ↦ ‖⟪x j, h⟫_ℂ‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun ⟨hn, _⟩ ↦ (h1 0).mp (hn 0) rfl, fun hj ↦ ⟨fun n ↦ (h1 n).mpr fun _ ↦ hj,
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp_rw [hterm (Finset.notMem_singleton.mp hn), tsum_zero]⟩⟩
  have htsum_eq (hj : Summable (fun j : J ↦ ‖⟪x j, h⟫_ℂ‖ ^ 2)) :
      (∑' p : ℕ × J, ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) =
        ∑' j : J, ‖⟪x j, h⟫_ℂ‖ ^ 2 := by
    have hsum_p := hsum_iff.mpr hj
    have hprod := (summable_prod_of_nonneg
      (f := fun p : ℕ × J ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2)
      (fun _ ↦ sq_nonneg _)).mp hsum_p
    rw [hsum_p.tsum_prod' hprod.1, tsum_eq_single 0]
    · simp [unilateralOrbit_apply]
    · intro n hn; simp_rw [hterm hn, tsum_zero]
  refine ⟨fun ⟨hsum, hlow, hhigh⟩ ↦ ?_, fun ⟨hj, hlow, hhigh⟩ ↦ ?_⟩
  · have hj := hsum_iff.mp hsum; rw [htsum_eq hj] at hlow hhigh; exact ⟨hj, hlow, hhigh⟩
  · refine ⟨hsum_iff.mpr hj, ?_, ?_⟩ <;> rwa [htsum_eq hj]

/-- **Example 2.11 (`exx3`, Case 2 single orbit divergence, lines 735–736)**: if
$\|\langle g, f \rangle\| \ge 1$, $f \ne 0$, and $\langle g, x \rangle \ne 0$, then $\{T^n x\}$ is
not a Bessel sequence. -/
theorem not_isBesselFamily_rankOneCLM_single_orbit_of_one_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g x : H} (hfg : 1 ≤ ‖⟪g, f⟫_ℂ‖) (hf : f ≠ 0) (hgx : ⟪g, x⟫_ℂ ≠ 0) :
    ¬ ∃ B : ℝ, IsBesselFamily ℂ (fun n : ℕ ↦ (rankOneCLM f g ^ n) x) B := by
  rintro ⟨B, hB⟩; rw [isBesselFamily_iff] at hB
  have htend := ((summable_nat_add_iff 1).mpr (hB.2 f).1).tendsto_atTop_zero
  have hge : ∀ k : ℕ, ‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, f⟫_ℂ‖ ^ 2 ≤
      ‖⟪(rankOneCLM f g ^ (k + 1)) x, f⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [norm_inner_rankOneCLM_pow_succ_sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by nlinarith))
  have hpos : 0 < ‖⟪g, x⟫_ℂ‖ ^ 2 * ‖⟪f, f⟫_ℂ‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hgx))
      (sq_pos_of_pos (norm_pos_iff.mpr (inner_self_ne_zero.mpr hf)))
  exact not_le_of_gt hpos (ge_of_tendsto htend (Filter.Eventually.of_forall hge))

/-- **Example 2.11 (`exx3`, Case 2 non-existence of orbit frames, lines 735–737)**: if
$\|\langle g, f \rangle\| \ge 1$ with $f \ne 0$ and $g \ne 0$, then $\{T^n x_j\}$ is never a frame
for $H$. -/
theorem not_isHilbertFrame_unilateralOrbit_rankOneCLM_of_one_le
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : 1 ≤ ‖⟪g, f⟫_ℂ‖) (hf : f ≠ 0) (hg : g ≠ 0) (x : J → H) :
    ¬ ∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (rankOneCLM f g) x) A B := by
  rintro ⟨A, B, hframe⟩
  by_cases hex : ∃ j : J, ⟪g, x j⟫_ℂ ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    apply not_isBesselFamily_rankOneCLM_single_orbit_of_one_le hfg hf hj₀
    refine ⟨B, isBesselFamily_iff.mpr
      ⟨(isHilbertFrame_iff.mp hframe).1.le.trans (isHilbertFrame_iff.mp hframe).2.1, fun h ↦ ?_⟩⟩
    obtain ⟨hsum, _, hupper⟩ := (isHilbertFrame_iff.mp hframe).2.2 h
    obtain ⟨hsum_j₀, hle⟩ := summable_and_tsum_fst_le_tsum_prod
      (φ := fun p : ℕ × J ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hsum j₀
    simp only [unilateralOrbit_apply] at hsum_j₀ hle; exact ⟨hsum_j₀, hle.trans hupper⟩
  · push Not at hex; rw [isHilbertFrame_iff] at hframe
    obtain ⟨hA_pos, _, hbounds⟩ := hframe; obtain ⟨_, hlow, _⟩ := hbounds g
    have hall_zero : ∀ p : ℕ × J, ⟪unilateralOrbit (rankOneCLM f g) x p, g⟫_ℂ = 0 := by
      rintro ⟨_ | k, j⟩
      · rw [unilateralOrbit_apply, pow_zero, one_apply_eq_self, ← inner_conj_symm, hex j, map_zero]
      · rw [unilateralOrbit_apply, rankOneCLM_pow_succ_apply, hex j, zero_mul, zero_smul,
          inner_zero_left]
    simp only [hall_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, tsum_zero] at hlow
    exact not_le_of_gt (mul_pos hA_pos (sq_pos_of_pos (norm_pos_iff.mpr hg))) hlow

/-- **Example 2.11 (`exx3`, Case 2 frame number non-existence, line 737)**. -/
theorem not_hasUnilateralOrbitFrameOfCard_rankOneCLM_of_one_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : 1 ≤ ‖⟪g, f⟫_ℂ‖) (hf : f ≠ 0) (hg : g ≠ 0) (k : ℕ) :
    ¬ HasUnilateralOrbitFrameOfCard (rankOneCLM f g) k := by
  rw [hasUnilateralOrbitFrameOfCard_iff]; rintro ⟨x, A, B, hx⟩
  exact not_isHilbertFrame_unilateralOrbit_rankOneCLM_of_one_le hfg hf hg x ⟨A, B, hx⟩

/-! ### Section 3: Gelfand Evaluation on $\mathcal{M}(H^\infty)$, `(2.8)` & Remark 2.12 -/

/-- The $\mathbb{C}$-algebra homomorphism evaluating $a \in H^\infty(\mathbb{T})$ at a character
$x \in \mathcal{M}(H^\infty)$ (`HInftyCharacterSpace`). -/
def evalHInftyCharAlgHom (x : HInftyCharacterSpace) : TauCeti.hardyMultiplierAlgebra →ₐ[ℂ] ℂ :=
  (WeakDual.CharacterSpace.toAlgHom x).comp hardyMultiplierToHInfty.toAlgHom

@[simp] theorem evalHInftyCharAlgHom_apply (x : HInftyCharacterSpace)
    (a : TauCeti.hardyMultiplierAlgebra) : evalHInftyCharAlgHom x a = evalHInftyChar a x :=
  (evalHInftyChar_def a x).symm

theorem evalHInftyMatrixChar_eq_mapMatrix {m : ℕ} (F : HInftyMatrix m m)
    (x : HInftyCharacterSpace) :
    evalHInftyMatrixChar F x = (evalHInftyCharAlgHom x).mapMatrix F := by
  ext i j; rw [evalHInftyMatrixChar_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
    evalHInftyCharAlgHom_apply]

theorem evalHInftyChar_add (a b : TauCeti.hardyMultiplierAlgebra) (x : HInftyCharacterSpace) :
    evalHInftyChar (a + b) x = evalHInftyChar a x + evalHInftyChar b x := by
  simp only [← evalHInftyCharAlgHom_apply, map_add]
theorem evalHInftyChar_sub (a b : TauCeti.hardyMultiplierAlgebra) (x : HInftyCharacterSpace) :
    evalHInftyChar (a - b) x = evalHInftyChar a x - evalHInftyChar b x := by
  simp only [← evalHInftyCharAlgHom_apply, map_sub]
theorem evalHInftyChar_mul (a b : TauCeti.hardyMultiplierAlgebra) (x : HInftyCharacterSpace) :
    evalHInftyChar (a * b) x = evalHInftyChar a x * evalHInftyChar b x := by
  simp only [← evalHInftyCharAlgHom_apply, map_mul]
@[simp] theorem evalHInftyChar_one (x : HInftyCharacterSpace) : evalHInftyChar 1 x = 1 := by
  simp only [← evalHInftyCharAlgHom_apply, map_one]
@[simp] theorem evalHInftyChar_zero (x : HInftyCharacterSpace) : evalHInftyChar 0 x = 0 := by
  simp only [← evalHInftyCharAlgHom_apply, map_zero]
@[simp] theorem evalHInftyChar_algebraMap (c : ℂ) (x : HInftyCharacterSpace) :
    evalHInftyChar (algebraMap ℂ TauCeti.hardyMultiplierAlgebra c) x = c := by
  rw [← evalHInftyCharAlgHom_apply]; exact (evalHInftyCharAlgHom x).commutes c
theorem evalHInftyChar_det {m : ℕ} (A : HInftyMatrix m m) (x : HInftyCharacterSpace) :
    evalHInftyChar A.det x = (evalHInftyMatrixChar A x).det := by
  rw [evalHInftyMatrixChar_eq_mapMatrix A x, ← AlgHom.map_det (evalHInftyCharAlgHom x) A,
    evalHInftyCharAlgHom_apply]
theorem evalHInftyMatrixChar_adjugate {m : ℕ} (A : HInftyMatrix m m) (x : HInftyCharacterSpace) :
    evalHInftyMatrixChar A.adjugate x = (evalHInftyMatrixChar A x).adjugate := by
  rw [evalHInftyMatrixChar_eq_mapMatrix A.adjugate x, evalHInftyMatrixChar_eq_mapMatrix A x,
    ← AlgHom.map_adjugate (evalHInftyCharAlgHom x) A]
theorem evalHInftyMatrixChar_add {m k : ℕ} (A B : HInftyMatrix m k) (x : HInftyCharacterSpace) :
    evalHInftyMatrixChar (A + B) x = evalHInftyMatrixChar A x + evalHInftyMatrixChar B x := by
  ext i j; simp [evalHInftyChar_add]
theorem evalHInftyMatrixChar_mul {m k l : ℕ} (A : HInftyMatrix m k) (B : HInftyMatrix k l)
    (x : HInftyCharacterSpace) :
    evalHInftyMatrixChar (A * B) x = evalHInftyMatrixChar A x * evalHInftyMatrixChar B x := by
  ext i j; simp only [evalHInftyMatrixChar_apply, Matrix.mul_apply]
  rw [← evalHInftyCharAlgHom_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_mul, evalHInftyCharAlgHom_apply, evalHInftyCharAlgHom_apply]
@[simp] theorem evalHInftyMatrixChar_constHInftyMatrix {m k : ℕ} (P : Matrix (Fin m) (Fin k) ℂ)
    (x : HInftyCharacterSpace) : evalHInftyMatrixChar (constHInftyMatrix P) x = P := by
  ext i j; simp
@[simp] theorem evalHInftyMatrixChar_one {m : ℕ} (x : HInftyCharacterSpace) :
    evalHInftyMatrixChar (1 : HInftyMatrix m m) x = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne hij]

/-- Continuity of `evalHInftyChar a` on $\mathcal{M}(H^\infty)$ (lines 786–788). -/
theorem continuous_evalHInftyChar (a : TauCeti.hardyMultiplierAlgebra) :
    Continuous (evalHInftyChar a) := by
  rw [show evalHInftyChar a = fun x : HInftyCharacterSpace ↦ x (hardyMultiplierToHInfty a) from
    funext (evalHInftyChar_def a)]
  exact (WeakDual.eval_continuous (hardyMultiplierToHInfty a)).comp continuous_subtype_val

/-- Continuity of `evalHInftyMatrixChar F` on $\mathcal{M}(H^\infty)$ (lines 789–791). -/
theorem continuous_evalHInftyMatrixChar {m k : ℕ} (F : HInftyMatrix m k) :
    Continuous (evalHInftyMatrixChar F) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simpa only [evalHInftyMatrixChar_apply] using continuous_evalHInftyChar (F i j)

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {l : Filter α} {g : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_norm_toEuclideanLin_evalHInftyMatrixChar_conjTranspose_sq {m k : ℕ}
    (F : HInftyMatrix m k) :
    Continuous (fun p : HInftyCharacterSpace × EuclideanSpace ℂ (Fin m) ↦
      ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F p.1)ᴴ p.2‖ ^ 2) := by
  have hsum : (fun p : HInftyCharacterSpace × EuclideanSpace ℂ (Fin m) ↦
      ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F p.1)ᴴ p.2‖ ^ 2) =
      fun p ↦ ∑ j : Fin k,
        ‖∑ i : Fin m, star (evalHInftyChar (F i j) p.1) * p.2.ofLp i‖ ^ 2 := by
    ext p; rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hsum]
  refine continuous_finset_sum' Finset.univ fun j _ ↦
    ((continuous_finset_sum' Finset.univ fun i _ ↦ ?_).norm).pow 2
  exact ((continuous_evalHInftyChar (F i j)).comp continuous_fst).star.mul
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_snd))

private def frobNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, ‖A i j‖ ^ 2

private lemma frobNormSq_conjTranspose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  dsimp [frobNormSq]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

private lemma norm_toEuclideanLin_sq_le_frobNormSq {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (x : EuclideanSpace ℂ (Fin k)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ frobNormSq A * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, frobNormSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : (Matrix.toEuclideanLin A x).ofLp i = ∑ j : Fin k, A i j * x.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  calc ‖∑ j : Fin k, A i j * x.ofLp j‖ ^ 2
      ≤ (∑ j : Fin k, ‖A i j * x.ofLp j‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
          (norm_sum_le _ _)
    _ = (∑ j : Fin k, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by simp only [norm_mul]
    _ ≤ (∑ j : Fin k, ‖A i j‖ ^ 2) * ∑ j : Fin k, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)

/-- **Equivalence with Equation `(2.8)` (`maxcoro`, lines 809–820 of `arXiv:2203.01301v3`)**: by
density of $\mathbb{D}$ in $\mathcal{M}(H^\infty)$ and compactness of
$\mathcal{M}(H^\infty) \times \mathfrak{S}$, the uniform disk lower bound holds iff
$\|F(x)^* c\|_{\mathbb{C}^k}^2 + \|\Theta(x)^* c\|_{\mathbb{C}^m}^2 > 0$ for all
$x \in \mathcal{M}(H^\infty)$ and $c \in \mathbb{C}^m \setminus \{0\}$. -/
theorem exists_disk_lowerBound_iff_forall_char_pos {m k : ℕ}
    (F : HInftyMatrix m k) (Θ : HInftyMatrix m m) :
    (∃ η > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
        η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2) ↔
      (∀ x : HInftyCharacterSpace, ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
        0 < ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖ ^ 2) := by
  let Φ : HInftyCharacterSpace × EuclideanSpace ℂ (Fin m) → ℝ := fun p ↦
    ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F p.1)ᴴ p.2‖ ^ 2 +
      ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ p.1)ᴴ p.2‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    (continuous_norm_toEuclideanLin_evalHInftyMatrixChar_conjTranspose_sq F).add
      (continuous_norm_toEuclideanLin_evalHInftyMatrixChar_conjTranspose_sq Θ)
  constructor
  · rintro ⟨η, hη, hdisk⟩ x c hc
    have hclosed : IsClosed {y : HInftyCharacterSpace | η ^ 2 * ‖c‖ ^ 2 ≤ Φ (y, c)} :=
      isClosed_le continuous_const (hΦ_cont.comp (continuous_id.prodMk continuous_const))
    have hrange : Set.range (Complex.evalCharacter (Ω := Metric.ball (0 : ℂ) 1)) ⊆
        {y : HInftyCharacterSpace | η ^ 2 * ‖c‖ ^ 2 ≤ Φ (y, c)} := by
      rintro _ ⟨z, rfl⟩
      change η ^ 2 * ‖c‖ ^ 2 ≤
        ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F (Complex.evalCharacter z))ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ (Complex.evalCharacter z))ᴴ c‖ ^ 2
      rw [evalHInftyMatrixChar_evalCharacter, evalHInftyMatrixChar_evalCharacter]
      exact hdisk z.1 z.2 c
    have hx_le : η ^ 2 * ‖c‖ ^ 2 ≤ Φ (x, c) :=
      (Complex.denseRange_evalCharacter_ball.closure_eq ▸ closure_minimal hrange hclosed)
        (Set.mem_univ x)
    exact (mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos (norm_pos_iff.mpr hc))).trans_le hx_le
  · intro hpos
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, zero_lt_one, fun _ _ c ↦ by simp [Subsingleton.elim c 0]⟩
    · let S : Set (EuclideanSpace ℂ (Fin m)) := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1
      have hc₀_S : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℂ) ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
      obtain ⟨p_min, hp_mem, hp_min⟩ := (isCompact_univ.prod (isCompact_sphere 0 1)).exists_isMinOn
        ⟨(Complex.evalCharacter ⟨0, Metric.mem_ball_self zero_lt_one⟩, _), Set.mem_univ _, hc₀_S⟩
        hΦ_cont.continuousOn
      have hp_norm : ‖p_min.2‖ = 1 := by
        simpa only [S, Metric.mem_sphere, dist_zero_right] using hp_mem.2
      have hδ_pos : 0 < Φ p_min := hpos p_min.1 p_min.2 fun h0 ↦ by
        rw [h0, norm_zero] at hp_norm; norm_num at hp_norm
      refine ⟨Real.sqrt (Φ p_min), Real.sqrt_pos.mpr hδ_pos, fun z hz c ↦ ?_⟩
      rw [Real.sq_sqrt hδ_pos.le]
      by_cases hc : c = 0
      · simp [hc]
      · have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        let u : EuclideanSpace ℂ (Fin m) := (‖c‖⁻¹ : ℂ) • c
        have hu_S : u ∈ S := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg c), inv_mul_cancel₀ hc_norm_pos.ne']
        have hmin_u : Φ p_min ≤ Φ (Complex.evalCharacter ⟨z, hz⟩, u) :=
          hp_min ⟨Set.mem_univ _, hu_S⟩
        have hΦ_u : Φ (Complex.evalCharacter ⟨z, hz⟩, u) = (‖c‖ ^ 2)⁻¹ *
            (‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
              ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2) := by
          dsimp [Φ, u]
          rw [evalHInftyMatrixChar_evalCharacter, evalHInftyMatrixChar_evalCharacter,
            map_smul, map_smul, norm_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg c), mul_pow, mul_pow, inv_pow, ← mul_add]
        rw [hΦ_u, le_inv_mul_iff₀ (sq_pos_of_pos hc_norm_pos), mul_comm] at hmin_u; exact hmin_u

/-- Kernel-intersection reformulation of `(2.8)` (`maxcoro`, lines 817–833): `(2.8)` holds iff
$\ker F(x)^* \cap \ker \Theta(x)^* = \{0\}$ for all $x \in \mathcal{M}(H^\infty)$. -/
theorem exists_disk_lowerBound_iff_forall_char_ker_inf_eq_bot {m k : ℕ}
    (F : HInftyMatrix m k) (Θ : HInftyMatrix m m) :
    (∃ η > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
        η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2) ↔
      (∀ x : HInftyCharacterSpace, LinearMap.ker (Matrix.toLin' (evalHInftyMatrixChar F x)ᴴ) ⊓
        LinearMap.ker (Matrix.toLin' (evalHInftyMatrixChar Θ x)ᴴ) = ⊥) := by
  rw [exists_disk_lowerBound_iff_forall_char_pos]
  refine forall_congr' fun x ↦ ?_; rw [Submodule.eq_bot_iff]; constructor
  · intro hpos v ⟨hvF, hvΘ⟩; by_contra hv0
    let c : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
    have hFc : Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c = 0 := by
      ext j; exact congrFun hvF j
    have hΘc : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c = 0 := by
      ext i; exact congrFun hvΘ i
    have hlt := hpos c fun h ↦ hv0 (congrArg WithLp.ofLp h); simp [hFc, hΘc] at hlt
  · intro hbot c hc; by_contra! hle
    have hF0 : Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖])
        (sq_nonneg _)))
    have hΘ0 : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c‖])
        (sq_nonneg _)))
    have hbot0 := hbot c.ofLp ⟨congrArg WithLp.ofLp hF0, congrArg WithLp.ofLp hΘ0⟩
    exact hc (by ext i; exact congrFun hbot0 i)

/-- Characterization of `HasUnilateralOrbitFrameOfCard (vecCompressedShift Θ) k` via the uniform
disk lower bound (Theorem 2.8 `coronaframe` and Proposition 2.7 `manyy`, lines 767–771). -/
theorem hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_disk_lowerBound {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    HasUnilateralOrbitFrameOfCard (H := vecModelSpace Θ) (vecCompressedShift Θ) k ↔
      ∃ (F : HInftyMatrix m k) (η : ℝ), 0 < η ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
          η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2 :=
  hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff hΘ

/-- Characterization of `HasUnilateralOrbitFrameOfCard (vecCompressedShift Θ) k` via `(2.8)`
(`maxcoro`, lines 809–820 of `arXiv:2203.01301v3`). -/
theorem hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_char_pos {m k : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    HasUnilateralOrbitFrameOfCard (H := vecModelSpace Θ) (vecCompressedShift Θ) k ↔
      ∃ F : HInftyMatrix m k, ∀ x : HInftyCharacterSpace, ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
        0 < ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖ ^ 2 := by
  rw [hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_disk_lowerBound hΘ]
  exact exists_congr fun F ↦ exists_disk_lowerBound_iff_forall_char_pos F Θ

/-- For every $\Theta \in (H^\infty)^{m \times m}$, $S_\Theta$ admits a Parseval frame of $m$
unilateral orbits, so $\vartheta_+(S_\Theta) \le m$. -/
theorem hasUnilateralOrbitFrameOfCard_vecCompressedShift_self {m : ℕ} (Θ : HInftyMatrix m m) :
    HasUnilateralOrbitFrameOfCard (H := vecModelSpace Θ) (vecCompressedShift Θ) m := by
  rw [hasUnilateralOrbitFrameOfCard_iff]
  refine ⟨fun j : Fin m ↦ (vecModelSpace Θ).orthogonalProjectionOnto (vecHardyStdBasis j),
    1, 1, isParsevalFrame_iff.mp ?_⟩
  simpa only [vecCompressedShift_def] using
    unilateralOrbit_compressedVecShift_isParsevalFrame (isVecShiftCoinvariant_vecModelSpace Θ)

theorem unilateralFrameNumberNat_vecCompressedShift_le {m : ℕ} (Θ : HInftyMatrix m m) :
    unilateralFrameNumberNat (H := vecModelSpace Θ) (vecCompressedShift Θ) ≤ m := by
  rw [unilateralFrameNumberNat_def]
  exact Nat.sInf_le (hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ)

/-- **Remark 2.12 (Display `(756)`, lines 753–758)**: if $(F, \Theta)$ satisfies the disk lower
bound with $\eta > 0$ and $\Theta(z_n) \to 0$ along $z_n \in \mathbb{D}$, then
$\|F(z_n)^* c\|_{\mathbb{C}^k}^2 \ge (\eta / 2)^2 \|c\|_{\mathbb{C}^m}^2$ eventually. -/
theorem eventually_disk_lowerBound_of_tendsto_zero {m k : ℕ}
    (F : HInftyMatrix m k) (Θ : HInftyMatrix m m) {η : ℝ} (hη : 0 < η)
    (hdisk : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
      η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
        ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2)
    {z : ℕ → ℂ} (hz : ∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ evalHInftyMatrixDisk Θ (z n)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ c : EuclideanSpace ℂ (Fin m),
      (η / 2) ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F (z n))ᴴ c‖ ^ 2 := by
  have hfrob_lim :
      Tendsto (fun n : ℕ ↦ frobNormSq (evalHInftyMatrixDisk Θ (z n))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin m, ∑ _j : Fin m, ‖(0 : Matrix (Fin m) (Fin m) ℂ) _i _j‖ ^ 2
      by simp]
    refine tendsto_finset_sum' Finset.univ fun i _ ↦ tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
    exact (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j).norm).pow 2)
  filter_upwards [hfrob_lim.eventually (gt_mem_nhds (by positivity : 0 < (3 / 4 : ℝ) * η ^ 2))]
    with n hn c
  have h1 := hdisk (z n) (hz n) c
  have h2 : ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ (z n))ᴴ c‖ ^ 2 ≤
      ((3 / 4 : ℝ) * η ^ 2) * ‖c‖ ^ 2 := by
    refine (norm_toEuclideanLin_sq_le_frobNormSq (evalHInftyMatrixDisk Θ (z n))ᴴ c).trans ?_
    rw [frobNormSq_conjTranspose]; exact mul_le_mul_of_nonneg_right hn.le (sq_nonneg ‖c‖)
  linarith [show (η / 2) ^ 2 * ‖c‖ ^ 2 = η ^ 2 * ‖c‖ ^ 2 - ((3 / 4 : ℝ) * η ^ 2) * ‖c‖ ^ 2
    by ring]

/-- **Remark 2.12 (lines 751–759)**: if $(F, \Theta)$ satisfies the disk lower bound and
$\Theta(z_n) \to 0$ along $z_n \in \mathbb{D}$, then $m \le k$. -/
theorem le_of_disk_lowerBound_of_tendsto_zero {m k : ℕ}
    (F : HInftyMatrix m k) (Θ : HInftyMatrix m m)
    (hdisk : ∃ η > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ c : EuclideanSpace ℂ (Fin m),
        η ^ 2 * ‖c‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk F z)ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalHInftyMatrixDisk Θ z)ᴴ c‖ ^ 2)
    (hz : ∃ z : ℕ → ℂ, (∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1) ∧
      Tendsto (fun n : ℕ ↦ evalHInftyMatrixDisk Θ (z n)) atTop (𝓝 0)) : m ≤ k := by
  rcases hdisk with ⟨η, hη, hlow⟩; rcases hz with ⟨z, hz_ball, hlim⟩
  obtain ⟨N, hN⟩ := (eventually_disk_lowerBound_of_tendsto_zero F Θ hη hlow hz_ball hlim).exists
  have hinj : Function.Injective (Matrix.toEuclideanLin (evalHInftyMatrixDisk F (z N))ᴴ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc; have h1 := hN c; rw [LinearMap.mem_ker.mp hc, norm_zero] at h1
    have heta : 0 < (η / 2) ^ 2 := by positivity
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖c‖]))
  simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Remark 2.12 (Main Result, lines 751–759)**: if $\Theta \in (H^\infty)^{m \times m}$ is rigid
and $\Theta(z_n) \to 0$ along some sequence $z_n \in \mathbb{D}$, then $\vartheta_+(S_\Theta) = m$.
-/
theorem unilateralFrameNumberNat_vecCompressedShift_eq_of_tendsto_zero {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    (hz : ∃ z : ℕ → ℂ, (∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1) ∧
      Tendsto (fun n : ℕ ↦ evalHInftyMatrixDisk Θ (z n)) atTop (𝓝 0)) :
    unilateralFrameNumberNat (H := vecModelSpace Θ) (vecCompressedShift Θ) = m := by
  refine le_antisymm (unilateralFrameNumberNat_vecCompressedShift_le Θ) ?_
  rw [unilateralFrameNumberNat_def]
  refine le_csInf ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ⟩ fun k hk ↦ ?_
  obtain ⟨F, η, hη, hdisk⟩ :=
    (hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_disk_lowerBound hΘ).mp hk
  exact le_of_disk_lowerBound_of_tendsto_zero F Θ ⟨η, hη, hdisk⟩ hz

/-- **Remark 2.12 ($\Theta \equiv 0$, lines 749–750)**: $\vartheta_+(S_0) = m$. -/
theorem unilateralFrameNumberNat_vecCompressedShift_zero (m : ℕ) :
    unilateralFrameNumberNat (H := vecModelSpace (0 : HInftyMatrix m m))
      (vecCompressedShift (0 : HInftyMatrix m m)) = m := by
  have h0_rigid : IsRigidMatrix (0 : HInftyMatrix m m) := by
    rw [isRigidMatrix_iff]; refine ⟨0, mul_zero 0, Matrix.conjTranspose_zero, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
    have heval0 : evalHInftyMatrixCircle (0 : HInftyMatrix m m) t = 0 := by
      ext i j; rw [evalHInftyMatrixCircle_apply]; exact ht
    rw [heval0, Matrix.conjTranspose_zero, mul_zero]
  refine unilateralFrameNumberNat_vecCompressedShift_eq_of_tendsto_zero h0_rigid
    ⟨fun _ ↦ 0, fun _ ↦ Metric.mem_ball_self zero_lt_one, ?_⟩
  have heq : (fun _ : ℕ ↦ evalHInftyMatrixDisk (0 : HInftyMatrix m m) 0) = fun _ ↦ 0 := by
    ext _ i j
    rw [evalHInftyMatrixDisk_apply, Matrix.zero_apply,
      show (0 : ℂ) = (⟨0, Metric.mem_ball_self zero_lt_one⟩ : Metric.ball (0 : ℂ) 1).1 from rfl,
      evalHInftyDisk_mem_ball, map_zero]; rfl
  rw [heq]; exact tendsto_const_nhds

/-- For the unilateral shift $S_m$ of multiplicity $m$ on $(H^2)^m$, $\vartheta_+(S_m) = m$
(lines 749–750 and 772–774 of `arXiv:2203.01301v3`). -/
theorem unilateralFrameNumberNat_finHardyShift (m : ℕ) :
    unilateralFrameNumberNat (finHardyShift m) = m := by
  have hK0 : ∀ h : FinHardySpace m, h ∈ vecModelSpace (0 : HInftyMatrix m m) := fun h ↦ by
    rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    ext1; ext1 j; simp [matrixToeplitzStar_apply]
  let V : (vecModelSpace (0 : HInftyMatrix m m)) ≃L[ℂ] FinHardySpace m :=
    ({ toFun := Subtype.val, invFun := fun h ↦ ⟨h, hK0 h⟩, left_inv := fun _ ↦ Subtype.ext rfl,
       right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       norm_map' := fun _ ↦ rfl } :
      (vecModelSpace (0 : HInftyMatrix m m)) ≃ₗᵢ[ℂ] FinHardySpace m).toContinuousLinearEquiv
  have hconj : V.symm.toContinuousLinearMap ∘L finHardyShift m ∘L V.toContinuousLinearMap =
      vecCompressedShift (0 : HInftyMatrix m m) := by
    ext1 x; apply Subtype.ext
    change finHardyShift m x.1 = (vecCompressedShift (0 : HInftyMatrix m m) x : FinHardySpace m)
    rw [coe_vecCompressedShift_apply, Submodule.starProjection_eq_self_iff.mpr (hK0 _)]
  rw [← unilateralFrameNumberNat_conj (H₀ := vecModelSpace (0 : HInftyMatrix m m))
    (H := FinHardySpace m) V (finHardyShift m), hconj,
    unilateralFrameNumberNat_vecCompressedShift_zero]

/-! ### Section 4: Conjecture 2.13 (`unifn`, `framechu`, lines 798–864) -/

private lemma finrank_ker_toLin'_eq_toEuclideanLin {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' B)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin B)) := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm
  exact LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨e x.1, by rw [LinearMap.mem_ker]; ext i; exact congrFun x.2 i⟩
      invFun := fun y ↦ ⟨e.symm y.1, congrArg WithLp.ofLp y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- **Dimension Theorem (line 821)**: $\dim \ker A^{\mathrm{H}} = \dim \ker A$. -/
theorem matrixKerDim_conjTranspose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matrixKerDim Aᴴ = matrixKerDim A := by
  rw [matrixKerDim_def, matrixKerDim_def,
    finrank_ker_toLin'_eq_toEuclideanLin Aᴴ, finrank_ker_toLin'_eq_toEuclideanLin A]
  have horth : LinearMap.ker (Matrix.toEuclideanLin Aᴴ) =
      (LinearMap.range (Matrix.toEuclideanLin A))ᗮ := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    refine ⟨fun hx _ ⟨y, hy⟩ ↦ ?_, fun hx ↦ ext_inner_left ℂ fun y ↦ ?_⟩
    · rw [← hy, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hx, inner_zero_right]
    · rw [inner_zero_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right]
      exact hx (Matrix.toEuclideanLin A y) ⟨y, rfl⟩
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (Matrix.toEuclideanLin A))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
  rw [← horth] at h1; omega

/-- **Kernel dimension bound from `(2.8)` (lines 822–834)**: if $(F, \Theta)$ satisfies `(2.8)`
at $x \in \mathcal{M}(H^\infty)$, then $\dim \ker \Theta(x) \le k$. -/
theorem matrixKerDim_evalHInftyMatrixChar_le_of_char_pos {m k : ℕ}
    (F : HInftyMatrix m k) (Θ : HInftyMatrix m m) (x : HInftyCharacterSpace)
    (hx : ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
      0 < ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c‖ ^ 2 +
        ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖ ^ 2) :
    matrixKerDim (evalHInftyMatrixChar Θ x) ≤ k := by
  rw [← matrixKerDim_conjTranspose, matrixKerDim_def]
  let L : LinearMap.ker (Matrix.toLin' (evalHInftyMatrixChar Θ x)ᴴ) →ₗ[ℂ] (Fin k → ℂ) :=
    (Matrix.toLin' (evalHInftyMatrixChar F x)ᴴ).comp (Submodule.subtype _)
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    let c : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v.1
    have hFc : Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c = 0 := by
      ext j; exact congrFun hv j
    have hΘc : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c = 0 := by
      ext i; exact congrFun v.2 i
    have hlt := hx c fun h ↦ hv0 (Subtype.ext (congrArg WithLp.ofLp h)); simp [hFc, hΘc] at hlt
  exact (LinearMap.finrank_le_finrank_of_injective hL_inj).trans_eq (Module.finrank_fin_fun ℂ)

theorem bddAbove_range_matrixKerDim_evalHInftyMatrixChar {m : ℕ} (Θ : HInftyMatrix m m) :
    BddAbove (Set.range fun x : HInftyCharacterSpace ↦ matrixKerDim (evalHInftyMatrixChar Θ x)) :=
  ⟨m, by rintro _ ⟨x, rfl⟩; dsimp only; rw [matrixKerDim_def]
         exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)⟩

/-- **Proof of $(\ge)$ in Conjecture 2.13 (`unifn`, `framechu`, lines 808–834)**: for every rigid
$\Theta \in (H^\infty)^{m \times m}$, $\sup_{x \in \mathcal{M}(H^\infty)} \dim \ker \Theta(x)
\le \vartheta_+(S_\Theta)$. -/
theorem sSup_matrixKerDim_le_unilateralFrameNumberNat {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    sSup (Set.range fun x : HInftyCharacterSpace ↦ matrixKerDim (evalHInftyMatrixChar Θ x)) ≤
      unilateralFrameNumberNat (H := vecModelSpace Θ) (vecCompressedShift Θ) := by
  rw [unilateralFrameNumberNat_def]
  refine le_csInf ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ⟩ fun k hk ↦ ?_
  obtain ⟨F, hchar⟩ := (hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_char_pos hΘ).mp hk
  refine csSup_le ⟨_, ⟨Complex.evalCharacter ⟨0, Metric.mem_ball_self zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩; exact matrixKerDim_evalHInftyMatrixChar_le_of_char_pos F Θ x (hchar x)

/-- Block-diagonal extension of $H^\infty$ matrices (lines 843–864). -/
def blockDiagHInftyMatrix {m₁ m₂ k₁ k₂ : ℕ}
    (A : HInftyMatrix m₁ k₁) (B : HInftyMatrix m₂ k₂) : HInftyMatrix (m₁ + m₂) (k₁ + k₂) :=
  Matrix.of (Fin.addCases
    (fun i : Fin m₁ ↦ Fin.addCases (fun j : Fin k₁ ↦ A i j) (fun _ : Fin k₂ ↦ 0))
    (fun i : Fin m₂ ↦ Fin.addCases (fun _ : Fin k₁ ↦ 0) (fun j : Fin k₂ ↦ B i j)))

@[simp] theorem blockDiagHInftyMatrix_castAdd_castAdd {m₁ m₂ k₁ k₂ : ℕ}
    (A : HInftyMatrix m₁ k₁) (B : HInftyMatrix m₂ k₂) (i : Fin m₁) (j : Fin k₁) :
    blockDiagHInftyMatrix A B (Fin.castAdd m₂ i) (Fin.castAdd k₂ j) = A i j := by
  simp [blockDiagHInftyMatrix]
@[simp] theorem blockDiagHInftyMatrix_castAdd_natAdd {m₁ m₂ k₁ k₂ : ℕ}
    (A : HInftyMatrix m₁ k₁) (B : HInftyMatrix m₂ k₂) (i : Fin m₁) (j : Fin k₂) :
    blockDiagHInftyMatrix A B (Fin.castAdd m₂ i) (Fin.natAdd k₁ j) = 0 := by
  simp [blockDiagHInftyMatrix]
@[simp] theorem blockDiagHInftyMatrix_natAdd_castAdd {m₁ m₂ k₁ k₂ : ℕ}
    (A : HInftyMatrix m₁ k₁) (B : HInftyMatrix m₂ k₂) (i : Fin m₂) (j : Fin k₁) :
    blockDiagHInftyMatrix A B (Fin.natAdd m₁ i) (Fin.castAdd k₂ j) = 0 := by
  simp [blockDiagHInftyMatrix]
@[simp] theorem blockDiagHInftyMatrix_natAdd_natAdd {m₁ m₂ k₁ k₂ : ℕ}
    (A : HInftyMatrix m₁ k₁) (B : HInftyMatrix m₂ k₂) (i : Fin m₂) (j : Fin k₂) :
    blockDiagHInftyMatrix A B (Fin.natAdd m₁ i) (Fin.natAdd k₁ j) = B i j := by
  simp [blockDiagHInftyMatrix]

/-- **Reduction to Inner Matrices in Conjecture 2.13 (lines 853–864)**: if $(F_1, \Theta_1)$
satisfies `(2.8)`, then $F = \mathrm{diag}(F_1, I_{m_2})$ and
$\Theta = \mathrm{diag}(\Theta_1, 0_{m_2 \times m_2}) V$ satisfy `(2.8)` for any unitary $V$. -/
theorem char_pos_block_extension {m₁ m₂ k₁ : ℕ}
    (F₁ : HInftyMatrix m₁ k₁) (Θ₁ : HInftyMatrix m₁ m₁)
    (hchar₁ : ∀ x : HInftyCharacterSpace, ∀ c₁ : EuclideanSpace ℂ (Fin m₁), c₁ ≠ 0 →
      0 < ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F₁ x)ᴴ c₁‖ ^ 2 +
        ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ₁ x)ᴴ c₁‖ ^ 2)
    (V : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℂ) (hV : V * Vᴴ = 1) :
    let F := blockDiagHInftyMatrix F₁ (1 : HInftyMatrix m₂ m₂)
    let Θ := blockDiagHInftyMatrix Θ₁ (0 : HInftyMatrix m₂ m₂) * constHInftyMatrix V
    ∀ x : HInftyCharacterSpace, ∀ c : EuclideanSpace ℂ (Fin (m₁ + m₂)), c ≠ 0 →
      0 < ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c‖ ^ 2 +
        ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖ ^ 2 := by
  intro F Θ x c hc
  let c₁ : EuclideanSpace ℂ (Fin m₁) := WithLp.toLp 2 fun i : Fin m₁ ↦ c.ofLp (Fin.castAdd m₂ i)
  let c₂ : EuclideanSpace ℂ (Fin m₂) := WithLp.toLp 2 fun i : Fin m₂ ↦ c.ofLp (Fin.natAdd m₁ i)
  have hF_norm : ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F x)ᴴ c‖ ^ 2 =
      ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F₁ x)ᴴ c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, Matrix.conjTranspose_apply, Fin.sum_univ_add]
      have h2 : ∑ i : Fin m₂, star (evalHInftyMatrixChar F x (Fin.natAdd m₁ i) (Fin.castAdd m₂ j))
          * c.ofLp (Fin.natAdd m₁ i) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [F]
      rw [h2, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp [F, c₁]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, Matrix.conjTranspose_apply, Fin.sum_univ_add]
      rw [Finset.sum_eq_zero (fun i _ ↦ by simp [F]), zero_add, Finset.sum_eq_single j]
      · simp [F, c₂]
      · intro i _ hij; simp [F, Matrix.one_apply_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hΘ_norm : ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ₁ x)ᴴ c₁‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖ ^ 2 := by
    let Θ₀ := blockDiagHInftyMatrix Θ₁ (0 : HInftyMatrix m₂ m₂)
    have hunit : ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖ ^ 2 =
        ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ₀ x)ᴴ c‖ ^ 2 := by
      rw [show evalHInftyMatrixChar Θ x = evalHInftyMatrixChar Θ₀ x * V by
        dsimp [Θ, Θ₀]; rw [evalHInftyMatrixChar_mul, evalHInftyMatrixChar_constHInftyMatrix],
        Matrix.conjTranspose_mul]
      set u := Matrix.toEuclideanLin (evalHInftyMatrixChar Θ₀ x)ᴴ c
      rw [show Matrix.toEuclideanLin (Vᴴ * (evalHInftyMatrixChar Θ₀ x)ᴴ) c =
        Matrix.toEuclideanLin Vᴴ u by simp [u, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
        ← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_left,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_conjTranspose]
      have hVV : Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᴴ u) = u := by
        rw [show Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᴴ u) =
          Matrix.toEuclideanLin (V * Vᴴ) u by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
          hV]; simp [Matrix.toEuclideanLin]
      rw [hVV, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [hunit, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
    have h1 : (∑ j : Fin m₁,
        ‖(Matrix.toEuclideanLin (evalHInftyMatrixChar Θ₀ x)ᴴ c).ofLp (Fin.castAdd m₂ j)‖ ^ 2) =
        ∑ j : Fin m₁, ‖(Matrix.toEuclideanLin (evalHInftyMatrixChar Θ₁ x)ᴴ c₁).ofLp j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, Matrix.conjTranspose_apply, Fin.sum_univ_add]
      have hzero : ∑ i : Fin m₂, star (evalHInftyMatrixChar Θ₀ x (Fin.natAdd m₁ i)
          (Fin.castAdd m₂ j)) * c.ofLp (Fin.natAdd m₁ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Θ₀]
      rw [hzero, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Θ₀, c₁]
    rw [← h1]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hc₂ : c₂ = 0
  · have hc₁ : c₁ ≠ 0 := fun hc₁ ↦ hc <| by
      ext k; refine Fin.addCases (fun i ↦ congrFun (congrArg WithLp.ofLp hc₁) i)
        (fun i ↦ congrFun (congrArg WithLp.ofLp hc₂) i) k
    have h0 : ‖c₂‖ ^ 2 = 0 := by rw [hc₂, norm_zero, zero_pow two_ne_zero]
    linarith [hchar₁ x c₁ hc₁]
  · have hc₂_pos : 0 < ‖c₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₂)
    linarith [sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F₁ x)ᴴ c₁‖,
      sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ x)ᴴ c‖]

/-! ### Section 5: Example 2.14 (Interpolating Blaschke Determinant Case, lines 871–919) -/

private lemma norm_apply_sub_apply_le_of_hInfty'
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z a : Metric.ball (0 : ℂ) 1) :
    ‖f.1 z - f.1 a‖ ≤ 2 * (‖f‖ + 1) * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by
  let L : ℝ := ‖f‖ + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [norm_nonneg f]
  let g : ℂ → ℂ := fun w ↦ (L : ℂ)⁻¹ * Complex.bcfZeroExtend f.1 w
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := f.2.const_mul _
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w _ ↦ by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hL_pos.le, ← div_eq_inv_mul, div_lt_one hL_pos]
    exact (Complex.norm_bcfZeroExtend_le_norm f w).trans_lt (by dsimp only [L]; linarith)
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps z.2 a.2
  have hgz : ‖g z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hg_maps z.2
  have hga : ‖g a.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hg_maps a.2
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hgz.le hga
  have hden_le : ‖1 - starRingEnd ℂ (g a.1) * g z.1‖ ≤ 2 :=
    (norm_sub_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_conj]
      linarith [mul_le_mul hga.le hgz.le (norm_nonneg _) zero_le_one])
  have hg_diff_le : ‖g z.1 - g a.1‖ ≤ 2 * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_le_iff₀ hden_pos] at hsp
    calc ‖g z.1 - g a.1‖ ≤ TauCeti.pseudoHyperbolicExpr z.1 a.1 *
            ‖1 - starRingEnd ℂ (g a.1) * g z.1‖ := hsp
      _ ≤ TauCeti.pseudoHyperbolicExpr z.1 a.1 * 2 :=
          mul_le_mul_of_nonneg_left hden_le (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      _ = 2 * TauCeti.pseudoHyperbolicExpr z.1 a.1 := mul_comm _ _
  have hfg : ‖f.1 z - f.1 a‖ = L * ‖g z.1 - g a.1‖ := by
    dsimp only [g]
    rw [Complex.bcfZeroExtend_of_mem f.1 z.2, Complex.bcfZeroExtend_of_mem f.1 a.2, ← mul_sub,
      norm_mul, norm_inv, Complex.norm_of_nonneg hL_pos.le, ← mul_assoc,
      mul_inv_cancel₀ hL_pos.ne', one_mul]
  rw [hfg]
  calc L * ‖g z.1 - g a.1‖ ≤ L * (2 * TauCeti.pseudoHyperbolicExpr z.1 a.1) :=
        mul_le_mul_of_nonneg_left hg_diff_le hL_pos.le
    _ = 2 * L * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by ring

private lemma norm_char_le_of_blaschkeSubProd_eq_zero {ι : Type*} {z : ι → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) (A : Set ι)
    (g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ k ∈ A, ‖g.1 ⟨z k, hz.1 k⟩‖ ≤ M)
    {x : HInftyCharacterSpace}
    (hx : x (Complex.blaschkeSubProd 1 hz.isBlaschkeSeq A) = 0) :
    ‖x g‖ ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ', hδ'_pos, hsep'⟩ := hz.2
  let δ : ℝ := min δ' 1
  have hδ0 : 0 < δ := lt_min hδ'_pos zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsep_A : ∀ k : A,
      (Multipliable fun j : {j : A // j ≠ k} ↦
        TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1)) ∧
        δ ≤ ∏' j : {j : A // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1) := by
    intro k
    have hz_sub : Complex.IsBlaschkeSeq (fun j : {j : A // j ≠ k} ↦ z j.1.1) :=
      ⟨fun j ↦ hz.1 j.1.1,
        (hz.isBlaschkeSeq.2.subtype (fun i : ι ↦ i ∈ A)).subtype (fun j : A ↦ j ≠ k)⟩
    have hm_A : Multipliable (fun j : {j : A // j ≠ k} ↦
        TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1)) := by
      have hm1 := Complex.multipliable_pseudoHyperbolicExpr hz_sub (hz.1 k.1)
      simpa only [TauCeti.pseudoHyperbolicExpr_comm (z k.1)] using hm1
    refine ⟨hm_A, ge_of_tendsto hm_A.hasProd (Eventually.of_forall fun s ↦ ?_)⟩
    classical
    let emb : {j : A // j ≠ k} ↪ {j : ι // j ≠ k.1} :=
      ⟨fun j ↦ ⟨j.1.1, fun h ↦ j.2 (Subtype.ext h)⟩,
        fun j₁ j₂ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
    have hmap : (∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1)) =
        ∏ j ∈ s.map emb, TauCeti.pseudoHyperbolicExpr (z j.1) (z k.1) :=
      (Finset.prod_map s emb fun j ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k.1)).symm
    rw [hmap]
    obtain ⟨hm, hge⟩ := hsep' k.1
    have hle_s : (∏' j : {j : ι // j ≠ k.1}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k.1)) ≤
        ∏ j ∈ s.map emb, TauCeti.pseudoHyperbolicExpr (z j.1) (z k.1) :=
      le_of_tendsto hm.hasProd <| by
        filter_upwards [Filter.eventually_ge_atTop (s.map emb)] with t hst
        exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
          (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
            (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1 j.1)
            (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1 k.1)).le)
    exact ((min_le_left _ _).trans hge).trans hle_s
  let L : ℝ := ‖g‖ + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [norm_nonneg g]
  let r : ℝ := min (1 / 2) (ε / (2 * L))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  let η : ℝ := Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))
  have hη_pos : 0 < η := Real.exp_pos _
  let B_A := Complex.blaschkeSubProd 1 hz.isBlaschkeSeq A
  have hdisk : ∀ w : Metric.ball (0 : ℂ) 1,
      ‖g.1 w‖ ≤ (M + ε) + (‖g‖ / η) * ‖B_A.1 w‖ := fun w ↦ by
    by_cases hnear : ∃ k : A, TauCeti.pseudoHyperbolicExpr w.1 (z k.1) < r
    · rcases hnear with ⟨k, hdist⟩
      have hlip := norm_apply_sub_apply_le_of_hInfty' g w ⟨z k.1, hz.1 k.1⟩
      have h2Lr : 2 * L * r ≤ ε := by
        calc 2 * L * r ≤ 2 * L * (ε / (2 * L)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      have hdiff : ‖g.1 w - g.1 ⟨z k.1, hz.1 k.1⟩‖ ≤ ε :=
        hlip.trans ((mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans h2Lr)
      have htri := norm_sub_norm_le (g.1 w) (g.1 ⟨z k.1, hz.1 k.1⟩)
      have h1 : ‖g.1 w‖ ≤ M + ε := by linarith [hg k.1 k.2]
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · push Not at hnear
      have hB_ge : η ≤ ‖B_A.1 w‖ :=
        Complex.exp_le_norm_blaschkeSeqHInfty_of_sep 1 hδ0 hδ1 hr_pos (fun k : A ↦ hz.1 k.1)
          hsep_A hnear
      have hg_le : ‖g.1 w‖ ≤ (‖g‖ / η) * ‖B_A.1 w‖ := by
        calc ‖g.1 w‖ ≤ ‖g‖ := BoundedContinuousFunction.norm_coe_le_norm g.1 w
          _ = (‖g‖ / η) * η := (div_mul_cancel₀ ‖g‖ hη_pos.ne').symm
          _ ≤ (‖g‖ / η) * ‖B_A.1 w‖ :=
              mul_le_mul_of_nonneg_left hB_ge (div_nonneg (norm_nonneg g) hη_pos.le)
      exact hg_le.trans (le_add_of_nonneg_left (by positivity))
  have hclosed : IsClosed
      {y : HInftyCharacterSpace | ‖y g‖ ≤ (M + ε) + (‖g‖ / η) * ‖y B_A‖} :=
    isClosed_le (((WeakDual.eval_continuous g).comp continuous_subtype_val).norm)
      (continuous_const.add (continuous_const.mul
        (((WeakDual.eval_continuous B_A).comp continuous_subtype_val).norm)))
  have hrange : Set.range (Complex.evalCharacter (Ω := Metric.ball (0 : ℂ) 1)) ⊆
      {y : HInftyCharacterSpace | ‖y g‖ ≤ (M + ε) + (‖g‖ / η) * ‖y B_A‖} := by
    rintro _ ⟨w, rfl⟩; exact hdisk w
  have huniv := Complex.denseRange_evalCharacter_ball.closure_eq ▸
    closure_minimal hrange hclosed
  have hx_le : ‖x g‖ ≤ (M + ε) + (‖g‖ / η) * ‖x B_A‖ := huniv (Set.mem_univ x)
  have hx_B : x B_A = 0 := hx
  rw [hx_B, norm_zero, mul_zero, add_zero] at hx_le
  exact hx_le

private lemma exists_const_matrix_char_pos_at {m p : ℕ} (hm : 0 < m)
    (Θ : HInftyMatrix m m) (x : HInftyCharacterSpace)
    (hdim : matrixKerDim (evalHInftyMatrixChar Θ x) ≤ p) :
    ∃ (Fx : Matrix (Fin m) (Fin p) ℂ) (βx : ℝ), 0 < βx ∧
      ∀ y : HInftyCharacterSpace,
        frobNormSq (evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) < βx →
        ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
          0 < ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c‖ ^ 2 := by
  let A := evalHInftyMatrixChar Θ x
  let K := LinearMap.ker (Matrix.toEuclideanLin Aᴴ)
  let r := Module.finrank ℂ K
  have hrp : r ≤ p := by
    dsimp [r, K]
    rw [← finrank_ker_toLin'_eq_toEuclideanLin Aᴴ, ← matrixKerDim_def, matrixKerDim_conjTranspose]
    exact hdim
  let b : OrthonormalBasis (Fin r) ℂ K := stdOrthonormalBasis ℂ K
  let Fx : Matrix (Fin m) (Fin p) ℂ := Matrix.of fun i s ↦
    if hs : s.1 < r then (b ⟨s.1, hs⟩ : K).1.ofLp i else 0
  have hpos_x : ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
      0 < ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 + ‖Matrix.toEuclideanLin Aᴴ c‖ ^ 2 := by
    intro c hc
    by_cases hAc : Matrix.toEuclideanLin Aᴴ c = 0
    · have hcK : c ∈ K := hAc
      have hcK_ne : (⟨c, hcK⟩ : K) ≠ 0 := fun h0 ↦ hc (congrArg Subtype.val h0)
      have hrepr_ne : b.repr ⟨c, hcK⟩ ≠ 0 := b.repr.map_ne_zero_iff.mpr hcK_ne
      have hex_j : ∃ j : Fin r, ⟪b j, ⟨c, hcK⟩⟫_ℂ ≠ 0 := by
        by_contra! hall
        apply hrepr_ne
        ext j
        rw [b.repr_apply_apply, hall j]; rfl
      obtain ⟨j, hj⟩ := hex_j
      let s : Fin p := ⟨j.1, j.2.trans_le hrp⟩
      have hFs_ne : (Matrix.toEuclideanLin Fxᴴ c).ofLp s ≠ 0 := by
        have hcoord : (Matrix.toEuclideanLin Fxᴴ c).ofLp s = ⟪b j, ⟨c, hcK⟩⟫_ℂ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            WithLp.ofLp_toLp, Matrix.conjTranspose_apply, Fx, Matrix.of_apply, s, j.2,
            ↓reduceDIte, Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcoord]; exact hj
      have hF_ne : Matrix.toEuclideanLin Fxᴴ c ≠ 0 := fun h0 ↦
        hFs_ne (congrFun (congrArg WithLp.ofLp h0) s)
      have hF_pos : 0 < ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hF_ne)
      linarith [sq_nonneg ‖Matrix.toEuclideanLin Aᴴ c‖]
    · have hA_pos : 0 < ‖Matrix.toEuclideanLin Aᴴ c‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hAc)
      linarith [sq_nonneg ‖Matrix.toEuclideanLin Fxᴴ c‖]
  let S : Set (EuclideanSpace ℂ (Fin m)) := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  let φ : EuclideanSpace ℂ (Fin m) → ℝ := fun c ↦
    ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 + ‖Matrix.toEuclideanLin Aᴴ c‖ ^ 2
  have hφ_cont : Continuous φ :=
    (((Matrix.toEuclideanLin Fxᴴ).continuous_of_finiteDimensional.norm).pow 2).add
      (((Matrix.toEuclideanLin Aᴴ).continuous_of_finiteDimensional.norm).pow 2)
  obtain ⟨u_min, hu_mem, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont.continuousOn
  have hu_norm : ‖u_min‖ = 1 := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hu_mem
  have hu_ne : u_min ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hβ_pos : 0 < φ u_min := hpos_x u_min hu_ne
  refine ⟨Fx, φ u_min, hβ_pos, fun y hy c hc ↦ ?_⟩
  by_contra! hle
  have hFc0 : Matrix.toEuclideanLin Fxᴴ c = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c‖])
      (sq_nonneg _)))
  have hΘyc0 : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg ‖Matrix.toEuclideanLin Fxᴴ c‖])
      (sq_nonneg _)))
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : EuclideanSpace ℂ (Fin m) := (‖c‖⁻¹ : ℂ) • c
  have hu_S : u ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg c), inv_mul_cancel₀ hc_pos.ne']
  have hFu0 : Matrix.toEuclideanLin Fxᴴ u = 0 := by
    dsimp [u]; rw [map_smul, hFc0, smul_zero]
  have hΘyu0 : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ u = 0 := by
    dsimp [u]; rw [map_smul, hΘyc0, smul_zero]
  have hAu_eq : Matrix.toEuclideanLin Aᴴ u =
      -Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y - A)ᴴ u := by
    have hsub : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y - A)ᴴ u =
        Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ u - Matrix.toEuclideanLin Aᴴ u := by
      rw [Matrix.conjTranspose_sub, map_sub, LinearMap.sub_apply]
    rw [hsub, hΘyu0, zero_sub, neg_neg]
  have hmin_u : φ u_min ≤ φ u := hu_min hu_S
  have hφu_le : φ u ≤ frobNormSq (evalHInftyMatrixChar Θ y - A) := by
    dsimp [φ]
    rw [hFu0, norm_zero, zero_pow two_ne_zero, zero_add, hAu_eq, norm_neg]
    have h1 := norm_toEuclideanLin_sq_le_frobNormSq (evalHInftyMatrixChar Θ y - A)ᴴ u
    have hu1 : ‖u‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hu_S
    rw [frobNormSq_conjTranspose, hu1, one_pow, mul_one] at h1
    exact h1
  linarith

private lemma exists_countable_uniformlySeparated_of_isInterpolatingBlaschke'
    {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB : Complex.IsInterpolatingBlaschkeElement B) :
    ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ)
      (hz : Complex.IsUniformlySeparatedSeq z),
      B = Complex.blaschkeSeqHInfty u hz.isBlaschkeSeq := by
  rcases hB with ⟨u, s, hs, rfl⟩ | ⟨u, z, hz, rfl⟩
  · classical
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let z : Fin (Fintype.card s) → ℂ := fun i ↦ (e i).1
    have hz_ball : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact hs (e i).1 (Finset.mem_val.mpr (e i).2)
    have hz_inj : Function.Injective z := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hz := Complex.isUniformlySeparatedSeq_of_finite_of_injective hz_ball hz_inj
    obtain ⟨u', hA', heq⟩ := Complex.blaschkeSeqHInfty_eq_finiteBlaschkeHInfty 1 hz.isBlaschkeSeq
    have hmap : Finset.univ.val.map z = s.val := by
      have himg : (Finset.univ.image z) = s := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, z]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      have hval : (Finset.univ.image z).val = s.val := congrArg Finset.val himg
      rw [← hval, Finset.image_val, Multiset.dedup_eq_self.mpr (Finset.univ.nodup.map hz_inj)]
    let v : Circle := u * u'⁻¹
    refine ⟨Fin (Fintype.card s), inferInstance, v, z, hz, Subtype.ext ?_⟩
    ext w
    have h1 := congrArg (fun f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ f.1 w) heq
    simp only [Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def, Circle.coe_one,
      one_mul, Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_def, hmap] at h1 ⊢
    rw [h1]
    have hcoe : (v : ℂ) * (u' : ℂ) = (u : ℂ) := by
      dsimp only [v]
      rw [Circle.coe_mul, mul_assoc, Circle.coe_inv_eq_conj, mul_comm (conj (u' : ℂ)),
        Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, mul_one]
    calc (u : ℂ) * (Multiset.map (fun a ↦ Complex.blaschkeFactor a w.1) s.val).prod
        = ((v : ℂ) * (u' : ℂ)) *
            (Multiset.map (fun a ↦ Complex.blaschkeFactor a w.1) s.val).prod := by rw [hcoe]
      _ = (v : ℂ) *
            ((u' : ℂ) * (Multiset.map (fun a ↦ Complex.blaschkeFactor a w.1) s.val).prod) := by
          ring
  · exact ⟨ℕ, inferInstance, u, z, hz, rfl⟩

/-- **Example 2.14 (Interpolating Blaschke Determinant Case, lines 871–919 of
`arXiv:2203.01301v3`)**: if $\Theta \in (H^\infty)^{m \times m}$ is a rigid matrix such that
$u := \det \Theta$ is an interpolating Blaschke product, then Conjecture 2.13
(`UnilateralFrameNumberConjectureFor Θ`) holds:
$$\vartheta_+(S_\Theta) = \sup_{x \in \mathcal{M}(H^\infty)} \dim \ker \Theta(x).$$ -/
theorem unilateralFrameNumberConjectureFor_of_isInterpolatingBlaschkeElement_det
    {m : ℕ} {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    (hu : Complex.IsInterpolatingBlaschkeElement (hardyMultiplierToHInfty Θ.det)) :
    UnilateralFrameNumberConjectureFor Θ := by
  classical
  rw [unilateralFrameNumberConjectureFor_def]
  let p : ℕ := sSup (Set.range fun x : HInftyCharacterSpace ↦
    matrixKerDim (evalHInftyMatrixChar Θ x))
  refine le_antisymm ?_ (sSup_matrixKerDim_le_unilateralFrameNumberNat hΘ)
  rw [unilateralFrameNumberNat_def]
  refine Nat.sInf_le ((hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_char_pos hΘ).mpr ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun _ c hc ↦ False.elim (hc (Subsingleton.elim c 0))⟩
  have hdim_le : ∀ x : HInftyCharacterSpace, matrixKerDim (evalHInftyMatrixChar Θ x) ≤ p :=
    fun x ↦ le_csSup (bddAbove_range_matrixKerDim_evalHInftyMatrixChar Θ) ⟨x, rfl⟩
  choose Fx βx hβx_pos hFx_pos using fun x : HInftyCharacterSpace ↦
    exists_const_matrix_char_pos_at hm Θ x (hdim_le x)
  let rx : HInftyCharacterSpace → ℝ := fun x ↦
    Real.sqrt (βx x / (2 * ((m : ℝ) ^ 2 + 1)))
  have hrx_pos : ∀ x : HInftyCharacterSpace, 0 < rx x := fun x ↦
    Real.sqrt_pos.mpr (div_pos (hβx_pos x) (by positivity))
  have hrx_sq_lt : ∀ x : HInftyCharacterSpace, (m : ℝ) ^ 2 * rx x ^ 2 < βx x := fun x ↦ by
    dsimp [rx]
    rw [Real.sq_sqrt (div_nonneg (hβx_pos x).le (by positivity)),
      mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm (βx x)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (hβx_pos x)
  let Ux : HInftyCharacterSpace → Set HInftyCharacterSpace := fun x ↦
    {y : HInftyCharacterSpace |
      ∀ i l : Fin m, ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ < rx x}
  have hUx_open : ∀ x : HInftyCharacterSpace, IsOpen (Ux x) := fun x ↦ by
    have heq : Ux x = ⋂ i : Fin m, ⋂ l : Fin m,
        {y : HInftyCharacterSpace |
          ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ < rx x} := by
      ext y; simp only [Ux, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun l ↦
      isOpen_lt (((continuous_evalHInftyChar (Θ i l)).sub continuous_const).norm) continuous_const
  have hUx_self : ∀ x : HInftyCharacterSpace, x ∈ Ux x := fun x _ _ ↦ by
    rw [sub_self, norm_zero]; exact hrx_pos x
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hUx_self x⟩)
  obtain ⟨ι, _, u₀, z, hz, hu_eq⟩ :=
    exists_countable_uniformlySeparated_of_isInterpolatingBlaschke' hu
  have hex_idx : ∀ k : ι, ∃ x ∈ t, Complex.evalCharacter ⟨z k, hz.1 k⟩ ∈ Ux x := fun k ↦ by
    obtain ⟨x, hx⟩ :=
      Set.mem_iUnion.mp (ht_cov (Set.mem_univ (Complex.evalCharacter ⟨z k, hz.1 k⟩)))
    obtain ⟨hxt, hxU⟩ := Set.mem_iUnion.mp hx
    exact ⟨x, hxt, hxU⟩
  choose idx hidx_mem hidx_Ux using hex_idx
  let A : HInftyCharacterSpace → Set ι := fun x ↦ {k : ι | idx k = x}
  have hA_disj : (t : Set HInftyCharacterSpace).Pairwise (Function.onFun Disjoint A) := by
    intro x₁ _ x₂ _ hne
    change Disjoint (A x₁) (A x₂)
    rw [Set.disjoint_left]
    intro k hk₁ hk₂; exact hne (hk₁.symm.trans hk₂)
  have hA_union : (⋃ x ∈ t, A x) = Set.univ := by
    ext k; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq]
    exact ⟨idx k, hidx_mem k, rfl⟩
  have hu_prod : hardyMultiplierToHInfty Θ.det =
      algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (u₀ : ℂ) *
        ∏ x ∈ t, Complex.blaschkeSubProd 1 hz.isBlaschkeSeq (A x) := by
    rw [hu_eq, ← Complex.blaschkeSubProd_univ u₀ hz.isBlaschkeSeq, ← hA_union]
    exact Complex.blaschkeSubProd_finset_biUnion u₀ hz.isBlaschkeSeq t A hA_disj
  obtain ⟨δ, hδ_pos, hsep⟩ := hz.2
  let S_z : Set ℂ := Set.range z
  have hS_ball : S_z ⊆ Metric.ball (0 : ℂ) 1 := by rintro _ ⟨k, rfl⟩; exact hz.1 k
  have hS_sep : ∀ F_set : Finset ℂ, (↑F_set : Set ℂ) ⊆ S_z → ∀ a ∈ F_set,
      δ ≤ ∏ b ∈ F_set.erase a, TauCeti.pseudoHyperbolicExpr b a := by
    intro F_set hFS a haF
    rcases hFS haF with ⟨k, hzk⟩
    obtain ⟨hm_k, hge_k⟩ := hsep k
    have hlift : ∀ b ∈ F_set.erase a, ∃ i : {i : ι // i ≠ k}, z i.1 = b := fun b hb ↦ by
      rcases hFS (Finset.mem_of_mem_erase hb) with ⟨i, rfl⟩
      exact ⟨⟨i, fun hik ↦ (Finset.ne_of_mem_erase hb) (by rw [hik, hzk])⟩, rfl⟩
    choose lift hlift_eq using fun b : F_set.erase a ↦ hlift b.1 b.2
    have hlift_inj : Function.Injective lift := fun b₁ b₂ h ↦ Subtype.ext (by
      rw [← hlift_eq b₁, ← hlift_eq b₂, h])
    let T_set : Finset {i : ι // i ≠ k} := Finset.univ.image lift
    have hprod_eq : ∏ b ∈ F_set.erase a, TauCeti.pseudoHyperbolicExpr b a =
        ∏ i ∈ T_set, TauCeti.pseudoHyperbolicExpr (z i.1) (z k) := by
      rw [Finset.prod_image (fun x _ y _ h ↦ hlift_inj h),
        ← Finset.prod_coe_sort (F_set.erase a)]
      exact Finset.prod_congr rfl fun b _ ↦ by rw [hlift_eq b, hzk]
    rw [hprod_eq]
    have hle_T : (∏' i : {i : ι // i ≠ k}, TauCeti.pseudoHyperbolicExpr (z i.1) (z k)) ≤
        ∏ i ∈ T_set, TauCeti.pseudoHyperbolicExpr (z i.1) (z k) :=
      le_of_tendsto hm_k.hasProd <| by
        filter_upwards [Filter.eventually_ge_atTop T_set] with s hTs
        exact Finset.prod_le_prod_of_subset_of_le_one₀ hTs
          (fun i _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (fun i _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
            (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1 i.1)
            (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1 k)).le)
    exact hge_k.trans hle_T
  have hex_entry : ∀ (i : Fin m) (s : Fin p),
      ∃ f_is : TauCeti.hardyMultiplierAlgebra,
        ∀ k : ι, (hardyMultiplierToHInfty f_is).1 ⟨z k, hz.1 k⟩ = Fx (idx k) i s := by
    intro i s
    let M_is : ℝ := ∑ x ∈ t, ‖Fx x i s‖
    have hM_nn : 0 ≤ M_is := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    let w_is : ℂ → ℂ := fun ζ ↦
      if h : ∃ k : ι, z k = ζ then Fx (idx (Classical.choose h)) i s else 0
    have hw_eq : ∀ k : ι, w_is (z k) = Fx (idx k) i s := fun k ↦ by
      have hex : ∃ j : ι, z j = z k := ⟨k, rfl⟩
      simp only [w_is, hex, ↓reduceDIte]
      rw [hz.injective (Classical.choose_spec hex)]
    have hw_bd : ∀ ζ ∈ S_z, ‖w_is ζ‖ ≤ M_is := by
      rintro _ ⟨k, rfl⟩; rw [hw_eq k]
      exact Finset.single_le_sum (fun x _ ↦ norm_nonneg (Fx x i s)) (hidx_mem k)
    obtain ⟨h_is, hh_eq, _⟩ :=
      Complex.exists_hInfty_apply_eq_of_finset_prod_ge hS_ball hδ_pos hM_nn hS_sep hw_bd
    refine ⟨hardyMultiplierToHInfty.symm h_is, fun k ↦ ?_⟩
    rw [AlgEquiv.apply_symm_apply, hh_eq (z k) ⟨k, rfl⟩, hw_eq k]
  choose F_entry hF_entry using hex_entry
  let F : HInftyMatrix m p := Matrix.of F_entry
  refine ⟨F, fun y c hc ↦ ?_⟩
  by_cases hdet : evalHInftyChar Θ.det y = 0
  · have hy_prod : y (hardyMultiplierToHInfty Θ.det) = 0 := by rwa [← evalHInftyChar_def]
    rw [hu_prod, map_mul, map_prod, AlgHomClass.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, mul_eq_zero,
      or_iff_right (Circle.coe_ne_zero u₀), Finset.prod_eq_zero_iff] at hy_prod
    rcases hy_prod with ⟨x, _, hy_Ax⟩
    have hFy_eq : evalHInftyMatrixChar F y = Fx x := by
      ext i s
      rw [evalHInftyMatrixChar_apply, ← sub_eq_zero, ← norm_eq_zero]
      let g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
        hardyMultiplierToHInfty (F i s - algebraMap ℂ _ (Fx x i s))
      have hy_g : ‖y g‖ = ‖evalHInftyChar (F i s) y - Fx x i s‖ := by
        dsimp [g]; rw [← evalHInftyChar_def, evalHInftyChar_sub, evalHInftyChar_algebraMap]
      rw [← hy_g]
      refine le_antisymm (norm_char_le_of_blaschkeSubProd_eq_zero hz (A x) g le_rfl
        (fun k hk ↦ ?_) hy_Ax) (norm_nonneg _)
      have hk_eq : idx k = x := hk
      dsimp [g, F]; rw [map_sub, AlgHomClass.commutes]
      change ‖(hardyMultiplierToHInfty (F_entry i s)).1 ⟨z k, hz.1 k⟩ - Fx x i s‖ ≤ 0
      rw [hF_entry i s k, hk_eq, sub_self, norm_zero]
    have hfrob_lt : frobNormSq (evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) < βx x := by
      have hentry_le : ∀ i l : Fin m,
          ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ ≤ rx x := fun i l ↦ by
        let g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
          hardyMultiplierToHInfty (Θ i l - algebraMap ℂ _ (evalHInftyChar (Θ i l) x))
        have hy_g : ‖y g‖ = ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ := by
          dsimp [g]; rw [← evalHInftyChar_def, evalHInftyChar_sub, evalHInftyChar_algebraMap]
        rw [← hy_g]
        refine norm_char_le_of_blaschkeSubProd_eq_zero hz (A x) g (hrx_pos x).le
          (fun k hk ↦ ?_) hy_Ax
        have hk_Ux : Complex.evalCharacter ⟨z k, hz.1 k⟩ ∈ Ux x := hk ▸ hidx_Ux k
        have hlt := hk_Ux i l
        dsimp [g]; rw [map_sub, AlgHomClass.commutes]
        have heval :
            (hardyMultiplierToHInfty (Θ i l) -
              algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
                (evalHInftyChar (Θ i l) x)).1 ⟨z k, hz.1 k⟩ =
            evalHInftyChar (Θ i l) (Complex.evalCharacter ⟨z k, hz.1 k⟩) -
              evalHInftyChar (Θ i l) x := by
          rw [evalHInftyChar_def (Θ i l) (Complex.evalCharacter ⟨z k, hz.1 k⟩),
            Complex.evalCharacter_apply]; rfl
        rw [heval]
        exact hlt.le
      have hfrob_le : frobNormSq (evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) ≤
          (m : ℝ) ^ 2 * rx x ^ 2 := by
        dsimp [frobNormSq]
        calc (∑ i : Fin m, ∑ l : Fin m,
              ‖(evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) i l‖ ^ 2)
            ≤ ∑ _i : Fin m, ∑ _l : Fin m, rx x ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ by
                simp only [Matrix.sub_apply, evalHInftyMatrixChar_apply]
                exact (sq_le_sq₀ (norm_nonneg _) (hrx_pos x).le).mpr (hentry_le i l)
          _ = (m : ℝ) ^ 2 * rx x ^ 2 := by simp [Finset.sum_const, sq]; ring
      exact hfrob_le.trans_lt (hrx_sq_lt x)
    rw [hFy_eq]
    exact hFx_pos x y hfrob_lt c hc
  · rw [evalHInftyChar_det] at hdet
    have hΘc_ne : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c ≠ 0 := by
      intro h0
      have hv : (evalHInftyMatrixChar Θ y)ᴴ *ᵥ c.ofLp = 0 := congrArg WithLp.ofLp h0
      have hadj := congrArg ((evalHInftyMatrixChar Θ y)ᴴ.adjugate *ᵥ ·) hv
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.det_conjTranspose,
        smul_eq_zero] at hadj
      rcases hadj with hdet0 | hc0
      · exact hdet (star_eq_zero.mp hdet0)
      · exact hc (by ext i; exact congrFun hc0 i)
    have hpos : 0 < ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hΘc_ne)
    linarith [sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F y)ᴴ c‖]

end Papers.arxiv_2203_01301
