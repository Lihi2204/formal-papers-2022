module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Geometry.IsotropicConvex.GaussianSandwiched
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIntegration
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta
public import Papers.arxiv_2208_05405.Defs
public import Papers.arxiv_2208_05405.IntegralRepresentation
public import Papers.arxiv_2208_05405.SubspacePoints

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Main Algorithm and FPRAS for the Theta Function (Sections 1.2, 2.1, 2.2, and 3.2–3.3)

This module formalizes Section 1.2 (Gram determinant and shortest nonzero vector attainment),
Section 3.2 (spectral square-root factorization, infinite-product truncation tail bounds, and
Gaussian-sandwiched log-concavity of the truncated integrand), Theorem 3.3 (FPRAS for the
character-modulated and unshifted theta functions in `(2.1.1)` and `(2.1.2)`), Section 2.1
(reciprocal FPRAS for shifted theta functions in `(2.1.3)` and `(2.1.4)`), and the algorithmic
subspace theta approximation of Section 2.2 / Example 5.2 from Alexander Barvinok,
*Computing the theta function* (`arXiv:2208.05405`).

All results in this module (including the randomized oracle complexity theorems via
`MeasureTheory.exists_logConcave_integration` and
`MeasureTheory.exists_amplified_logConcave_integration`, derived from
`MeasureTheory.lovasz_vempala_logConcave_integration`) are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) unconditionally with zero custom axioms.
-/

namespace Papers.arxiv_2208_05405

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Real InnerProductSpace Matrix.Norms.L2Operator Topology

public section

/-! ## Section 1.2: Lattice Covolume vs. Gram Determinant and Shortest Nonzero Vector -/

/-- Section 1.2 (`det Λ = √det B`): for any full `ℤ`-lattice `Λ ⊂ ℝⁿ` and any `ℤ`-basis `u` of
`Λ`, `ZLattice.covolume Λ` equals `√(det (Matrix.gram ℝ u))`. -/
theorem covolume_eq_sqrt_det_gram {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (u : Module.Basis (Fin n) ℤ Λ) :
    ZLattice.covolume Λ =
      Real.sqrt (Matrix.gram ℝ fun i : Fin n ↦ (u i : EuclideanSpace ℝ (Fin n))).det := by
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := u.ofZLatticeBasis ℝ Λ
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hspan : Submodule.span ℤ (Set.range b) = Λ := u.ofZLatticeBasis_span ℝ Λ
  have hfund : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain b) volume := by
    have h := ZSpan.isAddFundamentalDomain b volume
    rwa [hspan] at h
  have hvol_o : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    have hfund_o :
        IsAddFundamentalDomain (stdZLattice n) (ZSpan.fundamentalDomain o.toBasis) volume := by
      rw [stdZLattice_def]
      exact ZSpan.isAddFundamentalDomain o.toBasis volume
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain (stdZLattice n) volume hfund_o,
      covolume_stdZLattice n]
  have hcov : ZLattice.covolume Λ = |o.toBasis.det b| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfund,
      ZSpan.measureReal_fundamentalDomain b volume o.toBasis, hvol_o, mul_one]
  let M : Matrix (Fin n) (Fin n) ℝ := o.toBasis.toMatrix b
  have hgram :
      Matrix.gram ℝ (fun i : Fin n ↦ (u i : EuclideanSpace ℝ (Fin n))) = Mᵀ * M := by
    ext i j
    rw [Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hMk : ∀ r : Fin n, M k r = (u r : EuclideanSpace ℝ (Fin n)) k := fun r ↦ by
      dsimp [M, b]
      rw [Module.Basis.toMatrix_apply, u.ofZLatticeBasis_apply ℝ Λ r]
      change (o.repr (u r : EuclideanSpace ℝ (Fin n))) k = _
      simp [o]
    rw [Matrix.transpose_apply, hMk i, hMk j, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcov, Module.Basis.det_apply, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq,
    Real.sqrt_sq_eq_abs]

/-- Section 1.2 (`λ(Λ) = min_{u ∈ Λ \ {0}} ‖u‖`): every discrete full `ℤ`-lattice `Λ` in
`EuclideanSpace ℝ (Fin n)` with `0 < n` admits a shortest nonzero lattice vector. -/
theorem exists_min_norm_nonzero_mem {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ u₀ ∈ Λ, u₀ ≠ 0 ∧ ∀ u ∈ Λ, u ≠ 0 → ‖u₀‖ ≤ ‖u‖ := by
  let b := Module.Free.chooseBasis ℤ Λ
  have hfin : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = n := by
    have h1 := Module.finrank_eq_card_basis (b.ofZLatticeBasis ℝ Λ)
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  have _hne : Nonempty (Module.Free.ChooseBasisIndex ℤ Λ) :=
    Fintype.card_pos_iff.mp (by omega)
  let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex ℤ Λ)
  have hb_nz : (b i₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0
    exact (b.linearIndependent.ne_zero i₀) (Subtype.ext h0)
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Λ : Set (EuclideanSpace ℝ (Fin n))) \ {0}
  have hS_ne : S.Nonempty := ⟨(b i₀ : EuclideanSpace ℝ (Fin n)), ⟨(b i₀).2, hb_nz⟩⟩
  have hΛ_closed : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
    Λ.toAddSubgroup.isClosed_of_discreteTopology
  have hS_closed : IsClosed S := by
    have hc_sub : IsClosed ({(0 : Λ)}ᶜ : Set Λ) := isClosed_compl_iff.mpr (isOpen_discrete _)
    obtain ⟨F, hF_closed, hF_pre⟩ := isClosed_induced_iff.mp hc_sub
    have hEq : S = (Λ : Set (EuclideanSpace ℝ (Fin n))) ∩ F := by
      ext x
      simp only [S, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨hx, hne⟩
        refine ⟨hx, ?_⟩
        have hmem : (⟨x, hx⟩ : Λ) ∈ ({(0 : Λ)}ᶜ : Set Λ) := fun h0 ↦
          hne (congrArg Subtype.val h0)
        rw [← hF_pre] at hmem
        exact hmem
      · rintro ⟨hx, hxF⟩
        refine ⟨hx, fun h0 ↦ ?_⟩
        have hmem : (⟨x, hx⟩ : Λ) ∈ Subtype.val ⁻¹' F := hxF
        rw [hF_pre] at hmem
        exact hmem (Subtype.ext h0)
    rw [hEq]
    exact hΛ_closed.inter hF_closed
  obtain ⟨u₀, hu₀, hdist⟩ :=
    hS_closed.exists_infDist_eq_dist hS_ne (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨u₀, hu₀.1, hu₀.2, fun u hu hne ↦ ?_⟩
  have hle := Metric.infDist_le_dist_of_mem (show u ∈ S from ⟨hu, hne⟩)
    (x := (0 : EuclideanSpace ℝ (Fin n)))
  rw [hdist, dist_zero_left, dist_zero_left] at hle
  exact hle

/-! ## Section 3.2: Spectral Square-Root Factorization `B = s I + (1/2) Aᵀ A` -/

/-- Explicit `n × n` matrix `A` satisfying `B - s I = (1/2) Aᵀ A` when `s I ≼ B`, constructed via
the unitary spectral decomposition of `B - s I`. -/
@[nolint defsWithUnderscore]
noncomputable def thetaFactorMatrix {n : ℕ} (s : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let C : Matrix (Fin n) (Fin n) ℝ := B - s • 1
  if hH : C.IsHermitian then
    Matrix.diagonal (fun i ↦ Real.sqrt (2 * hH.eigenvalues i)) *
      star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  else 0

theorem thetaFactorMatrix_def {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    thetaFactorMatrix s B =
      (let C : Matrix (Fin n) (Fin n) ℝ := B - s • 1
      if hH : C.IsHermitian then
        Matrix.diagonal (fun i ↦ Real.sqrt (2 * hH.eigenvalues i)) *
          star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      else 0) := by
  rfl

/-- Section 3.2 factorization: if `s I ≼ B`, then `A = thetaFactorMatrix s B` satisfies
`Aᵀ * A = 2 • (B - s • 1)` and `B = s • 1 + (1 / 2) • (Aᵀ * A)`. -/
theorem thetaFactorMatrix_transpose_mul_self {n : ℕ} {s : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hlo : loewnerLE (s • 1) B) :
    let A := thetaFactorMatrix s B
    Aᵀ * A = (2 : ℝ) • (B - s • 1) ∧
      B = s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A) := by
  intro A
  let C : Matrix (Fin n) (Fin n) ℝ := B - s • 1
  have hC : C.PosSemidef := loewnerLE_iff.mp hlo
  have hH : C.IsHermitian := hC.isHermitian
  have hA : A = Matrix.diagonal (fun i ↦ Real.sqrt (2 * hH.eigenvalues i)) *
      star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp [A, thetaFactorMatrix]
    rw [dite_eq_left_of_eq_true (eq_true hH)]
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (2 * hH.eigenvalues i))
  have hAT : Aᵀ = U * D := by
    rw [hA, Matrix.transpose_mul]
    have hUtr : (star U)ᵀ = U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    have hDtr : Dᵀ = D := Matrix.diagonal_transpose _
    rw [hUtr, hDtr]
  have hDD : D * D = (2 : ℝ) • Matrix.diagonal hH.eigenvalues := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hnn : 0 ≤ 2 * hH.eigenvalues i :=
        mul_nonneg two_pos.le (hC.eigenvalues_nonneg i)
      rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      exact Real.mul_self_sqrt hnn
    · simp [hij]
  have hspec : U * Matrix.diagonal hH.eigenvalues * star U = C := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem.symm
  have hATA : Aᵀ * A = (2 : ℝ) • C := by
    calc Aᵀ * A
        = (U * D) * (D * star U) := by rw [hAT, hA]
      _ = U * (D * D) * star U := by simp only [Matrix.mul_assoc]
      _ = U * ((2 : ℝ) • Matrix.diagonal hH.eigenvalues) * star U := by rw [hDD]
      _ = (2 : ℝ) • (U * Matrix.diagonal hH.eigenvalues * star U) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (2 : ℝ) • C := by rw [hspec]
  refine ⟨hATA, ?_⟩
  rw [hATA, smul_smul]
  norm_num
  dsimp [C]
  abel

/-- Under spectral condition `(2.1.1)` (`InDirectThetaRange s B`), `A = thetaFactorMatrix s B`
satisfies `B = s I + (1/2) Aᵀ A` and
`‖Aᵀ * A‖ ≤ (1/2) e^s (1 - e^{-s})^2 (1 - e^{-2s})`. -/
theorem thetaFactorMatrix_spec {n : ℕ} {s : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : InDirectThetaRange s B) :
    let A := thetaFactorMatrix s B
    B = s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A) ∧
      ‖Aᵀ * A‖ ≤
        (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)) := by
  intro A
  obtain ⟨hs, _hB, hlo, hhi⟩ := inDirectThetaRange_iff.mp h
  obtain ⟨hATA, hB_eq⟩ := thetaFactorMatrix_transpose_mul_self hlo
  refine ⟨hB_eq, ?_⟩
  let α : ℝ := Real.exp s / 4 * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s))
  have hα_nn : 0 ≤ α := by
    dsimp [α]
    have h1 : 0 ≤ 1 - Real.exp (-s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2 : 0 ≤ 1 - Real.exp (-2 * s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    positivity
  have hC_hi : loewnerLE (B - s • 1) (α • 1) := by
    rw [loewnerLE_iff] at hhi ⊢
    have heq : α • (1 : Matrix (Fin n) (Fin n) ℝ) - (B - s • 1) =
        directThetaUpper s • (1 : Matrix (Fin n) (Fin n) ℝ) - B := by
      have hsum : α + s = directThetaUpper s := by
        rw [directThetaUpper_apply]
        dsimp [α]
        ring
      rw [← hsum, add_smul]
      abel
    rwa [heq]
  have hnormC : ‖B - s • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ α :=
    opNorm_le_of_posSemidef_of_loewnerLE_smul_one (loewnerLE_iff.mp hlo) hC_hi hα_nn
  rw [hATA, norm_smul, Real.norm_of_nonneg two_pos.le]
  calc 2 * ‖B - s • (1 : Matrix (Fin n) (Fin n) ℝ)‖
      ≤ 2 * α := mul_le_mul_of_nonneg_left hnormC two_pos.le
    _ = (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)) := by
        dsimp [α]; ring

/-! ## Section 3.2: Logarithmic Tail Inequalities and Truncation Bounds -/

/-- Section 3.2 (`|ln(1 + x)| ≤ 2 |x|` for `-0.5 ≤ x ≤ 0.5`). -/
theorem abs_log_one_add_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lo : -1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1x_pos : 0 < 1 + x := by linarith
  have hupper : Real.log (1 + x) ≤ 2 * |x| := by
    have h1 : Real.log (1 + x) ≤ x := by
      simpa using Real.log_le_sub_one_of_pos h1x_pos
    linarith [le_abs_self x, abs_nonneg x]
  have hlower : -(2 * |x|) ≤ Real.log (1 + x) := by
    by_cases hx0 : 0 ≤ x
    · have hlog0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      linarith [abs_nonneg x]
    · push Not at hx0
      let u : ℝ := -x
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_le : u ≤ 1 / 2 := by dsimp [u]; linarith
      have habs : |x| = u := by dsimp [u]; rw [abs_of_neg hx0]
      have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) := by
        have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by
          linarith [Real.add_one_le_exp (2 * u)]
        calc (1 : ℝ)
            ≤ 1 + u * (1 - 2 * u) := by nlinarith
          _ = (1 - u) * (1 + 2 * u) := by ring
          _ ≤ (1 - u) * Real.exp (2 * u) :=
              mul_le_mul_of_nonneg_left hexp (by linarith)
      have hexp_le : Real.exp (-(2 * u)) ≤ 1 + x := by
        rw [Real.exp_neg]
        have hinv : (Real.exp (2 * u))⁻¹ ≤ 1 - u := by
          calc (Real.exp (2 * u))⁻¹
              = (Real.exp (2 * u))⁻¹ * 1 := (mul_one _).symm
            _ ≤ (Real.exp (2 * u))⁻¹ * ((1 - u) * Real.exp (2 * u)) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = 1 - u := by field_simp [(Real.exp_pos (2 * u)).ne']
        dsimp [u] at hinv
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, ← habs] at hlog
      exact hlog
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma exp_neg_one_le_two_fifths : Real.exp (-1) ≤ 2 / 5 := by
  have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg]
  calc (Real.exp 1)⁻¹
      ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    _ = 2 / 5 := by norm_num

/-- Section 3.2 line 258: for `0 ≤ q ≤ e⁻¹` and `1 ≤ K`,
`|∑_{j=0}^∞ ln(1 - q^{K + j})| ≤ 4 q^K`. -/
theorem abs_tsum_log_one_sub_pow_tail_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ Real.exp (-1))
    {K : ℕ} (hK : 1 ≤ K) :
    |∑' j : ℕ, Real.log (1 - q ^ (K + j))| ≤ 4 * q ^ K := by
  have hq_25 : q ≤ 2 / 5 := hq₁.trans exp_neg_one_le_two_fifths
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_25 (by norm_num)
  have hterm : ∀ j : ℕ, ‖Real.log (1 - q ^ (K + j))‖ ≤ 2 * (q ^ K * q ^ j) := fun j ↦ by
    have hpow_le : q ^ (K + j) ≤ 1 / 2 := by
      have h1 : q ^ (K + j) ≤ q ^ 1 := pow_le_pow_of_le_one hq₀ hq_lt1.le (by omega)
      linarith
    have habs : |-q ^ (K + j)| ≤ 1 / 2 := by
      rw [abs_neg, abs_of_nonneg (pow_nonneg hq₀ _)]
      exact hpow_le
    have hlog := abs_log_one_add_le_two_mul_abs habs
    rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg (pow_nonneg hq₀ _)] at hlog
    rw [Real.norm_eq_abs]
    exact hlog.trans_eq (by rw [pow_add])
  have hdom : Summable fun j : ℕ ↦ 2 * (q ^ K * q ^ j) :=
    ((summable_geometric_of_lt_one hq₀ hq_lt1).mul_left (q ^ K)).mul_left 2
  have hsum : Summable fun j : ℕ ↦ ‖Real.log (1 - q ^ (K + j))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
  calc |∑' j : ℕ, Real.log (1 - q ^ (K + j))|
      = ‖∑' j : ℕ, Real.log (1 - q ^ (K + j))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖Real.log (1 - q ^ (K + j))‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j : ℕ, 2 * (q ^ K * q ^ j) := hsum.tsum_le_tsum hterm hdom
    _ = 2 * q ^ K / (1 - q) := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq_lt1]
        ring
    _ ≤ 4 * q ^ K := by
        have hden : (1 / 2 : ℝ) ≤ 1 - q := by linarith
        calc 2 * q ^ K / (1 - q)
            ≤ 2 * q ^ K / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
          _ = 4 * q ^ K := by ring

/-- Pointwise bound `|ln (jacobiCosFactor q θ k)| ≤ 4 q^{2k+1}` for `0 ≤ q ≤ e⁻¹`. -/
theorem abs_log_jacobiCosFactor_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ Real.exp (-1))
    (θ : ℝ) (k : ℕ) :
    |Real.log (jacobiCosFactor q θ k)| ≤ 4 * q ^ (2 * k + 1) := by
  have hq_25 : q ≤ 2 / 5 := hq₁.trans exp_neg_one_le_two_fifths
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_25 (by norm_num)
  set u : ℝ := q ^ (2 * k + 1)
  have hu_nn : 0 ≤ u := pow_nonneg hq₀ _
  have hu_half : u ≤ 1 / 2 := by
    have h1 : u ≤ q ^ 1 := pow_le_pow_of_le_one hq₀ hq_lt1.le (by omega)
    linarith
  have hpos_j : 0 < jacobiCosFactor q θ k := jacobiCosFactor_pos hq₀ hq_lt1 θ k
  have hlo : 2 * Real.log (1 - u) ≤ Real.log (jacobiCosFactor q θ k) := by
    have h1 := Real.log_le_log (sq_pos_of_pos (by linarith))
      (sq_one_sub_le_jacobiCosFactor hq₀ θ k)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hhi : Real.log (jacobiCosFactor q θ k) ≤ 2 * Real.log (1 + u) := by
    have h1 := Real.log_le_log hpos_j (jacobiCosFactor_le_sq_one_add hq₀ θ k)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have habs_sub : |Real.log (1 - u)| ≤ 2 * u := by
    have h := abs_log_one_add_le_two_mul_abs (x := -u)
      (by rw [abs_neg, abs_of_nonneg hu_nn]; exact hu_half)
    rwa [← sub_eq_add_neg, abs_neg, abs_of_nonneg hu_nn] at h
  have habs_add : |Real.log (1 + u)| ≤ 2 * u := by
    have h := abs_log_one_add_le_two_mul_abs (x := u)
      (by rw [abs_of_nonneg hu_nn]; exact hu_half)
    rwa [abs_of_nonneg hu_nn] at h
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [(abs_le.mp habs_sub).1]
  · linarith [(abs_le.mp habs_add).2]

/-- Section 3.2 lines 260–262: for `0 ≤ q ≤ e⁻¹`, `θ : ℝ`, and `K : ℕ`,
`|∑_{j=0}^∞ ln (jacobiCosFactor q θ (K + j))| ≤ 5 q^{2K + 1}`. -/
theorem abs_tsum_log_jacobiCosFactor_tail_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ Real.exp (-1))
    (θ : ℝ) (K : ℕ) :
    |∑' j : ℕ, Real.log (jacobiCosFactor q θ (K + j))| ≤ 5 * q ^ (2 * K + 1) := by
  have hq_25 : q ≤ 2 / 5 := hq₁.trans exp_neg_one_le_two_fifths
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have hterm : ∀ j : ℕ,
      ‖Real.log (jacobiCosFactor q θ (K + j))‖ ≤
        4 * q ^ (2 * K + 1) * (q ^ 2) ^ j := fun j ↦ by
    have h1 := abs_log_jacobiCosFactor_le hq₀ hq₁ θ (K + j)
    have hpow : q ^ (2 * (K + j) + 1) = q ^ (2 * K + 1) * (q ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [Real.norm_eq_abs]
    rw [hpow] at h1
    linarith
  have hdom : Summable fun j : ℕ ↦ 4 * q ^ (2 * K + 1) * (q ^ 2) ^ j :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2_lt1).mul_left _
  have hsum : Summable fun j : ℕ ↦ ‖Real.log (jacobiCosFactor q θ (K + j))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
  calc |∑' j : ℕ, Real.log (jacobiCosFactor q θ (K + j))|
      = ‖∑' j : ℕ, Real.log (jacobiCosFactor q θ (K + j))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖Real.log (jacobiCosFactor q θ (K + j))‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j : ℕ, 4 * q ^ (2 * K + 1) * (q ^ 2) ^ j := hsum.tsum_le_tsum hterm hdom
    _ = 4 * q ^ (2 * K + 1) / (1 - q ^ 2) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt1]
        ring
    _ ≤ 5 * q ^ (2 * K + 1) := by
        have hden : (4 / 5 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
        calc 4 * q ^ (2 * K + 1) / (1 - q ^ 2)
            ≤ 4 * q ^ (2 * K + 1) / (4 / 5) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
          _ = 5 * q ^ (2 * K + 1) := by ring

/-! ## Gaussian-Sandwich Property and Multiplicative Product Truncation -/

/-- Under `1 ≤ s` and the Section 3.2 operator-norm bound on `Aᵀ * A`, every `K`-truncated
integrand `truncLogConcaveIntegrand A b s K` is Gaussian-sandwiched log-concave at envelope
radius `5 * n`. -/
theorem isGaussianSandwichedLogConcave_truncLogConcaveIntegrand {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 1 ≤ s)
    (hA : ‖Aᵀ * A‖ ≤ (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)))
    (K : ℕ) :
    MeasureTheory.IsGaussianSandwichedLogConcave (5 * (n : ℝ))
      (truncLogConcaveIntegrand A b s K) := by
  have hs_pos : 0 < s := by linarith
  set q : ℝ := Real.exp (-s)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hq_25 : q ≤ 2 / 5 := hq₁.trans exp_neg_one_le_two_fifths
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_25 (by norm_num)
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  rw [MeasureTheory.isGaussianSandwichedLogConcave_iff]
  refine ⟨truncLogConcaveIntegrand_pos A b hs_pos K,
    concaveOn_log_truncLogConcaveIntegrand_of_opNorm_le A b hs_pos hA K, fun t ↦ ?_⟩
  have hlog_eq : Real.log (truncLogConcaveIntegrand A b s K t) + ‖t‖ ^ 2 / 2 =
      ∑ j : Fin n, ∑ k ∈ Finset.range K,
        Real.log (jacobiCosFactor q (phaseAngle A b t j) k) := by
    rw [truncLogConcaveIntegrand_apply,
      Real.log_mul (Real.exp_pos _).ne' (truncThetaIntegrandFactor_pos A b hs_pos K t).ne',
      Real.log_exp, truncThetaIntegrandFactor_apply,
      Real.log_prod fun j _ ↦ (Finset.prod_pos fun k _ ↦
        jacobiCosFactor_pos hq₀ hq_lt1 _ k).ne']
    have hinner : ∀ j : Fin n,
        Real.log (∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k) =
          ∑ k ∈ Finset.range K, Real.log (jacobiCosFactor q (phaseAngle A b t j) k) :=
      fun j ↦ Real.log_prod fun k _ ↦ (jacobiCosFactor_pos hq₀ hq_lt1 _ k).ne'
    simp_rw [hinner]
    ring
  rw [hlog_eq]
  have hsum_k : ∑ k ∈ Finset.range K, 4 * q ^ (2 * k + 1) ≤ 5 := by
    have hgeom : Summable fun k : ℕ ↦ 4 * q * (q ^ 2) ^ k :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq2_lt1).mul_left (4 * q)
    have heq : (fun k : ℕ ↦ 4 * q ^ (2 * k + 1)) = fun k : ℕ ↦ 4 * q * (q ^ 2) ^ k :=
      funext fun k ↦ by rw [pow_add, pow_one, pow_mul]; ring
    rw [heq]
    calc (∑ k ∈ Finset.range K, 4 * q * (q ^ 2) ^ k)
        ≤ ∑' k : ℕ, 4 * q * (q ^ 2) ^ k :=
          hgeom.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
      _ = 4 * q / (1 - q ^ 2) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt1]; ring
      _ ≤ 5 * q := by
          have hden : (4 / 5 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
          calc 4 * q / (1 - q ^ 2)
              ≤ 4 * q / (4 / 5) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
            _ = 5 * q := by ring
      _ ≤ 5 := by linarith
  calc |∑ j : Fin n, ∑ k ∈ Finset.range K,
          Real.log (jacobiCosFactor q (phaseAngle A b t j) k)|
      ≤ ∑ j : Fin n, |∑ k ∈ Finset.range K,
          Real.log (jacobiCosFactor q (phaseAngle A b t j) k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, ∑ k ∈ Finset.range K,
          |Real.log (jacobiCosFactor q (phaseAngle A b t j) k)| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ∑ k ∈ Finset.range K, 4 * q ^ (2 * k + 1) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          abs_log_jacobiCosFactor_le hq₀ hq₁ _ k
    _ ≤ ∑ _j : Fin n, (5 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hsum_k
    _ = 5 * (n : ℝ) := by simp [mul_comm]

private lemma tprod_sandwich_of_tail_exp {f : ℕ → ℝ} (hm : Multipliable f)
    (hpos : ∀ k, 0 ≤ f k) {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hlo : ∀ k, Real.exp (-c k) ≤ f k) (hhi : ∀ k, f k ≤ Real.exp (c k))
    (K : ℕ) {B : ℝ} (hB : (∑' j : ℕ, c (K + j)) ≤ B) :
    Real.exp (-B) * (∏ k ∈ Finset.range K, f k) ≤ (∏' k : ℕ, f k) ∧
      (∏' k : ℕ, f k) ≤ Real.exp B * (∏ k ∈ Finset.range K, f k) := by
  have htend : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range (M + K), f k) atTop (𝓝 (∏' k : ℕ, f k)) :=
    hm.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat K)
  have hshift_sum : Summable (fun j : ℕ ↦ c (K + j)) :=
    hc_sum.comp_injective (add_right_injective K)
  have hpartial_B : ∀ M : ℕ, (∑ j ∈ Finset.range M, c (K + j)) ≤ B := fun M ↦
    (hshift_sum.sum_le_tsum (Finset.range M) fun j _ ↦ hc_nn (K + j)).trans hB
  have hfin : ∀ M : ℕ,
      Real.exp (-B) * (∏ k ∈ Finset.range K, f k) ≤ ∏ k ∈ Finset.range (M + K), f k ∧
        (∏ k ∈ Finset.range (M + K), f k) ≤ Real.exp B * (∏ k ∈ Finset.range K, f k) := by
    intro M
    rw [Nat.add_comm M K, Finset.prod_range_add]
    have htail_lo : Real.exp (-B) ≤ ∏ j ∈ Finset.range M, f (K + j) := by
      calc Real.exp (-B)
          ≤ Real.exp (-(∑ j ∈ Finset.range M, c (K + j))) :=
            Real.exp_le_exp.mpr (neg_le_neg (hpartial_B M))
        _ = ∏ j ∈ Finset.range M, Real.exp (-c (K + j)) := by
            rw [← Finset.sum_neg_distrib, Real.exp_sum]
        _ ≤ ∏ j ∈ Finset.range M, f (K + j) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ hlo (K + j)
    have htail_hi : (∏ j ∈ Finset.range M, f (K + j)) ≤ Real.exp B := by
      calc (∏ j ∈ Finset.range M, f (K + j))
          ≤ ∏ j ∈ Finset.range M, Real.exp (c (K + j)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ hpos (K + j)) fun j _ ↦ hhi (K + j)
        _ = Real.exp (∑ j ∈ Finset.range M, c (K + j)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp B := Real.exp_le_exp.mpr (hpartial_B M)
    have hpref_nn : 0 ≤ ∏ k ∈ Finset.range K, f k := Finset.prod_nonneg fun k _ ↦ hpos k
    refine ⟨?_, ?_⟩
    · calc Real.exp (-B) * (∏ k ∈ Finset.range K, f k)
          = (∏ k ∈ Finset.range K, f k) * Real.exp (-B) := mul_comm _ _
        _ ≤ (∏ k ∈ Finset.range K, f k) * ∏ j ∈ Finset.range M, f (K + j) :=
            mul_le_mul_of_nonneg_left htail_lo hpref_nn
    · calc (∏ k ∈ Finset.range K, f k) * (∏ j ∈ Finset.range M, f (K + j))
          ≤ (∏ k ∈ Finset.range K, f k) * Real.exp B :=
            mul_le_mul_of_nonneg_left htail_hi hpref_nn
        _ = Real.exp B * (∏ k ∈ Finset.range K, f k) := mul_comm _ _
  exact ⟨ge_of_tendsto htend (Eventually.of_forall fun M ↦ (hfin M).1),
    le_of_tendsto htend (Eventually.of_forall fun M ↦ (hfin M).2)⟩

/-- Multiplicative truncation bounds for `qEvenProd q n` vs `truncQEvenProd q n K`
(`0 ≤ q ≤ e⁻¹`). -/
theorem qEvenProd_sandwich_truncQEvenProd {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ Real.exp (-1))
    (n K : ℕ) :
    Real.exp (-4 * (n : ℝ) * q ^ (2 * K + 1)) * truncQEvenProd q n K ≤ qEvenProd q n ∧
      qEvenProd q n ≤ Real.exp (4 * (n : ℝ) * q ^ (2 * K + 1)) * truncQEvenProd q n K := by
  have hq_25 : q ≤ 2 / 5 := hq₁.trans exp_neg_one_le_two_fifths
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_25 (by norm_num)
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  let f : ℕ → ℝ := fun k ↦ (1 - q ^ (2 * (k + 1))) ^ n
  let c : ℕ → ℝ := fun k ↦ 2 * (n : ℝ) * q ^ (2 * (k + 1))
  have hm1 : Multipliable fun k : ℕ ↦ 1 - q ^ (2 * (k + 1)) := by
    refine multipliable_one_sub_of_summable ?_
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2_lt1).mul_left (q ^ 2)).congr
      fun k ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hq₀ _), ← pow_succ', ← pow_mul, mul_comm 2 (k + 1)]
  have hm : Multipliable f := hm1.pow n
  have hpos : ∀ k, 0 ≤ f k := fun k ↦
    pow_nonneg (sub_nonneg.mpr (pow_lt_one₀ hq₀ hq_lt1 (by omega)).le) n
  have hc_nn : ∀ k, 0 ≤ c k := fun _ ↦ by positivity
  have hc_sum : Summable c := by
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2_lt1).mul_left
      (2 * (n : ℝ) * q ^ 2)).congr fun k ↦ ?_
    dsimp [c]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
    ring
  have hlo : ∀ k, Real.exp (-c k) ≤ f k := fun k ↦ by
    let u : ℝ := q ^ (2 * (k + 1))
    have hu_nn : 0 ≤ u := pow_nonneg hq₀ _
    have hu_half : u ≤ 1 / 2 := by
      have h1 : u ≤ q ^ 1 := pow_le_pow_of_le_one hq₀ hq_lt1.le (by omega)
      linarith
    have hlog := abs_log_one_add_le_two_mul_abs (x := -u)
      (by rw [abs_neg, abs_of_nonneg hu_nn]; exact hu_half)
    rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg hu_nn] at hlog
    have hexp1 : Real.exp (-(2 * u)) ≤ 1 - u := by
      have h := Real.exp_le_exp.mpr (abs_le.mp hlog).1
      rwa [Real.exp_log (by linarith)] at h
    calc Real.exp (-c k)
        = (Real.exp (-(2 * u))) ^ n := by
            rw [← Real.exp_nat_mul]
            congr 1
            dsimp [c, u]; ring
      _ ≤ (1 - u) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 n
  have hhi : ∀ k, f k ≤ Real.exp (c k) := fun k ↦ by
    have h1 : f k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (pow_lt_one₀ hq₀ hq_lt1 (by omega)).le)
      (sub_le_self 1 (pow_nonneg hq₀ _))
    exact h1.trans (Real.one_le_exp (hc_nn k))
  have htail : (∑' j : ℕ, c (K + j)) ≤ 4 * (n : ℝ) * q ^ (2 * K + 1) := by
    have heq : (fun j : ℕ ↦ c (K + j)) =
        fun j : ℕ ↦ (2 * (n : ℝ) * q ^ (2 * K + 2)) * (q ^ 2) ^ j := funext fun j ↦ by
      dsimp [c]
      rw [show 2 * (K + j + 1) = (2 * K + 2) + 2 * j by omega, pow_add, pow_mul]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt1]
    have hden : (1 / 2 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
    have hpow_le : q ^ (2 * K + 2) ≤ q ^ (2 * K + 1) :=
      pow_le_pow_of_le_one hq₀ hq_lt1.le (by omega)
    calc 2 * (n : ℝ) * q ^ (2 * K + 2) * (1 - q ^ 2)⁻¹
        ≤ 2 * (n : ℝ) * q ^ (2 * K + 1) * (1 / 2 : ℝ)⁻¹ := by gcongr
      _ = 4 * (n : ℝ) * q ^ (2 * K + 1) := by ring
  simpa [qEvenProd_apply, truncQEvenProd_apply, f, neg_mul] using
    tprod_sandwich_of_tail_exp hm hpos hc_nn hc_sum hlo hhi K htail

/-- Pointwise multiplicative truncation bounds for `thetaIntegrandFactor` vs
`truncThetaIntegrandFactor` (`1 ≤ s`). -/
theorem thetaIntegrandFactor_sandwich_trunc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 1 ≤ s) (K : ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    let q := Real.exp (-s)
    Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) * truncThetaIntegrandFactor A b s K t ≤
        thetaIntegrandFactor A b s t ∧
      thetaIntegrandFactor A b s t ≤
        Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) * truncThetaIntegrandFactor A b s K t := by
  intro q
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hq_25 : q ≤ 2 / 5 := hq₁.trans exp_neg_one_le_two_fifths
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_25 (by norm_num)
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  let c : ℕ → ℝ := fun k ↦ 4 * q ^ (2 * k + 1)
  have hc_nn : ∀ k, 0 ≤ c k := fun _ ↦ by positivity
  have hc_sum : Summable c := by
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2_lt1).mul_left (4 * q)).congr
      fun k ↦ ?_
    dsimp [c]; rw [pow_add, pow_one, pow_mul]; ring
  have htail : (∑' k : ℕ, c (K + k)) ≤ 5 * q ^ (2 * K + 1) := by
    have heq : (fun k : ℕ ↦ c (K + k)) =
        fun k : ℕ ↦ (4 * q ^ (2 * K + 1)) * (q ^ 2) ^ k := funext fun k ↦ by
      dsimp [c]
      rw [show 2 * (K + k) + 1 = (2 * K + 1) + 2 * k by omega, pow_add, pow_mul]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt1]
    have hden : (4 / 5 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
    calc 4 * q ^ (2 * K + 1) * (1 - q ^ 2)⁻¹
        ≤ 4 * q ^ (2 * K + 1) * (4 / 5 : ℝ)⁻¹ := by gcongr
      _ = 5 * q ^ (2 * K + 1) := by ring
  have hcoord : ∀ j : Fin n,
      Real.exp (-(5 * q ^ (2 * K + 1))) *
          (∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k) ≤
        (∏' k : ℕ, jacobiCosFactor q (phaseAngle A b t j) k) ∧
      (∏' k : ℕ, jacobiCosFactor q (phaseAngle A b t j) k) ≤
        Real.exp (5 * q ^ (2 * K + 1)) *
          (∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k) := fun j ↦ by
    let θ := phaseAngle A b t j
    refine tprod_sandwich_of_tail_exp (multipliable_jacobiCosFactor hq₀ hq_lt1 θ)
      (fun k ↦ (jacobiCosFactor_pos hq₀ hq_lt1 θ k).le) hc_nn hc_sum
      (fun k ↦ ?_) (fun k ↦ ?_) K htail
    · have hlog := (abs_le.mp (abs_log_jacobiCosFactor_le hq₀ hq₁ θ k)).1
      have hexp := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (jacobiCosFactor_pos hq₀ hq_lt1 θ k)] at hexp
    · have hlog := (abs_le.mp (abs_log_jacobiCosFactor_le hq₀ hq₁ θ k)).2
      have hexp := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (jacobiCosFactor_pos hq₀ hq_lt1 θ k)] at hexp
  rw [thetaIntegrandFactor_apply, truncThetaIntegrandFactor_apply]
  have hexp_neg_n : Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) =
      (Real.exp (-(5 * q ^ (2 * K + 1)))) ^ n := by
    rw [← Real.exp_nat_mul (-(5 * q ^ (2 * K + 1))) n]
    congr 1; ring
  have hexp_pos_n : Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) =
      (Real.exp (5 * q ^ (2 * K + 1))) ^ n := by
    rw [← Real.exp_nat_mul (5 * q ^ (2 * K + 1)) n]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · calc Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) *
          ∏ j : Fin n, ∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k
        = ∏ j : Fin n, (Real.exp (-(5 * q ^ (2 * K + 1))) *
            ∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hexp_neg_n]
      _ ≤ ∏ j : Fin n, ∏' k : ℕ, jacobiCosFactor q (phaseAngle A b t j) k :=
          Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Real.exp_pos _).le
            (Finset.prod_nonneg fun k _ ↦ (jacobiCosFactor_pos hq₀ hq_lt1 _ k).le))
            fun j _ ↦ (hcoord j).1
  · calc (∏ j : Fin n, ∏' k : ℕ, jacobiCosFactor q (phaseAngle A b t j) k)
        ≤ ∏ j : Fin n, (Real.exp (5 * q ^ (2 * K + 1)) *
            ∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (jacobiCosFactor_tprod_pos hq₀ hq_lt1 _).le)
            fun j _ ↦ (hcoord j).2
      _ = Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) *
            ∏ j : Fin n, ∏ k ∈ Finset.range K, jacobiCosFactor q (phaseAngle A b t j) k := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hexp_pos_n]

/-- Explicit truncation cutoff `K(n, ε) = ⌈(1/2) ln(54 (n + 1) / ε)⌉₊ + 1` of Section 3.2. -/
@[nolint defsWithUnderscore]
noncomputable def thetaTruncCutoff (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (54 * ((n : ℝ) + 1) / ε) / 2) + 1

theorem thetaTruncCutoff_def (n : ℕ) (ε : ℝ) :
    thetaTruncCutoff n ε = Nat.ceil (Real.log (54 * ((n : ℝ) + 1) / ε) / 2) + 1 := by
  rfl

theorem thetaTruncCutoff_pos (n : ℕ) (ε : ℝ) : 0 < thetaTruncCutoff n ε :=
  Nat.succ_pos _

/-- Logarithmic growth bound `thetaTruncCutoff n ε = O(ln((n + 1) / ε))` (`main.tex:264`). -/
theorem thetaTruncCutoff_le (n : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (thetaTruncCutoff n ε : ℝ) ≤ Real.log (((n : ℝ) + 1) / ε) + 5 := by
  have hdiv_ge1 : 1 ≤ ((n : ℝ) + 1) / ε := by
    rw [one_le_div hε₀]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h54 : Real.log 54 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.718 : ℝ) ^ 4 ≤ Real.exp 4 := by
      calc (2.718 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (54 : ℝ) ≤ (2.718 : ℝ) ^ 4 by norm_num]
  have hgt1 : 1 < 54 * ((n : ℝ) + 1) / ε := by
    calc (1 : ℝ)
        < 54 * 1 := by norm_num
      _ ≤ 54 * (((n : ℝ) + 1) / ε) := mul_le_mul_of_nonneg_left hdiv_ge1 (by norm_num)
      _ = 54 * ((n : ℝ) + 1) / ε := (mul_div_assoc _ _ _).symm
  have harg_pos : 0 < Real.log (54 * ((n : ℝ) + 1) / ε) / 2 :=
    div_pos (Real.log_pos hgt1) two_pos
  have hceil := Nat.ceil_lt_add_one harg_pos.le
  have hlog_split : Real.log (54 * ((n : ℝ) + 1) / ε) =
      Real.log 54 + Real.log (((n : ℝ) + 1) / ε) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hlog_nn : 0 ≤ Real.log (((n : ℝ) + 1) / ε) := Real.log_nonneg hdiv_ge1
  rw [thetaTruncCutoff_def]
  push_cast
  linarith

/-- Truncated integral approximation `(2π)^{-m/2} ∏_{k=1}^K (1 - q^{2k})^n ∫ F̂(t) e^{-‖t‖²/2} dt`
from Section 3.2 has relative error at most `ε / 3` from `(B.posDefThetaChar b).re`. -/
theorem abs_truncThetaIntegral_sub_posDefThetaChar_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {s ε : ℝ} (hs : 1 ≤ s)
    (hA : ‖Aᵀ * A‖ ≤ (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    let K := thetaTruncCutoff n ε
    let B := s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A)
    let I_K := (2 * Real.pi) ^ (-(m : ℝ) / 2) * truncQEvenProd (Real.exp (-s)) n K *
      ∫ t : EuclideanSpace ℝ (Fin m), truncLogConcaveIntegrand A b s K t
    |I_K - (B.posDefThetaChar b).re| ≤ (ε / 3) * (B.posDefThetaChar b).re := by
  intro K B I_K
  have hs_pos : 0 < s := by linarith
  set q : ℝ := Real.exp (-s)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgs := isGaussianSandwichedLogConcave_truncLogConcaveIntegrand A b hs hA K
  have hint_trunc : Integrable (truncLogConcaveIntegrand A b s K) volume := hgs.integrable
  have hint_full : Integrable (fullLogConcaveIntegrand A b s) volume :=
    integrable_fullLogConcaveIntegrand A b hs_pos
  let u : ℝ := 9 * (n : ℝ) * q ^ (2 * K + 1)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_le : u ≤ ε / 6 := by
    have hK_ge : Real.log (54 * ((n : ℝ) + 1) / ε) / 2 ≤ (K : ℝ) := by
      dsimp [K, thetaTruncCutoff]
      have h1 : Real.log (54 * ((n : ℝ) + 1) / ε) / 2 ≤
          (Nat.ceil (Real.log (54 * ((n : ℝ) + 1) / ε) / 2) : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hpow_le : q ^ (2 * K + 1) ≤ ε / (54 * ((n : ℝ) + 1)) := by
      have h1 : q ^ (2 * K + 1) ≤ Real.exp (-(2 * (K : ℝ))) := by
        dsimp [q]
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have : 2 * (K : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) * s := by
          push_cast
          nlinarith
        linarith
      have h2 : Real.exp (-(2 * (K : ℝ))) ≤ Real.exp (-Real.log (54 * ((n : ℝ) + 1) / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-Real.log (54 * ((n : ℝ) + 1) / ε)) = ε / (54 * ((n : ℝ) + 1)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      exact h1.trans (h2.trans_eq h3)
    dsimp [u]
    calc 9 * (n : ℝ) * q ^ (2 * K + 1)
        ≤ 9 * ((n : ℝ) + 1) * (ε / (54 * ((n : ℝ) + 1))) := by
          have : 0 ≤ q ^ (2 * K + 1) := pow_nonneg hq₀ _
          nlinarith
      _ = ε / 6 := by
          have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1_ne]
          ring
  obtain ⟨hq_lo, hq_hi⟩ := qEvenProd_sandwich_truncQEvenProd hq₀ hq₁ n K
  have hint_lo_hi :
      Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) *
          (∫ t, truncLogConcaveIntegrand A b s K t) ≤
        (∫ t, fullLogConcaveIntegrand A b s t) ∧
      (∫ t, fullLogConcaveIntegrand A b s t) ≤
        Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) *
          (∫ t, truncLogConcaveIntegrand A b s K t) := by
    have hpt_lo : ∀ t, Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) *
        truncLogConcaveIntegrand A b s K t ≤ fullLogConcaveIntegrand A b s t := fun t ↦ by
      have h := (thetaIntegrandFactor_sandwich_trunc A b hs K t).1
      rw [truncLogConcaveIntegrand_apply, fullLogConcaveIntegrand_apply]
      calc Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) *
            (Real.exp (-‖t‖ ^ 2 / 2) * truncThetaIntegrandFactor A b s K t)
          = (Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) *
              truncThetaIntegrandFactor A b s K t) * Real.exp (-‖t‖ ^ 2 / 2) := by ring
        _ ≤ thetaIntegrandFactor A b s t * Real.exp (-‖t‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    have hpt_hi : ∀ t, fullLogConcaveIntegrand A b s t ≤
        Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) *
          truncLogConcaveIntegrand A b s K t := fun t ↦ by
      have h := (thetaIntegrandFactor_sandwich_trunc A b hs K t).2
      rw [truncLogConcaveIntegrand_apply, fullLogConcaveIntegrand_apply]
      calc thetaIntegrandFactor A b s t * Real.exp (-‖t‖ ^ 2 / 2)
          ≤ (Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) *
              truncThetaIntegrandFactor A b s K t) * Real.exp (-‖t‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ = Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) *
              (Real.exp (-‖t‖ ^ 2 / 2) * truncThetaIntegrandFactor A b s K t) := by ring
    refine ⟨?_, ?_⟩
    · rw [← integral_const_mul]
      exact integral_mono (hint_trunc.const_mul _) hint_full hpt_lo
    · rw [← integral_const_mul]
      exact integral_mono hint_full (hint_trunc.const_mul _) hpt_hi
  let I_full := (B.posDefThetaChar b).re
  have hI_full_eq : I_full = (2 * Real.pi) ^ (-(m : ℝ) / 2) * qEvenProd q n *
      ∫ t, fullLogConcaveIntegrand A b s t :=
    (thetaIntegrand_integral_eq_posDefThetaChar A b hs_pos).symm
  have hpref_pos : 0 < (2 * Real.pi) ^ (-(m : ℝ) / 2) := by positivity
  have _htrunc_int_pos : 0 < ∫ t, truncLogConcaveIntegrand A b s K t := hgs.integral_pos
  have _htrunc_prod_pos : 0 < truncQEvenProd q n K := truncQEvenProd_pos hq₀ hq_lt1 n K
  have hfull_le : I_full ≤ Real.exp u * I_K := by
    rw [hI_full_eq]
    have hmul := mul_le_mul hq_hi hint_lo_hi.2
      (integral_nonneg fun t ↦ (fullLogConcaveIntegrand_pos A b hs_pos t).le)
      (by positivity)
    have hexp_sum : Real.exp (4 * (n : ℝ) * q ^ (2 * K + 1)) *
        Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    calc (2 * Real.pi) ^ (-(m : ℝ) / 2) * qEvenProd q n * ∫ t, fullLogConcaveIntegrand A b s t
        = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
            (qEvenProd q n * ∫ t, fullLogConcaveIntegrand A b s t) := by ring
      _ ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) *
            ((Real.exp (4 * (n : ℝ) * q ^ (2 * K + 1)) * truncQEvenProd q n K) *
              (Real.exp (5 * (n : ℝ) * q ^ (2 * K + 1)) *
                ∫ t, truncLogConcaveIntegrand A b s K t)) :=
          mul_le_mul_of_nonneg_left hmul hpref_pos.le
      _ = Real.exp u * I_K := by
          dsimp [I_K]
          linear_combination (2 * Real.pi) ^ (-(m : ℝ) / 2) * truncQEvenProd q n K *
            (∫ t, truncLogConcaveIntegrand A b s K t) * hexp_sum
  have hfull_ge : Real.exp (-u) * I_K ≤ I_full := by
    rw [hI_full_eq]
    have hmul := mul_le_mul hq_lo hint_lo_hi.1 (by positivity) (qEvenProd_pos hq₀ hq_lt1 n).le
    have hexp_sum : Real.exp (-4 * (n : ℝ) * q ^ (2 * K + 1)) *
        Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    calc Real.exp (-u) * I_K
        = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
            ((Real.exp (-4 * (n : ℝ) * q ^ (2 * K + 1)) * truncQEvenProd q n K) *
              (Real.exp (-5 * (n : ℝ) * q ^ (2 * K + 1)) *
                ∫ t, truncLogConcaveIntegrand A b s K t)) := by
          dsimp [I_K]
          linear_combination -(2 * Real.pi) ^ (-(m : ℝ) / 2) * truncQEvenProd q n K *
            (∫ t, truncLogConcaveIntegrand A b s K t) * hexp_sum
      _ ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) *
            (qEvenProd q n * ∫ t, fullLogConcaveIntegrand A b s t) :=
          mul_le_mul_of_nonneg_left hmul hpref_pos.le
      _ = (2 * Real.pi) ^ (-(m : ℝ) / 2) * qEvenProd q n *
            ∫ t, fullLogConcaveIntegrand A b s t := by ring
  have hIK_lo : Real.exp (-u) * I_full ≤ I_K := by
    have h1 := mul_le_mul_of_nonneg_left hfull_le (Real.exp_pos (-u)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  have hIK_hi : I_K ≤ Real.exp u * I_full := by
    have h1 := mul_le_mul_of_nonneg_left hfull_ge (Real.exp_pos u).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
  have hB_pd : B.PosDef := posDef_smul_one_add_half_transpose_mul_self hs_pos A
  have hIfull_pos : 0 < I_full := hB_pd.re_posDefThetaChar_pos b
  have hexp_u_sub : Real.exp u - 1 ≤ 2 * u := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hprod : (1 - u) * Real.exp u ≤ 1 := by
      calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_le2 : Real.exp u ≤ 2 := by nlinarith
    nlinarith
  have _hone_sub_exp : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -(2 * u) * I_full ≤ (Real.exp (-u) - 1) * I_full :=
      mul_le_mul_of_nonneg_right (by linarith) hIfull_pos.le
    nlinarith
  · have h1 : (Real.exp u - 1) * I_full ≤ (2 * u) * I_full :=
      mul_le_mul_of_nonneg_right hexp_u_sub hIfull_pos.le
    nlinarith

/-! ## Section 3.3 & Section 2.1: Main FPRAS (Theorem 3.3) and Reciprocal FPRAS -/

/-- Explicit output of Algorithm 3.2 when running an evaluation-oracle decision tree `T` on the
truncated Jacobi log-concave integrand associated with `(s, ε, B, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def evalDirectThetaTree {n : ℕ} (s ε : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ) : ℝ :=
  let K := thetaTruncCutoff n ε
  let A := thetaFactorMatrix s B
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * truncQEvenProd (Real.exp (-s)) n K *
    T.eval (truncLogConcaveIntegrand A b s K)

theorem evalDirectThetaTree_def {n : ℕ} (s ε : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ) :
    evalDirectThetaTree s ε B b T =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        truncQEvenProd (Real.exp (-s)) n (thetaTruncCutoff n ε) *
        T.eval (truncLogConcaveIntegrand (thetaFactorMatrix s B) b s (thetaTruncCutoff n ε)) := by
  rfl

/-- Explicit output of the Section 2.1 reciprocal algorithm approximating `Θ(B, y)` via
Bellman–Sherman reciprocity `(1.1.4)` and Algorithm 3.2 on `π² B⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def evalReciprocalThetaTree {n : ℕ} (s ε : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det *
    evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T

theorem evalReciprocalThetaTree_def {n : ℕ} (s ε : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ) :
    evalReciprocalThetaTree s ε B y T =
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det *
        evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T := by
  rfl

private lemma combine_trunc_and_quad_err {I_K I_full est ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hfull_pos : 0 < I_full)
    (htrunc : |I_K - I_full| ≤ (ε / 3) * I_full)
    (hquad : |est - I_K| ≤ (ε / 3) * I_K) :
    |est - I_full| ≤ ε * I_full := by
  have hIK_hi : I_K ≤ (1 + ε / 3) * I_full := by linarith [(abs_le.mp htrunc).2]
  have htri : |est - I_full| ≤ |est - I_K| + |I_K - I_full| := by
    simpa using abs_add_le (est - I_K) (I_K - I_full)
  have hq2 : |est - I_K| ≤ (ε / 3) * ((1 + ε / 3) * I_full) :=
    hquad.trans (mul_le_mul_of_nonneg_left hIK_hi (by positivity))
  have hsum_le : (ε / 3) * ((1 + ε / 3) * I_full) + (ε / 3) * I_full ≤ ε * I_full := by
    have hsq : ε * ε ≤ ε := mul_le_of_le_one_right hε₀.le hε₁
    nlinarith
  linarith

private lemma cutoff_poly_bound (n : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ((n * thetaTruncCutoff n ε : ℕ) : ℝ) ≤ 5 * ((n : ℝ) + ε⁻¹ + 1) ^ 2 := by
  have hK := thetaTruncCutoff_le n hε₀ hε₁
  have hlog_split : Real.log (((n : ℝ) + 1) / ε) =
      Real.log ((n : ℝ) + 1) + Real.log ε⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_pos.mpr hε₀).ne']
  have hlog_n : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 1 by positivity)
    linarith
  have hlog_eps : Real.log ε⁻¹ ≤ ε⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hε₀)
  have hε_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).mpr hε₁
  have hK_lin : (thetaTruncCutoff n ε : ℝ) ≤ 5 * ((n : ℝ) + ε⁻¹ + 1) := by linarith
  have hn_lin : (n : ℝ) ≤ (n : ℝ) + ε⁻¹ + 1 := by linarith
  push_cast
  calc (n : ℝ) * (thetaTruncCutoff n ε : ℝ)
      ≤ ((n : ℝ) + ε⁻¹ + 1) * (5 * ((n : ℝ) + ε⁻¹ + 1)) :=
        mul_le_mul hn_lin hK_lin (Nat.cast_nonneg _) (by positivity)
    _ = 5 * ((n : ℝ) + ε⁻¹ + 1) ^ 2 := by ring

private lemma directTheta_good_of_quad_good {n : ℕ} {s ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {B : Matrix (Fin n) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin n)) (hB : InDirectThetaRange s B)
    {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ}
    (hquad : |T.eval (truncLogConcaveIntegrand (thetaFactorMatrix s B) b s
        (thetaTruncCutoff n ε)) -
        ∫ t, truncLogConcaveIntegrand (thetaFactorMatrix s B) b s (thetaTruncCutoff n ε) t| ≤
      (ε / 3) * ∫ t, truncLogConcaveIntegrand (thetaFactorMatrix s B) b s
        (thetaTruncCutoff n ε) t) :
    |evalDirectThetaTree s ε B b T - (B.posDefThetaChar b).re| ≤
      ε * (B.posDefThetaChar b).re := by
  let K := thetaTruncCutoff n ε
  let A := thetaFactorMatrix s B
  obtain ⟨hB_eq, hATA⟩ := thetaFactorMatrix_spec hB
  obtain ⟨hs1, hB_pd, _, _⟩ := inDirectThetaRange_iff.mp hB
  have hq₀ : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hq_lt1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let pref : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * truncQEvenProd (Real.exp (-s)) n K
  have hpref_pos : 0 < pref :=
    mul_pos (by positivity) (truncQEvenProd_pos hq₀ hq_lt1 n K)
  let I_K : ℝ := pref * ∫ t, truncLogConcaveIntegrand A b s K t
  have htrunc := abs_truncThetaIntegral_sub_posDefThetaChar_le A b hs1 hATA hε₀ hε₁
  rw [← hB_eq] at htrunc
  have hscaled : |evalDirectThetaTree s ε B b T - I_K| ≤ (ε / 3) * I_K := by
    have heq : evalDirectThetaTree s ε B b T - I_K =
        pref * (T.eval (truncLogConcaveIntegrand A b s K) -
          ∫ t, truncLogConcaveIntegrand A b s K t) := by
      dsimp [evalDirectThetaTree, I_K, pref, K, A]
      ring
    rw [heq, abs_mul, abs_of_pos hpref_pos]
    calc pref * |T.eval (truncLogConcaveIntegrand A b s K) -
            ∫ t, truncLogConcaveIntegrand A b s K t|
        ≤ pref * ((ε / 3) * ∫ t, truncLogConcaveIntegrand A b s K t) :=
          mul_le_mul_of_nonneg_left hquad hpref_pos.le
      _ = (ε / 3) * I_K := by dsimp [I_K]; ring
  exact combine_trunc_and_quad_err hε₀ hε₁ (hB_pd.re_posDefThetaChar_pos b) htrunc hscaled

/-- **Theorem 3.3 (`arXiv:2208.05405`)**: Fully polynomial randomized approximation scheme (FPRAS)
for the character-modulated theta series `∑_{x ∈ ℤⁿ} exp(-⟨B x, x⟩ + i ⟨b, x⟩)` (and unshifted
`Θ(B)` at `b = 0`) across all matrices `B` satisfying `(2.1.1)` (`InDirectThetaRange s B`), with
polynomial query and scalar-factor complexity in `n`, `s`, and `ε⁻¹`. -/
theorem theorem_3_3 :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
            (T.cost h : ℝ) ≤ C * ((n : ℝ) + ε⁻¹ + 1) ^ d ∧
            ∀ s : ℝ, 1 ≤ s →
              ((n * thetaTruncCutoff n ε * T.cost h : ℕ) : ℝ) ≤
                C * ((n : ℝ) + s + ε⁻¹ + 1) ^ (d + 2)) ∧
          ∀ (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
            InDirectThetaRange s B →
            (3 / 4 : ℝ≥0∞) ≤
              M.toOuterMeasure
                {T | |evalDirectThetaTree s ε B b T - (B.posDefThetaChar b).re| ≤
                  ε * (B.posDefThetaChar b).re} := by
  obtain ⟨C₀, d₀, hC₀, hLV⟩ := MeasureTheory.exists_logConcave_integration.{0}
  let C : ℝ := 5 * C₀ * (6 : ℝ) ^ d₀
  refine ⟨C, d₀, by positivity, ?_⟩
  intro n ε hε₀ hε₁
  obtain ⟨M, hcost, hacc⟩ := hLV (E := EuclideanSpace ℝ (Fin n)) (5 * (n : ℝ)) (ε / 3)
    (by positivity) (by linarith) (by linarith)
  have hdim_n : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hdim_n] at hcost
  refine ⟨M, ?_, ?_⟩
  · intro T hT h
    have hc₀ := hcost T hT h
    have hbase_le : (n : ℝ) + 5 * (n : ℝ) + (ε / 3)⁻¹ + 1 ≤ 6 * ((n : ℝ) + ε⁻¹ + 1) := by
      have : (ε / 3)⁻¹ = 3 * ε⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε⁻¹ := (inv_pos.mpr hε₀).le
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcost_bound : (T.cost h : ℝ) ≤ (C₀ * (6 : ℝ) ^ d₀) * ((n : ℝ) + ε⁻¹ + 1) ^ d₀ := by
      calc (T.cost h : ℝ)
          ≤ C₀ * ((n : ℝ) + 5 * (n : ℝ) + (ε / 3)⁻¹ + 1) ^ d₀ := hc₀
        _ ≤ C₀ * (6 * ((n : ℝ) + ε⁻¹ + 1)) ^ d₀ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by have := inv_pos.mpr hε₀; positivity) hbase_le d₀) hC₀.le
        _ = (C₀ * (6 : ℝ) ^ d₀) * ((n : ℝ) + ε⁻¹ + 1) ^ d₀ := by rw [mul_pow]; ring
    refine ⟨?_, ?_⟩
    · calc (T.cost h : ℝ)
          ≤ (C₀ * (6 : ℝ) ^ d₀) * ((n : ℝ) + ε⁻¹ + 1) ^ d₀ := hcost_bound
        _ ≤ C * ((n : ℝ) + ε⁻¹ + 1) ^ d₀ := by
            dsimp [C]
            have hpow_nn : 0 ≤ ((n : ℝ) + ε⁻¹ + 1) ^ d₀ := by
              have := inv_pos.mpr hε₀; positivity
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) d₀]
    · intro s hs1
      have hcut := cutoff_poly_bound n hε₀ hε₁
      have hmon : (n : ℝ) + ε⁻¹ + 1 ≤ (n : ℝ) + s + ε⁻¹ + 1 := by linarith
      have hpow_le : ((n : ℝ) + ε⁻¹ + 1) ^ (d₀ + 2) ≤ ((n : ℝ) + s + ε⁻¹ + 1) ^ (d₀ + 2) :=
        pow_le_pow_left₀ (by have := inv_pos.mpr hε₀; positivity) hmon _
      calc ((n * thetaTruncCutoff n ε * T.cost h : ℕ) : ℝ)
          = ((n * thetaTruncCutoff n ε : ℕ) : ℝ) * (T.cost h : ℝ) := by push_cast; ring
        _ ≤ (5 * ((n : ℝ) + ε⁻¹ + 1) ^ 2) *
              ((C₀ * (6 : ℝ) ^ d₀) * ((n : ℝ) + ε⁻¹ + 1) ^ d₀) :=
            mul_le_mul hcut hcost_bound (Nat.cast_nonneg _)
              (by have := inv_pos.mpr hε₀; positivity)
        _ = C * ((n : ℝ) + ε⁻¹ + 1) ^ (d₀ + 2) := by
            dsimp [C]; rw [pow_add]; ring
        _ ≤ C * ((n : ℝ) + s + ε⁻¹ + 1) ^ (d₀ + 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by dsimp [C]; positivity)
  · intro s B b hB
    obtain ⟨_hB_eq, hATA⟩ := thetaFactorMatrix_spec hB
    obtain ⟨hs1, _, _, _⟩ := inDirectThetaRange_iff.mp hB
    have hgs := isGaussianSandwichedLogConcave_truncLogConcaveIntegrand
      (thetaFactorMatrix s B) b hs1 hATA (thetaTruncCutoff n ε)
    have hprob := hacc _ hgs
    refine hprob.trans (PMF.toOuterMeasure_mono M fun T hT ↦ ?_)
    exact directTheta_good_of_quad_good hε₀ hε₁ b hB hT.1

/-- Confidence-amplified form of Theorem 3.3 achieving arbitrary failure probability `0 < δ ≤ 1`
in `O((n + ε⁻¹ + 1)^d (ln δ⁻¹ + 1))` queries. -/
theorem theorem_3_3_amplified :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
            (T.cost h : ℝ) ≤ C * ((n : ℝ) + ε⁻¹ + 1) ^ d * (Real.log δ⁻¹ + 1)) ∧
          ∀ (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
            InDirectThetaRange s B →
            ENNReal.ofReal (1 - δ) ≤
              M.toOuterMeasure
                {T | |evalDirectThetaTree s ε B b T - (B.posDefThetaChar b).re| ≤
                  ε * (B.posDefThetaChar b).re} ∧
            M.toOuterMeasure
                {T | ε * (B.posDefThetaChar b).re <
                  |evalDirectThetaTree s ε B b T - (B.posDefThetaChar b).re|} ≤
              ENNReal.ofReal δ := by
  obtain ⟨C₀, d₀, hC₀, hAmp⟩ := MeasureTheory.exists_amplified_logConcave_integration.{0}
  let C : ℝ := C₀ * (6 : ℝ) ^ d₀
  refine ⟨C, d₀, by positivity, ?_⟩
  intro n ε δ hε₀ hε₁ hδ₀ hδ₁
  obtain ⟨M, hcost, hacc⟩ := hAmp (E := EuclideanSpace ℝ (Fin n)) (5 * (n : ℝ)) (ε / 3) δ
    (by positivity) (by linarith) (by linarith) hδ₀ hδ₁
  refine ⟨M, ?_, ?_⟩
  · intro T hT h
    have hc₀ := hcost T hT h
    rw [finrank_euclideanSpace_fin] at hc₀
    have hbase_le : (n : ℝ) + 5 * (n : ℝ) + (ε / 3)⁻¹ + 1 ≤ 6 * ((n : ℝ) + ε⁻¹ + 1) := by
      have : (ε / 3)⁻¹ = 3 * ε⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε⁻¹ := (inv_pos.mpr hε₀).le
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlog_nn : 0 ≤ Real.log δ⁻¹ + 1 := by
      have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).mpr hδ₁
      linarith [Real.log_nonneg this]
    have hpow_le : ((n : ℝ) + 5 * (n : ℝ) + (ε / 3)⁻¹ + 1) ^ d₀ ≤
        (6 * ((n : ℝ) + ε⁻¹ + 1)) ^ d₀ :=
      pow_le_pow_left₀ (by have := inv_pos.mpr hε₀; positivity) hbase_le d₀
    calc (T.cost h : ℝ)
        ≤ C₀ * ((n : ℝ) + 5 * (n : ℝ) + (ε / 3)⁻¹ + 1) ^ d₀ * (Real.log δ⁻¹ + 1) := hc₀
      _ ≤ C₀ * (6 * ((n : ℝ) + ε⁻¹ + 1)) ^ d₀ * (Real.log δ⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC₀.le) hlog_nn
      _ = C * ((n : ℝ) + ε⁻¹ + 1) ^ d₀ * (Real.log δ⁻¹ + 1) := by
          dsimp [C]; rw [mul_pow]; ring
  · intro s B b hB
    obtain ⟨_hB_eq, hATA⟩ := thetaFactorMatrix_spec hB
    obtain ⟨hs1, _, _, _⟩ := inDirectThetaRange_iff.mp hB
    have hgs := isGaussianSandwichedLogConcave_truncLogConcaveIntegrand
      (thetaFactorMatrix s B) b hs1 hATA (thetaTruncCutoff n ε)
    obtain ⟨hgood, hbad⟩ := hacc _ hgs
    refine ⟨hgood.trans (PMF.toOuterMeasure_mono M fun T hT ↦
      directTheta_good_of_quad_good hε₀ hε₁ b hB hT.1), ?_⟩
    refine (PMF.toOuterMeasure_mono M fun T hT ↦ ?_).trans hbad
    have hT1 : ε * (B.posDefThetaChar b).re <
        |evalDirectThetaTree s ε B b T - (B.posDefThetaChar b).re| := hT.1
    simp only [Set.mem_ofPred_eq]
    by_contra hle
    push Not at hle
    have hg := directTheta_good_of_quad_good hε₀ hε₁ b hB hle
    linarith

/-- **Section 2.1 Reciprocal FPRAS under `(2.1.3)` and `(2.1.4)`**: randomized polynomial-time
approximation of the shifted theta series `Θ(B, y)` within relative error `ε` whenever
`InReciprocalThetaRange s B` holds (including `InSimpleReciprocalThetaRange s B` for `s ≥ 3`). -/
theorem reciprocal_theta_fpras :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
            (T.cost h : ℝ) ≤ C * ((n : ℝ) + ε⁻¹ + 1) ^ d ∧
            ∀ s : ℝ, 1 ≤ s →
              ((n * thetaTruncCutoff n ε * T.cost h : ℕ) : ℝ) ≤
                C * ((n : ℝ) + s + ε⁻¹ + 1) ^ (d + 2)) ∧
          ∀ (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)),
            InReciprocalThetaRange s B →
            (3 / 4 : ℝ≥0∞) ≤
              M.toOuterMeasure
                {T | |evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y| ≤
                  ε * B.posDefThetaShift y} := by
  obtain ⟨C, d, hC, h33⟩ := theorem_3_3
  refine ⟨C, d, hC, ?_⟩
  intro n ε hε₀ hε₁
  obtain ⟨M, hcost, hacc⟩ := h33 n ε hε₀ hε₁
  refine ⟨M, hcost, ?_⟩
  intro s B y hB
  obtain ⟨_, hB_pd, _, _⟩ := inReciprocalThetaRange_iff.mp hB
  have hdual := inDirectThetaRange_pi_sq_inv_of_inReciprocalThetaRange hB
  have hprob := hacc s (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) hdual
  refine hprob.trans (PMF.toOuterMeasure_mono M fun T hT ↦ ?_)
  have hT1 : |evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T -
      ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re| ≤
      ε * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re := hT.1
  simp only [Set.mem_ofPred_eq]
  have hrec := Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hB_pd y
  rw [Fintype.card_fin] at hrec
  let fac : ℝ := Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det
  have hfac_pos : 0 < fac :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hB_pd.det_pos)
  have hsub : evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y =
      fac * (evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T -
        ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := by
    rw [evalReciprocalThetaTree_def, hrec]
    dsimp [fac]
    ring
  rw [hsub, abs_mul, abs_of_pos hfac_pos, hrec]
  calc fac * |evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T -
          ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re|
      ≤ fac * (ε * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) :=
        mul_le_mul_of_nonneg_left hT1 hfac_pos.le
    _ = ε * (fac * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := by ring

/-- Confidence-amplified reciprocal FPRAS achieving failure probability at most `δ` on
`Θ(B, y)` under `InReciprocalThetaRange s B`. -/
theorem reciprocal_theta_fpras_amplified :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
            (T.cost h : ℝ) ≤ C * ((n : ℝ) + ε⁻¹ + 1) ^ d * (Real.log δ⁻¹ + 1)) ∧
          ∀ (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)),
            InReciprocalThetaRange s B →
            ENNReal.ofReal (1 - δ) ≤
              M.toOuterMeasure
                {T | |evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y| ≤
                  ε * B.posDefThetaShift y} ∧
            M.toOuterMeasure
                {T | ε * B.posDefThetaShift y <
                  |evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y|} ≤
              ENNReal.ofReal δ := by
  obtain ⟨C, d, hC, h33⟩ := theorem_3_3_amplified
  refine ⟨C, d, hC, ?_⟩
  intro n ε δ hε₀ hε₁ hδ₀ hδ₁
  obtain ⟨M, hcost, hacc⟩ := h33 n ε δ hε₀ hε₁ hδ₀ hδ₁
  refine ⟨M, hcost, ?_⟩
  intro s B y hB
  obtain ⟨_, hB_pd, _, _⟩ := inReciprocalThetaRange_iff.mp hB
  have hdual := inDirectThetaRange_pi_sq_inv_of_inReciprocalThetaRange hB
  obtain ⟨hgood, hbad⟩ := hacc s (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) hdual
  have hrec := Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hB_pd y
  rw [Fintype.card_fin] at hrec
  let fac : ℝ := Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det
  have hfac_pos : 0 < fac :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hB_pd.det_pos)
  have hiff : ∀ T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ,
      (|evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y| ≤
          ε * B.posDefThetaShift y) ↔
        (|evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T -
            ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re| ≤
          ε * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := fun T ↦ by
    have hsub : evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y =
        fac * (evalDirectThetaTree s ε (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) T -
          ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := by
      rw [evalReciprocalThetaTree_def, hrec]; dsimp [fac]; ring
    rw [hsub, abs_mul, abs_of_pos hfac_pos, hrec]
    have hrhs : ε * (fac * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) =
        fac * (ε * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := by ring
    rw [hrhs]
    exact mul_le_mul_iff_right₀ hfac_pos
  refine ⟨hgood.trans (PMF.toOuterMeasure_mono M fun T hT ↦ (hiff T).mpr hT.1), ?_⟩
  refine (PMF.toOuterMeasure_mono M fun T hT ↦ ?_).trans hbad
  have hT1 : ε * B.posDefThetaShift y <
      |evalReciprocalThetaTree s ε B y T - B.posDefThetaShift y| := hT.1
  simp only [Set.mem_ofPred_eq, ← not_le] at hT1 ⊢
  exact mt (hiff T).mpr hT1

private lemma abs_posDefTheta_sub_shiftedTheta_kerLattice_smooth_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    let B := subspaceSplitMatrix (kerSubspace A) s t
    |B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) s 0| ≤
      Real.exp (2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) - 1 := by
  intro B
  have hB : B.PosDef := posDef_subspaceSplitMatrix (kerSubspace A) hs ht
  have hsum_lat : Summable fun u : kerLattice A ↦
      Real.exp (-s * ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    simpa only [sub_zero] using ZLattice.summable_shiftedTheta (kerLattice A) hs 0
  have hsum_B : Summable fun x : Fin n → ℤ ↦
      Real.exp (-((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)))) :=
    hB.summable_posDefTheta
  let f : kerLattice A → (Fin n → ℤ) := fun u ↦
    Classical.choose (mem_stdZLattice_iff.mp ((mem_kerLattice_iff A).mp u.2).1)
  have hf_spec : ∀ u : kerLattice A, zVec (f u) = (u : EuclideanSpace ℝ (Fin n)) := fun u ↦
    Classical.choose_spec (mem_stdZLattice_iff.mp ((mem_kerLattice_iff A).mp u.2).1)
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    apply Subtype.ext
    rw [← hf_spec u, ← hf_spec v, huv]
  have hker_le_B : ZLattice.shiftedTheta (kerLattice A) s 0 ≤ B.posDefTheta := by
    rw [shiftedTheta_kerLattice_eq, Matrix.posDefTheta_def]
    refine hsum_lat.tsum_le_tsum_of_inj f hf_inj (fun _ _ ↦ (Real.exp_pos _).le) (fun u ↦ ?_)
      hsum_B
    refine Real.exp_le_exp.mpr ?_
    rw [← quadForm_zVec, hf_spec u, quadForm_def,
      toEuclideanLin_subspaceSplitMatrix_of_mem _ s t ((mem_kerLattice_iff A).mp u.2).2,
      inner_smul_right, real_inner_self_eq_norm_sq, neg_mul]
  have hs_pd : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hs
  have hB_le_s : B.posDefTheta ≤ Matrix.posDefTheta (s • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.posDefTheta_def, Matrix.posDefTheta_def]
    refine hsum_B.tsum_le_tsum (fun x ↦ Real.exp_le_exp.mpr ?_) hs_pd.summable_posDefTheta
    have hle := quadForm_le_of_loewnerLE (loewnerLE_subspaceSplitMatrix (kerSubspace A) s ht)
      (zVec x)
    rw [quadForm_smul, quadForm_one] at hle
    rw [← quadForm_zVec, ← quadForm_zVec, quadForm_smul, quadForm_one]
    exact neg_le_neg hle
  have h1_le : 1 ≤ ZLattice.shiftedTheta (kerLattice A) s 0 :=
    ZLattice.one_le_shiftedTheta_zero (kerLattice A) hs
  rw [abs_of_nonneg (sub_nonneg.mpr hker_le_B)]
  linarith [posDefTheta_smul_one_le n hs]

/-- **Section 2.2 / Example 5.2 Algorithmic Subspace Theta Approximation**: for fixed `δ > 0` and
`γₙ = o(n^δ)` with `1 ≤ γₙ`, Algorithm 3.2 provides a uniform randomized decision tree `M` (for
each `0 < ε ≤ 1` and sufficiently large `n`) that, for every `m × n` integer matrix `A` of full
row rank `m < n` and `‖A‖ ≤ γₙ`, approximates `Θ_Λ(s)` on
`B = subspaceSplitMatrix (kerSubspace A) s (e^s/5)` at `s = (1/2 + δ) ln n` within relative error
`ε + errₙ` with `errₙ → 0` as `n → ∞`, in query complexity polynomial in `n` and `ε⁻¹`. -/
theorem subspace_theta_fpras_asymptotic {δ : ℝ} (hδ : 0 < δ)
    {γ : ℕ → ℝ} (hγ : ∀ᶠ n in atTop, 1 ≤ γ n)
    (h_o : Asymptotics.IsLittleO atTop γ (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    ∃ (C : ℝ) (d : ℕ) (err : ℕ → ℝ),
      0 < C ∧
      Tendsto err atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∀ᶠ (n : ℕ) in atTop,
          let s := (1 / 2 + δ) * Real.log (n : ℝ)
          ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin n)) ℝ ℝ),
            (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
              (T.cost h : ℝ) ≤ C * ((n : ℝ) + ε⁻¹ + 1) ^ d) ∧
            ∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
              (A.map (Int.cast : ℤ → ℝ)).rank = m →
              m < n →
              ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ γ n →
              let B := subspaceSplitMatrix (kerSubspace A) s (Real.exp s / 5)
              (3 / 4 : ℝ≥0∞) ≤
                M.toOuterMeasure
                  {T | |evalDirectThetaTree s ε B 0 T -
                      ZLattice.shiftedTheta (kerLattice A) s 0| ≤
                    (ε + err n) * ZLattice.shiftedTheta (kerLattice A) s 0} := by
  obtain ⟨C, d, hC, h33⟩ := theorem_3_3
  let sFn : ℕ → ℝ := fun n ↦ (1 / 2 + δ) * Real.log (n : ℝ)
  have hs_atTop : Tendsto sFn atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by linarith)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_s3 : ∀ᶠ (n : ℕ) in atTop, 3 ≤ sFn n := hs_atTop.eventually_ge_atTop 3
  by_cases hδ_le : δ ≤ 1 / 2
  · let diffBound : ℕ → ℝ := fun n ↦
      Real.exp (-(n : ℝ) ^ (1 / 2 + δ) / (5 * γ n ^ 2) +
        2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ))))
    let err : ℕ → ℝ := fun n ↦ 2 * diffBound n
    have hdiff_zero : Tendsto diffBound atTop (𝓝 0) :=
      tendsto_example52_bound_atTop hδ hδ_le hγ h_o
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      simpa [err] using hdiff_zero.const_mul 2
    refine ⟨C, d, err, hC, herr_zero, ?_⟩
    intro ε hε₀ hε₁
    filter_upwards [hev_s3, eventually_ge_atTop 2, hγ] with n hs3 hn2 hγn
    obtain ⟨M, hcost, hacc⟩ := h33 n ε hε₀ hε₁
    refine ⟨M, fun T hT h ↦ (hcost T hT h).1, ?_⟩
    intro m A h_rk h_lt hA
    let B : Matrix (Fin n) (Fin n) ℝ :=
      subspaceSplitMatrix (kerSubspace A) (sFn n) (Real.exp (sFn n) / 5)
    have hrange : InDirectThetaRange (sFn n) B :=
      inDirectThetaRange_of_inSimpleDirectThetaRange
        (inSimpleDirectThetaRange_subspaceSplitMatrix (kerSubspace A) hs3)
    have hprob := hacc (sFn n) B 0 hrange
    have hdiff_le :
        |B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) (sFn n) 0| ≤ diffBound n :=
      abs_posDefTheta_sub_shiftedTheta_kerLattice_example52_le hn2 A h_rk h_lt hγn hδ hA
        (posDef_subspaceSplitMatrix _ (by linarith)
          (div_nonneg (Real.exp_pos _).le (by norm_num)))
        (fun v hv ↦ toEuclideanLin_subspaceSplitMatrix_of_mem _ _ _ hv)
        (fun v hv ↦ toEuclideanLin_subspaceSplitMatrix_of_mem_orthogonal _ _ _ hv)
    refine hprob.trans (PMF.toOuterMeasure_mono M fun T hT ↦ ?_)
    have hT1 := hT.1
    simp only [Set.mem_ofPred_eq, Matrix.posDefThetaChar_zero, Complex.ofReal_re] at hT1 ⊢
    let θB := B.posDefTheta
    let θΛ := ZLattice.shiftedTheta (kerLattice A) (sFn n) 0
    have hθΛ_ge1 : 1 ≤ θΛ := ZLattice.one_le_shiftedTheta_zero (kerLattice A) (by linarith)
    have hθB_le : θB ≤ θΛ + diffBound n := by
      have : θB - θΛ ≤ |θB - θΛ| := le_abs_self _
      dsimp [θB, θΛ] at this ⊢
      linarith
    have htri : |evalDirectThetaTree (sFn n) ε B 0 T - θΛ| ≤
        |evalDirectThetaTree (sFn n) ε B 0 T - θB| + diffBound n := by
      have h1 : |evalDirectThetaTree (sFn n) ε B 0 T - θΛ| ≤
          |evalDirectThetaTree (sFn n) ε B 0 T - θB| + |θB - θΛ| := by
        simpa [θB, θΛ] using
          abs_add_le (evalDirectThetaTree (sFn n) ε B 0 T - θB) (θB - θΛ)
      exact h1.trans (add_le_add le_rfl hdiff_le)
    have herr_nn : 0 ≤ diffBound n := (Real.exp_pos _).le
    dsimp [err]
    nlinarith
  · have hδ_gt : 1 / 2 < δ := lt_of_not_ge hδ_le
    let diffBound : ℕ → ℝ := fun n ↦
      Real.exp (2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) - 1
    let err : ℕ → ℝ := fun n ↦ 2 * diffBound n
    have hpow_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - δ)) atTop (𝓝 0) := by
      have h_eq : (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - δ)) = fun n : ℕ ↦ (n : ℝ) ^ (-(δ - 1 / 2)) := by
        ext n; ring_nf
      rw [h_eq]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hneg_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 + δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 + δ)).comp tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun n : ℕ ↦
        2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (hpow_neg.const_mul 2).mul ((hneg_rpow.const_sub 1).inv₀ (by norm_num))
    have hdiff_zero : Tendsto diffBound atTop (𝓝 0) := by
      simpa [diffBound] using ((Real.continuous_exp.tendsto 0).comp harg).sub_const 1
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      simpa [err] using hdiff_zero.const_mul 2
    refine ⟨C, d, err, hC, herr_zero, ?_⟩
    intro ε hε₀ hε₁
    filter_upwards [hev_s3, eventually_ge_atTop 2] with n hs3 hn2
    obtain ⟨M, hcost, hacc⟩ := h33 n ε hε₀ hε₁
    refine ⟨M, fun T hT h ↦ (hcost T hT h).1, ?_⟩
    intro m A _h_rk _h_lt _hA
    let B : Matrix (Fin n) (Fin n) ℝ :=
      subspaceSplitMatrix (kerSubspace A) (sFn n) (Real.exp (sFn n) / 5)
    have hrange : InDirectThetaRange (sFn n) B :=
      inDirectThetaRange_of_inSimpleDirectThetaRange
        (inSimpleDirectThetaRange_subspaceSplitMatrix (kerSubspace A) hs3)
    have hprob := hacc (sFn n) B 0 hrange
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hs_exp_eq : 2 * (n : ℝ) * Real.exp (-(sFn n)) / (1 - Real.exp (-(sFn n))) =
        2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ))) := by
      have hexp : Real.exp (-(sFn n)) = (n : ℝ) ^ (-(1 / 2 + δ)) := by
        dsimp [sFn]
        rw [Real.rpow_def_of_pos hn_pos]
        congr 1
        ring
      have hmul : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + δ)) = (n : ℝ) ^ (1 / 2 - δ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      rw [hexp, mul_assoc, hmul]
    have hdiff_le :
        |B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) (sFn n) 0| ≤ diffBound n := by
      have hsm := abs_posDefTheta_sub_shiftedTheta_kerLattice_smooth_le A (s := sFn n)
        (t := Real.exp (sFn n) / 5) (by linarith) (div_nonneg (Real.exp_pos _).le (by norm_num))
      simpa [B, diffBound, hs_exp_eq] using hsm
    refine hprob.trans (PMF.toOuterMeasure_mono M fun T hT ↦ ?_)
    have hT1 := hT.1
    simp only [Set.mem_ofPred_eq, Matrix.posDefThetaChar_zero, Complex.ofReal_re] at hT1 ⊢
    let θB := B.posDefTheta
    let θΛ := ZLattice.shiftedTheta (kerLattice A) (sFn n) 0
    have hθΛ_ge1 : 1 ≤ θΛ := ZLattice.one_le_shiftedTheta_zero (kerLattice A) (by linarith)
    have hθB_le : θB ≤ θΛ + diffBound n := by
      have : θB - θΛ ≤ |θB - θΛ| := le_abs_self _
      dsimp [θB, θΛ] at this ⊢
      linarith
    have htri : |evalDirectThetaTree (sFn n) ε B 0 T - θΛ| ≤
        |evalDirectThetaTree (sFn n) ε B 0 T - θB| + diffBound n := by
      have h1 : |evalDirectThetaTree (sFn n) ε B 0 T - θΛ| ≤
          |evalDirectThetaTree (sFn n) ε B 0 T - θB| + |θB - θΛ| := by
        simpa [θB, θΛ] using
          abs_add_le (evalDirectThetaTree (sFn n) ε B 0 T - θB) (θB - θΛ)
      exact h1.trans (add_le_add le_rfl hdiff_le)
    have herr_nn : 0 ≤ diffBound n := by
      have harg_nn : 0 ≤ 2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ))) := by
        have hp1 : 0 ≤ (n : ℝ) ^ (1 / 2 - δ) := Real.rpow_nonneg hn_pos.le _
        have hp2 : (n : ℝ) ^ (-(1 / 2 + δ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
        have hlt1 : (n : ℝ) ^ (-(1 / 2 + δ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn2) (by linarith)
        exact div_nonneg (by positivity) (sub_pos.mpr hlt1).le
      dsimp [diffBound]
      linarith [Real.one_le_exp harg_nn]
    dsimp [err]
    nlinarith

end

end Papers.arxiv_2208_05405
