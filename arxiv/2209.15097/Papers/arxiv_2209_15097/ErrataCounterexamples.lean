module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.CenterSeparation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Shared Counterexample Helpers for `lem:sepa1` and `thm:main_thm`

Scalar-covariance identities, exact two-scale `covRatioOpNorm` and `centroidSepSq` calculations,
contiguous cluster-size lemmas, and coordinate-product standard Gaussian probability helpers used by
the `arXiv:2209.15097v1` counterexample modules, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `smul_one_inv_ec`, `klDivEigRatio_smul_one_eq`, `norm_sq_inv_sqrt_smul_one_single_ec`: exact
  scalar-matrix inverse, KL eigenvalue ratio, and Mahalanobis norm for covariances `c • 1`.
- `covRatioOpNorm_two_scale_eq`, `centroidSepSq_two_scale_eq`: exact parameter formulas for
  two-scale covariance families `![1, L • 1]`.
- `card_clusterFiber_fin_range_eq`, `minHarmonicClusterSize_eq_of_const_card`: cluster-size
  identities for contiguous partitions.
- `exists_pi_product_stdGaussian`, `measureReal_gaussianReal_Icc_ge`, `log_one_add_sub_div_ge`:
  coordinate-product standard Gaussian spaces, rectangular lower bounds, and elementary KL bounds.

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 574–592)
  and Appendix A.5.3 (`\label{lem:sepa1}`, lines 1216–1241), and
  `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section CounterexampleHelpers

/-- Positive definiteness of a positive scalar multiple `c • 1` of the identity matrix. -/
lemma smul_one_posDef_ec {p : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

/-- Exact matrix inverse of a nonzero scalar multiple `c • 1`. -/
lemma smul_one_inv_ec {p : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = c⁻¹ • 1 :=
  Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul])

/-- Continuous functional calculus square root of a nonnegative scalar matrix `c • 1`. -/
lemma cfcSqrt_smul_one_ec {p : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin p) (Fin p) ℝ)) = √c • 1 := by
  have hpos : (0 : Matrix (Fin p) (Fin p) ℝ) ≤ √c • 1 :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c))
  exact CFC.sqrt_unique (b := √c • 1)
    (by rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hc]) hpos

/-- Operator `ℓ₂` norm of a scalar matrix `c • 1` for `0 < p`. -/
lemma l2_opNorm_smul_one_ec {p : ℕ} (hp : 0 < p) (c : ℝ) :
    ‖c • (1 : Matrix (Fin p) (Fin p) ℝ)‖ = |c| := by
  have hdiag : c • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact pi_norm_const c

private lemma eigenvalues_smul_one_ec {p : ℕ} {c : ℝ}
    (hB : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian) (i : Fin p) :
    hB.eigenvalues i = c := by
  have hdiag : c • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hcp : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).charpoly =
      ∏ _j : Fin p, (Polynomial.X - Polynomial.C c) := by
    rw [hdiag, Matrix.charpoly_diagonal]
  have hev := hB.charpoly_eq
  rw [hcp] at hev
  have hroot : Polynomial.IsRoot (∏ _j : Fin p, (Polynomial.X - Polynomial.C c))
      (hB.eigenvalues i) := by
    rw [hev, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  rcases hroot with ⟨_, _, h0⟩
  simpa [sub_eq_zero] using h0

/-- Exact spectral KL-divergence ratio for scalar covariance multiples `a • 1` and `b • 1`. -/
lemma klDivEigRatio_smul_one_eq {p : ℕ} (hp : 0 < p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    klDivEigRatio (a • (1 : Matrix (Fin p) (Fin p) ℝ)) (b • 1) =
      ((b / a - 1) - Real.log (b / a)) / |b / a - 1| := by
  have hB : (relCovDiff (a • (1 : Matrix (Fin p) (Fin p) ℝ)) (b • 1)).IsHermitian :=
    isHermitian_relCovDiff (smul_one_posDef_ec ha)
  have hs : √b * a⁻¹ * √b = b / a := by
    rw [mul_right_comm, Real.mul_self_sqrt hb.le, div_eq_mul_inv]
  have hdiff : relCovDiff (a • (1 : Matrix (Fin p) (Fin p) ℝ)) (b • 1) = (b / a - 1) • 1 := by
    rw [relCovDiff_def, cfcSqrt_smul_one_ec hb.le, smul_one_inv_ec ha.ne', smul_mul_smul_comm,
      smul_mul_smul_comm, mul_one, mul_one, hs, sub_smul, one_smul]
  have hB' : ((b / a - 1) • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := hdiff ▸ hB
  rw [klDivEigRatio_def, show (CFC.sqrt (b • (1 : Matrix (Fin p) (Fin p) ℝ)) *
      (a • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *
      CFC.sqrt (b • (1 : Matrix (Fin p) (Fin p) ℝ)) - 1) =
      (b / a - 1) • (1 : Matrix (Fin p) (Fin p) ℝ) from hdiff,
    dite_eq_left hB', dite_eq_left hp]
  dsimp only
  have heig : ∀ i : Fin p, hB'.eigenvalues i = b / a - 1 := fun i ↦
    eigenvalues_smul_one_ec hB' i
  have hm_eq : (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦
      |hB'.eigenvalues i|) = |b / a - 1| := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [heig i]) ?_
    exact (by rw [heig ⟨0, hp⟩] : |b / a - 1| ≤ |hB'.eigenvalues ⟨0, hp⟩|).trans
      (Finset.le_sup' (fun i : Fin p ↦ |hB'.eigenvalues i|) (Finset.mem_univ ⟨0, hp⟩))
  have hm_ne : |b / a - 1| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr (mt (div_eq_one_iff_eq ha.ne').mp hne))
  rw [hm_eq, ite_eq_right hm_ne]
  have hsum : (∑ i : Fin p, (hB'.eigenvalues i - Real.log (1 + hB'.eigenvalues i))) =
      (p : ℝ) * ((b / a - 1) - Real.log (b / a)) := by
    simp_rw [heig, add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [hsum, mul_div_mul_left _ _ hp_ne]

/-- Mahalanobis squared norm of a scalar multiple of the first basis vector under `c • 1`. -/
lemma norm_sq_inv_sqrt_smul_one_single_ec {p : ℕ} (hp : 0 < p) {c : ℝ}
    (hc : 0 < c) (t : ℝ) :
    ‖(CFC.sqrt (c • (1 : Matrix (Fin p) (Fin p) ℝ)))⁻¹.toEuclideanLin
        (t • EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ))‖ ^ 2 = t ^ 2 / c := by
  have hsc : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hlin : ((√c)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
      (EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)) =
      (√c)⁻¹ • EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ) := by
    ext i; simp
  rw [cfcSqrt_smul_one_ec hc.le, smul_one_inv_ec hsc, map_smul, hlin, smul_smul, norm_smul,
    Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt hc.le]
  ring

/-- Relative covariance operator norm for the two-scale family
`Sigma k = if k.1 = 0 then 1 else L • 1`. -/
lemma covRatioOpNorm_two_scale_eq {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K) {L : ℝ} (hL : 1 ≤ L) :
    covRatioOpNorm (fun k : Fin K ↦ if k.1 = 0 then (1 : Matrix (Fin p) (Fin p) ℝ) else L • 1) =
      L := by
  let Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ :=
    fun k ↦ if k.1 = 0 then (1 : Matrix (Fin p) (Fin p) ℝ) else L • 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hentry : ∀ a b : Fin K,
      ‖CFC.sqrt (Sigma b) * (Sigma a)⁻¹ * CFC.sqrt (Sigma b)‖ ≤ L := fun a b ↦ by
    have hsa : ∃ sa : ℝ, 0 < sa ∧ Sigma a = sa • 1 ∧ (sa = 1 ∨ sa = L) := by
      by_cases ha : a.1 = 0
      · exact ⟨1, zero_lt_one, by simp [Sigma, ha], Or.inl rfl⟩
      · exact ⟨L, hL_pos, by simp [Sigma, ha], Or.inr rfl⟩
    have hsb : ∃ sb : ℝ, 0 < sb ∧ Sigma b = sb • 1 ∧ (sb = 1 ∨ sb = L) := by
      by_cases hb : b.1 = 0
      · exact ⟨1, zero_lt_one, by simp [Sigma, hb], Or.inl rfl⟩
      · exact ⟨L, hL_pos, by simp [Sigma, hb], Or.inr rfl⟩
    rcases hsa with ⟨sa, hsa_pos, ha_eq, hsa_val⟩
    rcases hsb with ⟨sb, hsb_pos, hb_eq, hsb_val⟩
    have hs : √sb * sa⁻¹ * √sb = sb * sa⁻¹ := by
      rw [mul_right_comm, Real.mul_self_sqrt hsb_pos.le]
    rw [ha_eq, hb_eq, cfcSqrt_smul_one_ec hsb_pos.le, smul_one_inv_ec hsa_pos.ne',
      smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one, hs,
      l2_opNorm_smul_one_ec hp, abs_of_pos (by positivity)]
    rcases hsa_val with rfl | rfl <;> rcases hsb_val with rfl | rfl
    · simpa using hL
    · simp
    · simp only [one_mul, inv_le_iff_one_le_mul₀ hL_pos]; nlinarith
    · rw [mul_inv_cancel₀ hL_pos.ne']; exact hL
  rw [covRatioOpNorm_def, dite_eq_left hK]
  refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ hentry q.1 q.2) ?_
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  have hmem : (k₀, k₁) ∈
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2) := by
    simp [k₀, k₁, Fin.ext_iff]
  have hk₀ : Sigma k₀ = 1 := by simp [Sigma, k₀]
  have hk₁ : Sigma k₁ = L • 1 := by simp [Sigma, k₁, show (1 : ℕ) ≠ 0 by omega]
  have hval : ‖CFC.sqrt (Sigma k₁) * (Sigma k₀)⁻¹ * CFC.sqrt (Sigma k₁)‖ = L := by
    rw [hk₀, hk₁, inv_one, Matrix.mul_one, cfcSqrt_smul_one_ec hL_pos.le, smul_mul_smul_comm,
      mul_one, Real.mul_self_sqrt hL_pos.le, l2_opNorm_smul_one_ec hp, abs_of_pos hL_pos]
  exact hval.symm.le.trans (Finset.le_sup' (fun q : Fin K × Fin K ↦
    ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖) hmem)

/-- Centroid separation for the 2-cluster scale family with `μ = ![0, √(L * U) • e₀]`. -/
lemma centroidSepSq_two_scale_eq {p : ℕ} (hp : 0 < p) {L U : ℝ} (hL : 1 ≤ L) (hU : 0 ≤ U) :
    centroidSepSq (fun k : Fin 2 ↦ if k.1 = 0 then 0 else
        √(L * U) • EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ))
      (fun k : Fin 2 ↦ if k.1 = 0 then (1 : Matrix (Fin p) (Fin p) ℝ) else L • 1) = U := by
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ 1
  let d : ℝ := √(L * U)
  let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := fun k ↦ if k.1 = 0 then 0 else d • e₀
  let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := fun k ↦ if k.1 = 0 then 1 else L • 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hd_sq : d ^ 2 = L * U := Real.sq_sqrt (by positivity)
  have h01 : ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ ^ 2 = d ^ 2 := by
    rw [show Sigma 0 = (1 : ℝ) • 1 by simp [Sigma],
      show μ 0 - μ 1 = (-d) • e₀ by simp [μ, neg_smul],
      norm_sq_inv_sqrt_smul_one_single_ec hp zero_lt_one (-d), neg_sq, div_one]
  have h10 : ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 0)‖ ^ 2 = U := by
    rw [show Sigma 1 = L • 1 by simp [Sigma], show μ 1 - μ 0 = d • e₀ by simp [μ],
      norm_sq_inv_sqrt_smul_one_single_ec hp hL_pos d, hd_sq,
      mul_div_cancel_left₀ U hL_pos.ne']
  have h01_ge : U ≤ d ^ 2 := by rw [hd_sq]; nlinarith
  rw [centroidSepSq_def, dite_eq_left (le_rfl : 2 ≤ 2)]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun q hq ↦ ?_)
  · exact (Finset.inf'_le _ (by simp : ((1 : Fin 2), (0 : Fin 2)) ∈ _)).trans_eq h10
  · rcases q with ⟨a, b⟩
    have hab : a ≠ b := (Finset.mem_filter.mp hq).2
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact h01_ge.trans h01.ge
    · exact h10.ge
    · exact absurd rfl hab

/-- Cardinality of a contiguous cluster `[a, a + b)` in `Fin n`. -/
lemma card_clusterFiber_fin_range_eq {n K : ℕ} (z : Fin n → Fin K) (k : Fin K)
    (a b : ℕ) (hab : a + b ≤ n) (hmem : ∀ i : Fin n, z i = k ↔ a ≤ i.1 ∧ i.1 < a + b) :
    (clusterFiber z k).card = b := by
  let f : Fin b → Fin n := fun i ↦ ⟨a + i.1, by omega⟩
  have hf : Function.Injective f := fun i j h ↦ by
    have hv : (f i).1 = (f j).1 := congrArg Fin.val h
    exact Fin.ext (by dsimp [f] at hv; omega)
  have hset : clusterFiber z k = Finset.univ.map ⟨f, hf⟩ := by
    ext i
    simp only [mem_clusterFiber_iff, hmem, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hi₁, hi₂⟩ ↦ ⟨⟨i.1 - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩, ?_⟩
    rintro ⟨j, hj⟩
    rw [← hj]
    exact ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  rw [hset, Finset.card_map, Finset.card_fin]

/-- Exact `minHarmonicClusterSize` when all clusters have equal cardinality `m₀`. -/
lemma minHarmonicClusterSize_eq_of_const_card {n K m₀ : ℕ} (hK : 2 ≤ K)
    {z : Fin n → Fin K} (hcard : ∀ k : Fin K, (clusterFiber z k).card = m₀) :
    minHarmonicClusterSize z = (m₀ : ℝ) := by
  rw [minHarmonicClusterSize_def, dite_eq_left hK]
  have hval : ∀ q : Fin K × Fin K,
      (2 * ((clusterFiber z q.1).card : ℝ) * ((clusterFiber z q.2).card : ℝ)) /
        (((clusterFiber z q.1).card : ℝ) + ((clusterFiber z q.2).card : ℝ)) = (m₀ : ℝ) := by
    intro q
    rw [hcard q.1, hcard q.2]
    rcases eq_or_ne m₀ 0 with rfl | hm0
    · simp
    · have hm' : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      field_simp [hm']; ring
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun q _ ↦ (hval q).ge)
  obtain ⟨q₀, hq₀⟩ := distinctPairs_nonempty hK
  exact (Finset.inf'_le _ hq₀).trans_eq (hval q₀)

/-- Coordinate-product standard Gaussian probability space on `Ω = Fin n → Fin p → ℝ` together
with the exact product formula on coordinate boxes. -/
lemma exists_pi_product_stdGaussian (p n : ℕ) :
    let Ω := Fin n → Fin p → ℝ
    let μ₁ : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
    let P : Measure Ω := Measure.pi fun _ ↦ μ₁
    let Z : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ WithLp.toLp 2 (ω i)
    iIndepFun Z P ∧
      (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      (∀ S : Fin n → Fin p → Set ℝ,
        P.real {ω | ∀ i r, ω i r ∈ S i r} =
          ∏ i : Fin n, ∏ r : Fin p, (gaussianReal 0 1).real (S i r)) := by
  intro Ω μ₁ P Z
  have hind_eval : iIndepFun (fun i (ω : Ω) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.continuous.measurable
  have hind : iIndepFun Z P := hind_eval.comp (fun _ ↦ WithLp.toLp 2) (fun _ ↦ hmeas_toLp)
  have hlaw : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P := fun i ↦ by
    have heval : HasLaw (fun ω : Ω ↦ ω i) μ₁ P :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ₁) i).hasLaw
    have htoLp : HasLaw (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p))
        (stdGaussian (EuclideanSpace ℝ (Fin p))) μ₁ :=
      HasLaw.mk hmeas_toLp.aemeasurable map_pi_eq_stdGaussian
    exact htoLp.comp heval
  refine ⟨hind, hlaw, fun S ↦ ?_⟩
  have hset : {ω : Ω | ∀ i r, ω i r ∈ S i r} =
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun r ↦ S i r :=
    Set.ext fun _ ↦ ⟨fun h _ _ _ _ ↦ h _ _, fun h i r ↦ h i trivial r trivial⟩
  rw [hset, measureReal_def, Measure.pi_pi]
  have hrow : ∀ i : Fin n, μ₁ (Set.pi Set.univ fun r ↦ S i r) =
      ∏ r : Fin p, (gaussianReal 0 1 : Measure ℝ) (S i r) := fun i ↦
    Measure.pi_pi (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) (fun r ↦ S i r)
  simp_rw [hrow, ENNReal.toReal_prod, measureReal_def]

/-- Lower bound on `(gaussianReal 0 1).real (Set.Icc a b)` for any `[a, b] ⊆ [-L, L]`. -/
lemma measureReal_gaussianReal_Icc_ge {a b L : ℝ}
    (hab : a ≤ b) (ha : -L ≤ a) (hb : b ≤ L) :
    (b - a) * gaussianPDFReal 0 1 L ≤ (gaussianReal 0 1).real (Set.Icc a b) := by
  have hle : ∀ x ∈ Set.Icc a b, gaussianPDFReal 0 1 L ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hxL : |x| ≤ L := abs_le.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hsq : x ^ 2 ≤ L ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxL 2
    linarith
  calc (b - a) * gaussianPDFReal 0 1 L
      = volume.real (Set.Icc a b) * gaussianPDFReal 0 1 L := by
        rw [Real.volume_real_Icc_of_le hab]
    _ = ∫ _ in Set.Icc a b, gaussianPDFReal 0 1 L := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hle
    _ = (gaussianReal 0 1).real (Set.Icc a b) := by
        rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
            gaussianPDFReal_nonneg 0 1 x)]

/-- Quadratic lower bound `u ^ 2 / 4 ≤ log (1 + u) - u / (1 + u)` on `[0, 1 / 3]`. -/
lemma log_one_add_sub_div_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    u ^ 2 / 4 ≤ Real.log (1 + u) - u / (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / (1 + x) - x ^ 2 / 4
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (x * (2 - (1 + x) ^ 2) / (2 * (1 + x) ^ 2)) x := fun x hx ↦ by
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log hx1
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / (1 + y)) (1 / (1 + x) ^ 2) x := by
      have hq : HasDerivAt (fun y : ℝ ↦ y / (1 + y))
          ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
        (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) hx1
      exact hq.congr_deriv (by field_simp [hx1]; ring)
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (x / 2) x := by
      exact ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
    exact ((hlog.sub hdiv).sub hsq).congr_deriv (by field_simp [hx1]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ fun x hx ↦ ?_
    · refine ((ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1]).sub
        (ContinuousOn.div continuousOn_id (by fun_prop) fun x hx ↦ by linarith [hx.1])).sub
        (by fun_prop)
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · have hxIcc := interior_subset hx
      have hderiv' : deriv f x = x * (2 - (1 + x) ^ 2) / (2 * (1 + x) ^ 2) :=
        (hderiv x hxIcc).deriv
      rw [hderiv']
      have h1 : 0 ≤ x := hxIcc.1
      have h2 : (1 + x) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by nlinarith [hxIcc.1, hxIcc.2]
      have h3 : 0 ≤ 2 - (1 + x) ^ 2 := by linarith
      positivity
  have hle : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : 0 ≤ f u := hf0 ▸ hle
  dsimp [f] at hfu
  linarith

/-- Relative covariance operator norm for the 3-cluster two-scale family `![1, 1, M • 1]`. -/
lemma covRatioOpNorm_three_scale_ec {p : ℕ} (hp : 0 < p) {M : ℝ} (hM : 1 ≤ M) :
    covRatioOpNorm (![1, 1, M • 1] : Fin 3 → Matrix (Fin p) (Fin p) ℝ) = M := by
  let Sigma : Fin 3 → Matrix (Fin p) (Fin p) ℝ := ![1, 1, M • 1]
  have hscale : ∀ k : Fin 3, ∃ s : ℝ, 1 ≤ s ∧ s ≤ M ∧ Sigma k = s • 1 := fun k ↦ by
    fin_cases k
    · exact ⟨1, le_rfl, hM, by simp [Sigma]⟩
    · exact ⟨1, le_rfl, hM, by simp [Sigma]⟩
    · exact ⟨M, hM, le_rfl, by simp [Sigma]⟩
  have hentry : ∀ a b : Fin 3,
      ‖CFC.sqrt (Sigma b) * (Sigma a)⁻¹ * CFC.sqrt (Sigma b)‖ ≤ M := fun a b ↦ by
    rcases hscale a with ⟨sa, hsa1, _, ha_eq⟩
    rcases hscale b with ⟨sb, hsb1, hsbM, hb_eq⟩
    have hs : √sb * sa⁻¹ * √sb = sb * sa⁻¹ := by
      rw [mul_right_comm, Real.mul_self_sqrt (by linarith only [hsb1])]
    rw [ha_eq, hb_eq, cfcSqrt_smul_one_ec (by linarith only [hsb1]),
      smul_one_inv_ec (by linarith only [hsa1]), smul_mul_smul_comm, smul_mul_smul_comm,
      mul_one, mul_one, hs, l2_opNorm_smul_one_ec hp, abs_of_pos (by positivity),
      mul_inv_le_iff₀ (by linarith only [hsa1])]
    nlinarith only [hsb1, hsa1, hsbM, hM]
  rw [covRatioOpNorm_def, dite_eq_left (by norm_num : (2 : ℕ) ≤ 3)]
  refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ hentry q.1 q.2) ?_
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hval : ‖CFC.sqrt (Sigma 2) * (Sigma 0)⁻¹ * CFC.sqrt (Sigma 2)‖ = M := by
    change ‖CFC.sqrt (M • 1) * (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ * CFC.sqrt (M • 1)‖ = M
    rw [inv_one, mul_one, cfcSqrt_smul_one_ec hM_pos.le, smul_mul_smul_comm,
      mul_one, Real.mul_self_sqrt hM_pos.le, l2_opNorm_smul_one_ec hp, abs_of_pos hM_pos]
  exact hval.symm.le.trans (Finset.le_sup' (fun q : Fin 3 × Fin 3 ↦
    ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖)
    (by simp : ((0 : Fin 3), (2 : Fin 3)) ∈ _))

end CounterexampleHelpers

end Papers.arxiv_2209_15097

end
