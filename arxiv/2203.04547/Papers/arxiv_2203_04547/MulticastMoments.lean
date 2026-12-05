module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.LMMSEMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Multicast LMMSE Estimator Laws, Moments, Optimality, and Error Independence

Exact proper complex Gaussian distributions, second moments, antenna-diagonal MSE optimality, and
cross-system independence of the multicast user and group LMMSE channel estimators (`\hat{t}_{m,k}`
and `\hat{t}_m`) and estimation errors (`t_{m,k} - \hat{t}_{m,k}`) from `JUAM.tex` Eqs. (5)--(6).

## Main declarations

* `Papers.arxiv_2203_04547.hasLaw_multicastUserChannelHat`,
  `Papers.arxiv_2203_04547.hasLaw_multicastGroupChannelHat`,
  `Papers.arxiv_2203_04547.hasLaw_multicastUserChannelError`: exact multicast Gaussian laws.
* `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastUserChannelHat`,
  `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastGroupChannelHat`,
  `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastUserChannelError`: exact second moments.
* `Papers.arxiv_2203_04547.indepFun_multicastUserChannelError_blockProjection_compl`,
  `Papers.arxiv_2203_04547.indepFun_multicastUserChannelError_of_hatChannels`: independence of
  `t_{m,k} - \hat{t}_{m,k}` from all channel estimates `(\hat{c}, \hat{t})` across the system.
* `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastUserChannel_sub_diag_ge`: multicast LMMSE
  optimality among antenna-diagonal linear estimators.

## Source correspondence

* `JUAM.tex` Section II.C (Eqs. (5)--(6)), Section III.A (Eq. (10)), and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. Multicast Block-Matrix Helpers -/

private def multicastBlockMap (Km d : ℕ) (f : Fin Km → Fin d → ℂ) (g : Fin d → ℂ) :
    Matrix (Fin d) ((Fin Km × Fin d) ⊕ Fin d) ℂ :=
  Matrix.of fun i col ↦ match col with
    | Sum.inl (j, i') => if i = i' then f j i else 0
    | Sum.inr i' => if i = i' then g i else 0

private lemma multicastBlockMap_mulVec_sumElim {Km d : ℕ} (f : Fin Km → Fin d → ℂ) (g : Fin d → ℂ)
    (x : Fin Km → Fin d → ℂ) (y : Fin d → ℂ) (i : Fin d) :
    (multicastBlockMap Km d f g *ᵥ Sum.elim (fun p : Fin Km × Fin d ↦ x p.1 p.2) y) i =
      (∑ j : Fin Km, f j i * x j i) + g i * y i := by
  simp [multicastBlockMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma multicastBlockMap_mul_fromBlocks_mul_conjTranspose (Km d : ℕ) (σ : ℝ)
    (f₁ : Fin Km → Fin d → ℂ) (g₁ : Fin d → ℂ) (f₂ : Fin Km → Fin d → ℂ) (g₂ : Fin d → ℂ) :
    multicastBlockMap Km d f₁ g₁ *
        Matrix.fromBlocks (1 : Matrix (Fin Km × Fin d) (Fin Km × Fin d) ℂ) 0 0 ((σ : ℂ) • 1) *
        (multicastBlockMap Km d f₂ g₂)ᴴ =
      Matrix.diagonal fun i ↦
        (∑ j : Fin Km, f₁ j i * star (f₂ j i)) + (σ : ℂ) * (g₁ i * star (g₂ i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [multicastBlockMap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.diagonal_apply_eq, Prod.mk.injEq, ite_and]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · simp only [multicastBlockMap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.diagonal_apply_ne _ hij, Prod.mk.injEq, ite_and]
    simp [Ne.symm hij]

/-! ### 2. Multicast LMMSE Gaussian Laws, Moments, Independence, and Optimality -/

private noncomputable def multicastBlockObs {N L Km : ℕ} (tau : ℕ) (eta : Fin Km → Fin N → ℝ)
    (qUl : Fin Km → ℝ) (p : (Fin Km → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) :
    Fin (N * L) → ℂ :=
  fun i ↦ (∑ j : Fin Km,
    (Real.sqrt ((tau : ℝ) * qUl j) * Real.sqrt (eta j (rauOf N L i)) : ℂ) * p.1 j i) + p.2 i

private noncomputable def multicastBlockUserWeight {Km : ℕ} (tau : ℕ)
    (qUl etaAtN : Fin Km → ℝ) (sigmaUlSq : ℝ) (k : Fin Km) : ℝ :=
  Real.sqrt ((tau : ℝ) * qUl k) * etaAtN k /
    (sigmaUlSq + ∑ j : Fin Km, (tau : ℝ) * qUl j * etaAtN j)

private noncomputable def multicastBlockUserHat {N L Km : ℕ} (tau : ℕ)
    (eta : Fin Km → Fin N → ℝ) (qUl : Fin Km → ℝ) (sigmaUlSq : ℝ) (k : Fin Km)
    (p : (Fin Km → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (multicastBlockUserWeight tau qUl (fun j ↦ eta j (rauOf N L i)) sigmaUlSq k : ℂ) *
    multicastBlockObs tau eta qUl p i

private noncomputable def multicastBlockGroupHat {N L Km : ℕ} (tau : ℕ)
    (eta : Fin Km → Fin N → ℝ) (qUl : Fin Km → ℝ) (sigmaUlSq : ℝ)
    (p : (Fin Km → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (kappaCoeff tau qUl (fun j ↦ eta j (rauOf N L i)) sigmaUlSq : ℂ) *
    multicastBlockObs tau eta qUl p i

private noncomputable def multicastBlockUserErr {N L Km : ℕ} (tau : ℕ)
    (eta : Fin Km → Fin N → ℝ) (qUl : Fin Km → ℝ) (sigmaUlSq : ℝ) (k : Fin Km)
    (p : (Fin Km → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (Real.sqrt (eta k (rauOf N L i)) : ℂ) * p.1 k i -
    multicastBlockUserHat tau eta qUl sigmaUlSq k p i

private lemma multicastMatchedPilot_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastMatchedPilot eta qUl Phi m ω =
      multicastBlockObs tau (eta m) (qUl m) (blockProjection Phi ω (Sum.inr m)) := by
  ext i
  simp [multicastMatchedPilot_def, multicastChannel_def, antennaSqrt_def, Matrix.mulVec_diagonal,
    blockProjection_inr, multicastBlockObs, mul_assoc]

private lemma multicastUserChannelHat_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastUserChannelHat eta qUl sigmaUlSq Phi m k ω =
      multicastBlockUserHat tau (eta m) (qUl m) sigmaUlSq k
        (blockProjection Phi ω (Sum.inr m)) := by
  ext i
  rw [multicastUserChannelHat_apply, multicastMatchedPilot_eq_block]
  rfl

private lemma multicastGroupChannelHat_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω =
      multicastBlockGroupHat tau (eta m) (qUl m) sigmaUlSq
        (blockProjection Phi ω (Sum.inr m)) := by
  ext i
  rw [multicastGroupChannelHat_apply, multicastMatchedPilot_eq_block]
  rfl

private lemma multicastUserChannelError_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastUserChannelError eta qUl sigmaUlSq Phi m k ω =
      multicastBlockUserErr tau (eta m) (qUl m) sigmaUlSq k
        (blockProjection Phi ω (Sum.inr m)) := by
  ext i
  rw [multicastUserChannelError_def, Pi.sub_apply, multicastUserChannelHat_eq_block]
  simp [multicastChannel_def, antennaSqrt_def, Matrix.mulVec_diagonal, blockProjection_inr,
    multicastBlockUserErr]

private lemma hasLaw_sumElim_blockM {N L U M : ℕ} {K : Fin M → ℕ} {sigmaUlSq : ℝ}
    (hσ : 0 ≤ sigmaUlSq) (m : Fin M) :
    HasLaw (fun p : BlockType N L U M K (Sum.inr m) ↦
        Sum.elim (fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2) p.2)
      (properComplexGaussianMeasure (0 : ((Fin (K m) × Fin (N * L)) ⊕ Fin (N * L)) → ℂ)
        (Matrix.fromBlocks 1 0 0 ((sigmaUlSq : ℂ) • 1)))
      (blockMeasure N L U M K sigmaUlSq (Sum.inr m)) := by
  let μ₁ : Measure (Fin (K m) → Fin (N * L) → ℂ) :=
    Measure.pi fun _ : Fin (K m) ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1
  let μ₂ := properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((sigmaUlSq : ℂ) • 1)
  have hpsd2 : ((sigmaUlSq : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ)).PosSemidef := by
    have heq : (sigmaUlSq : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) =
        sigmaUlSq • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]; exact Matrix.PosSemidef.one.smul hσ
  change HasLaw (fun p : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦
      Sum.elim (fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2) p.2)
    _ (μ₁.prod μ₂)
  have hfst : HasLaw (fun p : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦
      fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2)
      (properComplexGaussianMeasure (0 : (Fin (K m) × Fin (N * L)) → ℂ) 1) (μ₁.prod μ₂) :=
    hasLaw_uncurry_pi_properComplexGaussianMeasure (K m)
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hsnd : HasLaw (Prod.snd : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) → _)
      μ₂ (μ₁.prod μ₂) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hind : IndepFun (fun p : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦
      fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2) Prod.snd (μ₁.prod μ₂) := by
    have hcur_meas : Measurable (fun f : Fin (K m) → Fin (N * L) → ℂ ↦
        fun q : Fin (K m) × Fin (N * L) ↦ f q.1 q.2) :=
      Measurable.of_eval fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
    have hbase : IndepFun (Prod.fst : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) → _)
        Prod.snd (μ₁.prod μ₂) :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mpr (by
          rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
            one_smul, one_smul,
            show (fun p : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦ (p.1, p.2)) = id
              from rfl,
            Measure.map_id])
    exact hbase.comp hcur_meas measurable_id
  exact hasLaw_sumElim_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef hpsd2 hfst hsnd
    hind

private lemma hasLaw_multicastBlockMap_mulVec {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (m : Fin M)
    (f : Fin (K m) → Fin (N * L) → ℝ) (g : Fin (N * L) → ℝ) {d : Fin N → ℝ}
    (hcov_pt : ∀ i : Fin (N * L),
      (∑ j : Fin (K m), f j i * f j i) + sigmaUlSq * (g i * g i) = d (rauOf N L i))
    (target : UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (htarget : ∀ ω i,
      (∑ j : Fin (K m), (f j i : ℂ) * (blockProjection Phi ω (Sum.inr m)).1 j i) +
        (g i : ℂ) * (blockProjection Phi ω (Sum.inr m)).2 i = target ω i) :
    HasLaw target (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) (antennaCov N L d))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  let B := multicastBlockMap (K m) (N * L)
    (fun j i ↦ (f j i : ℂ)) (fun i ↦ (g i : ℂ))
  have hC := posSemidef_fromBlocks_one_smul
    (ι₁ := Fin (K m) × Fin (N * L)) (ι₂ := Fin (N * L)) hσ
  have hblk := (hasLaw_sumElim_blockM (N := N) (L := L) (U := U) (M := M) (K := K)
    hσ m).comp (hasLaw_blockProjection_eval hσ hPhi (Sum.inr m))
  have haff := hblk.affine_properComplexGaussianMeasure hC B 0
  have hcov : B * Matrix.fromBlocks 1 0 0 ((sigmaUlSq : ℂ) • 1) * Bᴴ = antennaCov N L d := by
    rw [multicastBlockMap_mul_fromBlocks_mul_conjTranspose, antennaCov_def]
    congr 1; funext i
    have hstar : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ by simp
    simp only [hstar]
    exact_mod_cast hcov_pt i
  have hfun : (fun ω ↦ B *ᵥ ((fun p : BlockType N L U M K (Sum.inr m) ↦
      Sum.elim (fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2) p.2) ∘
        fun ω ↦ blockProjection Phi ω (Sum.inr m)) ω + 0) = target := by
    funext ω; ext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.zero_apply, add_zero, B,
      multicastBlockMap_mulVec_sumElim]
    exact htarget ω i
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  rwa [hfun] at haff

theorem hasLaw_multicastUserChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) :
    HasLaw (multicastUserChannelHat (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m k)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  refine hasLaw_multicastBlockMap_mulVec hσ.le hPhi m
    (fun j i ↦ multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k *
      Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))
    (fun i ↦ multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k)
    (fun i ↦ ?_) (multicastUserChannelHat eta qUl sigmaUlSq Phi m k) (fun ω i ↦ ?_)
  · let S := ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq m j)) (hη m j _)
    have hden : sigmaUlSq + S ≠ 0 := by positivity
    have hsum_sq : (∑ j : Fin (K m),
        (multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k *
            Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
          (multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k *
            Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))) =
        multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k ^ 2 *
          S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m j))
      have h2 := Real.sq_sqrt (hη m j (rauOf N L i))
      calc _ = (multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k) ^
                2 *
              (Real.sqrt ((tau : ℝ) * qUl m j) ^ 2 *
                Real.sqrt (eta m j (rauOf N L i)) ^ 2) := by
            ring
        _ = _ := by rw [h1, h2]
    have hsqk : Real.sqrt ((tau : ℝ) * qUl m k) ^ 2 = (tau : ℝ) * qUl m k :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m k))
    let w := multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k
    have hw2 : w ^ 2 = (tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) ^ 2 := by
      dsimp only [w, multicastBlockUserWeight, S]
      rw [div_pow, mul_pow, hsqk]
    calc (∑ j : Fin (K m),
            (w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
            (w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))) +
          sigmaUlSq * (w * w)
        = w ^ 2 * (S + sigmaUlSq) := by rw [hsum_sq]; ring
      _ = ((tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) ^ 2) *
            (sigmaUlSq + S) := by rw [hw2, add_comm S]
      _ = (tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) := by
            rw [div_mul_eq_mul_div, sq (sigmaUlSq + S), mul_div_mul_right _ _ hden]
      _ = xiCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq k := by
            rw [xiCoeff_def]
  · rw [multicastUserChannelHat_eq_block]
    simp only [multicastBlockUserHat, multicastBlockObs, Complex.ofReal_mul]
    rw [mul_add, Finset.mul_sum]
    simp_rw [mul_assoc]

theorem hasLaw_multicastGroupChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) :
    HasLaw (multicastGroupChannelHat (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  refine hasLaw_multicastBlockMap_mulVec hσ.le hPhi m
    (fun j i ↦ kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq *
      Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))
    (fun i ↦ kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq)
    (fun i ↦ ?_) (multicastGroupChannelHat eta qUl sigmaUlSq Phi m) (fun ω i ↦ ?_)
  · let S := ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq m j)) (hη m j _)
    have hden : sigmaUlSq + S ≠ 0 := by positivity
    have hsum_sq : (∑ j : Fin (K m),
        (kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq *
            Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
          (kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq *
            Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))) =
        kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq ^ 2 * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m j))
      have h2 := Real.sq_sqrt (hη m j (rauOf N L i))
      calc _ = kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq ^ 2 *
              (Real.sqrt ((tau : ℝ) * qUl m j) ^ 2 * Real.sqrt (eta m j (rauOf N L i)) ^ 2) := by
            ring
        _ = _ := by rw [h1, h2]
    let kS := kappaCoeff tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq
    have hkS : kS = S / (sigmaUlSq + S) := by
      dsimp only [kS, S]
      exact kappaCoeff_def tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq
    calc (∑ j : Fin (K m),
            (kS * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
            (kS * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))) +
          sigmaUlSq * (kS * kS)
        = kS ^ 2 * (S + sigmaUlSq) := by rw [hsum_sq]; ring
      _ = (S ^ 2 / (sigmaUlSq + S) ^ 2) * (sigmaUlSq + S) := by
          rw [hkS, div_pow, add_comm S]
      _ = S ^ 2 / (sigmaUlSq + S) := by
          rw [div_mul_eq_mul_div, sq (sigmaUlSq + S), mul_div_mul_right _ _ hden]
      _ = muCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq := by
          rw [muCoeff_def]
  · rw [multicastGroupChannelHat_eq_block]
    simp only [multicastBlockGroupHat, multicastBlockObs, Complex.ofReal_mul]
    rw [mul_add, Finset.mul_sum]
    simp_rw [mul_assoc]

theorem hasLaw_multicastUserChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) :
    HasLaw (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m k)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ eta m k n -
          xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  refine hasLaw_multicastBlockMap_mulVec hσ.le hPhi m
    (fun j i ↦ (if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
      multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k *
        Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))
    (fun i ↦ -multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k)
    (fun i ↦ ?_) (multicastUserChannelError eta qUl sigmaUlSq Phi m k) (fun ω i ↦ ?_)
  · let S := ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq m j)) (hη m j _)
    have hden : sigmaUlSq + S ≠ 0 := by positivity
    let w := multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k
    have hsq_sum : (∑ j : Fin (K m),
        ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
          w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
        ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
          w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))) =
        eta m k (rauOf N L i) - 2 * w * Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) +
          w ^ 2 * S := by
      have hexp : ∀ j : Fin (K m),
          ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
            w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
          ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
            w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) =
          (if j = k then eta m k (rauOf N L i) else 0) -
            (if j = k then 2 * w * Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i)
              else 0) + w ^ 2 * ((tau : ℝ) * qUl m j * eta m j (rauOf N L i)) := by
        intro j
        by_cases hj : j = k
        · subst hj
          have h1 := Real.sq_sqrt (hη m j (rauOf N L i))
          have h2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m j))
          simp only [↓reduceIte]
          calc _ = Real.sqrt (eta m j (rauOf N L i)) ^ 2 -
                  2 * w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)) ^ 2 +
                  w ^ 2 * (Real.sqrt ((tau : ℝ) * qUl m j) ^ 2 *
                    Real.sqrt (eta m j (rauOf N L i)) ^ 2) := by ring
            _ = _ := by rw [h1, h2]
        · have h1 := Real.sq_sqrt (hη m j (rauOf N L i))
          have h2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m j))
          simp only [hj, ↓reduceIte, zero_sub, neg_mul, mul_neg, neg_neg, sub_zero, zero_add]
          calc _ = w ^ 2 * (Real.sqrt ((tau : ℝ) * qUl m j) ^ 2 *
                  Real.sqrt (eta m j (rauOf N L i)) ^ 2) := by ring
            _ = _ := by rw [h1, h2]
      dsimp only [S]
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    change (∑ j : Fin (K m),
        ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
          w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
        ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
          w * Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))) +
        sigmaUlSq * (-w * -w) = _
    rw [hsq_sum, xiCoeff_def]
    have hsqk : Real.sqrt ((tau : ℝ) * qUl m k) ^ 2 = (tau : ℝ) * qUl m k :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m k))
    have hwk : w * Real.sqrt ((tau : ℝ) * qUl m k) =
        (tau : ℝ) * qUl m k * eta m k (rauOf N L i) / (sigmaUlSq + S) := by
      dsimp only [w, multicastBlockUserWeight, S]
      rw [div_mul_eq_mul_div]
      congr 1
      calc Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) *
              Real.sqrt ((tau : ℝ) * qUl m k)
          = Real.sqrt ((tau : ℝ) * qUl m k) ^ 2 * eta m k (rauOf N L i) := by ring
        _ = (tau : ℝ) * qUl m k * eta m k (rauOf N L i) := by rw [hsqk]
    have hw2 : w ^ 2 = (tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) ^ 2 := by
      dsimp only [w, multicastBlockUserWeight, S]
      rw [div_pow, mul_pow, hsqk]
    calc eta m k (rauOf N L i) - 2 * w * Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) +
          w ^ 2 * S + sigmaUlSq * (-w * -w)
        = eta m k (rauOf N L i) - 2 * (w * Real.sqrt ((tau : ℝ) * qUl m k)) *
            eta m k (rauOf N L i) + w ^ 2 * (sigmaUlSq + S) := by ring
      _ = eta m k (rauOf N L i) -
            2 * ((tau : ℝ) * qUl m k * eta m k (rauOf N L i) / (sigmaUlSq + S)) *
              eta m k (rauOf N L i) +
            ((tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) ^ 2) *
              (sigmaUlSq + S) := by rw [hwk, hw2]
      _ = eta m k (rauOf N L i) -
            2 * ((tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S)) +
            (tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) := by
          rw [div_mul_eq_mul_div, sq (sigmaUlSq + S), mul_div_mul_right _ _ hden]
          ring
      _ = eta m k (rauOf N L i) -
            (tau : ℝ) * qUl m k * eta m k (rauOf N L i) ^ 2 / (sigmaUlSq + S) := by ring
  · rw [multicastUserChannelError_eq_block]
    simp only [multicastBlockUserErr, multicastBlockUserHat, multicastBlockObs,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib]
    have hite :
        (∑ x : Fin (K m),
          ((if x = k then Real.sqrt (eta m k (rauOf N L i)) else 0 : ℝ) : ℂ) *
            (blockProjection Phi ω (Sum.inr m)).1 x i) =
          (Real.sqrt (eta m k (rauOf N L i)) : ℂ) *
            (blockProjection Phi ω (Sum.inr m)).1 k i := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp
    rw [hite, mul_add, Finset.mul_sum]
    simp_rw [mul_assoc]
    ring

theorem indepFun_multicastUserChannelError_blockProjection_compl {N L U M tau : ℕ}
    {K : Fin M → ℕ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) :
    IndepFun
      (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m k)
      (fun ω ↦ (multicastMatchedPilot eta qUl Phi m ω,
        fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inr m} ↦ blockProjection Phi ω j.1))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  let B_err := multicastBlockMap (K m) (N * L)
    (fun j i ↦ ((if j = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
      multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k *
        Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)) : ℂ))
    (fun i ↦ ((-multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i))
      sigmaUlSq k : ℝ) : ℂ))
  let B_obs := multicastBlockMap (K m) (N * L)
    (fun j i ↦ (Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)) : ℂ))
    (fun _ : Fin (N * L) ↦ (1 : ℂ))
  have hC := posSemidef_fromBlocks_one_smul
    (ι₁ := Fin (K m) × Fin (N * L)) (ι₂ := Fin (N * L)) hσ.le
  have hcross : B_err * Matrix.fromBlocks
      (1 : Matrix (Fin (K m) × Fin (N * L)) (Fin (K m) × Fin (N * L)) ℂ) 0 0
      ((sigmaUlSq : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ)) * B_obsᴴ = 0 := by
    rw [multicastBlockMap_mul_fromBlocks_mul_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      have hstar : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ by simp
      simp only [star_mul, hstar, star_one, mul_one]
      norm_cast
      let S := ∑ r : Fin (K m), (tau : ℝ) * qUl m r * eta m r (rauOf N L i)
      have hS : 0 ≤ S := Finset.sum_nonneg fun r _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq m r)) (hη m r _)
      have hden : sigmaUlSq + S ≠ 0 := by positivity
      let w := multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k
      have hterm : ∀ r : Fin (K m),
          ((if r = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
            w * Real.sqrt ((tau : ℝ) * qUl m r) * Real.sqrt (eta m r (rauOf N L i))) *
          (Real.sqrt (eta m r (rauOf N L i)) * Real.sqrt ((tau : ℝ) * qUl m r)) =
          (if r = k then Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) else 0) -
            w * ((tau : ℝ) * qUl m r * eta m r (rauOf N L i)) := by
        intro r
        by_cases hr : r = k
        · subst hr
          have h1 := Real.sq_sqrt (hη m r (rauOf N L i))
          have h2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m r))
          simp only [↓reduceIte]
          calc _ = Real.sqrt ((tau : ℝ) * qUl m r) * Real.sqrt (eta m r (rauOf N L i)) ^ 2 -
                  w * (Real.sqrt ((tau : ℝ) * qUl m r) ^ 2 *
                    Real.sqrt (eta m r (rauOf N L i)) ^ 2) := by ring
            _ = _ := by rw [h1, h2]
        · have h1 := Real.sq_sqrt (hη m r (rauOf N L i))
          have h2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m r))
          simp only [hr, ↓reduceIte, zero_sub, neg_mul]
          calc _ = -(w * (Real.sqrt ((tau : ℝ) * qUl m r) ^ 2 *
                  Real.sqrt (eta m r (rauOf N L i)) ^ 2)) := by ring
            _ = _ := by rw [h1, h2]
      have hsum_eq :
          (∑ r : Fin (K m),
            ((if r = k then Real.sqrt (eta m k (rauOf N L i)) else 0) -
              multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i))
                  sigmaUlSq k *
                Real.sqrt ((tau : ℝ) * qUl m r) * Real.sqrt (eta m r (rauOf N L i))) *
            (Real.sqrt (eta m r (rauOf N L i)) * Real.sqrt ((tau : ℝ) * qUl m r))) =
          ∑ r : Fin (K m),
            ((if r = k then Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) else 0) -
              w * ((tau : ℝ) * qUl m r * eta m r (rauOf N L i))) :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      have hw : w * (sigmaUlSq + S) =
          Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) := by
        dsimp only [w, multicastBlockUserWeight, S]
        exact div_mul_cancel₀ _ hden
      calc _
          = Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) - w * (sigmaUlSq + S) := by
            dsimp only [w, S]
            ring
        _ = 0 := by rw [hw]; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hind_blk : IndepFun
      (multicastBlockUserErr tau (eta m) (qUl m) sigmaUlSq k)
      (multicastBlockObs tau (eta m) (qUl m))
      (blockMeasure N L U M K sigmaUlSq (Sum.inr m)) := by
    have h0 := indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure hC
      (hasLaw_sumElim_blockM (N := N) (L := L) (U := U) (M := M) (K := K) hσ.le m) hcross
    have hA : (fun p : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦
        B_err *ᵥ Sum.elim (fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2) p.2) =
        multicastBlockUserErr tau (eta m) (qUl m) sigmaUlSq k := by
      funext p; ext i
      rw [multicastBlockMap_mulVec_sumElim]
      simp only [multicastBlockUserErr, multicastBlockUserHat, multicastBlockObs,
        Complex.ofReal_neg, sub_mul, Finset.sum_sub_distrib]
      have hite :
          (∑ x : Fin (K m),
            ((if x = k then Real.sqrt (eta m k (rauOf N L i)) else 0 : ℝ) : ℂ) * p.1 x i) =
            (Real.sqrt (eta m k (rauOf N L i)) : ℂ) * p.1 k i := by
        rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
        simp
      rw [hite, mul_add, Finset.mul_sum]
      simp_rw [mul_assoc]
      ring
    have hB : (fun p : (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦
        B_obs *ᵥ Sum.elim (fun q : Fin (K m) × Fin (N * L) ↦ p.1 q.1 q.2) p.2) =
        multicastBlockObs tau (eta m) (qUl m) := by
      funext p; ext i
      rw [multicastBlockMap_mulVec_sumElim]
      simp only [multicastBlockObs, one_mul]
    rwa [hA, hB] at h0
  have he_meas :
      Measurable (multicastBlockUserErr (L := L) tau (eta m) (qUl m) sigmaUlSq k) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [multicastBlockUserErr, multicastBlockUserHat, multicastBlockObs]
    refine (measurable_const.mul ((measurable_pi_apply i).comp
      ((measurable_pi_apply k).comp
        (measurable_fst (α := Fin (K m) → Fin (N * L) → ℂ) (β := Fin (N * L) → ℂ))))).sub ?_
    refine measurable_const.mul ((Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp
        ((measurable_pi_apply j).comp measurable_fst))).add
      ((measurable_pi_apply i).comp measurable_snd))
  have hobs_meas : Measurable (multicastBlockObs (L := L) tau (eta m) (qUl m)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [multicastBlockObs]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp
        ((measurable_pi_apply j).comp measurable_fst))).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hpi := indepFun_pi_coord_of_indepFun_prod (blockMeasure N L U M K sigmaUlSq)
    (hasLaw_blockProjection hσ.le hPhi) (Sum.inr m) he_meas hobs_meas hind_blk
  have hL : (fun ω : UplinkSampleSpace N L U M K tau ↦
      multicastBlockUserErr tau (eta m) (qUl m) sigmaUlSq k
        (blockProjection Phi ω (Sum.inr m))) =
      multicastUserChannelError eta qUl sigmaUlSq Phi m k := by
    funext ω; exact (multicastUserChannelError_eq_block eta qUl sigmaUlSq Phi m k ω).symm
  have hR : (fun ω : UplinkSampleSpace N L U M K tau ↦
      (multicastBlockObs tau (eta m) (qUl m)
          (blockProjection Phi ω (Sum.inr m)),
        fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inr m} ↦ blockProjection Phi ω j.1)) =
      fun ω ↦ (multicastMatchedPilot eta qUl Phi m ω,
        fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inr m} ↦ blockProjection Phi ω j.1) := by
    funext ω
    rw [multicastMatchedPilot_eq_block]
  rwa [hL, hR] at hpi

/-- Any measurable function `F` of the full estimated channel vectors `(\hat{c}_v)_v` and
`(\hat{t}_r)_r` across the system is independent of the multicast user estimation error
`t_{m,k} - \hat{t}_{m,k}`. -/
theorem indepFun_multicastUserChannelError_of_hatChannels {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) {E : Type*} [MeasurableSpace E]
    (F : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) → E)
    (hF : Measurable F) :
    IndepFun
      (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m k)
      (fun ω ↦ F (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
        fun r ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  classical
  let P_rest := ∀ j : {j : Fin U ⊕ Fin M // j ≠ Sum.inr m}, BlockType N L U M K j.1
  let g : (Fin (N * L) → ℂ) × P_rest → E :=
    fun p ↦ F
      (fun v ↦ fun i ↦
        ((Real.sqrt ((tau : ℝ) * pUl v) * beta (rauOf N L i) v /
            ((tau : ℝ) * pUl v * beta (rauOf N L i) v + sigmaUlSq) : ℝ) : ℂ) *
          ((Real.sqrt ((tau : ℝ) * pUl v) * Real.sqrt (beta (rauOf N L i) v) : ℂ) *
            (p.2 ⟨Sum.inl v, by simp⟩).1 i + (p.2 ⟨Sum.inl v, by simp⟩).2 i),
      fun r ↦ if hr : r = m then
          fun i ↦ (kappaCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq : ℂ) * p.1 i
        else
          multicastBlockGroupHat tau (eta r) (qUl r) sigmaUlSq
            (p.2 ⟨Sum.inr r, by simp [hr]⟩))
  have hP2 : ∀ j : {j : Fin U ⊕ Fin M // j ≠ Sum.inr m},
      Measurable (fun p : (Fin (N * L) → ℂ) × P_rest ↦ p.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hg_meas : Measurable g := by
    refine hF.comp (Measurable.prodMk (Measurable.of_eval fun v ↦ ?_)
        (Measurable.of_eval fun r ↦ ?_))
    · refine Measurable.of_eval fun i ↦ measurable_const.mul ?_
      exact (measurable_const.mul ((measurable_pi_apply i).comp
        (measurable_fst.comp (hP2 ⟨Sum.inl v, by simp⟩)))).add
        ((measurable_pi_apply i).comp (measurable_snd.comp (hP2 ⟨Sum.inl v, by simp⟩)))
    · by_cases hr : r = m
      · subst hr; simp only [↓reduceDIte]
        exact Measurable.of_eval fun i ↦ measurable_const.mul
          ((measurable_pi_apply i).comp measurable_fst)
      · simp only [hr, ↓reduceDIte]
        refine Measurable.of_eval fun i ↦ measurable_const.mul ?_
        exact (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
            (measurable_fst.comp (hP2 ⟨Sum.inr r, by simp [hr]⟩))))).add
          ((measurable_pi_apply i).comp
            (measurable_snd.comp (hP2 ⟨Sum.inr r, by simp [hr]⟩)))
  have hind := (indepFun_multicastUserChannelError_blockProjection_compl hη hq hσ hPhi m k).comp
    measurable_id hg_meas
  have hR : (g ∘ fun ω ↦ (multicastMatchedPilot eta qUl Phi m ω,
      fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inr m} ↦ blockProjection Phi ω j.1)) =
      fun ω ↦ F (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
        fun r ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω) := by
    funext ω
    dsimp only [Function.comp_apply, g]
    congr 1; refine Prod.ext ?_ ?_
    · funext v; ext i
      simp only [unicastChannelHat_apply, unicastMatchedPilot_def, unicastChannel_def,
        antennaSqrt_def, blockProjection_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_diagonal, mul_assoc]
    · funext r; by_cases hr : r = m
      · subst hr; ext i
        simp only [↓reduceDIte, multicastGroupChannelHat_apply]
      · simp only [hr, ↓reduceDIte]
        exact (multicastGroupChannelHat_eq_block eta qUl sigmaUlSq Phi r ω).symm
  rwa [Function.id_comp, hR] at hind

theorem integral_sqNorm₂_multicastUserChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) :
    ∫ ω, sqNorm₂ (multicastUserChannelHat (N := N) (L := L) (U := U) (M := M) (K := K)
        (tau := tau) eta qUl sigmaUlSq Phi m k ω) ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * zetaSum tau qUl sigmaUlSq eta m k := by
  have hd : ∀ n, 0 ≤ xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k := fun n ↦ by
    rw [xiCoeff_def]
    have ht : (0 : ℝ) ≤ tau := Nat.cast_nonneg _
    have hsum : 0 ≤ ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg ht (hq m j)) (hη m j n)
    have hq_k := hq m k
    have hη_k := hη m k n
    positivity
  exact integral_sqNorm₂_of_hasLaw_antennaCov hd
    (hasLaw_multicastUserChannelHat hη hq hσ hPhi m k)

theorem integral_sqNorm₂_multicastGroupChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastGroupChannelHat (N := N) (L := L) (U := U) (M := M) (K := K)
        (tau := tau) eta qUl sigmaUlSq Phi m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m := by
  have hd : ∀ n, 0 ≤ muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq := fun n ↦ by
    rw [muCoeff_def]
    have ht : (0 : ℝ) ≤ tau := Nat.cast_nonneg _
    have hsum : 0 ≤ ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg ht (hq m j)) (hη m j n)
    positivity
  exact integral_sqNorm₂_of_hasLaw_antennaCov hd
    (hasLaw_multicastGroupChannelHat hη hq hσ hPhi m)

theorem integral_sqNorm₂_multicastUserChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) :
    ∫ ω, sqNorm₂ (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
        (tau := tau) eta qUl sigmaUlSq Phi m k ω) ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * ∑ n : Fin N, (eta m k n -
        xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) := by
  have hd : ∀ n, 0 ≤ eta m k n - xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k :=
    fun n ↦ by
      rw [xiCoeff_def]
      have ht : (0 : ℝ) ≤ tau := Nat.cast_nonneg _
      have hsum : 0 ≤ ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg ht (hq m j)) (hη m j n)
      have hle : (tau : ℝ) * qUl m k * eta m k n ≤
          ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg ht (hq m j)) (hη m j n))
          (Finset.mem_univ k)
      have hden : 0 < sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n := by
        positivity
      rw [sub_nonneg, div_le_iff₀ hden]
      nlinarith [hη m k n]
  exact integral_sqNorm₂_of_hasLaw_antennaCov hd
    (hasLaw_multicastUserChannelError hη hq hσ hPhi m k)

theorem integral_sqNorm₂_multicastUserChannel_sub_diag_ge {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ}
    {sigmaUlSq : ℝ} (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k)
    (hσ : 0 < sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) (k : Fin (K m)) (d : Fin (N * L) → ℂ) :
    ∫ ω, sqNorm₂ (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
        (tau := tau) eta qUl sigmaUlSq Phi m k ω) ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      ∫ ω, sqNorm₂ (multicastChannel eta m k ω -
          Matrix.diagonal d *ᵥ multicastMatchedPilot eta qUl Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq := by
  have he := hasLaw_multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hη hq hσ hPhi m k
  have hobs : HasLaw (multicastMatchedPilot (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) eta qUl Phi m)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ sigmaUlSq +
          ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
    refine hasLaw_multicastBlockMap_mulVec hσ.le hPhi m
      (fun j i ↦ Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))
      (fun _ ↦ 1) (fun i ↦ ?_) (multicastMatchedPilot eta qUl Phi m) (fun ω i ↦ ?_)
    · rw [mul_one, mul_one, add_comm sigmaUlSq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hq m j))
      have h2 := Real.sq_sqrt (hη m j (rauOf N L i))
      calc (Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i))) *
            (Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)))
          = Real.sqrt ((tau : ℝ) * qUl m j) ^ 2 * Real.sqrt (eta m j (rauOf N L i)) ^ 2 := by
            ring
        _ = _ := by rw [h1, h2]
    · rw [multicastMatchedPilot_eq_block]
      simp [multicastBlockObs]
  have hind : IndepFun
      (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m k)
      (multicastMatchedPilot eta qUl Phi m)
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    (indepFun_multicastUserChannelError_blockProjection_compl hη hq hσ hPhi m k).comp
      measurable_id measurable_fst
  let g : Fin (N * L) → ℂ := fun i ↦
    (multicastBlockUserWeight tau (qUl m) (fun r ↦ eta m r (rauOf N L i)) sigmaUlSq k : ℂ) -
      d i
  have hpt : ∀ ω : UplinkSampleSpace N L U M K tau,
      multicastChannel eta m k ω -
        Matrix.diagonal d *ᵥ multicastMatchedPilot eta qUl Phi m ω =
      fun i ↦ multicastUserChannelError eta qUl sigmaUlSq Phi m k ω i +
        g i * multicastMatchedPilot eta qUl Phi m ω i := by
    intro ω; ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, multicastUserChannelError_def, Pi.sub_apply,
      multicastUserChannelHat_apply]
    simp only [g, multicastBlockUserWeight]
    ring
  simp_rw [hpt]
  exact integral_sqNorm₂_le_add_diag_of_indepFun he hobs hind g

end Papers.arxiv_2203_04547
