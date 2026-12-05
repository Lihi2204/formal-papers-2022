module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Papers.arxiv_2210_00200.ClassicSemiparametric
public import Papers.arxiv_2210_00200.DataFusedRAL
public import Papers.arxiv_2210_00200.EfficiencyBound
public import Papers.arxiv_2210_00200.EfficientEstimator
public import Papers.arxiv_2210_00200.FusedCharacterization
public import Papers.arxiv_2210_00200.GaussianFusionCLT

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamFirst
import PaperLib.Statistics.Asymptotic.PitmanEfficiency
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Genuine i.i.d. Finite-Sample Joint Non-Vacuity Witness on `Bool` (`arXiv:2210.00200v7`)

Constructs a genuine finite-sample i.i.d. witness on `Bool`
(`exists_joint_dataFusion_nonvacuity_witness`) simultaneously verifying every assumption of
Theorems 1, 2, and 5 of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao, *"Semiparametric Efficient
Fusion of Individual Data and Summary Statistics"* (`arXiv:2210.00200v7`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 3. Genuine i.i.d. Finite-Sample Joint Non-Vacuity Witness on `Bool` -/

section NonVacuityWitnessHelpers

private noncomputable abbrev symmBernoulli : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

local instance instIsProbabilityMeasureSymmBernoulli : IsProbabilityMeasure
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  isProbabilityMeasure_symmBernoulliBool

private abbrev boolSign : Bool → ℝ := fun b ↦ if b then 1 else -1
private noncomputable abbrev boolSampleMean (k : ℕ) (y : Fin k → Bool) :
    EuclideanSpace ℝ (Fin 1) := (k : ℝ)⁻¹ • ∑ j : Fin k, WithLp.toLp 2 ![boolSign (y j)]
private abbrev BoolProd (n : ℕ) : Type := (Fin n → Bool) × (Fin (n + 1) → Bool)
private noncomputable abbrev boolProdMeas (P : Measure Bool) (n : ℕ) : Measure (BoolProd n) :=
  (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin (n + 1) ↦ P)

private lemma forall_of_ae_symmBernoulli {Q : Bool → Prop} (h : ∀ᵐ b ∂symmBernoulli, Q b) :
    ∀ b : Bool, Q b := fun b ↦ by
  by_contra hnb; exact (by cases b <;> simp [symmBernoulli] : symmBernoulli {b} ≠ 0)
    (nonpos_iff_eq_zero.mp <| (measure_mono fun x hx ↦ by
      rwa [Set.mem_singleton_iff.mp hx]).trans_eq (ae_iff.mp h))

private lemma integral_symmBernoulli (φ : Bool → ℝ) :
    ∫ b, φ b ∂symmBernoulli = 2⁻¹ * φ true + 2⁻¹ * φ false := by
  rw [integral_add_measure (Integrable.of_finite.smul_measure (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ ⊤))
    (Integrable.of_finite.smul_measure (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ ⊤)),
    integral_smul_measure, integral_smul_measure]; simp

private lemma integral_eval_pi_bool (P : Measure Bool) [IsProbabilityMeasure P] {k : ℕ}
    (j : Fin k) (φ : Bool → ℝ) :
    ∫ x : Fin k → Bool, φ (x j) ∂Measure.pi (fun _ : Fin k ↦ P) = ∫ b, φ b ∂P := by
  have hmp := measurePreserving_eval (fun _ : Fin k ↦ P) j
  have h := (integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact (measurable_of_finite φ).aestronglyMeasurable)).symm
  rwa [hmp.map_eq] at h

private lemma integral_sub_mean_sq_eq_one_sub {f : Bool → ℝ} (hf_sq : ∀ b, f b ^ 2 = 1)
    (P : Measure Bool) [IsProbabilityMeasure P] :
    ∫ b, (f b - ∫ x, f x ∂P) ^ 2 ∂P = 1 - (∫ b, f b ∂P) ^ 2 := by
  let μ := ∫ x, f x ∂P; rw [show (fun b ↦ (f b - μ) ^ 2) = fun b ↦ (1 + μ ^ 2) - (2 * μ) * f b
    from funext fun b ↦ by linear_combination hf_sq b, integral_sub (integrable_const _)
    ((Integrable.of_finite (f := f)).const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul]; dsimp only [μ]; ring

private lemma tendsto_zero_of_sqrt_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ_seq : ℕ → E} {h : E} (hθ : Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h)) :
    Tendsto θ_seq atTop (𝓝 0) :=
  (by simpa only [zero_smul, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).smul hθ :
      Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ • (√(n : ℝ) • (θ_seq n - 0))) atTop (𝓝 0)).congr'
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      rw [sub_zero, inv_smul_smul₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'])

private lemma tendsto_apply0 {α : Type*} {l : Filter α} {u : α → EuclideanSpace ℝ (Fin 1)}
    {a : EuclideanSpace ℝ (Fin 1)} (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun x ↦ u x 0) l (𝓝 (a 0)) := by
  simpa [Function.comp_def] using
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto a).comp hu

private lemma tendsto_nat_add_one_div_nat :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h1.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; push_cast; field_simp [hnR]

private lemma tendsto_mul_inv_sqrt_cube (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) * |(√(m n : ℝ))⁻¹| ^ 3) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm))).congr' (hm.eventually_ge_atTop 1 |>.mono
    fun n hn ↦ by
      dsimp only [Function.comp_def]; have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hn
      rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)), inv_pow, show √(m n : ℝ) ^ 3 =
        (m n : ℝ) * √(m n : ℝ) by rw [pow_succ, Real.sq_sqrt hm_pos.le]]; field_simp [hm_pos.ne'])

private lemma iIndepFun_comp_measurePreserving {ι Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g : Ω₁ → Ω₂}
    (hg : MeasurePreserving g μ₁ μ₂) {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    {f : ∀ i, Ω₂ → β i} (hf_meas : ∀ i, Measurable (f i)) (hf : iIndepFun f μ₂) :
    iIndepFun (fun i ω ↦ f i (g ω)) μ₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets H
  have h2 : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) := fun i hi ↦ hf_meas i (H i hi)
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i) = g ⁻¹' ⋂ i ∈ S, f i ⁻¹' sets i by
    ext; simp]
  rw [hg.measure_preimage (s := ⋂ i ∈ S, f i ⁻¹' sets i)
    (MeasurableSet.biInter S.countable_toSet h2).nullMeasurableSet,
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf S H]
  exact Finset.prod_congr rfl fun i hi ↦ (hg.measure_preimage (h2 i hi).nullMeasurableSet).symm

private lemma tendstoInDistribution_comp_aemeasurable {ι : Type*} {l : Filter ι}
    {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {g : (i : ι) → Ω₁ i → Ω₂ i} (hg_meas : ∀ i, AEMeasurable (g i) (P₁ i))
    (hg_map : ∀ᶠ i in l, (P₁ i).map (g i) = P₂ i) {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [MeasurableSpace F] {X : (i : ι) → Ω₂ i → E}
    {Z : F → E} {μ_lim : Measure F} [IsProbabilityMeasure μ_lim] (hX_meas : ∀ i, Measurable (X i))
    (hX : TendstoInDistribution X l Z P₂ μ_lim) :
    TendstoInDistribution (fun i ω ↦ X i (g i ω)) l Z P₁ μ_lim :=
  ⟨fun i ↦ (hX_meas i).comp_aemeasurable (hg_meas i), hX.aemeasurable_limit,
    hX.tendsto.congr' (hg_map.mono fun i hi ↦ ProbabilityMeasure.toMeasure_injective <| by
      dsimp only [ProbabilityMeasure.coe_mk]; rw [show (fun ω ↦ X i (g i ω)) = X i ∘ g i from
        rfl, ← AEMeasurable.map_map_of_aemeasurable (hX_meas i).aemeasurable (hg_meas i), hi])⟩

private lemma tendstoInDistribution_of_hasLaw_id {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [MeasurableSpace F]
    [TopologicalSpace F] [BorelSpace F] {ν : Measure E} [IsProbabilityMeasure ν] {μ : Measure F}
    [IsProbabilityMeasure μ] {X : (i : ι) → Ω i → E} {g : E → F}
    (hX : TendstoInDistribution X l id P ν) (hg : Continuous g) (hlaw : HasLaw g μ ν) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l id P μ :=
  have hcomp := hX.continuous_comp hg
  have _ : IsProbabilityMeasure (ν.map (g ∘ id)) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  ⟨hcomp.forall_aemeasurable, aemeasurable_id, (ProbabilityMeasure.toMeasure_injective (by
    simpa only [ProbabilityMeasure.coe_mk, Function.comp_id, Measure.map_id] using hlaw.map_eq) :
    (⟨ν.map (g ∘ id), inferInstance⟩ : ProbabilityMeasure F) = ⟨μ.map id, inferInstance⟩) ▸
      hcomp.tendsto⟩

private lemma continuous_toLp_one_bool :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i; exact continuous_id

private lemma map_toLp_one_gaussianReal_bool (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) =
      multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![(v : ℝ)]]) := by
  refine Measure.ext_of_charFun ?_; ext u
  have hpsd : (Matrix.of ![![(v : ℝ)]]).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x ↦ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, star_trivial]; nlinarith [sq_nonneg (x 0), v.coe_nonneg]⟩
  rw [charFun_multivariateGaussian hpsd u, charFun_apply,
    integral_map continuous_toLp_one_bool.measurable.aemeasurable (by fun_prop)]
  simp_rw [show ∀ t : ℝ, ⟪(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)), u⟫_ℝ = ⟪t, u.ofLp 0⟫_ℝ
    from fun t ↦ by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct], ← charFun_apply,
    charFun_gaussianReal]
  congr 1; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; push_cast; ring

private lemma weighted_iid_bool_sum_tendstoInDistribution (g : Bool → ℝ) (P_law : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (P_law n)] (m : ℕ → ℕ) (c : ℕ → ℝ) (v : ℝ≥0)
    (h_csq : Tendsto (fun n : ℕ ↦ (m n : ℝ) * c n ^ 2 * ∫ b, (g b - ∫ x, g x ∂(P_law n)) ^ 2
      ∂(P_law n)) atTop (𝓝 (v : ℝ)))
    (h_ccube : Tendsto (fun n : ℕ ↦ (m n : ℝ) * |c n| ^ 3) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin (m n) → Bool) ↦ ∑ k : Fin (m n),
      c n * (g (x k) - ∫ b, g b ∂(P_law n))) atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (m n) ↦ P_law n) (gaussianReal 0 v) := by
  let Q (n : ℕ) := Measure.pi fun _ : Fin (m n) ↦ P_law n; let μ (n : ℕ) := ∫ b, g b ∂(P_law n)
  let B := max |g true| |g false|; have hg_le (b : Bool) : |g b| ≤ B := by cases b <;> simp [B]
  have hμ_le (n : ℕ) : |μ n| ≤ B := (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_mono Integrable.of_finite (integrable_const B) fun b ↦ (Real.norm_eq_abs _).trans_le
      (hg_le b)).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
  let X (n j : ℕ) (x : Fin (m n) → Bool) := if hj : j < m n then c n * (g (x ⟨j, hj⟩) - μ n) else 0
  have hlyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ x, |X n j x| ^ (2 + (1 : ℝ)) ∂(Q n))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (fun n ↦ ?_)
      (by simpa only [zero_mul] using h_ccube.mul_const ((2 * B) ^ 3))
    refine (Finset.sum_le_sum fun j hj ↦ (integral_mono Integrable.of_finite (integrable_const
      (|c n| ^ 3 * (2 * B) ^ 3)) fun x ↦ ?_).trans_eq (by rw [integral_const, probReal_univ,
        one_smul])).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc])
    have hjk : j < m n := Finset.mem_range.mp hj
    simp only [X, hjk, ↓reduceDIte, show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (g (x ⟨j, hjk⟩))
      (μ n)).trans (by linarith [hg_le (x ⟨j, hjk⟩), hμ_le n])) 3).trans_eq (mul_pow 2 B 3))
      (pow_nonneg (abs_nonneg _) 3)
  have hindep (n : ℕ) : iIndepFun ((Finset.range (m n)).restrict (X n)) (Q n) := by
    rw [show (Finset.range (m n)).restrict (X n) = fun (j : Finset.range (m n)) x ↦ (fun (_ :
        Fin (m n)) (b : Bool) ↦ c n * (g b - μ n)) ⟨j.1, Finset.mem_range.mp j.2⟩
        (x ⟨j.1, Finset.mem_range.mp j.2⟩) by ext j x; simp [X, Finset.mem_range.mp j.2]]
    exact (iIndepFun_pi (μ := fun _ : Fin (m n) ↦ P_law n) (X := fun _ b ↦ c n * (g b - μ n))
      fun _ ↦ (measurable_of_finite _).aemeasurable).precomp (g := fun j : Finset.range (m n) ↦
      ⟨j.1, Finset.mem_range.mp j.2⟩) fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)
  have hmean (n j : ℕ) (hj : j < m n) : ∫ x, X n j x ∂(Q n) = 0 := by
    rw [show X n j = fun x ↦ c n * (g (x ⟨j, hj⟩) - μ n) by ext x; simp [X, hj],
      integral_const_mul, integral_eval_pi_bool (P_law n) ⟨j, hj⟩ (fun b ↦ g b - μ n),
      integral_sub Integrable.of_finite (integrable_const (μ n)), integral_const, probReal_univ,
      one_smul, sub_self, mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ x, X n j x ^ 2 ∂(Q n))
      atTop (𝓝 (v : ℝ)) := h_csq.congr fun n ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ show ∫ x, X n j x ^ 2 ∂(Q n) = c n ^ 2 *
        ∫ b, (g b - μ n) ^ 2 ∂(P_law n) by
      have hjk : j < m n := Finset.mem_range.mp hj
      rw [show (fun x ↦ X n j x ^ 2) = fun x ↦ c n ^ 2 * (g (x ⟨j, hjk⟩) - μ n) ^ 2 by
        ext x; simp [X, hjk]; ring, integral_const_mul,
        integral_eval_pi_bool (P_law n) ⟨j, hjk⟩ (fun b ↦ (g b - μ n) ^ 2)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  rw [show (fun (n : ℕ) (x : Fin (m n) → Bool) ↦ ∑ k : Fin (m n), c n * (g (x k) - μ n)) =
      fun n x ↦ ∑ j ∈ Finset.range (m n), X n j x from funext₂ fun n x ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X n j x)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [X, k.isLt, ↓reduceDIte]]
  exact ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov zero_lt_one (fun n j _ ↦
    (measurable_of_finite (X n j)).aestronglyMeasurable) (fun _ _ _ ↦ Integrable.of_finite)
    hlyap hindep hmean hvar (HasLaw.id (μ := gaussianReal 0 v))

private lemma weighted_iid_bool_sum_toLp_tendstoInDistribution {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → ℕ) (p : (n : ℕ) → Ω n → Fin (m n) → Bool) (g : Bool → ℝ) (P_law : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (P_law n)] (hp_meas : ∀ n, AEMeasurable (p n) (P n))
    (hp_map : ∀ᶠ n in atTop, (P n).map (p n) = Measure.pi fun _ : Fin (m n) ↦ P_law n)
    (c : ℕ → ℝ) (v : ℝ≥0) (h_csq : Tendsto (fun n : ℕ ↦ (m n : ℝ) * c n ^ 2 * ∫ b, (g b -
      ∫ x, g x ∂(P_law n)) ^ 2 ∂(P_law n)) atTop (𝓝 (v : ℝ)))
    (h_ccube : Tendsto (fun n : ℕ ↦ (m n : ℝ) * |c n| ^ 3) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (WithLp.toLp 2 ![∑ k : Fin (m n), c n *
      (g (p n ω k) - ∫ b, g b ∂(P_law n))] : EuclideanSpace ℝ (Fin 1))) atTop id P
      (multivariateGaussian 0 (Matrix.of ![![(v : ℝ)]])) :=
  tendstoInDistribution_of_hasLaw_id (g := fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ _))
    (tendstoInDistribution_comp_aemeasurable hp_meas hp_map (fun _ ↦ measurable_of_finite _)
      (weighted_iid_bool_sum_tendstoInDistribution g P_law m c v h_csq h_ccube))
    continuous_toLp_one_bool ⟨continuous_toLp_one_bool.measurable.aemeasurable,
      (map_toLp_one_gaussianReal_bool 0 v).trans (by congr 1; ext i; fin_cases i; simp)⟩

private lemma abs_log_one_add_sub_quad_le_two_mul_cube {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, show (-u) ^ 1 / ((0 : ℕ) + 1 : ℝ) +
    (-u) ^ 2 / ((1 : ℕ) + 1 : ℝ) + Real.log (1 - -u) = Real.log (1 + u) - (u - u ^ 2 / 2) by
      push_cast; ring, abs_neg] at h
  refine h.trans ?_; rw [div_le_iff₀ (by linarith : 0 < 1 - |u|), show (2 + 1 : ℕ) = 3 from rfl]
  nlinarith [pow_nonneg (abs_nonneg u) 3]

private lemma tendsto_measureReal_abs_ge_of_gaussianReal_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Q : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
    {W : (n : ℕ) → Ω n → ℝ} (hW_meas : ∀ n, Measurable (W n))
    (hW : TendstoInDistribution W atTop (id : ℝ → ℝ) Q (gaussianReal 0 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (Q n).real {ω | δ ≤ |W n ω|}) atTop (𝓝 0) := by
  let E : Set ℝ := {x : ℝ | δ ≤ |x|}; have hE : IsClosed E := isClosed_le continuous_const
    continuous_abs; have h0 : (0 : ℝ) ∉ E := by simp [E, hδ]
  let μ : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 0).map id,
    (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
  have h_pt (s : Set ℝ) (hs : (0 : ℝ) ∉ s) : μ s = 0 := by
    dsimp [μ]; simp [gaussianReal_zero_var, Measure.dirac_apply, hs]
  have ht := NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    hW.tendsto (h_pt (frontier E) fun h ↦ h0 (frontier_subset_iff_isClosed.mpr hE h)))
  rw [h_pt E h0, NNReal.coe_zero] at ht; refine ht.congr fun n ↦ ?_
  rw [ProbabilityMeasure.coeFn_mk]; dsimp only
  rw [ENNReal.coe_toNNReal_eq_toReal, Measure.map_apply (hW_meas n) hE.measurableSet,
    ← measureReal_def]; rfl

private lemma linearPerturb_symmBernoulli_eq_withDensity {ω₀ : Bool → ℝ}
    (hω₀_mean : ∫ b, ω₀ b ∂symmBernoulli = 0) {t : ℝ}
    (ht : |t| * (max |ω₀ true| |ω₀ false| + 1) ≤ 1 / 2) :
    (∀ b : Bool, 1 / 2 ≤ 1 + t * ω₀ b) ∧ linearPerturbMeasure symmBernoulli ω₀ t =
        symmBernoulli.withDensity (fun b ↦ ENNReal.ofReal (1 + t * ω₀ b)) := by
  have hpos_all (b : Bool) : 1 / 2 ≤ 1 + t * ω₀ b := by
    have hω : |ω₀ b| ≤ max |ω₀ true| |ω₀ false| := by cases b <;> simp
    have h1 : |t * ω₀ b| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans ht
    linarith [(abs_le.mp h1).1]
  exact ⟨hpos_all, linearPerturbMeasure_eq_withDensity (ae_of_all _ fun b ↦ by
      linarith [hpos_all b]) Integrable.of_finite (by rw [integral_add (integrable_const 1)
    ((Integrable.of_finite (f := ω₀)).const_mul t), integral_const, probReal_univ, one_smul,
      integral_const_mul, hω₀_mean, mul_zero, add_zero])⟩

private lemma hasModelDQMScoreAt_linearPerturb_bool (g₀ : Lp ℝ 2 symmBernoulli)
    (hg₀ : g₀ ∈ zeroMeanL2 symmBernoulli) :
    let ω₀ : Bool → ℝ := fun b ↦ g₀ b
    HasModelDQMScoreAt (probMeasureModel Bool) (fun t : ℝ ↦ linearPerturbMeasure symmBernoulli ω₀ t)
      symmBernoulli g₀ := by
  intro ω₀; have hω₀_mean : ∫ b, ω₀ b ∂symmBernoulli = 0 := mem_zeroMeanL2_iff.mp hg₀
  let C := max |ω₀ true| |ω₀ false|; let δ₀ := (2 * (C + 1))⁻¹
  refine ⟨Eventually.of_forall fun _ ↦ mem_probMeasureModel_iff.mpr
    (instIsProbabilityMeasureLinearPerturbMeasure _ _ _), linearPerturbMeasure_zero _ _,
    Eventually.of_forall fun _ ↦ instIsProbabilityMeasureLinearPerturbMeasure _ _ _, ?_⟩
  have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ ^ 2 * dqmRemainderSq symmBernoulli
      (linearPerturbMeasure symmBernoulli ω₀ t) t g₀ =
        ∫ b, (t⁻¹ * (√(1 + t * ω₀ b) - 1 - (t / 2) * ω₀ b)) ^ 2 ∂symmBernoulli := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity : 0 < δ₀)),
      self_mem_nhdsWithin] with t ht _
    have h_le : |t| * (C + 1) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le)
        (by positivity)).trans_eq (by dsimp [δ₀]; field_simp [show C + 1 ≠ 0 by positivity])
    obtain ⟨hpos_all, h_wd⟩ := linearPerturb_symmBernoulli_eq_withDensity hω₀_mean h_le
    have _ : IsFiniteMeasure (symmBernoulli.withDensity fun b ↦ ENNReal.ofReal (1 + t * ω₀ b)) :=
      h_wd ▸ inferInstance
    rw [h_wd, dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g₀, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self symmBernoulli, Measure.rnDeriv_withDensity symmBernoulli
      (measurable_of_finite fun b ↦ ENNReal.ofReal (1 + t * ω₀ b))] with b hP hQ
    change symmBernoulli.rnDeriv symmBernoulli b = 1 at hP
    rw [hP, hQ, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (by linarith [hpos_all b])]; dsimp only [ω₀]; ring
  have h_pt (b : Bool) : Tendsto (fun t : ℝ ↦ (t⁻¹ * (√(1 + t * ω₀ b) - 1 - (t / 2) * ω₀ b)) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hd_sqrt : HasDerivAt (fun t : ℝ ↦ √(1 + t * ω₀ b)) (2⁻¹ * ω₀ b) 0 := by
      simpa [div_eq_mul_inv, mul_comm] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (ω₀ b)).const_add 1).sqrt (by simp)
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd_sqrt).sub (tendsto_const_nhds (x := 2⁻¹ * ω₀ b))
    rw [sub_self] at h0
    refine (by simpa only [zero_pow two_ne_zero] using h0.pow 2 : Tendsto (fun t : ℝ ↦
        (slope (fun s ↦ √(1 + s * ω₀ b)) 0 t - 2⁻¹ * ω₀ b) ^ 2) (𝓝[≠] 0) (𝓝 0)).congr'
      (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ by
        rw [slope_def_field, zero_mul, add_zero, Real.sqrt_one, sub_zero]; congr 1; field_simp [ht])
  refine (tendsto_congr' h_rem_eq).mpr ?_; simp_rw [integral_symmBernoulli]
  simpa using ((h_pt true).const_mul (2⁻¹ : ℝ)).add ((h_pt false).const_mul (2⁻¹ : ℝ))

private lemma tendsto_log_sum_quad_diff_proj {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} (ω₀ : Bool → ℝ) (m : ℕ → ℕ)
    (p : (n : ℕ) → Ω n → Fin (m n) → Bool)
    (hp : ∀ n, MeasurePreserving (p n) (P n) (Measure.pi fun _ : Fin (m n) ↦ symmBernoulli))
    (t : ℕ → ℝ) (ht0 : Tendsto t atTop (𝓝 0)) (h0 : ℝ)
    (h_sq : Tendsto (fun n : ℕ ↦ (m n : ℝ) * t n ^ 2) atTop (𝓝 (h0 ^ 2))) {ε : ℝ} (hε : 0 < ε) :
    let I₀ := ∫ b, ω₀ b ^ 2 ∂symmBernoulli
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |∑ i : Fin (m n), Real.log (1 + t n * ω₀ (p n ω i)) -
        ((∑ i : Fin (m n), t n * ω₀ (p n ω i)) - (1 / 2) * (h0 ^ 2 * I₀))|}) atTop (𝓝 0) := by
  intro I₀; let C := max |ω₀ true| |ω₀ false|
  have hω₀_bdd (b : Bool) : |ω₀ b| ≤ C := by cases b <;> simp [C]
  have h_small : ∀ᶠ n in atTop, |t n| * (C + 1) ≤ 1 / 2 :=
    (ht0.abs.mul_const (C + 1)).eventually (Iic_mem_nhds (by simp : |(0 : ℝ)| * (C + 1) < 1 / 2))
  let err (n : ℕ) :=
    |(1 / 2 : ℝ) * ((m n : ℝ) * t n ^ 2 * I₀ - h0 ^ 2 * I₀)| + 2 * (m n : ℝ) * |t n| ^ 3 * C ^ 3
  have herr : Tendsto err atTop (𝓝 0) := by
    have h0' := (((h_sq.mul_const I₀).sub_const (h0 ^ 2 * I₀)).const_mul (1 / 2 : ℝ)).abs
    rw [sub_self, mul_zero, abs_zero] at h0'
    have h_cube : Tendsto (fun n ↦ (m n : ℝ) * |t n| ^ 3) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using (h_sq.mul ht0.abs).congr fun n ↦ by rw [← sq_abs]; ring
    simpa [err, mul_assoc] using h0'.add ((h_cube.const_mul 2).mul_const (C ^ 3))
  have h_avg' := tendsto_measureReal_abs_ge_of_gaussianReal_zero (fun _ ↦ measurable_of_finite _)
    (weighted_iid_bool_sum_tendstoInDistribution (fun b ↦ ω₀ b ^ 2) (fun _ ↦ symmBernoulli) m
      (fun n ↦ (1 / 2 : ℝ) * t n ^ 2) 0
      (by simpa only [zero_pow two_ne_zero, mul_zero, zero_mul, NNReal.coe_zero] using
        (((h_sq.mul (ht0.pow 2)).const_mul (1 / 4 : ℝ)).mul_const
          (∫ b, (ω₀ b ^ 2 - I₀) ^ 2 ∂symmBernoulli)).congr fun n ↦ by ring)
      (by simpa only [zero_pow two_ne_zero, mul_zero] using
        ((h_sq.mul ((ht0.pow 2).pow 2)).const_mul (1 / 8 : ℝ)).congr fun n ↦
          by rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * t n ^ 2)]; ring))
    (half_pos hε)
  have h_pi : Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ symmBernoulli).real
      {x : Fin (m n) → Bool | ε ≤ |∑ i : Fin (m n), Real.log (1 + t n * ω₀ (x i)) -
        ((∑ i : Fin (m n), t n * ω₀ (x i)) - (1 / 2) * (h0 ^ 2 * I₀))|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_avg'
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [h_small, herr.eventually (Iio_mem_nhds (half_pos hε))] with n hn_sm hn_err
    refine measureReal_mono fun x hx ↦ ?_; simp only [Set.mem_ofPred_eq] at hx ⊢
    let u (i : Fin (m n)) := t n * ω₀ (x i)
    let rem (i : Fin (m n)) := Real.log (1 + u i) - (u i - u i ^ 2 / 2)
    have hrem : |∑ i : Fin (m n), rem i| ≤ 2 * (m n : ℝ) * |t n| ^ 3 * C ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        (show |rem i| ≤ 2 * |t n| ^ 3 * C ^ 3 from (abs_log_one_add_sub_quad_le_two_mul_cube <| by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (by linarith [hω₀_bdd (x i)])
            (abs_nonneg _)).trans hn_sm).trans (by
          rw [abs_mul, mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hω₀_bdd (x i)) 3) (by positivity)))).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    rw [show ∑ i : Fin (m n), Real.log (1 + u i) - ((∑ i : Fin (m n), u i) - (1 / 2) *
        (h0 ^ 2 * I₀)) = (∑ i : Fin (m n), rem i) - (∑ i : Fin (m n), (1 / 2 : ℝ) * t n ^ 2 *
        (ω₀ (x i) ^ 2 - I₀)) - (1 / 2) * ((m n : ℝ) * t n ^ 2 * I₀ - h0 ^ 2 * I₀) by
      simp_rw [rem, u, mul_sub, div_eq_mul_inv, mul_pow, sub_sub_eq_add_sub,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring] at hx
    linarith [hx.trans ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)), hrem, hn_err]
  refine h_pi.congr fun n ↦ ?_; rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal ((hp n).measure_preimage
    (measurableSet_le measurable_const (measurable_of_finite _)).nullMeasurableSet).symm

private lemma isContiguous_linearPerturbProd (g₀ : Lp ℝ 2 symmBernoulli)
    (hg₀ : g₀ ∈ zeroMeanL2 symmBernoulli) (h : EuclideanSpace ℝ (Fin 1))
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1))
    (hθ : Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h)) :
    let ω₀ : Bool → ℝ := fun b ↦ g₀ b
    IsContiguous atTop (fun n ↦ (linearPerturbPi symmBernoulli ω₀ n (θ_seq n)).prod
      (linearPerturbPi symmBernoulli ω₀ (n + 1) (θ_seq n))) (boolProdMeas symmBernoulli) := by
  intro ω₀; let ℙn := boolProdMeas symmBernoulli
  let Qn (n : ℕ) := (linearPerturbPi symmBernoulli ω₀ n (θ_seq n)).prod
    (linearPerturbPi symmBernoulli ω₀ (n + 1) (θ_seq n))
  have hθ_coord : Tendsto (fun n : ℕ ↦ √(n : ℝ) * θ_seq n 0) atTop (𝓝 (h 0)) := by
    simpa [Function.comp_def] using tendsto_apply0 hθ
  have hθ_zero : Tendsto (fun n : ℕ ↦ θ_seq n 0) atTop (𝓝 0) := by
    simpa using tendsto_apply0 (tendsto_zero_of_sqrt_smul hθ)
  have hω₀_mean : ∫ b, ω₀ b ∂symmBernoulli = 0 := mem_zeroMeanL2_iff.mp hg₀
  let I₀ := ∫ b, ω₀ b ^ 2 ∂symmBernoulli; let C := max |ω₀ true| |ω₀ false|
  let Λ (n : ℕ) (ω : BoolProd n) : ℝ := (∑ i : Fin n, Real.log (1 + θ_seq n 0 * ω₀ (ω.1 i))) +
    ∑ j : Fin (n + 1), Real.log (1 + θ_seq n 0 * ω₀ (ω.2 j))
  have h_ac : ∀ᶠ n in atTop, Qn n ≪ ℙn n := Eventually.of_forall fun n ↦
    (linearPerturbPi_absolutelyContinuous symmBernoulli ω₀ n (θ_seq n)).prod
      (linearPerturbPi_absolutelyContinuous symmBernoulli ω₀ (n + 1) (θ_seq n))
  have h_small : ∀ᶠ n in atTop, |θ_seq n 0| * (C + 1) ≤ 1 / 2 :=
    (hθ_zero.abs.mul_const (C + 1)).eventually (Iic_mem_nhds (by norm_num))
  have h_rn : ∀ᶠ n in atTop,
      (fun ω ↦ ((Qn n).rnDeriv (ℙn n) ω).toReal) =ᵐ[ℙn n] fun ω ↦ Real.exp (Λ n ω) := by
    filter_upwards [h_small] with n hn
    obtain ⟨hpos_all, h_wd⟩ := linearPerturb_symmBernoulli_eq_withDensity hω₀_mean hn
    have _ : IsProbabilityMeasure (symmBernoulli.withDensity fun b ↦
        ENNReal.ofReal (1 + θ_seq n 0 * ω₀ b)) := h_wd ▸ inferInstance
    have hLP (k : ℕ) : linearPerturbPi symmBernoulli ω₀ k (θ_seq n) =
        (Measure.pi fun _ : Fin k ↦ symmBernoulli).withDensity fun x ↦
          ∏ i : Fin k, ENNReal.ofReal (1 + θ_seq n 0 * ω₀ (x i)) := by
      rw [linearPerturbPi_def, h_wd]
      exact TauCeti.pi_withDensity (fun _ : Fin k ↦ symmBernoulli) fun _ ↦ measurable_of_finite _
    rw [show Qn n = (ℙn n).withDensity (fun ω ↦ (∏ i : Fin n, ENNReal.ofReal (1 + θ_seq n 0 *
        ω₀ (ω.1 i))) * ∏ j : Fin (n + 1), ENNReal.ofReal (1 + θ_seq n 0 * ω₀ (ω.2 j))) by
      dsimp only [Qn, ℙn]; rw [hLP n, hLP (n + 1)]
      exact prod_withDensity (measurable_of_finite _) (measurable_of_finite _)]
    filter_upwards [(ℙn n).rnDeriv_withDensity (measurable_of_finite _)] with ω hω
    rw [hω]; dsimp only [Λ]; rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Real.exp_add, Real.exp_sum, Real.exp_sum]
    have hb (b : Bool) : 0 < 1 + θ_seq n 0 * ω₀ b := by linarith [hpos_all b]
    simp_rw [fun b ↦ ENNReal.toReal_ofReal (hb b).le, fun b ↦ Real.exp_log (hb b)]
  let v₀ : ℝ≥0 := ⟨h 0 ^ 2 * I₀, mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)⟩
  let v : ℝ≥0 := v₀ + v₀
  have hnsq : Tendsto (fun n : ℕ ↦ (n : ℝ) * θ_seq n 0 ^ 2) atTop (𝓝 (h 0 ^ 2)) :=
    (hθ_coord.pow 2).congr fun n ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn1sq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * θ_seq n 0 ^ 2) atTop (𝓝 (h 0 ^ 2)) :=
    (by simpa only [one_mul] using tendsto_nat_add_one_div_nat.mul hnsq : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * θ_seq n 0 ^ 2)) atTop (𝓝 (h 0 ^ 2))).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp [hnR])
  have hS_proj (m : ℕ → ℕ) (hm : Tendsto (fun n ↦ (m n : ℝ) * θ_seq n 0 ^ 2) atTop (𝓝 (h 0 ^ 2)))
      (p : (n : ℕ) → BoolProd n → Fin (m n) → Bool) (hp_meas : ∀ n, Measurable (p n))
      (hp_map : ∀ n, (ℙn n).map (p n) = Measure.pi fun _ : Fin (m n) ↦ symmBernoulli) :
      TendstoInDistribution (fun (n : ℕ) ω ↦ ∑ i : Fin (m n), θ_seq n 0 * ω₀ (p n ω i))
        atTop id ℙn (gaussianReal 0 v₀) := by
    have hbase := weighted_iid_bool_sum_tendstoInDistribution ω₀ (fun _ ↦ symmBernoulli) m
      (fun n ↦ θ_seq n 0) v₀ (by simp only [hω₀_mean, sub_zero]; exact hm.mul_const I₀) (by
        simpa only [abs_zero, mul_zero] using (hm.mul hθ_zero.abs).congr fun n ↦ by
          rw [← sq_abs]; ring)
    simp only [hω₀_mean, sub_zero] at hbase
    exact tendstoInDistribution_comp_aemeasurable (fun n ↦ (hp_meas n).aemeasurable)
      (Eventually.of_forall hp_map) (fun _ ↦ measurable_of_finite _) hbase
  have hS_sum : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i : Fin n, θ_seq n 0 * ω₀ (ω.1 i)) +
      ∑ j : Fin (n + 1), θ_seq n 0 * ω₀ (ω.2 j)) atTop id ℙn (gaussianReal 0 v) := by
    have hadd := tendstoInDistribution_add_of_indepFun
      (hS_proj (fun n ↦ n) hnsq (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
        fun _ ↦ measurePreserving_fst.map_eq)
      (hS_proj (· + 1) hn1sq (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
        fun _ ↦ measurePreserving_snd.map_eq)
      fun n ↦ indepFun_prod (X := fun x : Fin n → Bool ↦ ∑ i : Fin n, θ_seq n 0 * ω₀ (x i))
        (Y := fun y : Fin (n + 1) → Bool ↦ ∑ j : Fin (n + 1), θ_seq n 0 * ω₀ (y j))
        (measurable_of_finite _) (measurable_of_finite _)
    have hpm : (⟨(gaussianReal 0 v₀ ∗ gaussianReal 0 v₀).map id, inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 v).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simp [gaussianReal_conv_gaussianReal]; rfl)
    exact ⟨hadd.forall_aemeasurable, aemeasurable_id, hpm ▸ hadd.tendsto⟩
  have hS_shift : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i : Fin n, θ_seq n 0 * ω₀ (ω.1 i)) +
      (∑ j : Fin (n + 1), θ_seq n 0 * ω₀ (ω.2 j)) - (v₀ : ℝ))
      atTop id ℙn (gaussianReal (-(v : ℝ) / 2) v) :=
    tendstoInDistribution_of_hasLaw_id hS_sum (continuous_id.sub continuous_const) (by
      rw [show -(v : ℝ) / 2 = 0 - (v₀ : ℝ) by dsimp [v]; ring]
      exact gaussianReal_sub_const (HasLaw.id (μ := gaussianReal 0 v)) _)
  have hΛ_dist : TendstoInDistribution Λ atTop (id : ℝ → ℝ) ℙn (gaussianReal (-(v : ℝ) / 2) v) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hS_shift
      (fun n ↦ (measurable_of_finite (Λ n)).aemeasurable) fun ε hε ↦ ?_
    have h_quad1 := tendsto_log_sum_quad_diff_proj (P := ℙn) ω₀ (fun n ↦ n) (fun _ ↦ Prod.fst)
      (fun _ ↦ measurePreserving_fst) (fun n ↦ θ_seq n 0) hθ_zero (h 0) hnsq (half_pos hε)
    have h_quad2 := tendsto_log_sum_quad_diff_proj (P := ℙn) ω₀ (· + 1) (fun _ ↦ Prod.snd)
      (fun _ ↦ measurePreserving_snd) (fun n ↦ θ_seq n 0) hθ_zero (h 0) hn1sq (half_pos hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
      (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)) (by simpa only [add_zero] using h_quad1.add h_quad2)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    let d1 := ∑ i : Fin n, Real.log (1 + θ_seq n 0 * ω₀ (ω.1 i)) -
      ((∑ i : Fin n, θ_seq n 0 * ω₀ (ω.1 i)) - (1 / 2) * (h 0 ^ 2 * I₀))
    let d2 := ∑ j : Fin (n + 1), Real.log (1 + θ_seq n 0 * ω₀ (ω.2 j)) -
      ((∑ j : Fin (n + 1), θ_seq n 0 * ω₀ (ω.2 j)) - (1 / 2) * (h 0 ^ 2 * I₀))
    rw [show Λ n ω - ((∑ i : Fin n, θ_seq n 0 * ω₀ (ω.1 i)) + (∑ j : Fin (n + 1), θ_seq n 0 *
        ω₀ (ω.2 j)) - (v₀ : ℝ)) = d1 + d2 by
      dsimp only [Λ, d1, d2]; rw [show (v₀ : ℝ) = h 0 ^ 2 * I₀ from rfl]; ring] at hω
    by_contra! hlt; linarith [abs_add_le d1 d2]
  exact (isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal
    hΛ_dist (HasLaw.id (μ := gaussianReal (-(v : ℝ) / 2) v)) h_ac h_rn).1

private lemma linearPerturb_mean_var_boolSign (ω₀ : Bool → ℝ)
    (hω₀_mean : ∫ b, ω₀ b ∂symmBernoulli = 0) (t_seq : ℕ → ℝ) (ht : Tendsto t_seq atTop (𝓝 0)) :
    let P_law (n : ℕ) := linearPerturbMeasure symmBernoulli ω₀ (t_seq n)
    Tendsto (fun n ↦ ∫ b, boolSign b ∂(P_law n)) atTop (𝓝 0) ∧ Tendsto (fun n ↦
      ∫ b, (boolSign b - ∫ x, boolSign x ∂(P_law n)) ^ 2 ∂(P_law n)) atTop (𝓝 1) := by
  intro P_law; let C := max |ω₀ true| |ω₀ false|
  have h_small : ∀ᶠ n in atTop, |t_seq n| * (C + 1) ≤ 1 / 2 :=
    (ht.abs.mul_const (C + 1)).eventually (Iic_mem_nhds (by norm_num))
  have hf_int : ∫ b, boolSign b ∂symmBernoulli = 0 := by rw [integral_symmBernoulli]; norm_num
  have h_mean : Tendsto (fun n ↦ ∫ b, boolSign b ∂(P_law n)) atTop (𝓝 0) := by
    have heq : ∀ᶠ n in atTop, ∫ b, boolSign b ∂(P_law n) =
        t_seq n * ∫ b, ω₀ b * boolSign b ∂symmBernoulli := by
      filter_upwards [h_small] with n hn
      obtain ⟨hpos, hwd⟩ := linearPerturb_symmBernoulli_eq_withDensity hω₀_mean hn
      dsimp only [P_law]; rw [hwd, integral_withDensity_eq_integral_toReal_smul
        (measurable_of_finite _) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        show (fun b ↦ (ENNReal.ofReal (1 + t_seq n * ω₀ b)).toReal • boolSign b) = fun b ↦
          boolSign b + t_seq n * (ω₀ b * boolSign b) from funext fun b ↦ by
            rw [ENNReal.toReal_ofReal (by linarith [hpos b]), smul_eq_mul]; ring,
        integral_add Integrable.of_finite ((Integrable.of_finite (f := fun b ↦ ω₀ b *
          boolSign b)).const_mul _), integral_const_mul, hf_int, zero_add]
    exact (tendsto_congr' heq).mpr (by simpa using ht.mul_const _)
  have h_var_eq (n : ℕ) : ∫ b, (boolSign b - ∫ x, boolSign x ∂(P_law n)) ^ 2 ∂(P_law n) =
      1 - (∫ b, boolSign b ∂(P_law n)) ^ 2 :=
    have _ : IsProbabilityMeasure (P_law n) := instIsProbabilityMeasureLinearPerturbMeasure _ _ _
    integral_sub_mean_sq_eq_one_sub (fun b ↦ by cases b <;> norm_num) (P_law n)
  simp_rw [h_var_eq]; exact ⟨h_mean, by simpa using tendsto_const_nhds.sub (h_mean.pow 2)⟩

private lemma coupledLANSubmodel_linearPerturb_bool (g₀ : Lp ℝ 2 symmBernoulli)
    (hg₀ : g₀ ∈ zeroMeanL2 symmBernoulli) :
    let τ := meanFunctional1 boolSign; let ℙn := boolProdMeas symmBernoulli
    let Z : (n : ℕ) → BoolProd n → Fin n → Bool := fun _ ω ↦ ω.1
    let β_tilde : (n : ℕ) → BoolProd n → EuclideanSpace ℝ (Fin 1) := fun n ω ↦
      boolSampleMean (n + 1) ω.2
    let ω₀ : Bool → ℝ := fun b ↦ g₀ b
    let P₀_param (θ : EuclideanSpace ℝ (Fin 1)) := linearPerturbMeasure symmBernoulli ω₀ (θ 0)
    let ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (BoolProd n) := fun n θ ↦
      (linearPerturbPi symmBernoulli ω₀ n θ).prod (linearPerturbPi symmBernoulli ω₀ (n + 1) θ)
    IsCoupledLANSubmodel (probMeasureModel Bool) (probMeasureModel Bool) τ τ symmBernoulli
      symmBernoulli (fun n ↦ n + 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) ℙn Z β_tilde
      ℙn_param P₀_param P₀_param g₀ := by
  intro τ ℙn Z β_tilde ω₀ P₀_param ℙn_param
  have hω₀_mean : ∫ b, ω₀ b ∂symmBernoulli = 0 := mem_zeroMeanL2_iff.mp hg₀
  let C := max |ω₀ true| |ω₀ false|
  have _ : ∀ n θ, IsProbabilityMeasure (ℙn_param n θ) := fun _ _ ↦ inferInstance
  have hmap_pt (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
      (ℙn_param n θ).map (Z n) = linearPerturbPi symmBernoulli ω₀ n θ := by
    dsimp [ℙn_param, Z]; rw [show (fun ω : BoolProd n ↦ ω.1) = Prod.fst from rfl,
      Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨fun n ↦ by simp [ℙn_param, ℙn, linearPerturbPi_zero], by simp [P₀_param,
    linearPerturbMeasure_zero], by simp [P₀_param, linearPerturbMeasure_zero],
    Eventually.of_forall fun θ ↦ mem_fusedSemiparametricModel_iff.mpr
      ⟨instIsProbabilityMeasureLinearPerturbMeasure _ _ _,
       instIsProbabilityMeasureLinearPerturbMeasure _ _ _, rfl⟩,
    hasModelDQMScoreAt_linearPerturb_bool g₀ hg₀, fun _ _ ↦ measurable_fst.aemeasurable, hmap_pt,
    ?_, fun _ _ _ n ↦ indepFun_prod (X := id) (Y := boolSampleMean (n + 1)) measurable_id
      (measurable_of_finite _), fun _ _ _ _ ↦ (measurable_of_finite _).aemeasurable,
    fun h θ_seq hθ ↦ ?_, fun h θ_seq hθ ↦ isContiguous_linearPerturbProd g₀ hg₀ h θ_seq hθ⟩
  · intro _; refine ⟨fun n h x ↦ ∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω₀ (x i)), ?_⟩
    have hI : ∫ b, ω₀ b ^ 2 ∂symmBernoulli = ⟪g₀, g₀⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun b ↦ by simp [ω₀, sq])
    rw [← hI]; convert hasLAN_linearPerturbPi (measurable_of_finite ω₀).aemeasurable hω₀_mean
      ⟨C, ae_of_all _ fun b ↦ by cases b <;> simp [C]⟩; exact hmap_pt _ _
  · have hθ_zero : Tendsto (fun n : ℕ ↦ θ_seq n 0) atTop (𝓝 0) := by
      simpa using tendsto_apply0 (tendsto_zero_of_sqrt_smul hθ)
    obtain ⟨_, hvar_f⟩ := linearPerturb_mean_var_boolSign ω₀ hω₀_mean (fun n ↦ θ_seq n 0) hθ_zero
    have h_csq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((√((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 *
        ∫ b, (boolSign b - ∫ x, boolSign x ∂P₀_param (θ_seq n)) ^ 2 ∂P₀_param (θ_seq n))
        atTop (𝓝 (1 : ℝ)) := hvar_f.congr fun n ↦ by
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      dsimp; rw [inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', one_mul]
    have hclt_vec := weighted_iid_bool_sum_toLp_tendstoInDistribution
      (P := fun n ↦ ℙn_param n (θ_seq n)) (fun n ↦ n + 1) (fun _ (ω : BoolProd _) ↦ ω.2)
      boolSign (fun n ↦ P₀_param (θ_seq n)) (fun _ ↦ measurable_snd.aemeasurable)
      (Eventually.of_forall fun n ↦ by dsimp [ℙn_param, P₀_param]; rw [show (fun ω : BoolProd n ↦
        ω.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ, one_smul,
        linearPerturbPi_def]) (fun n ↦ (√((n + 1 : ℕ) : ℝ))⁻¹) 1 h_csq
      (tendsto_mul_inv_sqrt_cube (fun n ↦ n + 1) (tendsto_add_atTop_nat 1))
    rw [NNReal.coe_one, ← show (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of ![![(1 : ℝ)]] by
      ext i j; fin_cases i; fin_cases j; simp] at hclt_vec
    refine hclt_vec.congr' (fun n ↦ (measurable_of_finite _).aemeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hs_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hm_pos.le
    simp only [Nat.cast_add, Nat.cast_one, Fin.isValue, Matrix.cons_val_fin_one, boolSampleMean,
      Nat.succ_eq_add_one, PiLp.smul_apply, PiLp.sub_apply, ofLp_sum, Finset.sum_apply, smul_eq_mul,
      meanFunctional1_apply, β_tilde, τ]; simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; push_cast at hm_pos hs_pos hsq ⊢
    field_simp [hm_pos.ne', hs_pos.ne']; rw [hsq]

private lemma tendsto_meanFunctional1_dqm_seq {φ_eff : Fin 1 → Lp ℝ 2 symmBernoulli}
    (hcan : IsCanonicalGradientAt (probMeasureModel Bool) (meanFunctional1 boolSign)
      symmBernoulli φ_eff) {P₀_param : EuclideanSpace ℝ (Fin 1) → Measure Bool}
    {g₀ : Lp ℝ 2 symmBernoulli} (hbase : P₀_param 0 = symmBernoulli)
    (hdqm : HasModelDQMScoreAt (probMeasureModel Bool) (fun t : ℝ ↦ P₀_param (toLp 2 ![t]))
      symmBernoulli g₀) (hτ0 : meanFunctional1 boolSign symmBernoulli = 0)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)} (hθ_zero : Tendsto θ_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ meanFunctional1 boolSign (P₀_param (θ_seq n))) atTop (𝓝 0) := by
  let γ (t : ℝ) := meanFunctional1 boolSign (P₀_param (toLp 2 ![t]))
  have h_within : Tendsto γ (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • (γ t - meanFunctional1 boolSign symmBernoulli)))
        (𝓝[≠] 0) (𝓝 0) := by simpa using (continuous_id.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).smul (hcan.2 (fun t ↦ P₀_param (toLp 2 ![t])) g₀ hdqm)
    simpa [hτ0] using (h1.congr' (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦
      smul_inv_smul₀ ht _)).add_const (meanFunctional1 boolSign symmBernoulli)
  have hγ0 : γ 0 = 0 := by dsimp [γ]; rw [show (WithLp.toLp 2 ![0] : EuclideanSpace ℝ _) = 0 by
    ext i; fin_cases i; simp, hbase, hτ0]
  have h_cont : ContinuousAt γ 0 := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_within ε hε
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩; by_cases ht0 : t = 0
    · subst ht0; simpa using hε
    · simpa [hγ0] using hball ht0 ht
  have hγ_lim : Tendsto (fun n ↦ γ (θ_seq n 0)) atTop (𝓝 0) := by
    simpa only [hγ0, Function.comp_def] using
      h_cont.tendsto.comp (by simpa using tendsto_apply0 hθ_zero)
  refine hγ_lim.congr fun n ↦ by dsimp [γ]; rw [show (WithLp.toLp 2 ![θ_seq n 0] :
    EuclideanSpace ℝ (Fin 1)) = θ_seq n by ext i; fin_cases i; rfl]

private lemma tendstoInDistribution_bool_fused_seq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (Q : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (Q n)]
    (P₀_seq P₁_seq P_law : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (P_law n)]
    (Z : (n : ℕ) → Ω n → Fin n → Bool) (β_tilde T : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1))
    (hZ_meas : ∀ n, AEMeasurable (Z n) (Q n))
    (hZ_iid : ∀ n, (Q n).map (Z n) = Measure.pi fun _ : Fin n ↦ P₀_seq n)
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (Q n)) (hT_meas : ∀ n, AEMeasurable (T n) (Q n))
    (hIndep0 : ∀ n, IndepFun (Z n) (β_tilde n) (Q n))
    (hP_law_ev : ∀ᶠ n in atTop, P_law n = P₀_seq n) (hUnb_ev : ∀ᶠ n in atTop,
      meanFunctional1 boolSign (P₀_seq n) = meanFunctional1 boolSign (P₁_seq n))
    (hτ_lim : Tendsto (fun n ↦ meanFunctional1 boolSign (P₀_seq n)) atTop (𝓝 0))
    (hExt_reg : TendstoInDistribution (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) •
      (β_tilde n ω - meanFunctional1 boolSign (P₁_seq n))) atTop id Q (multivariateGaussian 0 1))
    (hT_eq : ∀ n ω, (T n ω).ofLp 0 =
      (n : ℝ)⁻¹ * ∑ k : Fin n, 2⁻¹ * boolSign (Z n ω k) + 2⁻¹ * (β_tilde n ω).ofLp 0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (T n ω - meanFunctional1 boolSign (P₀_seq n))) atTop id Q
      (multivariateGaussian 0 (Matrix.of ![![(2⁻¹ : ℝ)]])) := by
  have hμ_law : Tendsto (fun n ↦ ∫ b, boolSign b ∂(P_law n)) atTop (𝓝 0) :=
    (by simpa [meanFunctional1_apply] using tendsto_apply0 hτ_lim : Tendsto (fun n ↦
      ∫ b, boolSign b ∂(P₀_seq n)) atTop (𝓝 0)).congr' (hP_law_ev.mono fun n hn ↦ hn ▸ rfl)
  have hvar_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((√(n : ℝ))⁻¹) ^ 2 *
      ∫ b, (boolSign b - ∫ x, boolSign x ∂(P_law n)) ^ 2 ∂(P_law n)) atTop (𝓝 (1 : ℝ)) :=
    (by simp_rw [integral_sub_mean_sq_eq_one_sub (f := boolSign) (fun b ↦ by cases b <;> norm_num)]
        simpa using tendsto_const_nhds.sub (hμ_law.pow 2) : Tendsto (fun n ↦ ∫ b, (boolSign b -
        ∫ x, boolSign x ∂(P_law n)) ^ 2 ∂(P_law n)) atTop (𝓝 1)).congr' (eventually_ge_atTop 1
      |>.mono fun n hn ↦ by
        have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp only; rw [inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne', one_mul])
  let U₁ (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Fin 1) :=
    toLp 2 ![∑ k : Fin n, (√(n : ℝ))⁻¹ * (boolSign (Z n ω k) - ∫ b, boolSign b ∂(P_law n))]
  have hU₁ :
      TendstoInDistribution U₁ atTop id Q (multivariateGaussian 0 (Matrix.of ![![(1 : ℝ)]])) :=
    weighted_iid_bool_sum_toLp_tendstoInDistribution (fun n ↦ n) Z boolSign P_law hZ_meas
      (hP_law_ev.mono fun n hn ↦ by rw [hZ_iid n, hn]) (fun n ↦ (√(n : ℝ))⁻¹) 1 hvar_lim
      (tendsto_mul_inv_sqrt_cube (fun n ↦ n) tendsto_id)
  let U₂ (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Fin 1) :=
    √(n : ℝ) • (β_tilde n ω - meanFunctional1 boolSign (P₁_seq n))
  have h1_mat : (Matrix.of ![![(1 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have hU₂ :
      TendstoInDistribution U₂ atTop id Q (multivariateGaussian 0 (Matrix.of ![![(1 : ℝ)]])) := by
    let s : (n : ℕ) → Ω n → ℝ := fun n _ ↦ √((n + 1 : ℕ) : ℝ) / √(n : ℝ)
    have hs_lim : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ) / √(n : ℝ)) atTop (𝓝 1) := by
      simpa [Real.sqrt_one] using ((Real.continuous_sqrt.tendsto 1).comp
        tendsto_nat_add_one_div_nat).congr fun n ↦ Real.sqrt_div (Nat.cast_nonneg (n + 1)) _
    have h_inv := hExt_reg.inv_smul_of_tendsto_measure_abs_sub_ge one_ne_zero (fun _ ↦
      aemeasurable_const) fun ε hε ↦ tendsto_const_nhds.congr' ((hs_lim.eventually
      (Metric.ball_mem_nhds 1 hε)).mono fun n hn ↦ by
        dsimp; rw [show {ω : Ω n | ε ≤ |s n ω - 1|} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
          fun _ h ↦ not_le_of_gt (by simpa [Real.dist_eq] using hn) (by simpa [s] using h),
          measureReal_empty])
    have h_eq : ∀ᶠ n in atTop, (fun ω ↦ (s n ω)⁻¹ • (√((n + 1 : ℕ) : ℝ) •
        (β_tilde n ω - meanFunctional1 boolSign (P₁_seq n)))) =ᵐ[Q n] U₂ n :=
      eventually_ge_atTop 1 |>.mono fun n _ ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [s, U₂]; rw [inv_div, smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (Nat.succ_pos n))).ne']
    rw [h1_mat]; exact h_inv.congr' (fun n ↦ (continuous_const_smul
      √(n : ℝ)).measurable.comp_aemeasurable ((hβ_meas n).sub_const _))
      h_eq (T := id) (Eventually.of_forall fun _ ↦ by simp)
  have hIndep (n : ℕ) : IndepFun (U₁ n) (U₂ n) (Q n) := (hIndep0 n).comp
    (φ := fun z : Fin n → Bool ↦ toLp 2 ![∑ k : Fin n, (√(n : ℝ))⁻¹ * (boolSign (z k) - ∫ b,
      boolSign b ∂(P_law n))]) (ψ := fun v : EuclideanSpace ℝ (Fin 1) ↦ √(n : ℝ) • (v -
      meanFunctional1 boolSign (P₁_seq n))) (measurable_of_finite _) ((continuous_const_smul
      √(n : ℝ)).measurable.comp (continuous_id.sub continuous_const).measurable)
  let M_half : Matrix (Fin 1) (Fin 1) ℝ := !![(2⁻¹ : ℝ)]
  have hAdd := tendstoInDistribution_matrix_add_of_indepFun (h1_mat.symm ▸ Matrix.PosSemidef.one)
    (h1_mat.symm ▸ Matrix.PosSemidef.one) M_half M_half hU₁ hU₂ hIndep
  have hCov : M_half * Matrix.of ![![(1 : ℝ)]] * M_halfᵀ +
      M_half * Matrix.of ![![(1 : ℝ)]] * M_halfᵀ = Matrix.of ![![(2⁻¹ : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp only [M_half, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.cons_val_zero]; norm_num
  rw [map_zero, add_zero, hCov] at hAdd
  refine hAdd.congr' (fun n ↦ ((continuous_const_smul √(n : ℝ)).measurable.comp
    (continuous_id.sub continuous_const).measurable).comp_aemeasurable (hT_meas n))
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1, hUnb_ev, hP_law_ev] with n hn hUnb hPlaw
  refine Eventually.of_forall fun ω ↦ ?_; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hU1_0 : (U₁ n ω).ofLp 0 = (√(n : ℝ))⁻¹ * ∑ k : Fin n, boolSign (Z n ω k) -
      √(n : ℝ) * (meanFunctional1 boolSign (P₀_seq n)).ofLp 0 := by
    simp only [U₁, Matrix.cons_val_zero, meanFunctional1_apply, hPlaw, mul_sub,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne', hs_pos.ne']; rw [hsq]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, Matrix.of_apply, M_half, hT_eq n ω, smul_eq_mul, U₂, ← hUnb,
    hU1_0]
  rw [← Finset.mul_sum]; field_simp [hn_pos.ne', hs_pos.ne']
  simp only [hsq, Matrix.cons_val_zero]; ring

private lemma isDataFusedRegular_bool (hfm : MemLp boolSign 2 symmBernoulli)
    (hcan : IsCanonicalGradientAt (probMeasureModel Bool) (meanFunctional1 boolSign) symmBernoulli
      (fun _ ↦ (zeroMeanL2 symmBernoulli).starProjection (hfm.toLp boolSign)))
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (ℙn : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙn n)] (Z : (n : ℕ) → Ω n → Fin n → Bool)
    (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1)) :
    let τ := meanFunctional1 boolSign; let φ_eff : Fin 1 → Lp ℝ 2 symmBernoulli :=
      fun _ ↦ (zeroMeanL2 symmBernoulli).starProjection (hfm.toLp boolSign)
    let T : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ τ symmBernoulli +
      dataFusedEmpiricalInfluence symmBernoulli (Z n ω) (fun _ ↦ (2⁻¹ : ℝ) • φ_eff 0) +
      (!![(2⁻¹ : ℝ)]).toEuclideanLin (β_tilde n ω - τ symmBernoulli)
    IsDataFusedRegular (probMeasureModel Bool) (probMeasureModel Bool) τ τ τ symmBernoulli
      symmBernoulli (fun n ↦ n + 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) ℙn Z β_tilde T
      (multivariateGaussian 0 (Matrix.of ![![(2⁻¹ : ℝ)]])) := by
  classical
  intro τ φ_eff T
  have hf_int0 : ∫ b, boolSign b ∂symmBernoulli = 0 := by rw [integral_symmBernoulli]; norm_num
  have hτ0 : τ symmBernoulli = 0 := by ext i; fin_cases i; simp [τ, meanFunctional1_apply, hf_int0]
  have hφ_ae : φ_eff 0 =ᵐ[symmBernoulli] boolSign := by
    simpa only [φ_eff, Submodule.starProjection_eq_self_iff.mpr (mem_zeroMeanL2_iff.mpr
      ((integral_congr_ae hfm.coeFn_toLp).trans hf_int0))] using hfm.coeFn_toLp
  have hhalf_pt : ∀ b : Bool, ((2⁻¹ : ℝ) • φ_eff 0) b = 2⁻¹ * boolSign b :=
    forall_of_ae_symmBernoulli ((Lp.coeFn_smul (2⁻¹ : ℝ) (φ_eff 0)).mono fun b hb ↦ by
      rw [hb, Pi.smul_apply, smul_eq_mul, forall_of_ae_symmBernoulli hφ_ae b])
  rw [isDataFusedRegular_def]; intro ℙn_param _ P₀_param P₁_param g₀ hsub
  refine ⟨hsub.base_P₀, hsub.base_P₁, hsub.model_nhds, fun h θ_seq hθ ↦ ?_⟩
  have hθ_zero : Tendsto θ_seq atTop (𝓝 0) := tendsto_zero_of_sqrt_smul hθ
  have h_in_model : ∀ᶠ n in atTop, (P₀_param (θ_seq n), P₁_param (θ_seq n)) ∈
      fusedSemiparametricModel (probMeasureModel Bool) (probMeasureModel Bool) τ τ :=
    hθ_zero.eventually hsub.model_nhds
  let P_law (n : ℕ) :=
    if _ : IsProbabilityMeasure (P₀_param (θ_seq n)) then P₀_param (θ_seq n) else symmBernoulli
  have _ (n : ℕ) : IsProbabilityMeasure (P_law n) := by dsimp [P_law]; split_ifs <;> infer_instance
  exact tendstoInDistribution_bool_fused_seq (fun n ↦ ℙn_param n (θ_seq n))
    (fun n ↦ P₀_param (θ_seq n)) (fun n ↦ P₁_param (θ_seq n)) P_law Z β_tilde T
    (fun n ↦ hsub.Z_meas n (θ_seq n)) (fun n ↦ hsub.Z_iid n (θ_seq n))
    (hsub.ext_meas_local h θ_seq hθ)
    (fun n ↦ ((measurable_of_finite fun z ↦ τ symmBernoulli + dataFusedEmpiricalInfluence
      symmBernoulli z (fun _ ↦ (2⁻¹ : ℝ) • φ_eff 0)).comp_aemeasurable
      (hsub.Z_meas n (θ_seq n))).add (Measurable.comp_aemeasurable
        (!![(2⁻¹ : ℝ)]).toEuclideanLin.toContinuousLinearMap.continuous.measurable
        ((hsub.ext_meas_local h θ_seq hθ n).sub_const _)))
    (hsub.indep_local h θ_seq hθ) (h_in_model.mono fun n hn ↦ dite_eq_left
      (mem_probMeasureModel_iff.mp (mem_fusedSemiparametricModel_iff.mp hn).1))
    (h_in_model.mono fun _ hn ↦ (mem_fusedSemiparametricModel_iff.mp hn).2.2)
    (tendsto_meanFunctional1_dqm_seq hcan hsub.base_P₀ hsub.dqm hτ0 hθ_zero)
    (hsub.ext_regular h θ_seq hθ) fun n ω ↦ by
      simp [T, hτ0, dataFusedEmpiricalInfluence_apply, hhalf_pt, Matrix.toLpLin_apply, dotProduct]

/-- **Genuine i.i.d. finite-sample joint non-vacuity witness on `Bool`**: simultaneously exhibits
canonical gradients, unbiased external summary, genuine i.i.d. internal sample `Z n ω = ω.1`,
independent external sample mean `β_tilde n ω`, dense coupled 1D LAN submodels via
`linearPerturbPi`, a data-fused RAL estimator `T`, strict positive definiteness, and strict Loewner
efficiency gain over the internal bound. -/
theorem exists_joint_dataFusion_nonvacuity_witness :
    let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have : IsProbabilityMeasure P₀ := isProbabilityMeasure_symmBernoulliBool
    ∃ (τ β₀ β₁ : Measure Bool → EuclideanSpace ℝ (Fin 1)) (φ_eff η_eff : Fin 1 → Lp ℝ 2 P₀)
      (S₁ : Matrix (Fin 1) (Fin 1) ℝ) (ρ : ℝ)
      (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (ℙn : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (ℙn n))
      (Z : (n : ℕ) → Ω n → Fin n → Bool) (β_tilde T : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1))
      (S₁_hat : (n : ℕ) → Ω n → Matrix (Fin 1) (Fin 1) ℝ)
      (M_law : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure M_law)
      (ψ : Fin 1 → Lp ℝ 2 P₀) (γ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ξ : Matrix (Fin 1) (Fin 1) ℝ),
      IsCanonicalGradientAt (probMeasureModel Bool) τ P₀ φ_eff ∧
      IsCanonicalGradientAt (probMeasureModel Bool) β₀ P₀ η_eff ∧ IsUnbiasedSummary β₀ β₁ P₀ P₀ ∧
      ExternalSummaryAssumption (fun n ↦ n + 1) ρ (β₁ P₀) S₁ ℙn β_tilde S₁_hat ∧
      (∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n)) ∧
      (∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n)) ∧
      (∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀) ∧
      (∀ n, IndepFun (Z n) (β_tilde n) (ℙn n)) ∧
      (∀ n, AEMeasurable (β_tilde n) (ℙn n)) ∧ (∀ n, AEMeasurable (T n) (ℙn n)) ∧
      HasDenseCoupledLANSubmodels (probMeasureModel Bool) (probMeasureModel Bool) β₀ β₁ P₀ P₀
        (fun n ↦ n + 1) S₁ ℙn Z β_tilde ∧
      IsDataFusedRAL (probMeasureModel Bool) (probMeasureModel Bool) P₀ P₀ τ β₀ β₁
        (fun n ↦ n + 1) S₁ ℙn Z β_tilde T M_law ψ γ ξ ∧
      (l2CovMatrix P₀ φ_eff).PosDef ∧ (l2CovMatrix P₀ η_eff).PosDef ∧ S₁.PosDef ∧
      (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef ∧
      (l2CovMatrix P₀ φ_eff - dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ).PosDef ∧
      (l2CovMatrix P₀ ψ).PosDef := by
  intro P₀; have hf_bdd (b : Bool) : |boolSign b| ≤ 1 := by cases b <;> norm_num [boolSign]
  let hfm : MemLp boolSign 2 P₀ := MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hf_bdd b)
  let τ := meanFunctional1 boolSign
  let φ_eff : Fin 1 → Lp ℝ 2 P₀ := fun _ ↦ (zeroMeanL2 P₀).starProjection (hfm.toLp boolSign)
  have hcan : IsCanonicalGradientAt (probMeasureModel Bool) τ P₀ φ_eff :=
    isCanonicalGradientAt_meanFunctional1 (measurable_of_finite _) ⟨1, hf_bdd⟩ hfm
  have hφ_cov : l2CovMatrix P₀ φ_eff = 1 := by
    have hp1 : (zeroMeanL2 P₀).starProjection (hfm.toLp boolSign) = hfm.toLp boolSign :=
      Submodule.starProjection_eq_self_iff.mpr (mem_zeroMeanL2_iff.mpr
        ((integral_congr_ae hfm.coeFn_toLp).trans (by rw [integral_symmBernoulli]; norm_num)))
    ext i j; fin_cases i; fin_cases j; change ⟪φ_eff 0, φ_eff 0⟫_ℝ = 1; dsimp [φ_eff]
    rw [hp1, L2.inner_def, integral_congr_ae (hfm.coeFn_toLp.mono fun b hb ↦ by
      dsimp only; rw [hb]; cases b <;> norm_num : (fun b : Bool ↦ ⟪(hfm.toLp boolSign) b,
      (hfm.toLp boolSign) b⟫_ℝ) =ᵐ[P₀] fun _ ↦ (1 : ℝ)), integral_const, probReal_univ]; simp
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let Ω := BoolProd; let ℙn := boolProdMeas P₀
  let Z : (n : ℕ) → Ω n → Fin n → Bool := fun _ ω ↦ ω.1; let ξ : Matrix (Fin 1) (Fin 1) ℝ := !![2⁻¹]
  let β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ boolSampleMean (n + 1) ω.2
  let T : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ τ P₀ +
    dataFusedEmpiricalInfluence P₀ (Z n ω) (fun _ ↦ (2⁻¹ : ℝ) • φ_eff 0) +
    ξ.toEuclideanLin (β_tilde n ω - τ P₀)
  let S₁_hat : (n : ℕ) → Ω n → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ S₁
  let ψ := dataFusedLinearInfluence P₀ φ_eff ξ φ_eff
  let γ (b : EuclideanSpace ℝ (Fin 1)) := ξ.toEuclideanLin (b - τ P₀)
  let B := dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff φ_eff)
    (l2CovMatrix P₀ φ_eff) S₁ 1
  have hB_half : B = (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show B = dataFusedEfficiencyBound _ _ _ S₁ 1 from rfl, dataFusedEfficiencyBound_def, hφ_cov,
      show l2InnerMatrix P₀ φ_eff φ_eff = 1 from hφ_cov, show S₁ = 1 from rfl, inv_one, one_smul,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, ← two_smul ℝ (1 : Matrix _ _ ℝ),
      Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp :
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((2 : ℝ) • 1) = 1)]
    ext i j; fin_cases i; fin_cases j; norm_num
  have hB_mat : B = Matrix.of ![![(2⁻¹ : ℝ)]] := by
    rw [hB_half]; ext i j; fin_cases i; fin_cases j; simp
  let M_law := multivariateGaussian 0 B
  have hsub0 := coupledLANSubmodel_linearPerturb_bool 0 (zeroMeanL2 symmBernoulli).zero_mem
  have hψ_eq : ψ = fun _ ↦ (2⁻¹ : ℝ) • φ_eff 0 := by
    ext i : 1; fin_cases i; simp only [ψ, dataFusedLinearInfluence_apply, ξ, Fintype.sum_unique,
      Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_fin_one]; module
  have hψ_pd : (l2CovMatrix P₀ ψ).PosDef := (show l2CovMatrix P₀ ψ = (4⁻¹ : ℝ) • 1 by
    have h11 : ⟪φ_eff 0, φ_eff 0⟫_ℝ = 1 := by
      simpa [l2CovMatrix_apply] using congrFun (congrFun hφ_cov 0) 0
    ext i j; fin_cases i; fin_cases j; simp only [hψ_eq, l2CovMatrix_apply, inner_smul_left,
      inner_smul_right, conj_trivial, h11, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num) ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4⁻¹)
  refine ⟨τ, τ, τ, φ_eff, φ_eff, S₁, 1, Ω, inferInstance, ℙn, fun _ ↦ inferInstance, Z, β_tilde,
    T, S₁_hat, M_law, inferInstance, ψ, γ, ξ, hcan, hcan, rfl,
    externalSummaryAssumption_iff.mpr ⟨zero_lt_one, Matrix.PosSemidef.one,
      tendsto_nat_add_one_div_nat,
      by simpa only [hsub0.base_prob, hsub0.base_P₁] using
          hsub0.ext_regular 0 (fun _ ↦ 0) (by simp),
      fun _ _ _ hε ↦ tendsto_const_nhds.congr fun _ ↦ by simp [S₁_hat, not_le_of_gt hε]⟩,
    fun n ↦ iIndepFun_comp_measurePreserving measurePreserving_fst (fun k ↦ measurable_pi_apply k)
      (iIndepFun_pi (μ := fun _ ↦ P₀) (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable),
    fun _ _ ↦ (measurable_of_finite _).aemeasurable,
    fun n k ↦ by dsimp [Z, ℙn]; rw [show (fun ω : Ω n ↦ ω.1 k) = (fun x : Fin n → Bool ↦ x k) ∘
      Prod.fst from rfl, ← Measure.map_map (measurable_pi_apply k) measurable_fst,
      measurePreserving_fst.map_eq, (measurePreserving_eval (fun _ : Fin n ↦ P₀) k).map_eq],
    fun n ↦ indepFun_prod (X := id) (Y := boolSampleMean (n + 1)) measurable_id
      (measurable_of_finite _),
    fun _ ↦ (measurable_of_finite _).aemeasurable, fun _ ↦ (measurable_of_finite _).aemeasurable,
    ⟨(zeroMeanL2 P₀ : Set (Lp ℝ 2 P₀)), (by
      rw [semiparametricTangentSpace_probMeasureModel]
      exact Submodule.subset_span.trans (Submodule.le_topologicalClosure _)), fun g₀ hg₀ ↦
      ⟨_, fun _ _ ↦ inferInstance, _, _, coupledLANSubmodel_linearPerturb_bool g₀ hg₀⟩⟩,
    ⟨by simpa only [M_law, hB_mat] using isDataFusedRegular_bool hfm hcan ℙn Z β_tilde,
      ⟨fun i ↦ dataFusedLinearInfluence_mem_zeroMeanL2 ξ hcan.isGradientAt.1 hcan.isGradientAt.1 i,
        hψ_pd, ξ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp (τ P₀)
          ((hasFDerivAt_id (τ P₀)).sub_const (τ P₀)), by simp [γ],
        fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ by simp [show ∀ ω, T n ω - τ P₀ -
          dataFusedEmpiricalInfluence P₀ (Z n ω) ψ - γ (β_tilde n ω) = 0 from fun ω ↦ by
            dsimp [T, γ]; rw [hψ_eq]; abel, not_le_of_gt hε]⟩⟩,
    hφ_cov.symm ▸ Matrix.PosDef.one, hφ_cov.symm ▸ Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_,
    hψ_pd⟩
  · rw [inv_one, one_smul, show S₁ = 1 from rfl, hφ_cov, ← two_smul ℝ (1 : Matrix _ _ ℝ)]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  · exact (show l2CovMatrix P₀ φ_eff - B = (2⁻¹ : ℝ) • 1 by
      rw [hφ_cov, hB_half]; ext i j; fin_cases i; fin_cases j; norm_num) ▸
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)

end NonVacuityWitnessHelpers

end Papers.arxiv_2210_00200
