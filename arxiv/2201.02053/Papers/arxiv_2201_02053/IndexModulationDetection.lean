module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v2), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2201_02053.Equalization
public import Papers.arxiv_2201_02053.IndexModulation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Detection and Performance Analysis for Index-Modulated CPSC-RIS

Formalizes the receiver detection algorithms and performance analysis in Section IV of Li et al.
(`arXiv:2201.02053v2`): joint maximum-likelihood (ML) detection of symbols and cyclic-delay
permutations, the low-complexity two-stage ZF/MMSE detector with anchor derotation and hard
$M$-PSK demodulation, exact conditional pairwise error probability (PEP) under perfect CSI for
proper complex Gaussian AWGN, the bit error rate (BER) union bound, and Remark 2 on multi-ring
active-RIS amplitude modulation.

## Main declarations

- `Papers.arxiv_2201_02053.IsIMMLDetectorEstimate`,
  `Papers.arxiv_2201_02053.exists_isIMMLDetectorEstimate`: joint ML detection of $(\mathbf{x},
  \mathbf{k})$ (`CPSC-RIS.tex`, ) and finite-codebook existence.
- `Papers.arxiv_2201_02053.anchorDerotate`, `Papers.arxiv_2201_02053.IsPSKHardDecision`,
  `Papers.arxiv_2201_02053.exists_isPSKHardDecision`,
  `Papers.arxiv_2201_02053.imCandidateMetric`,
  `Papers.arxiv_2201_02053.exists_min_imCandidateMetric`,
  `Papers.arxiv_2201_02053.lowComplexity_zf_noiseless_recovery`: two-stage low-complexity
  detector (`CPSC-RIS.tex`, eqs. `(36)`–`(37)`).
- `Papers.arxiv_2201_02053.imPairwiseMetricDiff_iff`,
  `Papers.arxiv_2201_02053.im_conditional_pep_perfect_csi_properComplexGaussian`,
  `Papers.arxiv_2201_02053.im_conditional_pep_perfect_csi`: exact Gaussian $Q$-function
  conditional PEP (`CPSC-RIS.tex`, eq. `(38)` / ).
- `Papers.arxiv_2201_02053.imBerUnionBound`,
  `Papers.arxiv_2201_02053.imBerUnionBound_mono`,
  `Papers.arxiv_2201_02053.average_ber_le_imBerUnionBound`: BER union bound (`CPSC-RIS.tex`,
  eq. `(39)`).
- `Papers.arxiv_2201_02053.activeRisMultiRing_norm`,
  `Papers.arxiv_2201_02053.activeRisSpectralEfficiency`,
  `Papers.arxiv_2201_02053.activeRisSpectralEfficiency_ge_spectralEfficiencyIM`: multi-ring
  active-RIS constellation modulus and spectral efficiency gain (`CPSC-RIS.tex`, Remark 2).

## Source correspondence

- `CPSC-RIS.tex`, Section IV (`L340-L384`), ,
  , , , eq. `(39)`, and Remark 2.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ZMod NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2201_02053

/-! ### Joint ML Detector (`CPSC-RIS.tex`, lines 340–347, ) -/

/-- Predicate characterizing an optimal joint ML detector estimate `(x_hat, k_hat)` minimizing
`‖y - cir(anchorRotate M x') g_{eq,k'}‖²` over all `M`-PSK vectors `x'` and cyclic-delay
permutations `k'` (`CPSC-RIS.tex`, ). -/
def IsIMMLDetectorEstimate {N R Δ M : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (y : ZMod N → ℂ) (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (x_hat : ZMod N → ℂ) (k_hat : Equiv.Perm (Fin R)) : Prop :=
  IsPSKVector M x_hat ∧
    ∀ (x' : ZMod N → ℂ) (k' : Equiv.Perm (Fin R)), IsPSKVector M x' →
      mlDetectorObj y (anchorRotate M x_hat) (imEquivCIR N R Δ g k_hat) ≤
        mlDetectorObj y (anchorRotate M x') (imEquivCIR N R Δ g k')

theorem isIMMLDetectorEstimate_def {N R Δ M : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (y : ZMod N → ℂ) (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (x_hat : ZMod N → ℂ) (k_hat : Equiv.Perm (Fin R)) :
    IsIMMLDetectorEstimate (Δ := Δ) (M := M) y g x_hat k_hat =
      (IsPSKVector M x_hat ∧
        ∀ (x' : ZMod N → ℂ) (k' : Equiv.Perm (Fin R)), IsPSKVector M x' →
          mlDetectorObj y (anchorRotate M x_hat) (imEquivCIR N R Δ g k_hat) ≤
            mlDetectorObj y (anchorRotate M x') (imEquivCIR N R Δ g k')) := by
  rfl

/-- Existence of a joint ML estimate `(x_hat, k_hat)` over the `R! M^N` candidate codebook for
every `M ≥ 1` (`CPSC-RIS.tex`, ). -/
theorem exists_isIMMLDetectorEstimate {N R : ℕ} [NeZero N] (Δ M : ℕ) [NeZero M]
    {L_tap : Fin (R + 1) → ℕ} (y : ZMod N → ℂ)
    (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ) :
    ∃ (x_hat : ZMod N → ℂ) (k_hat : Equiv.Perm (Fin R)),
      IsIMMLDetectorEstimate (Δ := Δ) (M := M) y g x_hat k_hat := by
  let _ : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  let codeVec (c : ZMod N → Fin M) : ZMod N → ℂ := fun n ↦ pskSymbol M (c n)
  obtain ⟨p₀, _, hp₀⟩ := Finset.univ.exists_min_image
    (fun p : (ZMod N → Fin M) × Equiv.Perm (Fin R) ↦
      mlDetectorObj y (anchorRotate M (codeVec p.1)) (imEquivCIR N R Δ g p.2))
    Finset.univ_nonempty
  refine ⟨codeVec p₀.1, p₀.2, ?_, fun x' k' hx' ↦ ?_⟩
  · rw [isPSKVector_def]; exact fun n ↦ ⟨p₀.1 n, rfl⟩
  · rw [isPSKVector_def] at hx'; choose c hc using hx'
    rw [show x' = codeVec c from funext hc]
    exact hp₀ (c, k') (Finset.mem_univ (c, k'))

/-! ### Low-Complexity Two-Stage Detector (`CPSC-RIS.tex`, lines 349–362, eqs. `(36)`–`(37)`) -/

/-- Inverse anchor-point phase rotation `x_tilde ⊙ [exp(-j π / M), 1, ..., 1]^T` applied after
ZF/MMSE equalization before symbol-by-symbol `M`-PSK demodulation (`CPSC-RIS.tex`, line 350). -/
noncomputable def anchorDerotate {N : ℕ} (M : ℕ) (x_tilde : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  if n = 0 then x_tilde 0 * Complex.exp (-Real.pi * Complex.I / (M : ℂ)) else x_tilde n

theorem anchorDerotate_def {N : ℕ} (M : ℕ) (x_tilde : ZMod N → ℂ) :
    anchorDerotate M x_tilde = fun n ↦
      if n = 0 then x_tilde 0 * Complex.exp (-Real.pi * Complex.I / (M : ℂ)) else x_tilde n := by
  rfl

@[simp]
theorem anchorDerotate_zero {N : ℕ} (M : ℕ) (x_tilde : ZMod N → ℂ) :
    anchorDerotate M x_tilde 0 = x_tilde 0 * Complex.exp (-Real.pi * Complex.I / (M : ℂ)) := by
  simp [anchorDerotate]

@[simp]
theorem anchorDerotate_of_ne_zero {N : ℕ} (M : ℕ) (x_tilde : ZMod N → ℂ) {n : ZMod N} (hn : n ≠ 0) :
    anchorDerotate M x_tilde n = x_tilde n :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- Anchor-point derotation is the exact left inverse of `anchorRotate`. -/
@[simp]
theorem anchorDerotate_anchorRotate {N : ℕ} (M : ℕ) (x : ZMod N → ℂ) :
    anchorDerotate M (anchorRotate M x) = x := by
  ext n; by_cases hn : n = 0
  · subst hn; rw [anchorDerotate_zero, anchorRotate_zero, mul_assoc, ← Complex.exp_add]
    rw [show Real.pi * Complex.I / (M : ℂ) + -Real.pi * Complex.I / (M : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  · rw [anchorDerotate_of_ne_zero M _ hn, anchorRotate_of_ne_zero M x hn]

/-- Anchor-point rotation is the exact right inverse of `anchorDerotate`. -/
@[simp]
theorem anchorRotate_anchorDerotate {N : ℕ} (M : ℕ) (x_tilde : ZMod N → ℂ) :
    anchorRotate M (anchorDerotate M x_tilde) = x_tilde := by
  ext n; by_cases hn : n = 0
  · subst hn; rw [anchorRotate_zero, anchorDerotate_zero, mul_assoc, ← Complex.exp_add]
    rw [show -Real.pi * Complex.I / (M : ℂ) + Real.pi * Complex.I / (M : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  · rw [anchorRotate_of_ne_zero M _ hn, anchorDerotate_of_ne_zero M x_tilde hn]

/-- Symbol-by-symbol nearest-neighbor `M`-PSK hard demodulation predicate (`CPSC-RIS.tex`,
eq. `(36)`): `s_hat(n) ∈ argmin_{s ∈ X} ‖x_hat(n) - s‖²` for every `n : ZMod N`. -/
def IsPSKHardDecision {N : ℕ} (M : ℕ) (x_hat s_hat : ZMod N → ℂ) : Prop :=
  IsPSKVector M s_hat ∧
    ∀ n : ZMod N, ∀ m : Fin M, ‖x_hat n - s_hat n‖ ^ 2 ≤ ‖x_hat n - pskSymbol M m‖ ^ 2

theorem isPSKHardDecision_def {N : ℕ} (M : ℕ) (x_hat s_hat : ZMod N → ℂ) :
    IsPSKHardDecision M x_hat s_hat =
      (IsPSKVector M s_hat ∧
        ∀ n : ZMod N, ∀ m : Fin M, ‖x_hat n - s_hat n‖ ^ 2 ≤ ‖x_hat n - pskSymbol M m‖ ^ 2) := by
  rfl

theorem IsPSKVector.isPSKHardDecision_self {N : ℕ} {M : ℕ} {x : ZMod N → ℂ}
    (hx : IsPSKVector M x) : IsPSKHardDecision M x x :=
  ⟨hx, fun n _ ↦ by rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _⟩

/-- Existence of a symbol-by-symbol nearest-neighbor `M`-PSK hard decision for any equalized
vector `x_hat` when `M ≥ 1` (`CPSC-RIS.tex`, ). -/
theorem exists_isPSKHardDecision {N M : ℕ} [NeZero M] (x_hat : ZMod N → ℂ) :
    ∃ s_hat : ZMod N → ℂ, IsPSKHardDecision M x_hat s_hat := by
  let _ : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  have hex : ∀ n : ZMod N, ∃ m₀ : Fin M,
      ∀ m : Fin M, ‖x_hat n - pskSymbol M m₀‖ ^ 2 ≤ ‖x_hat n - pskSymbol M m‖ ^ 2 := by
    intro n
    obtain ⟨m₀, _, hm₀⟩ := Finset.univ.exists_min_image
      (fun m : Fin M ↦ ‖x_hat n - pskSymbol M m‖ ^ 2) Finset.univ_nonempty
    exact ⟨m₀, fun m ↦ hm₀ m (Finset.mem_univ m)⟩
  choose m₀ hm₀ using hex
  refine ⟨fun n ↦ pskSymbol M (m₀ n), ?_, hm₀⟩
  rw [isPSKVector_def]; exact fun n ↦ ⟨m₀ n, rfl⟩

/-- Candidate permutation decision metric `T(k_i) = ‖y - S_tilde_{k_i} g_{eq,k_i}‖²` in the
low-complexity two-stage detector (`CPSC-RIS.tex`, eq. `(37)`). -/
noncomputable def imCandidateMetric {N : ℕ} [NeZero N] (y s_tilde g_eq_k : ZMod N → ℂ) : ℝ :=
  ∑ n : ZMod N, ‖y n - (Matrix.circulant s_tilde *ᵥ g_eq_k) n‖ ^ 2

theorem imCandidateMetric_def {N : ℕ} [NeZero N] (y s_tilde g_eq_k : ZMod N → ℂ) :
    imCandidateMetric y s_tilde g_eq_k =
      ∑ n : ZMod N, ‖y n - (Matrix.circulant s_tilde *ᵥ g_eq_k) n‖ ^ 2 := by
  rfl

theorem imCandidateMetric_eq_mlDetectorObj {N : ℕ} [NeZero N] (y s_tilde g_eq_k : ZMod N → ℂ) :
    imCandidateMetric y s_tilde g_eq_k = mlDetectorObj y s_tilde g_eq_k := by
  rw [imCandidateMetric_def, mlDetectorObj_def]

theorem imCandidateMetric_nonneg {N : ℕ} [NeZero N] (y s_tilde g_eq_k : ZMod N → ℂ) :
    0 ≤ imCandidateMetric y s_tilde g_eq_k := by
  rw [imCandidateMetric_eq_mlDetectorObj]; exact mlDetectorObj_nonneg y s_tilde g_eq_k

theorem imCandidateMetric_eq_zero_iff {N : ℕ} [NeZero N] (y s_tilde g_eq_k : ZMod N → ℂ) :
    imCandidateMetric y s_tilde g_eq_k = 0 ↔ y = Matrix.circulant s_tilde *ᵥ g_eq_k := by
  rw [imCandidateMetric_eq_mlDetectorObj]; exact mlDetectorObj_eq_zero_iff y s_tilde g_eq_k

/-- Existence of a minimizing candidate delay permutation `k_hat ∈ S` for the two-stage decision
metric `T(k_i)` over any nonempty candidate codebook `S` (`CPSC-RIS.tex`, lines 359–362). -/
theorem exists_min_imCandidateMetric {N R Δ M : ℕ} [NeZero N] {L_tap : Fin (R + 1) → ℕ}
    (y : ZMod N → ℂ) (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (s_fn : Equiv.Perm (Fin R) → ZMod N → ℂ)
    {S : Finset (Equiv.Perm (Fin R))} (hS : S.Nonempty) :
    ∃ k_hat ∈ S, ∀ k' ∈ S,
      imCandidateMetric y (anchorRotate M (s_fn k_hat)) (imEquivCIR N R Δ g k_hat) ≤
        imCandidateMetric y (anchorRotate M (s_fn k')) (imEquivCIR N R Δ g k') :=
  Finset.exists_min_image S
    (fun k' ↦ imCandidateMetric y (anchorRotate M (s_fn k')) (imEquivCIR N R Δ g k')) hS

private theorem circulant_mulVec_comm {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) :
    Matrix.circulant a *ᵥ b = Matrix.circulant b *ᵥ a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  have hcomp := Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ a (i - t) * b t)
  simp only [Equiv.subLeft_apply, sub_sub_cancel] at hcomp
  exact hcomp.symm.trans (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- In the noiseless regime (`w = 0`), evaluating the ZF branch of the low-complexity two-stage
detector at the true permutation `k` recovers `x` exactly after `anchorDerotate` and achieves
minimum metric `T(k) = 0`. -/
theorem lowComplexity_zf_noiseless_recovery {N R Δ M : ℕ} [NeZero N]
    {L_tap : Fin (R + 1) → ℕ} (g : (r : Fin (R + 1)) → Fin (L_tap r) → ℂ)
    (k : Equiv.Perm (Fin R)) (x : ZMod N → ℂ) (N_0 : ℝ)
    (hfreq : ∀ f : ZMod N, 𝓕 (imEquivCIR N R Δ g k) f ≠ 0) :
    let y := Matrix.circulant (anchorRotate M x) *ᵥ imEquivCIR N R Δ g k
    anchorDerotate M (freqDomainEqualizer (imEquivCIR N R Δ g k) N_0 0 y) = x ∧
      imCandidateMetric y (anchorRotate M x) (imEquivCIR N R Δ g k) = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [circulant_mulVec_comm, zf_equalizer_exact_noiseless _ _ N_0 hfreq,
      anchorDerotate_anchorRotate]
  · rw [imCandidateMetric_eq_mlDetectorObj]; exact mlDetectorObj_noiseless_exact _ _

/-! ### Conditional PEP under Perfect CSI and BER Union Bound (eqs. `(38)`–`(39)`) -/

private theorem norm_sq_sub_norm_sq_add (w d : ℂ) :
    ‖w‖ ^ 2 - ‖d + w‖ ^ 2 = -‖d‖ ^ 2 - 2 * (star w * d).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [Complex.star_def]
  have hre : (d * (starRingEnd ℂ) w).re = ((starRingEnd ℂ) w * d).re := by rw [mul_comm]
  linarith

private lemma re_dotProduct_star_symm {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∑ i : ι, (star (a i) * b i).re) = (star b ⬝ᵥ a).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : star (star (b i) * a i) = star (a i) * b i := by rw [star_mul, star_star, mul_comm]
  calc (star (a i) * b i).re = (star (star (b i) * a i)).re := by rw [hstar]
    _ = (star (b i) * a i).re := Complex.conj_re _

private lemma star_dotProduct_smul_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (q : ι → ℂ) :
    (star q ⬝ᵥ ((c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re = c * ∑ i : ι, ‖q i‖ ^ 2 := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : star q ⬝ᵥ q = ((∑ i : ι, ‖q i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hdot, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma gaussianReal_Ioi_zero_eq_gaussianQ (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Ioi 0) = gaussianQ (-m / Real.sqrt (v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv 0, gaussianQ_eq_cdf_neg]
  congr 1; ring

private lemma hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} {μ : Measure α} (hX : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) : P.real (X ⁻¹' s) = μ.real s := by
  rw [Measure.real_def, Measure.real_def, ← hX.map_eq,
    Measure.map_apply_of_aemeasurable hX.aemeasurable hs]

private theorem iIndepFun_hasLaw_sum_const_mul_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (a : ι → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, a i * X i ω)
      (gaussianReal (∑ i, a i * m i) (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)) P := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ a i * X i ω
  have hY_ind : iIndepFun Y P := hindep.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop
  have hY_law : ∀ i, HasLaw (Y i)
      (gaussianReal (a i * m i) (NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)) P :=
    fun i ↦ gaussianReal_const_mul (hX i) (a i)
  have key : ∀ s : Finset ι,
      HasLaw (∑ i ∈ s, Y i)
        (gaussianReal (∑ i ∈ s, a i * m i)
          (∑ i ∈ s, NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)) P := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
        have hind : IndepFun (∑ j ∈ s, Y j) (Y i) P :=
          hY_ind.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hY_law j).aemeasurable) hi
        have hadd := hind.symm.hasLaw_add (hY_law i) ih
        rw [gaussianReal_conv_gaussianReal] at hadd
        simpa only [Finset.sum_insert hi] using hadd
  have hfun : (fun ω ↦ ∑ i, a i * X i ω) = ∑ i ∈ Finset.univ, Y i := by
    funext ω; rw [Finset.sum_apply]
  rw [hfun]; exact key Finset.univ

/-- Deterministic ML metric difference identity for CPSC-RIS-IM under perfect CSI
(`CPSC-RIS.tex`, eqs. `(21)` and `(38)`). -/
theorem imPairwiseMetricDiff_iff {N R Δ M : ℕ} [NeZero N] (x x_hat w g_eq : ZMod N → ℂ)
    (k k_hat : Equiv.Perm (Fin R)) :
    let d := (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
        Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq
    let y := Matrix.circulant (anchorRotate M x) *ᵥ (delayPermMatrix N R Δ k *ᵥ g_eq) + w
    mlDetectorObj y (anchorRotate M x) (delayPermMatrix N R Δ k *ᵥ g_eq) >
      mlDetectorObj y (anchorRotate M x_hat) (delayPermMatrix N R Δ k_hat *ᵥ g_eq) ↔
      (∑ n : ZMod N, ‖d n‖ ^ 2) < -2 * ∑ n : ZMod N, (star (w n) * d n).re := by
  dsimp only
  set s_true := Matrix.circulant (anchorRotate M x) *ᵥ (delayPermMatrix N R Δ k *ᵥ g_eq)
  set s_hat := Matrix.circulant (anchorRotate M x_hat) *ᵥ (delayPermMatrix N R Δ k_hat *ᵥ g_eq)
  have hd : (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
      Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq =
      s_true - s_hat := by rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hd, mlDetectorObj_def, mlDetectorObj_def]
  change ∑ n : ZMod N, ‖(s_true + w) n - s_true n‖ ^ 2 >
      ∑ n : ZMod N, ‖(s_true + w) n - s_hat n‖ ^ 2 ↔
    (∑ n : ZMod N, ‖(s_true - s_hat) n‖ ^ 2) <
      -2 * ∑ n : ZMod N, (star (w n) * (s_true - s_hat) n).re
  have h1 : ∀ n : ZMod N, (s_true + w) n - s_true n = w n := fun n ↦ by
    rw [Pi.add_apply, add_sub_cancel_left]
  have h2 : ∀ n : ZMod N, (s_true + w) n - s_hat n = (s_true - s_hat) n + w n := fun n ↦ by
    rw [Pi.add_apply, Pi.sub_apply]; ring
  simp_rw [h1, h2]
  have hsum : (∑ n : ZMod N, ‖w n‖ ^ 2) - (∑ n : ZMod N, ‖(s_true - s_hat) n + w n‖ ^ 2) =
      -(∑ n : ZMod N, ‖(s_true - s_hat) n‖ ^ 2) -
        2 * ∑ n : ZMod N, (star (w n) * (s_true - s_hat) n).re := by
    rw [← Finset.sum_sub_distrib]; simp_rw [norm_sq_sub_norm_sq_add]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  exact ⟨fun hgt ↦ by linarith, fun hlt ↦ by linarith⟩

/-- **Conditional Pairwise Error Probability of CPSC-RIS-IM under Perfect CSI (Proper Complex
Gaussian Noise)** (`CPSC-RIS.tex`, eq. `(38)` / ):
for circularly symmetric complex AWGN `w ~ CN(0, N_0 I)` (`0 < N_0`) and nonzero codeword
difference `d = (X_tilde P_k - X_hat_tilde P_{k_hat}) g_eq ≠ 0`, the conditional PEP equals
`Q(√(‖d‖² / (2 N_0)))`. -/
theorem im_conditional_pep_perfect_csi_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N R Δ M : ℕ} [NeZero N]
    {N_0 : ℝ} (hN0 : 0 < N_0) (w : Ω → ZMod N → ℂ)
    (hw : HasLaw w (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P)
    (x x_hat g_eq : ZMod N → ℂ) (k k_hat : Equiv.Perm (Fin R))
    (hd : (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
      Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq ≠ 0) :
    let d := (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
        Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq
    P.real {ω |
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x) (delayPermMatrix N R Δ k *ᵥ g_eq) >
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x_hat) (delayPermMatrix N R Δ k_hat *ᵥ g_eq)} =
      gaussianQ (Real.sqrt ((∑ n : ZMod N, ‖d n‖ ^ 2) / (2 * N_0))) := by
  dsimp only
  set d := (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
      Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq
  set D : ℝ := ∑ n : ZMod N, ‖d n‖ ^ 2
  have hD_pos : 0 < D := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (fun n _ ↦ sq_nonneg (‖d n‖)) (Finset.mem_univ i₀))
  let v₀ : ℝ≥0 := ⟨N_0 * D / 2, by positivity⟩
  let Z : Ω → ℝ := fun ω ↦ (star d ⬝ᵥ w ω).re
  have hZ_law : HasLaw Z (gaussianReal 0 v₀) P := by
    open ComplexOrder in
    have hpsd : ((N_0 : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hN0.le)
    have h := hw.re_dotProduct_properComplexGaussianMeasure hpsd d
    have hm : (star d ⬝ᵥ (0 : ZMod N → ℂ)).re = 0 := by simp
    have hvar : ((star d ⬝ᵥ ((N_0 : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)) *ᵥ d).re / 2).toNNReal =
        v₀ := by
      ext; rw [star_dotProduct_smul_one_mulVec, Real.coe_toNNReal _ (by positivity)]; rfl
    rwa [hm, hvar] at h
  let varV : ℝ≥0 := ⟨(-2 : ℝ) ^ 2, sq_nonneg _⟩ * v₀
  let V : Ω → ℝ := fun ω ↦ -D + (-2) * Z ω
  have hV_law : HasLaw V (gaussianReal (-D) varV) P := by
    have hm_aff : Measurable fun z : ℝ ↦ -D + (-2) * z :=
      measurable_const.add (measurable_const.mul measurable_id)
    have hmap : HasLaw (fun ω ↦ -D + (-2) * Z ω)
        ((gaussianReal 0 v₀).map (fun z : ℝ ↦ -D + (-2) * z)) P :=
      (ProbabilityTheory.hasLaw_map hm_aff.aemeasurable).fun_comp hZ_law
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero] at hmap
    exact hmap
  have hset : {ω |
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x) (delayPermMatrix N R Δ k *ᵥ g_eq) >
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x_hat) (delayPermMatrix N R Δ k_hat *ᵥ g_eq)} =
      V ⁻¹' Set.Ioi 0 := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    refine (imPairwiseMetricDiff_iff x x_hat (w ω) g_eq k k_hat).trans ?_
    have hre : (∑ n : ZMod N, (star (w ω n) * d n).re) = Z ω := re_dotProduct_star_symm (w ω) d
    change D < -2 * ∑ n : ZMod N, (star (w ω n) * d n).re ↔ 0 < -D + (-2) * Z ω
    rw [hre]; constructor <;> intro h <;> linarith
  have hvarV_val : (varV : ℝ) = 2 * N_0 * D := by change ((-2 : ℝ) ^ 2) * (N_0 * D / 2) = _; ring
  have hvarV_ne : varV ≠ 0 := by
    intro h0; have hval0 : (varV : ℝ) = 0 := congr_arg NNReal.toReal h0
    linarith [show 0 < 2 * N_0 * D by positivity]
  rw [hset, hasLaw_measureReal_preimage hV_law measurableSet_Ioi,
    gaussianReal_Ioi_zero_eq_gaussianQ (-D) hvarV_ne]
  congr 1
  rw [neg_neg, hvarV_val, ← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hD_pos.ne', hN0.ne']

/-- **Conditional Pairwise Error Probability of CPSC-RIS-IM under Perfect CSI**
(`CPSC-RIS.tex`, eq. `(38)` / `CPEP_IM`):
for circularly symmetric complex AWGN `w(n) ~ CN(0, N_0)` (`N_0 > 0`) with independent
`N(0, N_0 / 2)` real and imaginary parts, the pairwise error probability conditioned on `g_eq` is
`Q(√(‖(X_tilde P_k - X_hat_tilde P_{k_hat}) g_eq‖² / (2 N_0)))`. -/
theorem im_conditional_pep_perfect_csi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N R Δ M : ℕ} [NeZero N]
    {N_0 : ℝ} (hN0 : 0 < N_0) (w : Ω → ZMod N → ℂ)
    (hindep : iIndepFun
      (fun p : ZMod N × Bool ↦ fun ω ↦ if p.2 then (w ω p.1).im else (w ω p.1).re) P)
    (hlaw : ∀ p : ZMod N × Bool,
      HasLaw (fun ω ↦ if p.2 then (w ω p.1).im else (w ω p.1).re)
        (gaussianReal 0 (NNReal.mk (N_0 / 2) (by positivity))) P)
    (x x_hat g_eq : ZMod N → ℂ) (k k_hat : Equiv.Perm (Fin R))
    (hd_pos : 0 < ∑ n : ZMod N,
      ‖((Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
        Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq) n‖ ^ 2) :
    let d := (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
        Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq
    P.real {ω |
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x) (delayPermMatrix N R Δ k *ᵥ g_eq) >
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x_hat) (delayPermMatrix N R Δ k_hat *ᵥ g_eq)} =
      gaussianQ (Real.sqrt ((∑ n : ZMod N, ‖d n‖ ^ 2) / (2 * N_0))) := by
  dsimp only
  set d := (Matrix.circulant (anchorRotate M x) * delayPermMatrix N R Δ k -
      Matrix.circulant (anchorRotate M x_hat) * delayPermMatrix N R Δ k_hat) *ᵥ g_eq
  set D : ℝ := ∑ n : ZMod N, ‖d n‖ ^ 2
  let a : ZMod N × Bool → ℝ := fun p ↦ if p.2 then -2 * (d p.1).im else -2 * (d p.1).re
  let V : Ω → ℝ := fun ω ↦ ∑ p : ZMod N × Bool, a p * (if p.2 then (w ω p.1).im else (w ω p.1).re)
  have hV_eq : ∀ ω : Ω, V ω = -2 * ∑ n : ZMod N, (star (w ω n) * d n).re := by
    intro ω; dsimp [V, a]; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hvar : (∑ p : ZMod N × Bool,
      NNReal.mk (a p ^ 2) (sq_nonneg _) * NNReal.mk (N_0 / 2) (by positivity)) =
      NNReal.mk (2 * N_0 * D) (by positivity) := by
    ext; push_cast; dsimp [a, D]; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hV_law : HasLaw V (gaussianReal 0 (NNReal.mk (2 * N_0 * D) (by positivity))) P := by
    have hsum := iIndepFun_hasLaw_sum_const_mul_gaussianReal hindep a hlaw
    rwa [show (∑ i : ZMod N × Bool, a i * 0) = 0 by simp, hvar] at hsum
  set σ : ℝ := Real.sqrt (2 * N_0 * D)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * N_0 * D := Real.sq_sqrt (by positivity)
  have hZ_law : HasLaw (fun ω ↦ V ω / σ) (gaussianReal 0 1) P := by
    have hdiv := gaussianReal_div_const hV_law σ
    have hvar1 : NNReal.mk (2 * N_0 * D) (by positivity) / NNReal.mk (σ ^ 2) (sq_nonneg _) = 1 := by
      ext; push_cast; rw [hσ_sq, div_self (by positivity)]
    rwa [zero_div σ, hvar1] at hdiv
  have hset : {ω |
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x) (delayPermMatrix N R Δ k *ᵥ g_eq) >
      mlDetectorObj (Matrix.circulant (anchorRotate M x) *ᵥ
          (delayPermMatrix N R Δ k *ᵥ g_eq) + w ω)
        (anchorRotate M x_hat) (delayPermMatrix N R Δ k_hat *ᵥ g_eq)} =
      (fun ω ↦ V ω / σ) ⁻¹' Set.Ioi (D / σ) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ioi]
    refine (imPairwiseMetricDiff_iff x x_hat (w ω) g_eq k k_hat).trans ?_
    change D < -2 * ∑ n : ZMod N, (star (w ω n) * d n).re ↔ D / σ < V ω / σ
    rw [← hV_eq ω, lt_div_iff₀ hσ_pos, div_mul_cancel₀ _ hσ_pos.ne']
  have harg : D / σ = Real.sqrt (D / (2 * N_0)) := by
    have hsq : (D / σ) ^ 2 = D / (2 * N_0) := by
      rw [div_pow, hσ_sq]; field_simp [hN0.ne', hd_pos.ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [hset, ← harg, hasLaw_measureReal_preimage hZ_law measurableSet_Ioi,
    gaussianQ_eq_measureReal_Ioi]

/-- Upper bound on the average bit error rate (BER) of CPSC-RIS-IM via the union bound over all
`2^b` transmitted and detected codeword pairs (`CPSC-RIS.tex`, eq. `(39)`). -/
noncomputable def imBerUnionBound {α : Type*} [Fintype α] (b : ℕ)
    (pep : α → α → ℝ) (bitErrors : α → α → ℕ) : ℝ :=
  ((b : ℝ) * (2 : ℝ) ^ b)⁻¹ *
    ∑ c : α, ∑ c_hat : α, pep c c_hat * (bitErrors c c_hat : ℝ)

theorem imBerUnionBound_def {α : Type*} [Fintype α] (b : ℕ)
    (pep : α → α → ℝ) (bitErrors : α → α → ℕ) :
    imBerUnionBound b pep bitErrors =
      ((b : ℝ) * (2 : ℝ) ^ b)⁻¹ *
        ∑ c : α, ∑ c_hat : α, pep c c_hat * (bitErrors c c_hat : ℝ) := by
  rfl

theorem imBerUnionBound_nonneg {α : Type*} [Fintype α] (b : ℕ)
    {pep : α → α → ℝ} (hpep : ∀ c c_hat, 0 ≤ pep c c_hat) (bitErrors : α → α → ℕ) :
    0 ≤ imBerUnionBound b pep bitErrors := by
  rw [imBerUnionBound_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun c_hat _ ↦
      mul_nonneg (hpep c c_hat) (Nat.cast_nonneg _))

theorem imBerUnionBound_mono {α : Type*} [Fintype α] (b : ℕ)
    (pep₁ pep₂ : α → α → ℝ) (bitErrors : α → α → ℕ)
    (hzero : ∀ c : α, bitErrors c c = 0)
    (hpep : ∀ c c_hat : α, c ≠ c_hat → pep₁ c c_hat ≤ pep₂ c c_hat) :
    imBerUnionBound b pep₁ bitErrors ≤ imBerUnionBound b pep₂ bitErrors := by
  rw [imBerUnionBound_def, imBerUnionBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun c_hat _ ↦ ?_
  by_cases hcc : c = c_hat
  · subst hcc; simp [hzero c]
  · exact mul_le_mul_of_nonneg_right (hpep c c_hat hcc) (Nat.cast_nonneg _)

/-- **BER Union Bound for CPSC-RIS-IM** (`CPSC-RIS.tex`, eq. `(39)`):
when `bitErrors c c = 0` and each off-diagonal error probability `P.real {ω | detected c ω = c_hat}`
is bounded by the unconditional PEP `pep c c_hat`, the average BER across all `2^b` codewords is
upper bounded by `imBerUnionBound b pep bitErrors`. -/
theorem average_ber_le_imBerUnionBound {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (b : ℕ)
    (detected : α → Ω → α) (hmeas : ∀ c, Measurable (detected c))
    (pep : α → α → ℝ) (bitErrors : α → α → ℕ)
    (hdiag : ∀ c, bitErrors c c = 0)
    (hpep : ∀ c c_hat, c ≠ c_hat → P.real {ω | detected c ω = c_hat} ≤ pep c c_hat) :
    ((b : ℝ) * (2 : ℝ) ^ b)⁻¹ * ∑ c : α, ∫ ω, (bitErrors c (detected c ω) : ℝ) ∂P ≤
      imBerUnionBound b pep bitErrors := by
  classical
  rw [imBerUnionBound_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (by positivity)
  have hpoint : ∀ ω : Ω, (bitErrors c (detected c ω) : ℝ) =
      ∑ c_hat : α, (bitErrors c c_hat : ℝ) *
        ({ω' | detected c ω' = c_hat}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    intro ω; rw [Finset.sum_eq_single (detected c ω)]
    · simp
    · intro c_hat _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum_int : ∀ s : Finset α,
      Integrable (fun ω ↦ ∑ c_hat ∈ s, (bitErrors c c_hat : ℝ) *
        ({ω' | detected c ω' = c_hat}.indicator (fun _ ↦ (1 : ℝ)) ω)) P ∧
      (∫ ω, (∑ c_hat ∈ s, (bitErrors c c_hat : ℝ) *
        ({ω' | detected c ω' = c_hat}.indicator (fun _ ↦ (1 : ℝ)) ω)) ∂P) =
      ∑ c_hat ∈ s, P.real {ω | detected c ω = c_hat} * (bitErrors c c_hat : ℝ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hia : Integrable (fun ω ↦ (bitErrors c a : ℝ) *
            ({ω' | detected c ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
          ((integrable_const (1 : ℝ)).indicator ((hmeas c) (measurableSet_singleton a))).const_mul _
        refine ⟨by simp_rw [Finset.sum_insert ha]; exact hia.add ih.1, ?_⟩
        simp_rw [Finset.sum_insert ha]; rw [integral_add hia ih.1, ih.2]; congr 1
        have hs : MeasurableSet {ω | detected c ω = a} := (hmeas c) (measurableSet_singleton a)
        rw [integral_const_mul, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
          mul_comm]
  rw [show (∫ ω, (bitErrors c (detected c ω) : ℝ) ∂P) =
      ∑ c_hat : α, P.real {ω | detected c ω = c_hat} * (bitErrors c c_hat : ℝ) from by
    simp_rw [hpoint]; exact (hsum_int Finset.univ).2]
  refine Finset.sum_le_sum fun c_hat _ ↦ ?_
  rcases eq_or_ne c c_hat with rfl | hne
  · simp [hdiag]
  · exact mul_le_mul_of_nonneg_right (hpep c c_hat hne) (Nat.cast_nonneg _)

/-! ### Active-RIS Multi-Ring Constellation and Spectral Efficiency (Remark 2) -/

/-- Multi-ring `M`-PSK constellation point modulus (`CPSC-RIS.tex`, Remark 2): scaling an `M`-PSK
symbol by a nonnegative reflection-amplifier amplitude `a` produces modulus `a`. -/
theorem activeRisMultiRing_norm {a : ℝ} (ha : 0 ≤ a) (M m : ℕ) :
    ‖(a : ℂ) * pskSymbol M m‖ = a := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, norm_pskSymbol, mul_one]

/-- Spectral efficiency of active-RIS CPSC-RIS-IM with `t` discrete amplitude levels per
reflecting group (`CPSC-RIS.tex`, Remark 2):
`F_{active} = (N * log₂(M) + ⌊log₂(R!)⌋ + R * log₂(t)) / (N + L)`. -/
noncomputable def activeRisSpectralEfficiency (N M L R t : ℕ) : ℝ :=
  ((N : ℝ) * Real.logb 2 (M : ℝ) + (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ) +
      (R : ℝ) * Real.logb 2 (t : ℝ)) /
    ((N : ℝ) + (L : ℝ))

theorem activeRisSpectralEfficiency_def (N M L R t : ℕ) :
    activeRisSpectralEfficiency N M L R t =
      ((N : ℝ) * Real.logb 2 (M : ℝ) + (⌊Real.logb 2 (Nat.factorial R : ℝ)⌋ : ℝ) +
          (R : ℝ) * Real.logb 2 (t : ℝ)) /
        ((N : ℝ) + (L : ℝ)) := by
  rfl

/-- Active-RIS amplitude modulation improves or preserves spectral efficiency relative to
unit-amplitude CPSC-RIS-IM whenever `1 ≤ t` (`CPSC-RIS.tex`, Remark 2). -/
theorem activeRisSpectralEfficiency_ge_spectralEfficiencyIM {N M L R t : ℕ} (ht : 1 ≤ t) :
    spectralEfficiencyIM N M L R ≤ activeRisSpectralEfficiency N M L R t := by
  rw [spectralEfficiencyIM_def, activeRisSpectralEfficiency_def]
  have hlog : 0 ≤ Real.logb 2 (t : ℝ) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr ht)
  have hterm : 0 ≤ (R : ℝ) * Real.logb 2 (t : ℝ) := mul_nonneg (Nat.cast_nonneg R) hlog
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hterm) (by positivity)

end Papers.arxiv_2201_02053

end
