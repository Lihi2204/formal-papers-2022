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

public import Papers.arxiv_2203_04547.MultiobjectiveOptimization
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Unsupervised Deep Learning Loss Equivalence and Dual-Softmax Output Layer

Formalization of `JUAM.tex` Section VI (Eqs. (33)--(37) and Fig. 10 `dl-eps-converted-to.pdf`):

* Per-sample and expected unsupervised DL losses (`dlSampleLoss`, `dlRateSumSampleLoss`,
  `dlOriginalLoss`, `dlFactorizedLoss`, `dlTransformedLoss`) matching Eqs. (33)--(35).
* Exact factorization `dlSampleLoss_eq_mul_dlRateSumSampleLoss` (`M + U ≤ T*`) and minimizer
  equivalence `isMinOn_dlOriginalLoss_iff` whenever `M + U < T*`, with boundary collapse at
  `T* = M + U`.
* Affine + dual-Softmax DNN output layer (`DlIdx`, `UlIdx`, `OutIdx`, `dnnLinearPreAct`,
  `dnnOutputAlloc`, Eqs. (36)--(37) and Fig. 10), exact uplink/downlink total power sums,
  positivity/`C4`, `C5`, sufficient conditions for `C2` and `C3`, sharpness counterexamples
  when total budgets exceed per-group or per-user caps, and joint `StandingHypotheses` wiring.

## Source correspondence

* `JUAM.tex` Section VI (lines 1014--1138) and Fig. 10 (`dl-eps-converted-to.pdf`).

## Formalization Notes and notation notes

* `JUAM.tex:1031, 1043, 1058` write `k` inside `\sum_{u=1}^U` for the unicast SE/SINR summation
  dummy variable `u`; `dlSampleLoss` and `dlRateSumSampleLoss` sum over `u : Fin U`.
* Fig. 10 (`dl-eps-converted-to.pdf`) mislabels the last downlink logit node as `t_{U+1}` instead
  of `t_{U+M}`; `JUAM.tex:1091-1115` clarifies the split `1..M+U` and `M+U+1..K`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. Unsupervised Deep Learning Losses (Eqs. (33)--(35)) -/

private lemma mul_ciInf_of_nonneg {ι : Type*} [Finite ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) :
    c * (⨅ i, f i) = ⨅ i, c * f i := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hbd : BddBelow (Set.range f) := Set.Finite.bddBelow (Set.finite_range f)
  have hbd' : BddBelow (Set.range (fun i ↦ c * f i)) := Set.Finite.bddBelow (Set.finite_range _)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i ↦ mul_le_mul_of_nonneg_left (ciInf_le hbd i) hc
  · have hle : (⨅ i, c * f i) / c ≤ ⨅ i, f i :=
      le_ciInf fun i ↦ (div_le_iff₀ hcp).mpr (by rw [mul_comm]; exact ciInf_le hbd' i)
    have hmul := mul_le_mul_of_nonneg_left hle hc
    rwa [mul_div_cancel₀ _ hc0] at hmul

/-- Per-realization unsupervised DL loss `loss_ase + loss_mmf` (`JUAM.tex` Eq. (33)). -/
@[expose] noncomputable def dlSampleLoss (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) : ℝ :=
  -aseObjective scheme (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a -
    mmfObjective scheme (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a

lemma dlSampleLoss_def (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) :
    dlSampleLoss scheme (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a =
      -(∑ u : Fin U, unicastSE scheme (N := N) (L := L) T beta eta
          a.pUl a.pDl a.qUl a.qDl sigmaUlSq sigmaDlSq (Phi a.tau) u) / (U : ℝ) -
        ⨅ p : (m : Fin M) × Fin (K m),
          multicastSE scheme (N := N) (L := L) T beta eta
            a.pUl a.pDl a.qUl a.qDl sigmaUlSq sigmaDlSq (Phi a.tau) p.1 p.2 := by
  simp only [dlSampleLoss, aseObjective_def, mmfObjective_def]; ring

/-- Per-realization achievable-rate loss after removing the `(1 - (M + U) / T*)` pre-log factor
(`JUAM.tex` Eq. (35)). -/
@[expose] noncomputable def dlRateSumSampleLoss (scheme : PrecodingScheme) {N L U M : ℕ}
    (tau : ℕ) {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (a : ResourceAllocation U M K) : ℝ :=
  -(∑ u : Fin U, Real.logb 2 (1 + unicastSINR scheme (N := N) (L := L) (K := K) (tau := tau)
      beta eta a.pUl a.pDl a.qUl a.qDl sigmaUlSq sigmaDlSq Phi u)) / (U : ℝ) -
    ⨅ p : (m : Fin M) × Fin (K m),
      Real.logb 2 (1 + multicastSINR scheme (N := N) (L := L) (K := K) (tau := tau)
        beta eta a.pUl a.pDl a.qUl a.qDl sigmaUlSq sigmaDlSq Phi p.1 p.2)

/-- Exact pointwise factorization from Eq. (33) to the integrand of Eq. (34) when `a.tau = M + U`
and `M + U ≤ T*`. -/
theorem dlSampleLoss_eq_mul_dlRateSumSampleLoss (scheme : PrecodingScheme) {N L U M TStar : ℕ}
    {K : Fin M → ℕ} (hM : 0 < M) (hK : ∀ m, 0 < K m) (hT : M + U ≤ TStar)
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    {a : ResourceAllocation U M K} (ha_tau : a.tau = M + U) :
    dlSampleLoss scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi a =
      (1 - ((M + U : ℕ) : ℝ) / (TStar : ℝ)) *
        dlRateSumSampleLoss scheme (N := N) (L := L) (M + U) beta eta sigmaUlSq sigmaDlSq
          (Phi (M + U)) a := by
  have hTpos : 0 < TStar := lt_of_lt_of_le hM (le_trans (Nat.le_add_right M U) hT)
  let : Nonempty ((m : Fin M) × Fin (K m)) := ⟨⟨⟨0, hM⟩, ⟨0, hK ⟨0, hM⟩⟩⟩⟩
  have hc_nn : 0 ≤ 1 - ((M + U : ℕ) : ℝ) / (TStar : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hTpos)]
    exact Nat.cast_le.mpr hT
  rw [dlSampleLoss_def, ha_tau, dlRateSumSampleLoss]
  simp only [unicastSE_def, multicastSE_def, spectralEfficiency_def, ← Finset.mul_sum,
    ← mul_ciInf_of_nonneg hc_nn]
  ring

/-- Expected unsupervised DL SE loss `loss` (`JUAM.tex` Eq. (33)). -/
@[expose] noncomputable def dlOriginalLoss {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (scheme : PrecodingScheme) {N L U M : ℕ} (TStar : ℕ) {K : Fin M → ℕ}
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (policy : Ω → ResourceAllocation U M K) : ℝ :=
  ∫ ω, dlSampleLoss scheme (N := N) (L := L) TStar (beta ω) (eta ω) sigmaUlSq sigmaDlSq
    Phi (policy ω) ∂ν

/-- Expected factorized SE loss (`JUAM.tex` Eq. (34)). -/
@[expose] noncomputable def dlFactorizedLoss {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (scheme : PrecodingScheme) {N L U M : ℕ} (TStar : ℕ) {K : Fin M → ℕ}
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin (M + U)) (Fin (U + M)) ℂ)
    (policy : Ω → ResourceAllocation U M K) : ℝ :=
  ∫ ω, (1 - ((M + U : ℕ) : ℝ) / (TStar : ℝ)) *
    dlRateSumSampleLoss scheme (N := N) (L := L) (M + U) (beta ω) (eta ω) sigmaUlSq sigmaDlSq
      Phi (policy ω) ∂ν

/-- Expected transformed rate-sum DL loss `loss'` (`JUAM.tex` Eq. (35)). -/
@[expose] noncomputable def dlTransformedLoss {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (scheme : PrecodingScheme) {N L U M : ℕ} {K : Fin M → ℕ}
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin (M + U)) (Fin (U + M)) ℂ)
    (policy : Ω → ResourceAllocation U M K) : ℝ :=
  ∫ ω, dlRateSumSampleLoss scheme (N := N) (L := L) (M + U) (beta ω) (eta ω) sigmaUlSq sigmaDlSq
    Phi (policy ω) ∂ν

/-- Exact equality of expected losses Eq. (33) and Eq. (34) for `τ = M + U ≤ T*`. -/
theorem dlOriginalLoss_eq_dlFactorizedLoss {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (scheme : PrecodingScheme) {N L U M TStar : ℕ} {K : Fin M → ℕ}
    (hM : 0 < M) (hK : ∀ m, 0 < K m) (hT : M + U ≤ TStar)
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    {policy : Ω → ResourceAllocation U M K} (hpolicy : ∀ ω, (policy ω).tau = M + U) :
    dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi policy =
      dlFactorizedLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq
        (Phi (M + U)) policy := by
  simp only [dlOriginalLoss, dlFactorizedLoss]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact dlSampleLoss_eq_mul_dlRateSumSampleLoss scheme hM hK hT (beta ω) (eta ω)
    sigmaUlSq sigmaDlSq Phi (hpolicy ω)

/-- Pulling the deterministic pre-log factor out of `dlFactorizedLoss`. -/
theorem dlFactorizedLoss_eq_mul_dlTransformedLoss {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (scheme : PrecodingScheme) {N L U M : ℕ} (TStar : ℕ) {K : Fin M → ℕ}
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin (M + U)) (Fin (U + M)) ℂ)
    (policy : Ω → ResourceAllocation U M K) :
    dlFactorizedLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi policy =
      (1 - ((M + U : ℕ) : ℝ) / (TStar : ℝ)) *
        dlTransformedLoss ν scheme (N := N) (L := L) beta eta sigmaUlSq sigmaDlSq Phi policy :=
  integral_const_mul _ _

/-- Equivalence of global minimizers between `dlOriginalLoss` (Eq. (33)/(34)) and
`dlTransformedLoss` (Eq. (35)) whenever `M + U < T*`. -/
theorem isMinOn_dlOriginalLoss_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (scheme : PrecodingScheme) {N L U M TStar : ℕ} {K : Fin M → ℕ}
    (hM : 0 < M) (hK : ∀ m, 0 < K m) (hT : M + U < TStar)
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (S : Set (Ω → ResourceAllocation U M K))
    (hS : ∀ π ∈ S, ∀ ω, (π ω).tau = M + U)
    {πStar : Ω → ResourceAllocation U M K} (hπ : πStar ∈ S) :
    IsMinOn (dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi)
        S πStar ↔
      IsMinOn (dlTransformedLoss ν scheme (N := N) (L := L) beta eta sigmaUlSq sigmaDlSq
        (Phi (M + U))) S πStar := by
  have hTpos : (0 : ℝ) < (TStar : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hT)
  have hc_pos : 0 < 1 - ((M + U : ℕ) : ℝ) / (TStar : ℝ) := by
    rw [sub_pos, div_lt_one hTpos]
    exact Nat.cast_lt.mpr hT
  have heq : ∀ π ∈ S,
      dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi π =
        (1 - ((M + U : ℕ) : ℝ) / (TStar : ℝ)) *
          dlTransformedLoss ν scheme (N := N) (L := L) beta eta sigmaUlSq sigmaDlSq
            (Phi (M + U)) π := fun π hπS ↦
    (dlOriginalLoss_eq_dlFactorizedLoss ν scheme hM hK hT.le beta eta sigmaUlSq sigmaDlSq Phi
      (hS π hπS)).trans (dlFactorizedLoss_eq_mul_dlTransformedLoss ν scheme TStar beta eta
        sigmaUlSq sigmaDlSq (Phi (M + U)) π)
  constructor
  · intro hmin π hπS
    have hle : dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq
        Phi πStar ≤
        dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi π :=
      hmin hπS
    rw [heq πStar hπ, heq π hπS] at hle
    exact le_of_mul_le_mul_left hle hc_pos
  · intro hmin π hπS
    have hle : dlTransformedLoss ν scheme (N := N) (L := L) beta eta sigmaUlSq sigmaDlSq
        (Phi (M + U)) πStar ≤
        dlTransformedLoss ν scheme (N := N) (L := L) beta eta sigmaUlSq sigmaDlSq
          (Phi (M + U)) π :=
      hmin hπS
    change dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq
        Phi πStar ≤
      dlOriginalLoss ν scheme (N := N) (L := L) TStar beta eta sigmaUlSq sigmaDlSq Phi π
    rw [heq πStar hπ, heq π hπS]
    exact mul_le_mul_of_nonneg_left hle hc_pos.le

/-- Sharpness of `M + U < T*`: when `T* = M + U`, `dlOriginalLoss` collapses identically to `0`. -/
theorem dlOriginalLoss_eq_zero_of_eq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (scheme : PrecodingScheme) {N L U M : ℕ} {K : Fin M → ℕ}
    (hM : 0 < M) (hK : ∀ m, 0 < K m)
    (beta : Ω → Fin N → Fin U → ℝ) (eta : Ω → (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    {policy : Ω → ResourceAllocation U M K} (hpolicy : ∀ ω, (policy ω).tau = M + U) :
    dlOriginalLoss ν scheme (N := N) (L := L) (M + U) beta eta sigmaUlSq sigmaDlSq Phi policy =
      0 := by
  have h1 := dlOriginalLoss_eq_dlFactorizedLoss ν scheme (L := L) hM hK (le_refl (M + U))
    beta eta sigmaUlSq sigmaDlSq Phi hpolicy
  have h2 := dlFactorizedLoss_eq_mul_dlTransformedLoss ν scheme (L := L) (M + U) beta eta
    sigmaUlSq sigmaDlSq (Phi (M + U)) policy
  have hne : ((M + U : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h1, h2, div_self hne, sub_self, zero_mul]

/-! ### 2. Affine + Dual-Softmax DNN Output Layer (Eqs. (36)--(37), Fig. 10) -/

/-- Downlink logit indices (`U + M` components: `p_{dl,1..U}` and `q_{dl,1..M}`). -/
abbrev DlIdx (U M : ℕ) : Type := Fin U ⊕ Fin M

/-- Uplink logit indices (`U + ∑ m, K m` components: `p_{ul,1..U}` and `q_{ul,m,k}`). -/
abbrev UlIdx (U M : ℕ) (K : Fin M → ℕ) : Type := Fin U ⊕ ((m : Fin M) × Fin (K m))

/-- Total output-layer logit index type (`K_out = 2U + M + ∑ m, K m`, `JUAM.tex:1093`). -/
abbrev OutIdx (U M : ℕ) (K : Fin M → ℕ) : Type := DlIdx U M ⊕ UlIdx U M K

/-- Total output node count matches `K = 2U + M + ∑_{m=1}^M K_m` (`JUAM.tex:1093`). -/
theorem card_outIdx (U M : ℕ) (K : Fin M → ℕ) :
    Fintype.card (OutIdx U M K) = 2 * U + M + ∑ m : Fin M, K m := by
  simp [OutIdx, DlIdx, UlIdx, Fintype.card_sigma]
  omega

/-- Linear pre-activation `g = W_L o_{L-1} + b_L` (`JUAM.tex:1088` and Fig. 10). -/
@[expose] noncomputable def dnnLinearPreAct {U M nPrev : ℕ} {K : Fin M → ℕ}
    (W : Matrix (OutIdx U M K) (Fin nPrev) ℝ) (b : OutIdx U M K → ℝ)
    (o : Fin nPrev → ℝ) : OutIdx U M K → ℝ :=
  W *ᵥ o + b

lemma dnnLinearPreAct_apply {U M nPrev : ℕ} {K : Fin M → ℕ}
    (W : Matrix (OutIdx U M K) (Fin nPrev) ℝ) (b : OutIdx U M K → ℝ)
    (o : Fin nPrev → ℝ) (i : OutIdx U M K) :
    dnnLinearPreAct W b o i = (W *ᵥ o) i + b i := rfl

/-- Dual-Softmax power allocation layer (`JUAM.tex` Eqs. (36)--(37), Fig. 10): splits logits
`g : OutIdx U M K → ℝ` into downlink (`DlIdx`) and uplink (`UlIdx`), applies `Finset.softmax`
to each block, scales by `p_{dl}^{tot}` and `p_{ul}^{tot}`, and sets `τ = M + U`. -/
@[expose] noncomputable def dnnOutputAlloc {U M : ℕ} {K : Fin M → ℕ}
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) : ResourceAllocation U M K where
  pUl u := pUlTot * (Finset.univ.softmax (fun j : UlIdx U M K ↦ g (Sum.inr j)) (Sum.inl u))
  qUl m k := pUlTot *
    (Finset.univ.softmax (fun j : UlIdx U M K ↦ g (Sum.inr j)) (Sum.inr ⟨m, k⟩))
  pDl u := pDlTot * (Finset.univ.softmax (fun j : DlIdx U M ↦ g (Sum.inl j)) (Sum.inl u))
  qDl m := pDlTot * (Finset.univ.softmax (fun j : DlIdx U M ↦ g (Sum.inl j)) (Sum.inr m))
  tau := M + U

@[simp]
lemma dnnOutputAlloc_pUl {U M : ℕ} {K : Fin M → ℕ}
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) (u : Fin U) :
    (dnnOutputAlloc pDlTot pUlTot g).pUl u =
      pUlTot * (Finset.univ.softmax (fun j : UlIdx U M K ↦ g (Sum.inr j)) (Sum.inl u)) := rfl

@[simp]
lemma dnnOutputAlloc_qUl {U M : ℕ} {K : Fin M → ℕ}
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) (m : Fin M) (k : Fin (K m)) :
    (dnnOutputAlloc pDlTot pUlTot g).qUl m k =
      pUlTot *
        (Finset.univ.softmax (fun j : UlIdx U M K ↦ g (Sum.inr j)) (Sum.inr ⟨m, k⟩)) := rfl

@[simp]
lemma dnnOutputAlloc_pDl {U M : ℕ} {K : Fin M → ℕ}
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) (u : Fin U) :
    (dnnOutputAlloc pDlTot pUlTot g).pDl u =
      pDlTot * (Finset.univ.softmax (fun j : DlIdx U M ↦ g (Sum.inl j)) (Sum.inl u)) := rfl

@[simp]
lemma dnnOutputAlloc_qDl {U M : ℕ} {K : Fin M → ℕ}
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) (m : Fin M) :
    (dnnOutputAlloc pDlTot pUlTot g).qDl m =
      pDlTot * (Finset.univ.softmax (fun j : DlIdx U M ↦ g (Sum.inl j)) (Sum.inr m)) := rfl

@[simp]
lemma dnnOutputAlloc_tau {U M : ℕ} {K : Fin M → ℕ}
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) :
    (dnnOutputAlloc pDlTot pUlTot g).tau = M + U := rfl

/-- Nonnegativity constraint `C4` holds unconditionally for `dnnOutputAlloc` when
`0 ≤ pDlTot` and `0 ≤ pUlTot`. -/
theorem satisfiesC4_dnnOutputAlloc {U M : ℕ} {K : Fin M → ℕ}
    {pDlTot pUlTot : ℝ} (hDl : 0 ≤ pDlTot) (hUl : 0 ≤ pUlTot) (g : OutIdx U M K → ℝ) :
    SatisfiesC4 (dnnOutputAlloc pDlTot pUlTot g) :=
  ⟨fun _ ↦ mul_nonneg hUl (Finset.softmax_nonneg _ _ _),
   fun _ _ ↦ mul_nonneg hUl (Finset.softmax_nonneg _ _ _),
   fun _ ↦ mul_nonneg hDl (Finset.softmax_nonneg _ _ _),
   fun _ ↦ mul_nonneg hDl (Finset.softmax_nonneg _ _ _)⟩

/-- Strict positivity of all power allocations emitted by `dnnOutputAlloc` when `0 < U`,
`0 < pDlTot`, and `0 < pUlTot`. -/
theorem dnnOutputAlloc_pos {U M : ℕ} {K : Fin M → ℕ} (hU : 0 < U)
    {pDlTot pUlTot : ℝ} (hDl : 0 < pDlTot) (hUl : 0 < pUlTot) (g : OutIdx U M K → ℝ) :
    (∀ u, 0 < (dnnOutputAlloc pDlTot pUlTot g).pUl u) ∧
      (∀ m k, 0 < (dnnOutputAlloc pDlTot pUlTot g).qUl m k) ∧
      (∀ u, 0 < (dnnOutputAlloc pDlTot pUlTot g).pDl u) ∧
      (∀ m, 0 < (dnnOutputAlloc pDlTot pUlTot g).qDl m) := by
  have hDl_ne : (Finset.univ : Finset (DlIdx U M)).Nonempty :=
    ⟨Sum.inl ⟨0, hU⟩, Finset.mem_univ _⟩
  have hUl_ne : (Finset.univ : Finset (UlIdx U M K)).Nonempty :=
    ⟨Sum.inl ⟨0, hU⟩, Finset.mem_univ _⟩
  exact ⟨fun u ↦ mul_pos hUl (Finset.softmax_pos hUl_ne _ _),
    fun m k ↦ mul_pos hUl (Finset.softmax_pos hUl_ne _ _),
    fun u ↦ mul_pos hDl (Finset.softmax_pos hDl_ne _ _),
    fun m ↦ mul_pos hDl (Finset.softmax_pos hDl_ne _ _)⟩

/-- Pilot-length constraint `C5` holds for `dnnOutputAlloc` whenever `M + U ≤ T`. -/
theorem satisfiesC5_dnnOutputAlloc {U M T : ℕ} {K : Fin M → ℕ} (hT : M + U ≤ T)
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) :
    SatisfiesC5 U M T (dnnOutputAlloc pDlTot pUlTot g) :=
  ⟨le_refl _, hT⟩

/-- Exact downlink total power conservation `∑ p_{dl} + ∑ q_{dl} = p_{dl}^{tot}`
(`JUAM.tex:1116`). -/
theorem sum_dl_dnnOutputAlloc {U M : ℕ} {K : Fin M → ℕ} (hUM : 0 < U ∨ 0 < M)
    (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) :
    (∑ u : Fin U, (dnnOutputAlloc pDlTot pUlTot g).pDl u) +
        ∑ m : Fin M, (dnnOutputAlloc pDlTot pUlTot g).qDl m = pDlTot := by
  have hDl_ne : (Finset.univ : Finset (DlIdx U M)).Nonempty := by
    rcases hUM with hU | hM
    · exact ⟨Sum.inl ⟨0, hU⟩, Finset.mem_univ _⟩
    · exact ⟨Sum.inr ⟨0, hM⟩, Finset.mem_univ _⟩
  have hsum := Finset.sum_softmax hDl_ne (fun j : DlIdx U M ↦ g (Sum.inl j))
  rw [Fintype.sum_sum_type] at hsum
  calc (∑ u : Fin U, (dnnOutputAlloc pDlTot pUlTot g).pDl u) +
        ∑ m : Fin M, (dnnOutputAlloc pDlTot pUlTot g).qDl m
      = pDlTot * ((∑ u : Fin U, Finset.univ.softmax (fun j : DlIdx U M ↦ g (Sum.inl j))
          (Sum.inl u)) +
        ∑ m : Fin M, Finset.univ.softmax (fun j : DlIdx U M ↦ g (Sum.inl j)) (Sum.inr m)) := by
        simp only [dnnOutputAlloc_pDl, dnnOutputAlloc_qDl, ← Finset.mul_sum]; ring
    _ = pDlTot * 1 := by rw [hsum]
    _ = pDlTot := mul_one _

/-- Exact uplink total power conservation `∑ p_{ul} + ∑ q_{ul} = p_{ul}^{tot}`
(`JUAM.tex:1117`). -/
theorem sum_ul_dnnOutputAlloc {U M : ℕ} {K : Fin M → ℕ}
    (hUK : 0 < U ∨ ∃ m, 0 < K m) (pDlTot pUlTot : ℝ) (g : OutIdx U M K → ℝ) :
    (∑ u : Fin U, (dnnOutputAlloc pDlTot pUlTot g).pUl u) +
        ∑ m : Fin M, ∑ k : Fin (K m), (dnnOutputAlloc pDlTot pUlTot g).qUl m k = pUlTot := by
  have hUl_ne : (Finset.univ : Finset (UlIdx U M K)).Nonempty := by
    rcases hUK with hU | ⟨m, hKm⟩
    · exact ⟨Sum.inl ⟨0, hU⟩, Finset.mem_univ _⟩
    · exact ⟨Sum.inr ⟨m, ⟨0, hKm⟩⟩, Finset.mem_univ _⟩
  have hsum := Finset.sum_softmax hUl_ne (fun j : UlIdx U M K ↦ g (Sum.inr j))
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hsum
  calc (∑ u : Fin U, (dnnOutputAlloc pDlTot pUlTot g).pUl u) +
        ∑ m : Fin M, ∑ k : Fin (K m), (dnnOutputAlloc pDlTot pUlTot g).qUl m k
      = pUlTot * ((∑ u : Fin U, Finset.univ.softmax (fun j : UlIdx U M K ↦ g (Sum.inr j))
          (Sum.inl u)) +
        ∑ m : Fin M, ∑ k : Fin (K m),
          Finset.univ.softmax (fun j : UlIdx U M K ↦ g (Sum.inr j)) (Sum.inr ⟨m, k⟩)) := by
        simp only [dnnOutputAlloc_pUl, dnnOutputAlloc_qUl, ← Finset.mul_sum]; ring
    _ = pUlTot * 1 := by rw [hsum]
    _ = pUlTot := mul_one _

/-- Sufficient condition for `C2`: `dnnOutputAlloc` satisfies `C2` whenever
`0 ≤ p_{ul}^{tot} ≤ min(P_{ul,un}, P_{ul,mu})`. -/
theorem satisfiesC2_dnnOutputAlloc_of_le {U M : ℕ} {K : Fin M → ℕ}
    {pDlTot pUlTot pUlMax qUlMax : ℝ} (hUl : 0 ≤ pUlTot)
    (hp : pUlTot ≤ pUlMax) (hq : pUlTot ≤ qUlMax) (g : OutIdx U M K → ℝ) :
    SatisfiesC2 pUlMax qUlMax (dnnOutputAlloc pDlTot pUlTot g) := by
  refine ⟨fun u ↦ ?_, fun m k ↦ ?_⟩
  · calc (dnnOutputAlloc pDlTot pUlTot g).pUl u
        ≤ pUlTot * 1 := mul_le_mul_of_nonneg_left
          (Finset.softmax_le_one _ (Finset.mem_univ _)) hUl
      _ ≤ pUlMax := by simpa using hp
  · calc (dnnOutputAlloc pDlTot pUlTot g).qUl m k
        ≤ pUlTot * 1 := mul_le_mul_of_nonneg_left
          (Finset.softmax_le_one _ (Finset.mem_univ _)) hUl
      _ ≤ qUlMax := by simpa using hq

/-- Sufficient condition for `C3`: `dnnOutputAlloc` satisfies `C3` whenever
`0 ≤ p_{dl}^{tot} ≤ min(P_{dl,un}, P_{dl,mu}, P_{dl})`. -/
theorem satisfiesC3_dnnOutputAlloc_of_le {U M : ℕ} {K : Fin M → ℕ} (hUM : 0 < U ∨ 0 < M)
    {pDlTot pUlTot pDlUnMax pDlMuMax pDlMax : ℝ} (hDl : 0 ≤ pDlTot)
    (hu : pDlTot ≤ pDlUnMax) (hm : pDlTot ≤ pDlMuMax) (ht : pDlTot ≤ pDlMax)
    (g : OutIdx U M K → ℝ) :
    SatisfiesC3 pDlUnMax pDlMuMax pDlMax (dnnOutputAlloc pDlTot pUlTot g) := by
  have hsum := sum_dl_dnnOutputAlloc hUM pDlTot pUlTot g
  have hp_nn : 0 ≤ ∑ u : Fin U, (dnnOutputAlloc pDlTot pUlTot g).pDl u :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg hDl (Finset.softmax_nonneg _ _ _)
  have hq_nn : 0 ≤ ∑ m : Fin M, (dnnOutputAlloc pDlTot pUlTot g).qDl m :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg hDl (Finset.softmax_nonneg _ _ _)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharpness of `p_{dl}^{tot} ≤ P_{dl,un}` in `C3`: even when `p_{dl}^{tot} = P_{dl} =
P_{dl,mu}` and `0 < P_{dl,un}`, having `P_{dl,un} < p_{dl}^{tot}` allows Softmax to violate
`C3`. -/
theorem not_satisfiesC3_dnnOutputAlloc_of_lt :
    ∃ (pDlTot pDlUnMax pDlMuMax pDlMax : ℝ) (g : OutIdx 1 1 (fun _ ↦ 1) → ℝ),
      0 < pDlTot ∧ 0 < pDlUnMax ∧ pDlTot ≤ pDlMuMax ∧ pDlTot ≤ pDlMax ∧
      pDlUnMax < pDlTot ∧
      ¬ SatisfiesC3 pDlUnMax pDlMuMax pDlMax (dnnOutputAlloc pDlTot 1 g) := by
  let g : OutIdx 1 1 (fun _ ↦ 1) → ℝ := fun
    | Sum.inl (Sum.inl 0) => 1
    | _ => 0
  refine ⟨1, 1 / 2, 1, 1, g, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ⟨hc3u, _, _⟩
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hsum : (∑ u : Fin 1, (dnnOutputAlloc (U := 1) (M := 1) (K := fun _ ↦ 1) 1 1 g).pDl u) =
      Real.exp 1 / (Real.exp 1 + 1) := by
    simp only [Fin.sum_univ_one, dnnOutputAlloc_pDl, one_mul, Finset.softmax_apply,
      Fintype.sum_sum_type, g]
    simp
  simp only [Fin.sum_univ_one] at hc3u hsum
  rw [hsum, div_le_iff₀ (by linarith)] at hc3u
  linarith

/-- Sharpness of `p_{ul}^{tot} ≤ P_{ul,un}` in `C2`: Softmax enforces only the aggregate sum
`p_{ul}^{tot}`, so even with `0 < P_{ul,un}`, having `P_{ul,un} < p_{ul}^{tot}` allows a logit
favoring one unicast user to violate the per-user cap `C2`. -/
theorem not_satisfiesC2_dnnOutputAlloc_of_lt :
    ∃ (pUlTot pUlMax qUlMax : ℝ) (g : OutIdx 1 1 (fun _ ↦ 1) → ℝ),
      0 < pUlTot ∧ 0 < pUlMax ∧ pUlTot ≤ qUlMax ∧ pUlMax < pUlTot ∧
      ¬ SatisfiesC2 pUlMax qUlMax (dnnOutputAlloc 1 pUlTot g) := by
  let g : OutIdx 1 1 (fun _ ↦ 1) → ℝ := fun
    | Sum.inr (Sum.inl 0) => 1
    | _ => 0
  refine ⟨2, 1, 2, g, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ⟨hc2u, _⟩
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hp0 : (dnnOutputAlloc (U := 1) (M := 1) (K := fun _ ↦ 1) 1 2 g).pUl 0 =
      2 * (Real.exp 1 / (Real.exp 1 + 1)) := by
    simp only [dnnOutputAlloc_pUl, Finset.softmax_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, Fin.sum_univ_one, g]
    simp
  have h0 := hc2u 0
  rw [hp0, mul_div_assoc', div_le_iff₀ (by linarith)] at h0
  linarith

/-- End-to-end wiring of the affine + dual-Softmax output layer (`dnnLinearPreAct` +
`dnnOutputAlloc`, Fig. 10) into `StandingHypotheses` and constraints `C2`--`C5`. -/
theorem standingHypotheses_dnnOutputAlloc {N L U M T nPrev : ℕ} {K : Fin M → ℕ}
    (hN : 0 < N) (hL : 0 < L) (hU : 0 < U) (hM : 0 < M) (hK : ∀ m, 0 < K m)
    (hT : M + U < T) (hdim : M + U < N * L)
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    {sigmaUlSq sigmaDlSq pDlTot pUlTot pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ}
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq)
    (hDl : 0 < pDlTot) (hUl : 0 < pUlTot)
    (hC2p : pUlTot ≤ pUlMax) (hC2q : pUlTot ≤ qUlMax)
    (hC3u : pDlTot ≤ pDlUnMax) (hC3m : pDlTot ≤ pDlMuMax) (hC3t : pDlTot ≤ pDlMax)
    (W : Matrix (OutIdx U M K) (Fin nPrev) ℝ) (b : OutIdx U M K → ℝ) (o : Fin nPrev → ℝ) :
    let a := dnnOutputAlloc pDlTot pUlTot (dnnLinearPreAct W b o)
    StandingHypotheses N L U M a.tau T K beta eta a.pUl a.pDl a.qUl a.qDl
        sigmaUlSq sigmaDlSq (canonPilotMatrix a.tau (U + M)) ∧
      SatisfiesC2 pUlMax qUlMax a ∧
      SatisfiesC3 pDlUnMax pDlMuMax pDlMax a ∧
      SatisfiesC4 a ∧
      SatisfiesC5 U M T a := by
  intro a
  obtain ⟨hpU, hqU, hpD, hqD⟩ := dnnOutputAlloc_pos hU hDl hUl (dnnLinearPreAct W b o)
  have hPhi : (canonPilotMatrix a.tau (U + M))ᴴ * canonPilotMatrix a.tau (U + M) = 1 :=
    conjTranspose_mul_canonPilotMatrix (by simp only [a, dnnOutputAlloc_tau]; omega)
  refine ⟨?_,
    satisfiesC2_dnnOutputAlloc_of_le hUl.le hC2p hC2q _,
    satisfiesC3_dnnOutputAlloc_of_le (Or.inl hU) hDl.le hC3u hC3m hC3t _,
    satisfiesC4_dnnOutputAlloc hDl.le hUl.le _,
    satisfiesC5_dnnOutputAlloc hT.le _ _ _⟩
  rw [standingHypotheses_iff]
  exact ⟨hN, hL, hU, hM, hK, by simp [a], by simp [a, hT], hdim, hβ, hη,
    hpU, hpD, hqU, hqD, hσUl, hσDl, hPhi⟩

end Papers.arxiv_2203_04547
