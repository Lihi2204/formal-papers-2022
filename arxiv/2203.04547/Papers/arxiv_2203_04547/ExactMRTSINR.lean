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

public import Papers.arxiv_2203_04547.SpectralEfficiency

/-!
# Exact Finite-Antenna Closed-Form MRT SINR Formulas

Exact finite-`(N, L)` closed-form UatF SINR expressions and proofs for MRT unicast and multigroup
multicast transmission under Eq. (8) average power normalization (`JUAM.tex` Section IV, Theorem 1
MRT case and Appendix A, lines 1651--1729).

## Mathematical findings

* For MRT unicast, the exact finite-`(N, L)` SINR has signal numerator `L p_{dl,k} θ_k` and
  interference terms `p_{dl,u} (∑ n, β_{n,k} λ_{n,u}) / θ_u` and
  `q_{dl,r} (∑ n, β_{n,k} μ_{n,r}) / υ_r`, missing a factor of `L` in the denominator of
  `JUAM.tex` Eq. (20) even in the RAU-homogeneous regime (`1/N` vs `1/(NL)`).
* For MRT multicast, the exact finite-`(N, L)` SINR numerator is
  `L q_{dl,m} (∑ n, √(ξ_{n,m,k} μ_{n,m}))^2 / υ_m`, which equals `L q_{dl,m} ζ_{m,k}` only
  when `(ξ_{n,m,k})_n` and `(μ_{n,m})_n` are proportional across RAUs `n` and is strictly
  smaller whenever they are non-proportional (correcting the Cauchy--Schwarz slip in
  `JUAM.tex:1714-1727`).

## Main declarations

* `Papers.arxiv_2203_04547.exactUnicastSINR_mrt`,
  `Papers.arxiv_2203_04547.unicastSINR_mrt_eq`: exact closed-form MRT unicast UatF SINR.
* `Papers.arxiv_2203_04547.exactMulticastSINR_mrt`,
  `Papers.arxiv_2203_04547.multicastSINR_mrt_eq`: exact closed-form MRT multicast UatF SINR.

## Source correspondence

* `JUAM.tex` Section IV (`\label{closeun}`, Theorem 1) and Appendix A
  (lines 1651--1729).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-- Exact finite-`(N, L)` closed-form unicast UatF SINR under MRT precoding. -/
@[expose] noncomputable def exactUnicastSINR_mrt {N L U M : ℕ} (tau : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (k : Fin U) : ℝ :=
  ((L : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k) /
    (sigmaDlSq +
      (∑ u : Fin U, pDl u *
        (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) +
      (∑ r : Fin M, qDl r *
        (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r))

lemma exactUnicastSINR_mrt_def {N L U M : ℕ} (tau : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (k : Fin U) :
    exactUnicastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq k =
      ((L : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k) /
        (sigmaDlSq +
          (∑ u : Fin U, pDl u *
            (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
            thetaSum tau pUl sigmaUlSq beta u) +
          (∑ r : Fin M, qDl r *
            (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
            upsilonSum tau qUl sigmaUlSq eta r)) := rfl

/-- Exact finite-`(N, L)` closed-form multicast UatF SINR under MRT precoding. -/
@[expose] noncomputable def exactMulticastSINR_mrt {N L U M : ℕ} (tau : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  ((L : ℝ) * qDl m *
      (∑ n : Fin N, Real.sqrt (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)) ^ 2 /
      upsilonSum tau qUl sigmaUlSq eta m) /
    (sigmaDlSq +
      (∑ u : Fin U, pDl u *
        (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) +
      (∑ r : Fin M, qDl r *
        (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r))

lemma exactMulticastSINR_mrt_def {N L U M : ℕ} (tau : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (m : Fin M) (k : Fin (K m)) :
    exactMulticastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq m k =
      ((L : ℝ) * qDl m *
          (∑ n : Fin N, Real.sqrt (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
            muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)) ^ 2 /
          upsilonSum tau qUl sigmaUlSq eta m) /
        (sigmaDlSq +
          (∑ u : Fin U, pDl u *
            (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
            thetaSum tau pUl sigmaUlSq beta u) +
          (∑ r : Fin M, qDl r *
            (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
            upsilonSum tau qUl sigmaUlSq eta r)) := rfl

private noncomputable def unicastBlockHatLocal {N L : ℕ} (tau : ℕ) (beta : Fin N → ℝ)
    (pUl sigmaUlSq : ℝ) (p : (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦
    ((Real.sqrt ((tau : ℝ) * pUl) * beta (rauOf N L i) /
        ((tau : ℝ) * pUl * beta (rauOf N L i) + sigmaUlSq) : ℝ) : ℂ) *
      ((Real.sqrt ((tau : ℝ) * pUl) * Real.sqrt (beta (rauOf N L i)) : ℂ) * p.1 i + p.2 i)

private lemma unicastChannelHat_eq_blockLocal {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastChannelHat beta pUl sigmaUlSq Phi u ω =
      unicastBlockHatLocal tau (fun n ↦ beta n u) (pUl u) sigmaUlSq
        (blockProjection Phi ω (Sum.inl u)) := by
  ext i
  simp [unicastChannelHat_apply, unicastMatchedPilot_def, unicastChannel_def, antennaSqrt_def,
    Matrix.mulVec_diagonal, blockProjection_inl, unicastBlockHatLocal, mul_assoc]

private noncomputable def multicastBlockGroupHatLocal {N L Km : ℕ} (tau : ℕ)
    (eta : Fin Km → Fin N → ℝ) (qUl : Fin Km → ℝ) (sigmaUlSq : ℝ)
    (p : (Fin Km → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (kappaCoeff tau qUl (fun j ↦ eta j (rauOf N L i)) sigmaUlSq : ℂ) *
    ((∑ j : Fin Km,
        (Real.sqrt ((tau : ℝ) * qUl j) * Real.sqrt (eta j (rauOf N L i)) : ℂ) * p.1 j i) +
      p.2 i)

private lemma multicastGroupChannelHat_eq_blockLocal {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω =
      multicastBlockGroupHatLocal tau (eta m) (qUl m) sigmaUlSq
        (blockProjection Phi ω (Sum.inr m)) := by
  ext i
  simp [multicastGroupChannelHat_apply, multicastMatchedPilot_def, multicastChannel_def,
    antennaSqrt_def, Matrix.mulVec_diagonal, blockProjection_inr, multicastBlockGroupHatLocal,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma integral_dot_mrt_unicast_cross {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (k u : Fin U) (hku : u ≠ k) :
    ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
      unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω‖ ^ 2
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      pDl u * (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u := by
  rcases hH with ⟨hN, hL, _, _, _, htau_ge, _, _, hβ, _, hpUl, hpDl, _, _, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hβ0 : ∀ n u, 0 ≤ beta n u := fun n u ↦ (hβ n u).le
  have hp0 : ∀ u, 0 ≤ pUl u := fun u ↦ (hpUl u).le
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hθ_pos : 0 < thetaSum tau pUl sigmaUlSq beta u := thetaSum_pos hN htau hpUl hσUl hβ u
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let cU := Real.sqrt (pDl u / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta u))
  have hcU_sq : cU ^ 2 = pDl u / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta u) :=
    Real.sq_sqrt (div_nonneg (hpDl u).le (mul_pos hL_pos hθ_pos).le)
  have hv_eq : ∀ ω, unicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω =
      (cU : ℂ) • unicastChannelHat beta pUl sigmaUlSq Phi u ω :=
    fun ω ↦ unicastPrecode_mrt_eq sigmaDlSq (fun v ↦ (hpDl v).le) hβ0 hp0 hσUl hPhi u ω
  have hck_block : (unicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta k) =
      (fun b : BlockType N L U M K (Sum.inl k) ↦ fun i ↦
        (Real.sqrt (beta (rauOf N L i) k) : ℂ) * b.1 i) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inl k) := by
    funext ω; exact unicastChannel_eq_block beta Phi k ω
  have hvu_block : (unicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u) =
      (fun b : BlockType N L U M K (Sum.inl u) ↦
        (cU : ℂ) • unicastBlockHatLocal tau (fun n ↦ beta n u) (pUl u) sigmaUlSq b) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inl u) := by
    funext ω; rw [hv_eq ω, unicastChannelHat_eq_blockLocal]; rfl
  have hf1 : Measurable (fun b : BlockType N L U M K (Sum.inl k) ↦ fun i ↦
      (Real.sqrt (beta (rauOf N L i) k) : ℂ) * b.1 i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  have hf2 : Measurable (fun b : BlockType N L U M K (Sum.inl u) ↦
      (cU : ℂ) • unicastBlockHatLocal tau (fun n ↦ beta n u) (pUl u) sigmaUlSq b) := by
    refine Measurable.const_smul (Measurable.of_eval fun i ↦ measurable_const.mul ?_) (cU : ℂ)
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hind := (indepFun_blockProjection_inl_inl hσUl.le hPhi hku).comp hf1 hf2
  rw [← hck_block, ← hvu_block] at hind
  have hck_law := hasLaw_unicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    hβ0 sigmaUlSq k
  have hvu_law := hasLaw_unicastChannelHat (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hβ0 hp0 hσUl hPhi u
  have hlam0 : ∀ n, 0 ≤ lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) := fun n ↦
    (lambdaCoeff_pos htau (hpUl u) hσUl (hβ n u)).le
  have hvu2 : ∀ i : Fin (N * L),
      Integrable (fun ω ↦ ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2) μ ∧
      ∫ ω, ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2 ∂μ =
        cU ^ 2 * lambdaCoeff tau (pUl u) sigmaUlSq (beta (rauOf N L i) u) := fun i ↦ by
    have hi := integral_norm_sq_coord_of_hasLaw_antennaCov hlam0 hvu_law i
    have hpt : (fun ω ↦ ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2) =
        fun ω ↦ cU ^ 2 * ‖unicastChannelHat beta pUl sigmaUlSq Phi u ω i‖ ^ 2 := by
      funext ω; rw [hv_eq ω]; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, integral_const_mul, hi.2]
    exact ⟨hi.1.const_mul _, rfl⟩
  have hres := integral_dotProduct_of_indepFun_left_diagonal (fun i ↦ hβ0 (rauOf N L i) k)
    hck_law (measurable_unicastPrecode .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi
      u).aemeasurable
    (fun i ↦ (hvu2 i).1) hind
  rw [hres.2.2.2]
  have hsub : ∀ i : Fin (N * L), beta (rauOf N L i) k *
      ∫ ω, ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2 ∂μ =
      cU ^ 2 * (beta (rauOf N L i) k *
        lambdaCoeff tau (pUl u) sigmaUlSq (beta (rauOf N L i) u)) := fun i ↦ by
    rw [(hvu2 i).2]; ring
  dsimp only [μ] at hsub
  simp_rw [hsub, ← Finset.mul_sum]
  rw [sum_fin_mul_rauOf (f := fun n ↦ beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)),
    hcU_sq]
  have hθne : thetaSum tau pUl sigmaUlSq beta u ≠ 0 := hθ_pos.ne'
  have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
  field_simp [hLne, hθne]

private lemma integral_dot_mrt_unicast_multicast {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (k : Fin U) (r : Fin M) :
    ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
      multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω‖ ^ 2
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      qDl r * (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r := by
  rcases hH with ⟨hN, hL, _, _, hK, htau_ge, _, _, hβ, hη, _, _, hqUl, hqDl, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hβ0 : ∀ n u, 0 ≤ beta n u := fun n u ↦ (hβ n u).le
  have hη0 : ∀ m j n, 0 ≤ eta m j n := fun m j n ↦ (hη m j n).le
  have hq0 : ∀ m j, 0 ≤ qUl m j := fun m j ↦ (hqUl m j).le
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hυ_pos : 0 < upsilonSum tau qUl sigmaUlSq eta r :=
    upsilonSum_pos hN htau hK hqUl hσUl hη r
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let cM := Real.sqrt (qDl r / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta r))
  have hcM_sq : cM ^ 2 = qDl r / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta r) :=
    Real.sq_sqrt (div_nonneg (hqDl r).le (mul_pos hL_pos hυ_pos).le)
  have hw_eq : ∀ ω, multicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω =
      (cM : ℂ) • multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω :=
    fun ω ↦ multicastPrecode_mrt_eq sigmaDlSq (fun m ↦ (hqDl m).le) hη0 hq0 hσUl hPhi r ω
  have hck_block : (unicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta k) =
      (fun b : BlockType N L U M K (Sum.inl k) ↦ fun i ↦
        (Real.sqrt (beta (rauOf N L i) k) : ℂ) * b.1 i) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inl k) := by
    funext ω; exact unicastChannel_eq_block beta Phi k ω
  have hwr_block : (multicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r) =
      (fun b : BlockType N L U M K (Sum.inr r) ↦
        (cM : ℂ) • multicastBlockGroupHatLocal tau (eta r) (qUl r) sigmaUlSq b) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inr r) := by
    funext ω; rw [hw_eq ω, multicastGroupChannelHat_eq_blockLocal]; rfl
  have hf1 : Measurable (fun b : BlockType N L U M K (Sum.inl k) ↦ fun i ↦
      (Real.sqrt (beta (rauOf N L i) k) : ℂ) * b.1 i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  have hf2 : Measurable (fun b : BlockType N L U M K (Sum.inr r) ↦
      (cM : ℂ) • multicastBlockGroupHatLocal tau (eta r) (qUl r) sigmaUlSq b) := by
    refine Measurable.const_smul (Measurable.of_eval fun i ↦ measurable_const.mul ?_) (cM : ℂ)
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hind := (indepFun_blockProjection_inl_inr hσUl.le hPhi k r).comp hf1 hf2
  rw [← hck_block, ← hwr_block] at hind
  have hck_law := hasLaw_unicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    hβ0 sigmaUlSq k
  have hwr_law := hasLaw_multicastGroupChannelHat (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hη0 hq0 hσUl hPhi r
  have hμ0 : ∀ n, 0 ≤ muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq := fun n ↦
    (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j n) hσUl).le
  have hwr2 : ∀ i : Fin (N * L),
      Integrable (fun ω ↦ ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2) μ ∧
      ∫ ω, ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2 ∂μ =
        cM ^ 2 * muCoeff tau (qUl r) (fun j ↦ eta r j (rauOf N L i)) sigmaUlSq := fun i ↦ by
    have hi := integral_norm_sq_coord_of_hasLaw_antennaCov hμ0 hwr_law i
    have hpt : (fun ω ↦ ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2) =
        fun ω ↦ cM ^ 2 * ‖multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω i‖ ^ 2 := by
      funext ω; rw [hw_eq ω]; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, integral_const_mul, hi.2]
    exact ⟨hi.1.const_mul _, rfl⟩
  have hres := integral_dotProduct_of_indepFun_left_diagonal (fun i ↦ hβ0 (rauOf N L i) k)
    hck_law (measurable_multicastPrecode .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi
      r).aemeasurable
    (fun i ↦ (hwr2 i).1) hind
  rw [hres.2.2.2]
  have hsub : ∀ i : Fin (N * L), beta (rauOf N L i) k *
      ∫ ω, ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2 ∂μ =
      cM ^ 2 * (beta (rauOf N L i) k *
        muCoeff tau (qUl r) (fun j ↦ eta r j (rauOf N L i)) sigmaUlSq) := fun i ↦ by
    rw [(hwr2 i).2]; ring
  dsimp only [μ] at hsub
  simp_rw [hsub, ← Finset.mul_sum]
  rw [sum_fin_mul_rauOf (f := fun n ↦ beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq),
    hcM_sq]
  have hυne : upsilonSum tau qUl sigmaUlSq eta r ≠ 0 := hυ_pos.ne'
  have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
  field_simp [hLne, hυne]

/-- Exact finite-`(N, L)` closed-form unicast UatF SINR theorem for MRT precoding. -/
theorem unicastSINR_mrt_eq {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (k : Fin U) :
    unicastSINR .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      exactUnicastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq k := by
  have hH' := hH
  rcases hH with ⟨hN, hL, _, _, _, htau_ge, _, _, hβ, _, hpUl, hpDl, _, _, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hβ0 : ∀ n u, 0 ≤ beta n u := fun n u ↦ (hβ n u).le
  have hp0 : ∀ u, 0 ≤ pUl u := fun u ↦ (hpUl u).le
  have hpDl0 : ∀ u, 0 ≤ pDl u := fun u ↦ (hpDl u).le
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hθ_pos : 0 < thetaSum tau pUl sigmaUlSq beta k := thetaSum_pos hN htau hpUl hσUl hβ k
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let cU := Real.sqrt (pDl k / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k))
  have hcU_sq : cU ^ 2 = pDl k / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) :=
    Real.sq_sqrt (div_nonneg (hpDl0 k) (mul_pos hL_pos hθ_pos).le)
  let hatF : UplinkSampleSpace N L U M K tau →
      (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) :=
    fun ω ↦ (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
      fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω)
  have hhatF_meas : Measurable hatF :=
    (Measurable.of_eval fun v ↦ measurable_unicastChannelHat beta pUl sigmaUlSq Phi v).prodMk
      (Measurable.of_eval fun m ↦ measurable_multicastGroupChannelHat eta qUl sigmaUlSq Phi m)
  have hv_eq : ∀ ω, unicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi k ω =
      (cU : ℂ) • unicastChannelHat beta pUl sigmaUlSq Phi k ω :=
    fun ω ↦ unicastPrecode_mrt_eq sigmaDlSq hpDl0 hβ0 hp0 hσUl hPhi k ω
  have hlam0 : ∀ n, 0 ≤ lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) := fun n ↦
    (lambdaCoeff_pos htau (hpUl k) hσUl (hβ n k)).le
  have hck_hat_law : HasLaw (unicastChannelHat (K := K) (tau := tau) beta pUl sigmaUlSq Phi k)
      (properComplexGaussianMeasure 0
        (antennaCov N L (fun n ↦ lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)))) μ :=
    hasLaw_unicastChannelHat hβ0 hp0 hσUl hPhi k
  have hZ1_moms := integral_weighted_sqNorm_of_diagonal (fun i ↦ hlam0 (rauOf N L i))
    hck_hat_law (fun _ ↦ 1)
  have hZ1_dot_eq : (fun ω ↦ star (unicastChannelHat (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi k ω) ⬝ᵥ
      ((cU : ℂ) • unicastChannelHat beta pUl sigmaUlSq Phi k ω)) =
      fun ω ↦ ((cU * ∑ i : Fin (N * L), (1 : ℝ) *
        ‖unicastChannelHat beta pUl sigmaUlSq Phi k ω i‖ ^ 2 : ℝ) : ℂ) := by
    funext ω
    rw [dotProduct_smul, smul_eq_mul, ← ofReal_sqNorm₂, sqNorm₂_def]
    simp [Complex.ofReal_mul]
  have hZ1_sq_eq : (fun ω ↦ ‖star (unicastChannelHat (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi k ω) ⬝ᵥ
      ((cU : ℂ) • unicastChannelHat beta pUl sigmaUlSq Phi k ω)‖ ^ 2) =
      fun ω ↦ cU ^ 2 * (∑ i : Fin (N * L), (1 : ℝ) *
        ‖unicastChannelHat beta pUl sigmaUlSq Phi k ω i‖ ^ 2) ^ 2 := by
    funext ω
    rw [congrFun hZ1_dot_eq ω, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hZ1_sq_int : Integrable (fun ω ↦ ‖star (unicastChannelHat (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi k ω) ⬝ᵥ
      ((cU : ℂ) • unicastChannelHat beta pUl sigmaUlSq Phi k ω)‖ ^ 2) μ := by
    rw [hZ1_sq_eq]
    exact hZ1_moms.1.const_mul _
  have hV2k : ∀ i : Fin (N * L),
      Integrable (fun ω ↦ ‖((cU : ℂ) • unicastChannelHat (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi k ω) i‖ ^ 2) μ ∧
      ∫ ω, ‖((cU : ℂ) • unicastChannelHat (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi k ω) i‖ ^ 2 ∂μ =
        cU ^ 2 * lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k) := fun i ↦ by
    have hi := integral_norm_sq_coord_of_hasLaw_antennaCov hlam0 hck_hat_law i
    have hpt : (fun ω ↦ ‖((cU : ℂ) • unicastChannelHat (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi k ω) i‖ ^ 2) =
        fun ω ↦ cU ^ 2 * ‖unicastChannelHat beta pUl sigmaUlSq Phi k ω i‖ ^ 2 := by
      funext ω; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, integral_const_mul, hi.2]
    exact ⟨hi.1.const_mul _, rfl⟩
  have hck_split : ∀ ω : UplinkSampleSpace N L U M K tau, unicastChannel beta k ω =
      unicastChannelHat beta pUl sigmaUlSq Phi k ω +
        unicastChannelError beta pUl sigmaUlSq Phi k ω := fun ω ↦ by
    ext i; rw [Pi.add_apply, unicastChannelError_def, Pi.sub_apply]; ring
  have herr_law : HasLaw (unicastChannelError (K := K) (tau := tau) beta pUl sigmaUlSq Phi k)
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦
        ((beta (rauOf N L i) k - lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k) : ℝ) :
          ℂ))) μ :=
    hasLaw_unicastChannelError hβ0 hp0 hσUl hPhi k
  have herr0 : ∀ i, 0 ≤ beta (rauOf N L i) k -
      lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k) := fun i ↦
    sub_nonneg.mpr (lambdaCoeff_lt_beta htau (hpUl k) hσUl (hβ (rauOf N L i) k)).le
  have hself := integral_norm_add_dotProduct_sq_of_indepFun herr0 herr_law hhatF_meas
    (indepFun_unicastChannelError_of_hatChannels (L := L) (eta := eta) (qUl := qUl)
      hβ0 hp0 hσUl hPhi k id measurable_id)
    ((measurable_pi_apply k).comp measurable_fst)
    (((measurable_pi_apply k).comp measurable_fst).const_smul (cU : ℂ))
    hZ1_sq_int (fun i ↦ (hV2k i).1)
  simp only [hatF, Function.comp_apply, Pi.smul_apply] at hself
  have hsig_val : ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ
      unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi k ω ∂μ‖ ^ 2 =
      (L : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k := by
    simp_rw [hv_eq, hck_split]
    rw [hself.2.2.1, hZ1_dot_eq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, integral_const_mul, hZ1_moms.2.1]
    simp_rw [one_mul]
    rw [sum_fin_mul_rauOf (f := fun n ↦ lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)),
      ← thetaSum_def, mul_pow, hcU_sq]
    have hθne : thetaSum tau pUl sigmaUlSq beta k ≠ 0 := hθ_pos.ne'
    have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
    field_simp [hLne, hθne]
  have hself_sq : ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
      unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi k ω‖ ^ 2 ∂μ =
      (L : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k +
        pDl k * (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) /
          thetaSum tau pUl sigmaUlSq beta k := by
    simp_rw [hv_eq, hck_split]
    rw [hself.2.2.2, hZ1_sq_eq, integral_const_mul, hZ1_moms.2.2]
    have hsum1 : (∑ i : Fin (N * L), (1 : ℝ) *
        lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k)) =
        (L : ℝ) * thetaSum tau pUl sigmaUlSq beta k := by
      simp_rw [one_mul]
      rw [sum_fin_mul_rauOf (f := fun n ↦ lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)),
        ← thetaSum_def]
    have hsum2 : (∑ i : Fin (N * L), ((1 : ℝ) *
        lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k)) ^ 2) =
        (L : ℝ) * ∑ n : Fin N, lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) ^ 2 := by
      simp_rw [one_mul]
      exact sum_fin_mul_rauOf (f := fun n ↦ lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) ^ 2)
    have hsum3 : (∑ i : Fin (N * L), (beta (rauOf N L i) k -
        lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k)) *
        ∫ ω, ‖((cU : ℂ) • unicastChannelHat (K := K) (tau := tau)
          beta pUl sigmaUlSq Phi k ω) i‖ ^ 2 ∂μ) =
        cU ^ 2 * ((L : ℝ) * ∑ n : Fin N, (beta n k -
          lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) *
          lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) := by
      have hsub : ∀ i : Fin (N * L), (beta (rauOf N L i) k -
          lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k)) *
          ∫ ω, ‖((cU : ℂ) • unicastChannelHat (K := K) (tau := tau)
            beta pUl sigmaUlSq Phi k ω) i‖ ^ 2 ∂μ =
          cU ^ 2 * ((beta (rauOf N L i) k -
            lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k)) *
            lambdaCoeff tau (pUl k) sigmaUlSq (beta (rauOf N L i) k)) := fun i ↦ by
        rw [(hV2k i).2]; ring
      simp_rw [hsub, ← Finset.mul_sum]
      rw [sum_fin_mul_rauOf (f := fun n ↦ (beta n k -
        lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) *
        lambdaCoeff tau (pUl k) sigmaUlSq (beta n k))]
    simp only [Pi.smul_apply] at hsum3
    rw [hsum1, hsum2, hsum3, hcU_sq]
    have hθne : thetaSum tau pUl sigmaUlSq beta k ≠ 0 := hθ_pos.ne'
    have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
    have hcomb : (∑ n : Fin N, lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) ^ 2) +
        (∑ n : Fin N, (beta n k - lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) *
          lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) =
        ∑ n : Fin N, beta n k * lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    calc pDl k / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) *
          (((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) ^ 2 +
            (L : ℝ) * ∑ n : Fin N, lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) ^ 2) +
          pDl k / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) *
            ((L : ℝ) * ∑ n : Fin N, (beta n k - lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) *
              lambdaCoeff tau (pUl k) sigmaUlSq (beta n k))
        = pDl k / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) *
            ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) ^ 2 +
          pDl k / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta k) * ((L : ℝ) *
            ((∑ n : Fin N, lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) ^ 2) +
              ∑ n : Fin N, (beta n k - lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) *
                lambdaCoeff tau (pUl k) sigmaUlSq (beta n k))) := by ring
      _ = _ := by rw [hcomb]; field_simp [hLne, hθne]
  rw [unicastSINR_def, uatfUnicastSINR_def, exactUnicastSINR_mrt_def]
  have hsum_u :
      (∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
          unicastPrecode .mrt (L := L) (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω‖ ^ 2 ∂μ) =
        (L : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k +
          ∑ u : Fin U, pDl u *
            (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
            thetaSum tau pUl sigmaUlSq beta u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hself_sq]
    have herase :
        (∑ u ∈ Finset.univ.erase k, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
            unicastPrecode .mrt (L := L) (K := K) (tau := tau)
              beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω‖ ^ 2 ∂μ) =
          ∑ u ∈ Finset.univ.erase k, pDl u *
            (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
            thetaSum tau pUl sigmaUlSq beta u :=
      Finset.sum_congr rfl fun u hu ↦
        integral_dot_mrt_unicast_cross hH' k u (Finset.mem_erase.mp hu).1
    rw [herase]
    have htot := Finset.add_sum_erase Finset.univ (fun u ↦ pDl u *
        (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) (Finset.mem_univ k)
    linarith
  have hsum_r :
      (∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
          multicastPrecode .mrt (L := L) (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω‖ ^ 2 ∂μ) =
        ∑ r : Fin M, qDl r *
          (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
          upsilonSum tau qUl sigmaUlSq eta r :=
    Finset.sum_congr rfl fun r _ ↦ integral_dot_mrt_unicast_multicast hH' k r
  rw [hsig_val, hsum_u, hsum_r]
  congr 1
  ring

private lemma integral_dot_mrt_multicast_unicast {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m : Fin M) (k : Fin (K m)) (u : Fin U) :
    ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
      unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω‖ ^ 2
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      pDl u * (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u := by
  rcases hH with ⟨hN, hL, _, _, _, htau_ge, _, _, hβ, hη, hpUl, hpDl, _, _, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hβ0 : ∀ n v, 0 ≤ beta n v := fun n v ↦ (hβ n v).le
  have hη0 : ∀ r j n, 0 ≤ eta r j n := fun r j n ↦ (hη r j n).le
  have hp0 : ∀ v, 0 ≤ pUl v := fun v ↦ (hpUl v).le
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hθ_pos : 0 < thetaSum tau pUl sigmaUlSq beta u := thetaSum_pos hN htau hpUl hσUl hβ u
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let cU := Real.sqrt (pDl u / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta u))
  have hcU_sq : cU ^ 2 = pDl u / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta u) :=
    Real.sq_sqrt (div_nonneg (hpDl u).le (mul_pos hL_pos hθ_pos).le)
  have hv_eq : ∀ ω, unicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω =
      (cU : ℂ) • unicastChannelHat beta pUl sigmaUlSq Phi u ω :=
    fun ω ↦ unicastPrecode_mrt_eq sigmaDlSq (fun v ↦ (hpDl v).le) hβ0 hp0 hσUl hPhi u ω
  have ht_block : (multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      eta m k) =
      (fun b : BlockType N L U M K (Sum.inr m) ↦ fun i ↦
        (Real.sqrt (eta m k (rauOf N L i)) : ℂ) * b.1 k i) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inr m) := by
    funext ω; exact multicastChannel_eq_block eta Phi m k ω
  have hvu_block : (unicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u) =
      (fun b : BlockType N L U M K (Sum.inl u) ↦
        (cU : ℂ) • unicastBlockHatLocal tau (fun n ↦ beta n u) (pUl u) sigmaUlSq b) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inl u) := by
    funext ω; rw [hv_eq ω, unicastChannelHat_eq_blockLocal]; rfl
  have hf1 : Measurable (fun b : BlockType N L U M K (Sum.inr m) ↦ fun i ↦
      (Real.sqrt (eta m k (rauOf N L i)) : ℂ) * b.1 k i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst))
  have hf2 : Measurable (fun b : BlockType N L U M K (Sum.inl u) ↦
      (cU : ℂ) • unicastBlockHatLocal tau (fun n ↦ beta n u) (pUl u) sigmaUlSq b) := by
    refine Measurable.const_smul (Measurable.of_eval fun i ↦ measurable_const.mul ?_) (cU : ℂ)
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hind := ((indepFun_blockProjection_inl_inr hσUl.le hPhi u m).symm).comp hf1 hf2
  rw [← ht_block, ← hvu_block] at hind
  have htmk_law := hasLaw_multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hη0 sigmaUlSq m k
  have hvu_law := hasLaw_unicastChannelHat (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hβ0 hp0 hσUl hPhi u
  have hlam0 : ∀ n, 0 ≤ lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) := fun n ↦
    (lambdaCoeff_pos htau (hpUl u) hσUl (hβ n u)).le
  have hvu2 : ∀ i : Fin (N * L),
      Integrable (fun ω ↦ ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2) μ ∧
      ∫ ω, ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2 ∂μ =
        cU ^ 2 * lambdaCoeff tau (pUl u) sigmaUlSq (beta (rauOf N L i) u) := fun i ↦ by
    have hi := integral_norm_sq_coord_of_hasLaw_antennaCov hlam0 hvu_law i
    have hpt : (fun ω ↦ ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2) =
        fun ω ↦ cU ^ 2 * ‖unicastChannelHat beta pUl sigmaUlSq Phi u ω i‖ ^ 2 := by
      funext ω; rw [hv_eq ω]; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, integral_const_mul, hi.2]
    exact ⟨hi.1.const_mul _, rfl⟩
  have hres := integral_dotProduct_of_indepFun_left_diagonal (fun i ↦ hη0 m k (rauOf N L i))
    htmk_law (measurable_unicastPrecode .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi
      u).aemeasurable
    (fun i ↦ (hvu2 i).1) hind
  rw [hres.2.2.2]
  have hsub : ∀ i : Fin (N * L), eta m k (rauOf N L i) *
      ∫ ω, ‖unicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω i‖ ^ 2 ∂μ =
      cU ^ 2 * (eta m k (rauOf N L i) *
        lambdaCoeff tau (pUl u) sigmaUlSq (beta (rauOf N L i) u)) := fun i ↦ by
    rw [(hvu2 i).2]; ring
  dsimp only [μ] at hsub
  simp_rw [hsub, ← Finset.mul_sum]
  rw [sum_fin_mul_rauOf (f := fun n ↦ eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)),
    hcU_sq]
  have hθne : thetaSum tau pUl sigmaUlSq beta u ≠ 0 := hθ_pos.ne'
  have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
  field_simp [hLne, hθne]

private lemma integral_dot_mrt_multicast_cross {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m r : Fin M) (k : Fin (K m)) (hmr : r ≠ m) :
    ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
      multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω‖ ^ 2
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      qDl r * (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r := by
  rcases hH with ⟨hN, hL, _, _, hK, htau_ge, _, _, _, hη, _, _, hqUl, hqDl, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hη0 : ∀ g j n, 0 ≤ eta g j n := fun g j n ↦ (hη g j n).le
  have hq0 : ∀ g j, 0 ≤ qUl g j := fun g j ↦ (hqUl g j).le
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hυ_pos : 0 < upsilonSum tau qUl sigmaUlSq eta r :=
    upsilonSum_pos hN htau hK hqUl hσUl hη r
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let cM := Real.sqrt (qDl r / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta r))
  have hcM_sq : cM ^ 2 = qDl r / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta r) :=
    Real.sq_sqrt (div_nonneg (hqDl r).le (mul_pos hL_pos hυ_pos).le)
  have hw_eq : ∀ ω, multicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω =
      (cM : ℂ) • multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω :=
    fun ω ↦ multicastPrecode_mrt_eq sigmaDlSq (fun g ↦ (hqDl g).le) hη0 hq0 hσUl hPhi r ω
  have ht_block : (multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      eta m k) =
      (fun b : BlockType N L U M K (Sum.inr m) ↦ fun i ↦
        (Real.sqrt (eta m k (rauOf N L i)) : ℂ) * b.1 k i) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inr m) := by
    funext ω; exact multicastChannel_eq_block eta Phi m k ω
  have hwr_block : (multicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r) =
      (fun b : BlockType N L U M K (Sum.inr r) ↦
        (cM : ℂ) • multicastBlockGroupHatLocal tau (eta r) (qUl r) sigmaUlSq b) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inr r) := by
    funext ω; rw [hw_eq ω, multicastGroupChannelHat_eq_blockLocal]; rfl
  have hf1 : Measurable (fun b : BlockType N L U M K (Sum.inr m) ↦ fun i ↦
      (Real.sqrt (eta m k (rauOf N L i)) : ℂ) * b.1 k i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst))
  have hf2 : Measurable (fun b : BlockType N L U M K (Sum.inr r) ↦
      (cM : ℂ) • multicastBlockGroupHatLocal tau (eta r) (qUl r) sigmaUlSq b) := by
    refine Measurable.const_smul (Measurable.of_eval fun i ↦ measurable_const.mul ?_) (cM : ℂ)
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hind := (indepFun_blockProjection_inr_inr hσUl.le hPhi hmr).comp hf1 hf2
  rw [← ht_block, ← hwr_block] at hind
  have htmk_law := hasLaw_multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hη0 sigmaUlSq m k
  have hwr_law := hasLaw_multicastGroupChannelHat (N := N) (L := L) (U := U) (M := M) (K := K)
    (tau := tau) hη0 hq0 hσUl hPhi r
  have hμ0 : ∀ n, 0 ≤ muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq := fun n ↦
    (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j n) hσUl).le
  have hwr2 : ∀ i : Fin (N * L),
      Integrable (fun ω ↦ ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2) μ ∧
      ∫ ω, ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2 ∂μ =
        cM ^ 2 * muCoeff tau (qUl r) (fun j ↦ eta r j (rauOf N L i)) sigmaUlSq := fun i ↦ by
    have hi := integral_norm_sq_coord_of_hasLaw_antennaCov hμ0 hwr_law i
    have hpt : (fun ω ↦ ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2) =
        fun ω ↦ cM ^ 2 * ‖multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω i‖ ^ 2 := by
      funext ω; rw [hw_eq ω]; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, integral_const_mul, hi.2]
    exact ⟨hi.1.const_mul _, rfl⟩
  have hres := integral_dotProduct_of_indepFun_left_diagonal (fun i ↦ hη0 m k (rauOf N L i))
    htmk_law (measurable_multicastPrecode .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi
      r).aemeasurable
    (fun i ↦ (hwr2 i).1) hind
  rw [hres.2.2.2]
  have hsub : ∀ i : Fin (N * L), eta m k (rauOf N L i) *
      ∫ ω, ‖multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω i‖ ^ 2 ∂μ =
      cM ^ 2 * (eta m k (rauOf N L i) *
        muCoeff tau (qUl r) (fun j ↦ eta r j (rauOf N L i)) sigmaUlSq) := fun i ↦ by
    rw [(hwr2 i).2]; ring
  dsimp only [μ] at hsub
  simp_rw [hsub, ← Finset.mul_sum]
  rw [sum_fin_mul_rauOf (f := fun n ↦
    eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq), hcM_sq]
  have hυne : upsilonSum tau qUl sigmaUlSq eta r ≠ 0 := hυ_pos.ne'
  have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
  field_simp [hLne, hυne]

/-- Exact finite-`(N, L)` closed-form multicast UatF SINR theorem for MRT precoding. -/
theorem multicastSINR_mrt_eq {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m : Fin M) (k : Fin (K m)) :
    multicastSINR .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      exactMulticastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  have hH' := hH
  rcases hH with ⟨hN, hL, _, _, hK, htau_ge, _, _, _, hη, _, _, hqUl, hqDl, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hη0 : ∀ r j n, 0 ≤ eta r j n := fun r j n ↦ (hη r j n).le
  have hq0 : ∀ r j, 0 ≤ qUl r j := fun r j ↦ (hqUl r j).le
  have hqDl0 : ∀ r, 0 ≤ qDl r := fun r ↦ (hqDl r).le
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hυ_pos : 0 < upsilonSum tau qUl sigmaUlSq eta m :=
    upsilonSum_pos hN htau hK hqUl hσUl hη m
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let cM := Real.sqrt (qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m))
  have hcM_sq : cM ^ 2 = qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) :=
    Real.sq_sqrt (div_nonneg (hqDl0 m) (mul_pos hL_pos hυ_pos).le)
  let hatF : UplinkSampleSpace N L U M K tau →
      (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) :=
    fun ω ↦ (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
      fun r ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω)
  have hhatF_meas : Measurable hatF :=
    (Measurable.of_eval fun v ↦ measurable_unicastChannelHat beta pUl sigmaUlSq Phi v).prodMk
      (Measurable.of_eval fun r ↦ measurable_multicastGroupChannelHat eta qUl sigmaUlSq Phi r)
  have hw_eq : ∀ ω, multicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω =
      (cM : ℂ) • multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω :=
    fun ω ↦ multicastPrecode_mrt_eq sigmaDlSq hqDl0 hη0 hq0 hσUl hPhi m ω
  have hξ0 : ∀ n, 0 ≤ xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k := fun n ↦
    (xiCoeff_pos htau (hqUl m) (fun j ↦ hη m j n) hσUl k).le
  have hμ0 : ∀ n, 0 ≤ muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq := fun n ↦
    (muCoeff_pos htau (hK m) (hqUl m) (fun j ↦ hη m j n) hσUl).le
  let wRatioN : Fin N → ℝ := fun n ↦
    Real.sqrt ((tau : ℝ) * qUl m k) * eta m k n /
      ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n
  have hS_pos : ∀ n : Fin N, 0 < ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n := fun n ↦ by
    have : Nonempty (Fin (K m)) := Fin.pos_iff_nonempty.mp (hK m)
    exact Finset.sum_pos (fun j _ ↦ by
      have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
      have hqj := hqUl m j
      have hηj := hη m j n
      positivity) Finset.univ_nonempty
  have hD_pos : ∀ n : Fin N,
      0 < sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n := fun n ↦
    add_pos hσUl (hS_pos n)
  have hwRatio_eq : ∀ n : Fin N,
      wRatioN n * muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq =
        Real.sqrt (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) := fun n ↦ by
    have hS : ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n ≠ 0 := (hS_pos n).ne'
    have hD : sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n ≠ 0 := (hD_pos n).ne'
    have hSn : 0 < ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n := hS_pos n
    have hDn : 0 < sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n := hD_pos n
    have hqmk : 0 < qUl m k := hqUl m k
    have hηmk : 0 < eta m k n := hη m k n
    have hτ : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
    rw [xiCoeff_def, muCoeff_def]
    have hleft : wRatioN n *
        ((∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) ^ 2 /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n)) =
        (Real.sqrt ((tau : ℝ) * qUl m k) * eta m k n *
          ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) := by
      dsimp only [wRatioN]; field_simp [hS, hD]
    have hright : Real.sqrt (((tau : ℝ) * qUl m k * eta m k n ^ 2 /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n)) *
        ((∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) ^ 2 /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n))) =
        (Real.sqrt ((tau : ℝ) * qUl m k) * eta m k n *
          ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) := by
      have harg : ((tau : ℝ) * qUl m k * eta m k n ^ 2 /
            (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n)) *
          ((∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) ^ 2 /
            (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n)) =
          (Real.sqrt ((tau : ℝ) * qUl m k) * eta m k n *
            (∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n) /
            (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j n)) ^ 2 := by
        have hd := (hD_pos n).ne'
        field_simp [hd]
        rw [Real.sq_sqrt (by positivity)]
      rw [harg, Real.sqrt_sq (by positivity)]
    exact hleft.trans hright.symm
  have htmk_hat_eq : ∀ ω,
      multicastUserChannelHat (K := K) (tau := tau) eta qUl sigmaUlSq Phi m k ω =
        fun i ↦ (wRatioN (rauOf N L i) : ℂ) *
          multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i := fun ω ↦ by
    ext i
    rw [multicastUserChannelHat_apply, multicastGroupChannelHat_apply, kappaCoeff_def]
    have hS : ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i) ≠ 0 :=
      (hS_pos (rauOf N L i)).ne'
    have hD : sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i) ≠ 0 :=
      (hD_pos (rauOf N L i)).ne'
    have hreal :
        Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) /
            (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)) =
          wRatioN (rauOf N L i) *
            ((∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)) /
              (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i))) := by
      dsimp only [wRatioN]; field_simp [hS, hD]
    rw [hreal, Complex.ofReal_mul, mul_assoc]
  have htm_hat_law : HasLaw (multicastGroupChannelHat (K := K) (tau := tau)
      eta qUl sigmaUlSq Phi m)
      (properComplexGaussianMeasure 0
        (antennaCov N L (fun n ↦ muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq))) μ :=
    hasLaw_multicastGroupChannelHat hη0 hq0 hσUl hPhi m
  have hZ1_moms := integral_weighted_sqNorm_of_diagonal (fun i ↦ hμ0 (rauOf N L i))
    htm_hat_law (fun i ↦ wRatioN (rauOf N L i))
  have hZ1_dot_eq :
      (fun ω ↦ star (fun i ↦ (wRatioN (rauOf N L i) : ℂ) *
          multicastGroupChannelHat (K := K) (tau := tau) eta qUl sigmaUlSq Phi m ω i) ⬝ᵥ
        ((cM : ℂ) • multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω)) =
      fun ω ↦ ((cM * ∑ i : Fin (N * L), wRatioN (rauOf N L i) *
        ‖multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i‖ ^ 2 : ℝ) : ℂ) := by
    funext ω
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def,
      map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : star (multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) *
        multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i =
        ((‖multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change (wRatioN (rauOf N L i) : ℂ) *
        star (multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) *
        ((cM : ℂ) * multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) = _
    calc (wRatioN (rauOf N L i) : ℂ) *
          star (multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) *
          ((cM : ℂ) * multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i)
        = (cM : ℂ) * ((wRatioN (rauOf N L i) : ℂ) *
            (star (multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) *
              multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i)) := by ring
      _ = _ := by rw [hmul]
  have hZ1_sq_eq :
      (fun ω ↦ ‖star (fun i ↦ (wRatioN (rauOf N L i) : ℂ) *
          multicastGroupChannelHat (K := K) (tau := tau) eta qUl sigmaUlSq Phi m ω i) ⬝ᵥ
        ((cM : ℂ) • multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω)‖ ^ 2) =
      fun ω ↦ cM ^ 2 * (∑ i : Fin (N * L), wRatioN (rauOf N L i) *
        ‖multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i‖ ^ 2) ^ 2 := by
    funext ω
    rw [congrFun hZ1_dot_eq ω, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hZ1_sq_int :
      Integrable (fun ω ↦ ‖star (fun i ↦ (wRatioN (rauOf N L i) : ℂ) *
          multicastGroupChannelHat (K := K) (tau := tau) eta qUl sigmaUlSq Phi m ω i) ⬝ᵥ
        ((cM : ℂ) • multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω)‖ ^ 2) μ := by
    rw [hZ1_sq_eq]; exact hZ1_moms.1.const_mul _
  have hV2m : ∀ i : Fin (N * L),
      Integrable (fun ω ↦ ‖((cM : ℂ) • multicastGroupChannelHat (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m ω) i‖ ^ 2) μ ∧
      ∫ ω, ‖((cM : ℂ) • multicastGroupChannelHat (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m ω) i‖ ^ 2 ∂μ =
        cM ^ 2 * muCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq := fun i ↦ by
    have hi := integral_norm_sq_coord_of_hasLaw_antennaCov hμ0 htm_hat_law i
    have hpt : (fun ω ↦ ‖((cM : ℂ) • multicastGroupChannelHat (K := K) (tau := tau)
        eta qUl sigmaUlSq Phi m ω) i‖ ^ 2) =
        fun ω ↦ cM ^ 2 * ‖multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i‖ ^ 2 := by
      funext ω; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hpt, integral_const_mul, hi.2]
    exact ⟨hi.1.const_mul _, rfl⟩
  have htmk_split : ∀ ω : UplinkSampleSpace N L U M K tau, multicastChannel eta m k ω =
      (fun i ↦ (wRatioN (rauOf N L i) : ℂ) *
        multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) +
      multicastUserChannelError eta qUl sigmaUlSq Phi m k ω := fun ω ↦ by
    ext i
    rw [Pi.add_apply, multicastUserChannelError_def, Pi.sub_apply,
      ← congrFun (htmk_hat_eq ω) i]
    ring
  have herr_law : HasLaw (multicastUserChannelError (K := K) (tau := tau)
      eta qUl sigmaUlSq Phi m k)
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦
        ((eta m k (rauOf N L i) - xiCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i))
          sigmaUlSq k : ℝ) : ℂ))) μ :=
    hasLaw_multicastUserChannelError hη0 hq0 hσUl hPhi m k
  have herr0 : ∀ i, 0 ≤ eta m k (rauOf N L i) -
      xiCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq k := fun i ↦ by
    rw [xiCoeff_def]
    have hden_pos := hD_pos (rauOf N L i)
    have hnn : ∀ j : Fin (K m), 0 ≤ (tau : ℝ) * qUl m j * eta m j (rauOf N L i) := fun j ↦ by
      have ht : (0 : ℝ) ≤ tau := Nat.cast_nonneg _
      have hqj := hq0 m j
      have hηj := hη0 m j (rauOf N L i)
      positivity
    have hle : (tau : ℝ) * qUl m k * eta m k (rauOf N L i) ≤
        ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i) :=
      Finset.single_le_sum (f := fun j : Fin (K m) ↦ (tau : ℝ) * qUl m j * eta m j (rauOf N L i))
        (fun j _ ↦ hnn j) (Finset.mem_univ k)
    rw [sub_nonneg, div_le_iff₀ hden_pos]
    nlinarith [hη0 m k (rauOf N L i)]
  have hA_meas : Measurable (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦
      fun i ↦ (wRatioN (rauOf N L i) : ℂ) * p.2 m i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply m).comp measurable_snd))
  have hV_meas : Measurable (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦
      (cM : ℂ) • p.2 m) :=
    ((measurable_pi_apply m).comp measurable_snd).const_smul (cM : ℂ)
  have hself := integral_norm_add_dotProduct_sq_of_indepFun herr0 herr_law hhatF_meas
    (indepFun_multicastUserChannelError_of_hatChannels (L := L) (beta := beta) (pUl := pUl)
      hη0 hq0 hσUl hPhi m k id measurable_id)
    hA_meas hV_meas hZ1_sq_int (fun i ↦ (hV2m i).1)
  dsimp only [hatF] at hself
  let Ssqrt : ℝ := ∑ n : Fin N, Real.sqrt (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
    muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)
  have hSsqrt_eq : (∑ i : Fin (N * L), wRatioN (rauOf N L i) *
      muCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq) = (L : ℝ) * Ssqrt := by
    simp_rw [hwRatio_eq]
    exact sum_fin_mul_rauOf (f := fun n ↦
      Real.sqrt (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq))
  have hsig_val : ‖∫ ω, star (multicastChannel eta m k ω) ⬝ᵥ
      multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω ∂μ‖ ^ 2 =
      (L : ℝ) * qDl m * Ssqrt ^ 2 / upsilonSum tau qUl sigmaUlSq eta m := by
    simp_rw [hw_eq, htmk_split]
    rw [hself.2.2.1, hZ1_dot_eq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, integral_const_mul, hZ1_moms.2.1, hSsqrt_eq, mul_pow, hcM_sq]
    have hυne : upsilonSum tau qUl sigmaUlSq eta m ≠ 0 := hυ_pos.ne'
    have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
    field_simp [hLne, hυne]
  have hself_sq : ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
      multicastPrecode .mrt (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω‖ ^ 2 ∂μ =
      (L : ℝ) * qDl m * Ssqrt ^ 2 / upsilonSum tau qUl sigmaUlSq eta m +
        qDl m * (∑ n : Fin N, eta m k n *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) /
          upsilonSum tau qUl sigmaUlSq eta m := by
    simp_rw [hw_eq, htmk_split]
    rw [hself.2.2.2, hZ1_sq_eq, integral_const_mul, hZ1_moms.2.2, hSsqrt_eq]
    have hsum2 : (∑ i : Fin (N * L), (wRatioN (rauOf N L i) *
        muCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq) ^ 2) =
        (L : ℝ) * ∑ n : Fin N, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq := by
      have hsq : ∀ n : Fin N, (wRatioN n * muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) ^ 2 =
          xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
            muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq := fun n ↦ by
        rw [hwRatio_eq, Real.sq_sqrt (mul_nonneg (hξ0 n) (hμ0 n))]
      simp_rw [hsq]
      exact sum_fin_mul_rauOf (f := fun n ↦
        xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)
    have hsum3 : (∑ i : Fin (N * L), (eta m k (rauOf N L i) -
        xiCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq k) *
        ∫ ω, ‖((cM : ℂ) • multicastGroupChannelHat (K := K) (tau := tau)
          eta qUl sigmaUlSq Phi m ω) i‖ ^ 2 ∂μ) =
        cM ^ 2 * ((L : ℝ) * ∑ n : Fin N, (eta m k n -
          xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) := by
      have hsub : ∀ i : Fin (N * L), (eta m k (rauOf N L i) -
          xiCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq k) *
          ∫ ω, ‖((cM : ℂ) • multicastGroupChannelHat (K := K) (tau := tau)
            eta qUl sigmaUlSq Phi m ω) i‖ ^ 2 ∂μ =
          cM ^ 2 * ((eta m k (rauOf N L i) -
            xiCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq k) *
            muCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq) := fun i ↦ by
        rw [(hV2m i).2]; ring
      simp_rw [hsub, ← Finset.mul_sum]
      rw [sum_fin_mul_rauOf (f := fun n ↦ (eta m k n -
        xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)]
    rw [hsum2, hsum3, hcM_sq]
    have hυne : upsilonSum tau qUl sigmaUlSq eta m ≠ 0 := hυ_pos.ne'
    have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
    have hcomb : (∑ n : Fin N, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) +
        (∑ n : Fin N, (eta m k n -
          xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) *
          muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) =
        ∑ n : Fin N, eta m k n * muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    calc qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) *
          (((L : ℝ) * Ssqrt) ^ 2 + (L : ℝ) * ∑ n : Fin N,
            xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
            muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) +
          qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) *
            ((L : ℝ) * ∑ n : Fin N, (eta m k n -
              xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) *
              muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)
        = qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) * (((L : ℝ) * Ssqrt) ^ 2) +
          qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) * ((L : ℝ) *
            ((∑ n : Fin N, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
              muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) +
              ∑ n : Fin N, (eta m k n -
                xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) *
                muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)) := by ring
      _ = _ := by rw [hcomb]; field_simp [hLne, hυne]
  rw [multicastSINR_def, uatfMulticastSINR_def, exactMulticastSINR_mrt_def]
  have hsum_u :
      (∑ u : Fin U, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
          unicastPrecode .mrt (L := L) (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω‖ ^ 2 ∂μ) =
        ∑ u : Fin U, pDl u *
          (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
          thetaSum tau pUl sigmaUlSq beta u :=
    Finset.sum_congr rfl fun u _ ↦ integral_dot_mrt_multicast_unicast hH' m k u
  have hsum_r :
      (∑ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
          multicastPrecode .mrt (L := L) (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω‖ ^ 2 ∂μ) =
        (L : ℝ) * qDl m * Ssqrt ^ 2 / upsilonSum tau qUl sigmaUlSq eta m +
          ∑ r : Fin M, qDl r *
            (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
            upsilonSum tau qUl sigmaUlSq eta r := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), hself_sq]
    have herase :
        (∑ r ∈ Finset.univ.erase m, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
            multicastPrecode .mrt (L := L) (K := K) (tau := tau)
              beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi r ω‖ ^ 2 ∂μ) =
          ∑ r ∈ Finset.univ.erase m, qDl r *
            (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
            upsilonSum tau qUl sigmaUlSq eta r :=
      Finset.sum_congr rfl fun r hr ↦
        integral_dot_mrt_multicast_cross hH' m r k (Finset.mem_erase.mp hr).1
    rw [herase]
    have htot := Finset.add_sum_erase Finset.univ (fun r ↦ qDl r *
        (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) (Finset.mem_univ m)
    linarith
  rw [hsig_val, hsum_u, hsum_r]
  congr 1
  ring

end Papers.arxiv_2203_04547
