module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v1), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TraceInverse
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Papers.arxiv_2205_15615.SystemModel
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# CRB-Rate Tradeoff Region, Extreme Boundary Points, and Problems `(P1)`/`(P1.1)`

This module formalizes the Cramér--Rao bound (CRB) versus multicast rate tradeoff region
`\mathcal{C}(P)`, its rate-maximization and CRB-minimization extreme points, the CRB-constrained
rate maximization problem `(P1)`, its epigraph reformulation `(P1.1)`, and the complete Pareto
boundary characterization of `\mathcal{C}(P)` under standard Lean axioms.

## Main declarations

* `MulticastISACChannel.feasibleCovs`, `MulticastISACChannel.crRegion`,
  `MulticastISACChannel.mem_crRegion_iff_posDef`,
  `MulticastISACChannel.crRegion_upward_rightward_closed`,
  `MulticastISACChannel.convex_crRegion`: power-constrained positive semidefinite covariance set,
  achievable CRB-rate tradeoff region, positive-definite characterization, monotonicity, and
  convexity.
* `MulticastISACChannel.maxRate`, `MulticastISACChannel.isCompact_feasibleCovs`,
  `MulticastISACChannel.exists_rateMaxCov`, `MulticastISACChannel.rate_le_maxRate`,
  `MulticastISACChannel.crbCom`, `MulticastISACChannel.exists_rateMaxCov_crb_eq_crbCom`,
  `MulticastISACChannel.crbCom_le_of_isMaxRate`: multicast rate maximization problem, compactness
  of the feasible covariance set, attainment of `maxRate`, and minimum achievable CRB `crbCom` among
  rate-maximizing covariances.
* `MulticastISACChannel.sensingCov`, `MulticastISACChannel.crbMin`,
  `MulticastISACChannel.sensingRate`, `MulticastISACChannel.sensingRate_eq_logb`,
  `MulticastISACChannel.crbMin_le_crb`, `MulticastISACChannel.crb_eq_crbMin_iff`,
  `MulticastISACChannel.crbMin_lt_crbCom_iff_sensingRate_lt_maxRate`: isotropic sensing covariance,
  minimum CRB `crbMin`, uniqueness of the CRB-minimizing covariance, and strict-tradeoff
  equivalence between `crbMin < crbCom` and `sensingRate < maxRate`.
* `MulticastISACChannel.IsP1Feasible`, `MulticastISACChannel.p1OptRate`,
  `MulticastISACChannel.crbTraceBound`, `MulticastISACChannel.IsP11Feasible`,
  `MulticastISACChannel.exists_p11Slater`, `MulticastISACChannel.isCompact_p11CovSet`,
  `MulticastISACChannel.exists_p11Optimal`, `MulticastISACChannel.exists_p1Optimal`,
  `MulticastISACChannel.p1_equiv_p11`, `MulticastISACChannel.p1BoundaryPoint_mem_crRegion`,
  `MulticastISACChannel.p1OptRate_mono`, `MulticastISACChannel.p1OptRate_strictMonoOn_crb`,
  `MulticastISACChannel.mem_crRegion_iff_p1OptRate`,
  `MulticastISACChannel.isParetoOptimal_crRegion_iff`: CRB-constrained rate maximization `(P1)`,
  epigraph reformulation `(P1.1)`, Slater condition, compactness, attainment, equivalence, and
  exact characterization of the Pareto boundary of `\mathcal{C}(P)`.

## Source correspondence

Corresponds to Section III-A and the Section III-B `(P1)`/`(P1.1)` setup of Zixiang Ren, Xianxin
Song, Yuan Fang, Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast
Channel with ISAC* (`arXiv:2205.15615v1`):
* C-R region `\mathcal{C}(P)`: `MulticastISACChannel.crRegion` and
  `MulticastISACChannel.convex_crRegion`.
* Rate maximization problem and `(\mathrm{CRB}_{\mathrm{com}}, R_{\max})`:
  `MulticastISACChannel.maxRate` and `MulticastISACChannel.crbCom`.
* CRB minimization problem and `(\mathrm{CRB}_{\min}, R_{\mathrm{sen}})`:
  `MulticastISACChannel.sensingCov`, `MulticastISACChannel.crbMin`,
  `MulticastISACChannel.sensingRate`, `MulticastISACChannel.crbMin_le_crb`, and
  `MulticastISACChannel.crb_eq_crbMin_iff`.
* Problems `(P1)` and `(P1.1)` and Pareto boundary (with
  `\Gamma = \bar{\Gamma} L / (N_r \sigma_r^2)` in `MulticastISACChannel.crbTraceBound`, where the
  source writes `N` for `N_r`):
  `MulticastISACChannel.IsP1Feasible`, `MulticastISACChannel.p1OptRate`,
  `MulticastISACChannel.IsP11Feasible`, `MulticastISACChannel.exists_p11Slater`,
  `MulticastISACChannel.p1_equiv_p11`, and `MulticastISACChannel.isParetoOptimal_crRegion_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix Filter
open scoped ComplexOrder Kronecker MatrixOrder Topology

namespace MulticastISACChannel

/-! ### 1. Achievable CRB--Rate Tradeoff Region -/

/-- Set of transmit covariance matrices `Sx ⪰ 0` satisfying the transmit power budget
`Re(tr(Sx)) ≤ P`. -/
def feasibleCovs (ch : MulticastISACChannel) : Set (Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
  {Sx | Sx.PosSemidef ∧ ch.powerTrace Sx ≤ ch.power}

theorem feasibleCovs_def (ch : MulticastISACChannel) :
    ch.feasibleCovs = {Sx | Sx.PosSemidef ∧ ch.powerTrace Sx ≤ ch.power} :=
  rfl

@[simp, grind =]
theorem mem_feasibleCovs_iff (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    Sx ∈ ch.feasibleCovs ↔ Sx.PosSemidef ∧ ch.powerTrace Sx ≤ ch.power :=
  Iff.rfl

/-- Achievable CRB--rate tradeoff region `\mathcal{C}(P)` consisting of all pairs `(Γhat, Rhat)`
simultaneously achievable by some feasible transmit covariance matrix. -/
def crRegion (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) : Set (ℝ × ℝ) :=
  {p | ∃ Sx ∈ ch.feasibleCovs, ch.crb Sx ≤ ↑p.1 ∧ p.2 ≤ ch.rate hK Sx}

theorem crRegion_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) :
    ch.crRegion hK = {p | ∃ Sx ∈ ch.feasibleCovs, ch.crb Sx ≤ ↑p.1 ∧ p.2 ≤ ch.rate hK Sx} :=
  rfl

@[simp, grind =]
theorem mem_crRegion_iff (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) (p : ℝ × ℝ) :
    p ∈ ch.crRegion hK ↔ ∃ Sx ∈ ch.feasibleCovs, ch.crb Sx ≤ ↑p.1 ∧ p.2 ≤ ch.rate hK Sx :=
  Iff.rfl

private lemma posDef_of_posSemidef_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosSemidef) (hu : IsUnit S) : S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS.isHermitian fun x hx ↦ ?_
  rw [RCLike.pos_iff]
  refine ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
    (hS.isHermitian.star_dotProduct_mulVec_comm x x)⟩
  refine lt_of_le_of_ne (hS.re_dotProduct_nonneg x) fun heq ↦ hx ?_
  classical
  let R : Matrix n n ℂ := CFC.sqrt S
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hdot : star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = star x ⬝ᵥ (S *ᵥ x) := by
    rw [star_mulVec, hR.eq, dotProduct_mulVec, vecMul_vecMul, hRR, dotProduct_mulVec]
  have hRx_zero : R *ᵥ x = 0 := by
    have hre : (star (R *ᵥ x) ⬝ᵥ (R *ᵥ x)).re = 0 := by
      change 0 = (star x ⬝ᵥ (S *ᵥ x)).re at heq
      rw [hdot, ← heq]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def] at hre
    simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at hre
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _] at hre
    ext i
    exact Complex.normSq_eq_zero.mp (hre i (Finset.mem_univ i))
  have hSx_zero : S *ᵥ x = 0 := by rw [← hRR, ← mulVec_mulVec, hRx_zero, mulVec_zero]
  obtain ⟨Sinv, hSinv⟩ := hu.exists_left_inv
  calc
    x = (1 : Matrix n n ℂ) *ᵥ x := (one_mulVec x).symm
    _ = (Sinv * S) *ᵥ x := by rw [hSinv]
    _ = Sinv *ᵥ (S *ᵥ x) := (mulVec_mulVec x Sinv S).symm
    _ = 0 := by rw [hSx_zero, mulVec_zero]

theorem crb_le_coe_iff_of_posSemidef (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) (Γhat : ℝ) :
    ch.crb Sx ≤ ↑Γhat ↔ Sx.PosDef ∧ ch.crbReal Sx ≤ Γhat := by
  classical
  rw [ch.crb_def Sx]
  split_ifs with hu
  · rw [WithTop.coe_le_coe]
    exact ⟨fun h ↦ ⟨posDef_of_posSemidef_of_isUnit hSx hu, h⟩, fun h ↦ h.2⟩
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff, not_and]
    exact fun hPos ↦ absurd hPos.isUnit hu

/-- Membership in `ch.crRegion hK` is equivalently witnessed by a positive-definite transmit
covariance matrix `Sx ≻ 0` satisfying `ch.powerTrace Sx ≤ ch.power`, `ch.crbReal Sx ≤ p.1`,
and `p.2 ≤ ch.rate hK Sx`. -/
theorem mem_crRegion_iff_posDef (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (p : ℝ × ℝ) :
    p ∈ ch.crRegion hK ↔
      ∃ Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ,
        Sx.PosDef ∧ ch.powerTrace Sx ≤ ch.power ∧
          ch.crbReal Sx ≤ p.1 ∧ p.2 ≤ ch.rate hK Sx := by
  rw [mem_crRegion_iff]
  constructor
  · rintro ⟨Sx, hFeas, hCrb, hRate⟩
    rw [mem_feasibleCovs_iff] at hFeas
    obtain ⟨hPos, hCrbReal⟩ := (ch.crb_le_coe_iff_of_posSemidef hFeas.1 p.1).mp hCrb
    exact ⟨Sx, hPos, hFeas.2, hCrbReal, hRate⟩
  · rintro ⟨Sx, hPos, hPow, hCrbReal, hRate⟩
    refine ⟨Sx, (ch.mem_feasibleCovs_iff Sx).mpr ⟨hPos.posSemidef, hPow⟩, ?_, hRate⟩
    rw [ch.crb_eq_coe_of_posDef hPos, WithTop.coe_le_coe]
    exact hCrbReal

/-- The achievable CRB--rate region is closed under increasing the CRB threshold and decreasing
the rate threshold. -/
theorem crRegion_upward_rightward_closed (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {p q : ℝ × ℝ} (hp : p ∈ ch.crRegion hK) (h1 : p.1 ≤ q.1) (h2 : q.2 ≤ p.2) :
    q ∈ ch.crRegion hK := by
  rw [mem_crRegion_iff] at hp ⊢
  obtain ⟨Sx, hFeas, hCrb, hRate⟩ := hp
  exact ⟨Sx, hFeas, le_trans hCrb (WithTop.coe_le_coe.mpr h1), le_trans h2 hRate⟩

private lemma posDef_convex_comb_complex {n : Type*}
    {B₁ B₂ : Matrix n n ℂ} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • B₁ + b • B₂).PosDef := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_smul, zero_add]
    exact hB₂.smul (by linarith)
  · exact (hB₁.smul ha_pos).add_posSemidef (hB₂.posSemidef.smul hb)

private lemma logb_two_one_add_concave {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.logb 2 (1 + x) + b * Real.logb 2 (1 + y) ≤
      Real.logb 2 (1 + (a * x + b * y)) := by
  have h_log := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 + x ∈ Set.Ioi (0 : ℝ) by rw [Set.mem_Ioi]; linarith)
    (show 1 + y ∈ Set.Ioi (0 : ℝ) by rw [Set.mem_Ioi]; linarith) ha hb hab
  rw [show a • (1 + x) + b • (1 + y) = 1 + (a * x + b * y) by simp only [smul_eq_mul]; linarith]
    at h_log
  simp only [Real.logb]
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right h_log (Real.log_pos one_lt_two).le

/-- Convexity of the achievable CRB--rate tradeoff region `\mathcal{C}(P)`. -/
theorem convex_crRegion (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) (hσr : 0 ≤ ch.sigmaRSq) :
    Convex ℝ (ch.crRegion hK) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_crRegion_iff_posDef] at hp₁ hp₂ ⊢
  obtain ⟨Sx₁, hPos₁, hPow₁, hCrb₁, hRate₁⟩ := hp₁
  obtain ⟨Sx₂, hPos₂, hPow₂, hCrb₂, hRate₂⟩ := hp₂
  refine ⟨a • Sx₁ + b • Sx₂, posDef_convex_comb_complex hPos₁ hPos₂ ha hb hab, ?_, ?_, ?_⟩
  · rw [powerTrace_add, powerTrace_smul, powerTrace_smul]
    calc
      a * ch.powerTrace Sx₁ + b * ch.powerTrace Sx₂
          ≤ a * ch.power + b * ch.power :=
            add_le_add (mul_le_mul_of_nonneg_left hPow₁ ha) (mul_le_mul_of_nonneg_left hPow₂ hb)
      _ = ch.power := by linear_combination ch.power * hab
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    have h_mul := mul_le_mul_of_nonneg_left
      (Matrix.PosDef.trace_inv_convex_comb_le hPos₁ hPos₂ ha hb hab)
      (show 0 ≤ (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples by positivity)
    calc
      ch.crbReal (a • Sx₁ + b • Sx₂)
          = (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * ((a • Sx₁ + b • Sx₂)⁻¹).trace.re :=
            ch.crbReal_def _
      _ ≤ (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples *
            (a * (Sx₁⁻¹).trace.re + b * (Sx₂⁻¹).trace.re) := h_mul
      _ = a * ch.crbReal Sx₁ + b * ch.crbReal Sx₂ := by simp only [crbReal_def]; ring
      _ ≤ a * p₁.1 + b * p₂.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hCrb₁ ha) (mul_le_mul_of_nonneg_left hCrb₂ hb)
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, rate_def]
    refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
    have hk₁ := le_trans hRate₁ (Finset.inf'_le _ (Finset.mem_univ k))
    have hk₂ := le_trans hRate₂ (Finset.inf'_le _ (Finset.mem_univ k))
    rw [show ch.snr (a • Sx₁ + b • Sx₂) k = a * ch.snr Sx₁ k + b * ch.snr Sx₂ k by
      simp only [snr_def, channelQuad_add, channelQuad_smul]; ring]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hk₁ ha)
      (mul_le_mul_of_nonneg_left hk₂ hb))
      (logb_two_one_add_concave (ch.snr_nonneg hPos₁.posSemidef hσ.le k)
        (ch.snr_nonneg hPos₂.posSemidef hσ.le k) ha hb hab)

/-! ### 2. Multicast Rate Maximization Problem -/

/-- Maximum achievable multicast rate `R_{\max} = \max_{Sx \in \mathcal{F}} R(Sx)` under
power budget `P`. -/
noncomputable def maxRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) : ℝ :=
  sSup (ch.rate hK '' ch.feasibleCovs)

theorem maxRate_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) :
    ch.maxRate hK = sSup (ch.rate hK '' ch.feasibleCovs) :=
  rfl

private lemma single_dotProduct_mulVec_single_tr {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (a b : n) (c d : ℂ) :
    Pi.single a c ⬝ᵥ (M *ᵥ Pi.single b d) = c * M a b * d := by
  simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
  ring

private lemma entry_norm_le_re_trace_of_posSemidef {n : Type*} [Fintype n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) (i j : n) : ‖B i j‖ ≤ B.trace.re := by
  classical
  have hdiag_nn : ∀ a : n, 0 ≤ (B a a).re := fun a ↦ by
    let e : n → ℂ := Pi.single a 1
    have h := hB.re_dotProduct_nonneg e
    have h1 : star e = e := by
      ext x
      simp only [e, Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [h1] at h
    dsimp only [e] at h
    rw [single_dotProduct_mulVec_single_tr, one_mul, mul_one] at h
    exact h
  have htr_eq : B.trace.re = ∑ a : n, (B a a).re := by
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have hdiag_le : ∀ a : n, (B a a).re ≤ B.trace.re := fun a ↦
    htr_eq ▸ Finset.single_le_sum (fun b _ ↦ hdiag_nn b) (Finset.mem_univ a)
  by_cases hij : i = j
  · subst hij
    have him : (B i i).im = 0 := by
      have hconj := congrArg Complex.im (hB.1.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    have hnorm := Complex.norm_le_abs_re_add_abs_im (B i i)
    rw [him, abs_zero, add_zero, abs_of_nonneg (hdiag_nn i)] at hnorm
    exact le_trans hnorm (hdiag_le i)
  · have hquad_re : ∀ z : ℂ, star z * z = 1 →
        0 ≤ (B i i).re + 2 * (z * B i j).re + (B j j).re := by
      intro z hz
      let x : n → ℂ := Pi.single i 1 + Pi.single j z
      have hnonneg : 0 ≤ (star x ⬝ᵥ (B *ᵥ x)).re := hB.re_dotProduct_nonneg x
      have hstar : star x = Pi.single i (1 : ℂ) + Pi.single j (star z) := by
        ext a
        simp only [x, Pi.add_apply, Pi.star_apply, Pi.single_apply, star_add]
        split_ifs <;> simp
      have hquad :
          star x ⬝ᵥ (B *ᵥ x) = B i i + z * B i j + star z * B j i + star z * z * B j j := by
        rw [hstar, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          single_dotProduct_mulVec_single_tr, single_dotProduct_mulVec_single_tr,
          single_dotProduct_mulVec_single_tr, single_dotProduct_mulVec_single_tr]
        ring
      have hji : star z * B j i = star (z * B i j) := by
        rw [(hB.1.apply j i).symm, ← star_mul, mul_comm]
      rw [hquad, hji, hz, one_mul] at hnonneg
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at hnonneg
      linarith
    have hsum2 : (B i i).re + (B j j).re ≤ B.trace.re := by
      have hle : (B i i).re + (B j j).re ≤ ∑ a : n, (B a a).re :=
        Finset.add_le_sum (fun a _ ↦ hdiag_nn a) (Finset.mem_univ i) (Finset.mem_univ j) hij
      linarith
    have hz1 := hquad_re 1 (by simp)
    have hzm1 := hquad_re (-1) (by simp)
    have hzI := hquad_re Complex.I (by simp)
    have hzmI := hquad_re (-Complex.I) (by simp)
    rw [one_mul] at hz1
    rw [neg_mul, one_mul, Complex.neg_re] at hzm1
    rw [Complex.I_mul_re] at hzI
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re] at hzmI
    have hre_abs : |(B i j).re| ≤ B.trace.re / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have him_abs : |(B i j).im| ≤ B.trace.re / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm := Complex.norm_le_abs_re_add_abs_im (B i j)
    linarith

/-- The feasible covariance set `ch.feasibleCovs` is closed. -/
theorem isClosed_feasibleCovs (ch : MulticastISACChannel) : IsClosed ch.feasibleCovs :=
  isClosed_setOfPred_posSemidef.inter (isClosed_Iic.preimage ch.continuous_powerTrace)

private lemma isCompact_matrix_entry_ball {n : Type*} (C : ℝ) :
    IsCompact {M : Matrix n n ℂ | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) C} := by
  have heq :
      ({M : n → n → ℂ | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) C} : Set (n → n → ℂ)) =
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) C := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  change IsCompact ({M : n → n → ℂ | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) C} : Set (n → n → ℂ))
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) C

/-- The feasible covariance set `ch.feasibleCovs` is compact. -/
theorem isCompact_feasibleCovs (ch : MulticastISACChannel) : IsCompact ch.feasibleCovs := by
  refine (isCompact_matrix_entry_ball ch.power).of_isClosed_subset ch.isClosed_feasibleCovs
    fun Sx hSx i j ↦ ?_
  rw [mem_feasibleCovs_iff] at hSx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_trans (entry_norm_le_re_trace_of_posSemidef hSx.1 i j) hSx.2

/-- Existence of a feasible transmit covariance matrix `SxCom` attaining the maximum multicast
rate `ch.maxRate hK`. -/
theorem exists_rateMaxCov (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) (hP : 0 ≤ ch.power) :
    ∃ SxCom ∈ ch.feasibleCovs, ch.rate hK SxCom = ch.maxRate hK := by
  have h0 : (0 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) ∈ ch.feasibleCovs :=
    ⟨Matrix.PosSemidef.zero, by simpa using hP⟩
  obtain ⟨SxCom, hMem, hMax⟩ := ch.isCompact_feasibleCovs.exists_isMaxOn ⟨0, h0⟩
    ((ch.continuousOn_rate hK hσ).mono fun _ h ↦ h.1)
  refine ⟨SxCom, hMem, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨ch.rate hK SxCom, ?_⟩ ⟨SxCom, hMem, rfl⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact hMax hSx
  · refine csSup_le ⟨ch.rate hK SxCom, ⟨SxCom, hMem, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact hMax hSx

/-- Every feasible transmit covariance matrix achieves rate at most `ch.maxRate hK`. -/
theorem rate_le_maxRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ}
    (hSx : Sx ∈ ch.feasibleCovs) :
    ch.rate hK Sx ≤ ch.maxRate hK := by
  have hBdd : BddAbove (ch.rate hK '' ch.feasibleCovs) := by
    refine ⟨Real.logb 2 (1 + ch.power *
      (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq), ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact ch.rate_le_bound hK hS.1 hS.2 hσ
  exact le_csSup hBdd ⟨Sx, hSx, rfl⟩

/-- Minimum CRB `\mathrm{CRB}_{\mathrm{com}}` among all rate-maximizing feasible covariance
matrices, taking value `⊤` if every rate-maximizing covariance is singular. -/
noncomputable def crbCom (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) : WithTop ℝ :=
  sInf (ch.crb '' {Sx ∈ ch.feasibleCovs | ch.rate hK Sx = ch.maxRate hK})

theorem crbCom_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) :
    ch.crbCom hK = sInf (ch.crb '' {Sx ∈ ch.feasibleCovs | ch.rate hK Sx = ch.maxRate hK}) :=
  rfl

private lemma crb_nonneg_of_posSemidef (ch : MulticastISACChannel) (hL : 0 < ch.radarSamples)
    (hσr : 0 ≤ ch.sigmaRSq) {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) :
    (0 : WithTop ℝ) ≤ ch.crb Sx := by
  classical
  rw [ch.crb_def Sx]
  split_ifs with hu
  · change ((0 : ℝ) : WithTop ℝ) ≤ ↑(ch.crbReal Sx)
    rw [WithTop.coe_le_coe, crbReal_def]
    have hinv_nonneg : 0 ≤ (Sx⁻¹).trace.re :=
      (Complex.nonneg_iff.mp (posDef_of_posSemidef_of_isUnit hSx hu).inv.posSemidef.trace_nonneg).1
    positivity
  · exact le_top

/-- Any feasible covariance achieving `ch.maxRate hK` has CRB at least `ch.crbCom hK`. -/
theorem crbCom_le_of_isMaxRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hL : 0 < ch.radarSamples) (hσr : 0 ≤ ch.sigmaRSq)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hFeas : Sx ∈ ch.feasibleCovs)
    (hMax : ch.rate hK Sx = ch.maxRate hK) :
    ch.crbCom hK ≤ ch.crb Sx := by
  refine csInf_le ⟨(0 : WithTop ℝ), ?_⟩ ⟨Sx, ⟨hFeas, hMax⟩, rfl⟩
  rintro _ ⟨S, hS, rfl⟩
  exact ch.crb_nonneg_of_posSemidef hL hσr hS.1.1

private lemma continuous_det' {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.det : Matrix n n ℂ → ℂ) := by
  change Continuous fun M : Matrix n n ℂ ↦ M.det
  simp_rw [Matrix.det_apply]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    Continuous.const_smul (continuous_finsetProd Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply (σ i))) _

private lemma continuous_adjugate' {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.adjugate : Matrix n n ℂ → Matrix n n ℂ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.adjugate_apply]
  refine continuous_det'.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases hrj : r = j
  · subst hrj; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hrj]; exact (continuous_apply c).comp (continuous_apply r)

private lemma continuousAt_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Sx : Matrix n n ℂ} (hSx : Sx.PosDef) :
    ContinuousAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) Sx := by
  have hinv_eq : (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) = fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact ((continuousAt_inv₀ hSx.det_pos.ne').comp continuous_det'.continuousAt).smul
    continuous_adjugate'.continuousAt

private lemma continuous_re_trace {n : Type*} [Fintype n] :
    Continuous fun M : Matrix n n ℂ ↦ M.trace.re :=
  Complex.continuous_re.comp
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i))

private lemma isClosed_posDef_trace_inv_le {n : Type*} [Fintype n] [DecidableEq n] (Γ : ℝ) :
    IsClosed {Sx : Matrix n n ℂ | Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ Γ} := by
  have hcnt : Countable n := Finite.to_countable
  have hfc : FirstCountableTopology (Matrix n n ℂ) :=
    (inferInstance : FirstCountableTopology (n → n → ℂ))
  rw [← isSeqClosed_iff_isClosed]
  intro u Sx hu hu_lim
  have hSx_psd : Sx.PosSemidef :=
    isClosed_setOfPred_posSemidef.isSeqClosed (fun m ↦ (hu m).1.posSemidef) hu_lim
  have hinv_box : ∀ m, (u m)⁻¹ ∈
      {M : Matrix n n ℂ | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) Γ} := fun m i j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (entry_norm_le_re_trace_of_posSemidef (hu m).1.inv.posSemidef i j) (hu m).2
  obtain ⟨T, _, φ, hφ_mono, hT_lim⟩ := (isCompact_matrix_entry_ball Γ).tendsto_subseq hinv_box
  have hBlock_psd : (fromBlocks Sx (1 : Matrix n n ℂ) 1 T).PosSemidef := by
    refine isClosed_setOfPred_posSemidef.isSeqClosed
      (fun m ↦ (hu (φ m)).1.posSemidef_fromBlocks_one_inv)
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    have hu_sub := hu_lim.comp hφ_mono.tendsto_atTop
    rcases i with i | i <;> rcases j with j | j
    · exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hu_sub
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hT_lim
  have hSx_pos : Sx.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSx_psd.isHermitian fun x hx ↦ ?_
    rw [RCLike.pos_iff]
    refine ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hSx_psd.isHermitian.star_dotProduct_mulVec_comm x x)⟩
    by_contra hle
    push Not at hle
    have h0 : (star x ⬝ᵥ (Sx *ᵥ x)).re = 0 := le_antisymm hle (hSx_psd.re_dotProduct_nonneg x)
    have hxx_pos : 0 < (star x ⬝ᵥ x).re := by
      have hnn : 0 ≤ (star x ⬝ᵥ x).re := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
        simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re]
        exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
      refine lt_of_le_of_ne hnn fun heq ↦ hx ?_
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def] at heq
      simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at heq
      rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _] at heq
      ext i; exact Complex.normSq_eq_zero.mp (heq i (Finset.mem_univ i))
    let a : ℝ := (star x ⬝ᵥ (T *ᵥ x)).re
    let b : ℝ := (star x ⬝ᵥ x).re
    let c : ℝ := (a + 1) / (2 * b)
    let z : n ⊕ n → ℂ := Sum.elim ((c : ℂ) • x) (-x)
    have hz_nonneg : 0 ≤ (star z ⬝ᵥ (fromBlocks Sx (1 : Matrix n n ℂ) 1 T *ᵥ z)).re :=
      hBlock_psd.re_dotProduct_nonneg z
    have hstar_z : star z = Sum.elim ((c : ℂ) • star x) (-star x) := by
      ext i; rcases i with i | i <;> simp [z]
    have hz_calc :
        star z ⬝ᵥ (fromBlocks Sx (1 : Matrix n n ℂ) 1 T *ᵥ z) =
          ((c ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (Sx *ᵥ x)) -
            ((2 * c : ℝ) : ℂ) * (star x ⬝ᵥ x) + star x ⬝ᵥ (T *ᵥ x) := by
      have hmul : fromBlocks Sx (1 : Matrix n n ℂ) 1 T *ᵥ z =
          Sum.elim (Sx *ᵥ ((c : ℂ) • x) + (-x)) ((c : ℂ) • x + T *ᵥ (-x)) := by
        ext i; rcases i with i | i <;> simp [z, fromBlocks_mulVec]
      have hdot : ∀ u₁ u₂ v₁ v₂ : n → ℂ,
          Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := fun u₁ u₂ v₁ v₂ ↦ by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [hstar_z, hmul, hdot, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_add]
      simp_rw [smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul]
      push_cast; ring
    have hz_re : (star z ⬝ᵥ (fromBlocks Sx (1 : Matrix n n ℂ) 1 T *ᵥ z)).re = -1 := by
      rw [hz_calc, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h0]
      have hb_ne : b ≠ 0 := hxx_pos.ne'
      have h1 : (c ^ 2 : ℝ) * 0 - 2 * c * b + a = -1 := by dsimp only [c]; field_simp; ring
      simpa only [a, b] using h1
    linarith
  refine ⟨hSx_pos, ?_⟩
  exact le_of_tendsto (continuous_re_trace.continuousAt.tendsto.comp
    ((continuousAt_inv_of_posDef hSx_pos).tendsto.comp hu_lim))
    (Eventually.of_forall fun m ↦ (hu m).2)

/-- Whenever `ch.crbCom hK < ⊤`, there exists a rate-maximizing feasible covariance matrix
attaining `ch.crb SxCom = ch.crbCom hK`. -/
theorem exists_rateMaxCov_crb_eq_crbCom (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hNr : 0 < ch.nr) (hL : 0 < ch.radarSamples) (hσ : 0 < ch.sigmaSq)
    (hσr : 0 < ch.sigmaRSq) (hlt : ch.crbCom hK < ⊤) :
    ∃ SxCom ∈ ch.feasibleCovs,
      ch.rate hK SxCom = ch.maxRate hK ∧ ch.crb SxCom = ch.crbCom hK := by
  let M : Set (Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
    {Sx ∈ ch.feasibleCovs | ch.rate hK Sx = ch.maxRate hK}
  obtain ⟨Sx₀, hSx₀_mem, hSx₀_lt⟩ : ∃ Sx₀ ∈ M, ch.crb Sx₀ < ⊤ := by
    by_contra! hall
    have htop_le : (⊤ : WithTop ℝ) ≤ ch.crbCom hK := by
      rw [crbCom_def]
      by_cases hne : (ch.crb '' M).Nonempty
      · exact le_csInf hne fun _ ⟨Sx, hSx, hb⟩ ↦ hb ▸ hall Sx hSx
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, WithTop.sInf_empty]
    exact not_le_of_gt hlt htop_le
  have hSx₀_unit : IsUnit Sx₀ := by
    classical
    by_contra hnu
    rw [ch.crb_eq_top_of_not_isUnit hnu] at hSx₀_lt
    exact lt_irrefl _ hSx₀_lt
  have hSx₀_pos : Sx₀.PosDef := posDef_of_posSemidef_of_isUnit hSx₀_mem.1.1 hSx₀_unit
  let Γ₀ : ℝ := ch.crbReal Sx₀
  let c : ℝ := (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples
  have hc_pos : 0 < c := by positivity
  let M₀ : Set (Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
    M ∩ {Sx | Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ Γ₀ / c}
  have hM_closed : IsClosed M :=
    ((ch.continuousOn_rate hK hσ).mono fun _ (h : _ ∈ ch.feasibleCovs) ↦
      h.1).preimage_isClosed_of_isClosed ch.isClosed_feasibleCovs isClosed_singleton
  have hM₀_compact : IsCompact M₀ :=
    (ch.isCompact_feasibleCovs.of_isClosed_subset hM_closed
      fun _ (h : _ ∈ M) ↦ h.1).inter_right (isClosed_posDef_trace_inv_le (Γ₀ / c))
  have hSx₀_M₀ : Sx₀ ∈ M₀ :=
    ⟨hSx₀_mem, hSx₀_pos, by rw [le_div_iff₀ hc_pos, mul_comm, ← crbReal_def]⟩
  have hcont_crb : ContinuousOn ch.crbReal M₀ := fun Sx hSx ↦
    ((continuous_const.mul continuous_re_trace).continuousAt.comp
      (continuousAt_inv_of_posDef hSx.2.1)).continuousWithinAt
  obtain ⟨SxCom, hCom_mem, hCom_min⟩ := hM₀_compact.exists_isMinOn ⟨Sx₀, hSx₀_M₀⟩ hcont_crb
  refine ⟨SxCom, hCom_mem.1.1, hCom_mem.1.2, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨ch.crb Sx₀, ⟨Sx₀, hSx₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    rw [ch.crb_eq_coe_of_posDef hCom_mem.2.1]
    classical
    rw [ch.crb_def Sx]
    split_ifs with hu
    · rw [WithTop.coe_le_coe]
      have hSx_pos : Sx.PosDef := posDef_of_posSemidef_of_isUnit hSx.1.1 hu
      rcases le_or_gt (ch.crbReal Sx) Γ₀ with hle | hgt
      · refine hCom_min ⟨hSx, hSx_pos, ?_⟩
        rw [le_div_iff₀ hc_pos, mul_comm, ← crbReal_def]
        exact hle
      · exact le_trans (hCom_min hSx₀_M₀) hgt.le
    · exact le_top
  · exact ch.crbCom_le_of_isMaxRate hK hL hσr.le hCom_mem.1.1 hCom_mem.1.2

/-- When `ch.crbCom hK = ⊤`, every rate-maximizing feasible covariance matrix has infinite CRB. -/
theorem crb_eq_top_of_isMaxRate_of_crbCom_eq_top (ch : MulticastISACChannel)
    (hK : 0 < ch.numUsers) (hL : 0 < ch.radarSamples) (hσr : 0 ≤ ch.sigmaRSq)
    (htop : ch.crbCom hK = ⊤) {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ}
    (hFeas : Sx ∈ ch.feasibleCovs) (hMax : ch.rate hK Sx = ch.maxRate hK) :
    ch.crb Sx = ⊤ :=
  top_le_iff.mp (htop ▸ ch.crbCom_le_of_isMaxRate hK hL hσr hFeas hMax)

/-! ### 3. CRB Minimization Problem -/

/-- Isotropic transmit covariance matrix `S_x^{\mathrm{sen}} = (P / N_t) I_{N_t}` minimizing
the target estimation CRB. -/
noncomputable def sensingCov (ch : MulticastISACChannel) :
    Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
  (ch.power / ch.nt : ℝ) • 1

theorem sensingCov_def (ch : MulticastISACChannel) :
    ch.sensingCov = (ch.power / ch.nt : ℝ) • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
  rfl

@[simp, grind =]
theorem sensingCov_apply (ch : MulticastISACChannel) (i j : Fin ch.nt) :
    ch.sensingCov i j = if i = j then ((ch.power / ch.nt : ℝ) : ℂ) else 0 := by
  rw [sensingCov_def]
  by_cases hij : i = j <;> simp [hij, Complex.real_smul]

/-- Minimum achievable Cramér--Rao bound `\mathrm{CRB}_{\min} = \frac{N_r N_t^2 \sigma_r^2}{L P}`.
-/
noncomputable def crbMin (ch : MulticastISACChannel) : ℝ :=
  ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power)

theorem crbMin_def (ch : MulticastISACChannel) :
    ch.crbMin = ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) :=
  rfl

/-- Multicast rate `R_{\mathrm{sen}} = R(S_x^{\mathrm{sen}})` achieved by isotropic sensing
transmission. -/
noncomputable def sensingRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) : ℝ :=
  ch.rate hK ch.sensingCov

theorem sensingRate_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) :
    ch.sensingRate hK = ch.rate hK ch.sensingCov :=
  rfl

/-- Positive definiteness of `ch.sensingCov` under positive antenna count and power budget. -/
theorem sensingCov_posDef (ch : MulticastISACChannel) (hNt : 0 < ch.nt) (hP : 0 < ch.power) :
    ch.sensingCov.PosDef :=
  Matrix.PosDef.one.smul (div_pos hP (Nat.cast_pos.mpr hNt))

/-- Feasibility of `ch.sensingCov` under non-negative power budget. -/
theorem sensingCov_mem_feasibleCovs (ch : MulticastISACChannel) (hP : 0 ≤ ch.power) :
    ch.sensingCov ∈ ch.feasibleCovs := by
  rw [mem_feasibleCovs_iff, sensingCov_def]
  have hscalar : 0 ≤ ch.power / ch.nt := div_nonneg hP (Nat.cast_nonneg ch.nt)
  refine ⟨Matrix.PosDef.one.posSemidef.smul hscalar, ?_⟩
  rw [powerTrace_smul, powerTrace_one]
  rcases Nat.eq_zero_or_pos ch.nt with h0 | hpos
  · simp [h0, hP]
  · have hnt_ne : (ch.nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [div_mul_cancel₀ _ hnt_ne]

/-- Closed-form multicast rate achieved by isotropic sensing covariance `ch.sensingCov`. -/
theorem sensingRate_eq_logb (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) (hP : 0 ≤ ch.power) :
    ch.sensingRate hK =
      Real.logb 2
        (1 + (ch.power / ch.nt) *
          (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
            ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq) := by
  have hS : ch.sensingCov.PosSemidef := (ch.sensingCov_mem_feasibleCovs hP).1
  rw [sensingRate_def, ch.rate_eq_logb_one_add_inf' hK hS hσ]
  congr 2
  have hquad (k : Fin ch.numUsers) :
      ch.channelQuad ch.sensingCov k =
        (ch.power / ch.nt) * ∑ i, Complex.normSq (ch.h k i) := by
    rw [sensingCov_def, channelQuad_smul, channelQuad_def, one_mulVec]
    congr 1
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hquad]
  have hscalar : 0 ≤ ch.power / ch.nt := div_nonneg hP (Nat.cast_nonneg ch.nt)
  set s : Finset (Fin ch.numUsers) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  set f : Fin ch.numUsers → ℝ := fun k ↦ ∑ i, Complex.normSq (ch.h k i)
  have hinf : (Finset.inf' s hs fun k ↦ (ch.power / ch.nt) * f k) =
      (ch.power / ch.nt) * Finset.inf' s hs f := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
      rw [hmin]
      exact Finset.inf'_le (fun k ↦ (ch.power / ch.nt) * f k) hk₀
    · refine Finset.le_inf' hs _ fun k hk ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hk) hscalar
  rw [hinf]

/-- Scalar CRB attained by `ch.sensingCov`. -/
theorem crbReal_sensingCov_eq_crbMin (ch : MulticastISACChannel)
    (hNt : 0 < ch.nt) (hP : 0 < ch.power) :
    ch.crbReal ch.sensingCov = ch.crbMin := by
  have hnt_ne : (ch.nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  have hP_ne : ch.power ≠ 0 := hP.ne'
  have hinv :
      ch.sensingCov⁻¹ = (ch.nt / ch.power : ℝ) • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [sensingCov_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have h1 : (ch.power / ch.nt) * (ch.nt / ch.power) = 1 := by field_simp
    rw [h1, one_smul]
  rw [crbReal_def, hinv, trace_smul, trace_one, Fintype.card_fin, crbMin_def]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  ring

/-- Extended CRB attained by `ch.sensingCov`. -/
theorem crb_sensingCov_eq_crbMin (ch : MulticastISACChannel)
    (hNt : 0 < ch.nt) (hP : 0 < ch.power) :
    ch.crb ch.sensingCov = ↑ch.crbMin := by
  rw [ch.crb_eq_coe_of_posDef (ch.sensingCov_posDef hNt hP),
    ch.crbReal_sensingCov_eq_crbMin hNt hP]

/-- Strict positivity of `ch.crbMin` for a well-posed multicast ISAC channel. -/
theorem crbMin_pos (ch : MulticastISACChannel) (hWell : ch.IsWellPosed) : 0 < ch.crbMin := by
  have hNt : (0 : ℝ) < ch.nt := Nat.cast_pos.mpr hWell.nt_pos
  have hNr : (0 : ℝ) < ch.nr := Nat.cast_pos.mpr hWell.nr_pos
  have hL : (0 : ℝ) < ch.radarSamples := Nat.cast_pos.mpr hWell.radarSamples_pos
  have hσr : 0 < ch.sigmaRSq := hWell.sigmaRSq_pos
  have hP : 0 < ch.power := hWell.power_pos
  rw [crbMin_def]
  positivity

/-- The CRB-minimization boundary point `(ch.crbMin, ch.sensingRate hK)` lies in `ch.crRegion hK`.
-/
theorem sensingPoint_mem_crRegion (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hNt : 0 < ch.nt) (hP : 0 < ch.power) :
    (ch.crbMin, ch.sensingRate hK) ∈ ch.crRegion hK := by
  rw [mem_crRegion_iff]
  refine ⟨ch.sensingCov, ch.sensingCov_mem_feasibleCovs hP.le, ?_, le_rfl⟩
  rw [ch.crb_sensingCov_eq_crbMin hNt hP]

/-- Every feasible covariance matrix has CRB at least `ch.crbMin`. -/
theorem crbMin_le_crb (ch : MulticastISACChannel) (hL : 0 < ch.radarSamples)
    (hσr : 0 ≤ ch.sigmaRSq) (hP : 0 < ch.power)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hFeas : Sx ∈ ch.feasibleCovs) :
    (ch.crbMin : WithTop ℝ) ≤ ch.crb Sx := by
  classical
  rw [ch.crb_def Sx]
  split_ifs with hu
  · rw [WithTop.coe_le_coe, crbMin_def, crbReal_def]
    have hPos : Sx.PosDef := posDef_of_posSemidef_of_isUnit hFeas.1 hu
    have hcard : (ch.nt : ℝ) ^ 2 ≤ Sx.trace.re * (Sx⁻¹).trace.re := by
      simpa only [Fintype.card_fin, RCLike.re_to_complex] using
        Matrix.PosDef.card_sq_le_trace_mul_trace_inv hPos
    have hinv_nonneg : 0 ≤ (Sx⁻¹).trace.re :=
      (Complex.nonneg_iff.mp hPos.inv.posSemidef.trace_nonneg).1
    have hprod_le : Sx.trace.re * (Sx⁻¹).trace.re ≤ ch.power * (Sx⁻¹).trace.re :=
      mul_le_mul_of_nonneg_right hFeas.2 hinv_nonneg
    have hdiv : (ch.nt : ℝ) ^ 2 / ch.power ≤ (Sx⁻¹).trace.re :=
      (div_le_iff₀' hP).mpr (le_trans hcard hprod_le)
    have hcoeff : 0 ≤ (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv hcoeff
    have heq : (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * ((ch.nt : ℝ) ^ 2 / ch.power) =
        ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) := by
      ring
    rwa [heq] at hmul
  · exact le_top

/-- Uniqueness of the CRB-minimizing covariance matrix: a feasible covariance achieves `ch.crbMin`
if and only if it equals the isotropic sensing covariance `ch.sensingCov`. -/
theorem crb_eq_crbMin_iff (ch : MulticastISACChannel) (hNt : 0 < ch.nt) (hNr : 0 < ch.nr)
    (hL : 0 < ch.radarSamples) (hσr : 0 < ch.sigmaRSq) (hP : 0 < ch.power)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hFeas : Sx ∈ ch.feasibleCovs) :
    ch.crb Sx = ↑ch.crbMin ↔ Sx = ch.sensingCov := by
  constructor
  · intro heq
    have hle : ch.crb Sx ≤ ↑ch.crbMin := le_of_eq heq
    obtain ⟨hPos, hReal⟩ := (ch.crb_le_coe_iff_of_posSemidef hFeas.1 ch.crbMin).mp hle
    have hReal_eq : ch.crbReal Sx = ch.crbMin :=
      le_antisymm hReal (WithTop.coe_le_coe.mp (by
        rw [← ch.crb_eq_coe_of_posDef hPos]
        exact ch.crbMin_le_crb hL hσr.le hP hFeas))
    have hcoeff_pos : 0 < (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples := by positivity
    have hinv_eq : (Sx⁻¹).trace.re = (ch.nt : ℝ) ^ 2 / ch.power := by
      rw [crbReal_def, crbMin_def] at hReal_eq
      have h1 : (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * (Sx⁻¹).trace.re =
          (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * ((ch.nt : ℝ) ^ 2 / ch.power) := by
        calc
          (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * (Sx⁻¹).trace.re
              = ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) := hReal_eq
          _ = (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * ((ch.nt : ℝ) ^ 2 / ch.power) := by
              ring
      exact mul_left_cancel₀ hcoeff_pos.ne' h1
    have hinv_pos : 0 < (Sx⁻¹).trace.re := by
      rw [hinv_eq]
      positivity
    have hcard : (ch.nt : ℝ) ^ 2 ≤ Sx.trace.re * (Sx⁻¹).trace.re := by
      simpa only [Fintype.card_fin, RCLike.re_to_complex] using
        Matrix.PosDef.card_sq_le_trace_mul_trace_inv hPos
    have hprod_eq : Sx.trace.re * (Sx⁻¹).trace.re = ch.power * (Sx⁻¹).trace.re := by
      refine le_antisymm (mul_le_mul_of_nonneg_right hFeas.2 hinv_pos.le) ?_
      calc
        ch.power * (Sx⁻¹).trace.re = ch.power * ((ch.nt : ℝ) ^ 2 / ch.power) := by rw [hinv_eq]
        _ = (ch.nt : ℝ) ^ 2 := by field_simp [hP.ne']
        _ ≤ Sx.trace.re * (Sx⁻¹).trace.re := hcard
    have htr_eq : Sx.trace.re = ch.power := mul_right_cancel₀ hinv_pos.ne' hprod_eq
    have hcard_eq : (Fintype.card (Fin ch.nt) : ℝ) ^ 2 =
        RCLike.re Sx.trace * RCLike.re (Sx⁻¹).trace := by
      simp only [Fintype.card_fin, RCLike.re_to_complex]
      rw [htr_eq, hinv_eq]
      field_simp [hP.ne']
    have hne : Nonempty (Fin ch.nt) := ⟨⟨0, hNt⟩⟩
    have hiso := (Matrix.PosDef.card_sq_eq_trace_mul_trace_inv_iff hPos).mp hcard_eq
    ext i j
    have hij := congrFun (congrFun hiso i) j
    change Sx i j = ((ch.power / ch.nt : ℝ) • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)) i j
    simp only [RCLike.re_to_complex, Fintype.card_fin, htr_eq] at hij
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul,
      mul_ite, mul_one, mul_zero] at hij ⊢
    exact hij
  · rintro rfl
    exact ch.crb_sensingCov_eq_crbMin hNt hP

/-- The rate-maximization boundary CRB `ch.crbCom hK` is at least `ch.crbMin`. -/
theorem crbMin_le_crbCom (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hL : 0 < ch.radarSamples) (hσr : 0 ≤ ch.sigmaRSq) (hP : 0 < ch.power) :
    (ch.crbMin : WithTop ℝ) ≤ ch.crbCom hK := by
  by_cases hne : (ch.crb '' {Sx ∈ ch.feasibleCovs | ch.rate hK Sx = ch.maxRate hK}).Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact ch.crbMin_le_crb hL hσr hP hSx.1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [crbCom_def, hne, WithTop.sInf_empty]
    exact le_top

/-- The isotropic sensing rate `ch.sensingRate hK` is at most `ch.maxRate hK`. -/
theorem sensingRate_le_maxRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) (hP : 0 ≤ ch.power) :
    ch.sensingRate hK ≤ ch.maxRate hK :=
  ch.rate_le_maxRate hK hσ (ch.sensingCov_mem_feasibleCovs hP)

/-- Strict CRB-rate tradeoff equivalence: `ch.crbMin < ch.crbCom hK` if and only if
`ch.sensingRate hK < ch.maxRate hK`. -/
theorem crbMin_lt_crbCom_iff_sensingRate_lt_maxRate (ch : MulticastISACChannel)
    (hWell : ch.IsWellPosed) :
    (ch.crbMin : WithTop ℝ) < ch.crbCom hWell.numUsers_pos ↔
      ch.sensingRate hWell.numUsers_pos < ch.maxRate hWell.numUsers_pos := by
  set hK := hWell.numUsers_pos
  have hle_crb : (ch.crbMin : WithTop ℝ) ≤ ch.crbCom hK :=
    ch.crbMin_le_crbCom hK hWell.radarSamples_pos hWell.sigmaRSq_pos.le hWell.power_pos
  have hle_rate : ch.sensingRate hK ≤ ch.maxRate hK :=
    ch.sensingRate_le_maxRate hK hWell.sigmaSq_pos hWell.power_pos.le
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp only [hle_crb, hle_rate, true_and, ne_eq, not_iff_not]
  constructor
  · intro heq
    have hlt : ch.crbCom hK < ⊤ := by
      rw [← heq]
      exact WithTop.coe_lt_top ch.crbMin
    obtain ⟨SxCom, hFeas, hMax, hCrb⟩ := ch.exists_rateMaxCov_crb_eq_crbCom hK hWell.nr_pos
      hWell.radarSamples_pos hWell.sigmaSq_pos hWell.sigmaRSq_pos hlt
    have hS_eq : SxCom = ch.sensingCov :=
      (ch.crb_eq_crbMin_iff hWell.nt_pos hWell.nr_pos hWell.radarSamples_pos
        hWell.sigmaRSq_pos hWell.power_pos hFeas).mp (hCrb.trans heq.symm)
    rw [sensingRate_def, ← hS_eq, hMax]
  · intro heq
    have heq' : ch.rate hK ch.sensingCov = ch.maxRate hK := heq
    have hle' : ch.crbCom hK ≤ ↑ch.crbMin := by
      rw [← ch.crb_sensingCov_eq_crbMin hWell.nt_pos hWell.power_pos]
      exact ch.crbCom_le_of_isMaxRate hK hWell.radarSamples_pos hWell.sigmaRSq_pos.le
        (ch.sensingCov_mem_feasibleCovs hWell.power_pos.le) heq'
    exact le_antisymm hle_crb hle'

/-! ### 4. CRB-Constrained Rate Maximization Problems `(P1)` and `(P1.1)` -/

/-- Feasibility predicate for CRB-constrained multicast rate maximization:
`Sx ∈ ch.feasibleCovs` and `ch.crb Sx ≤ ↑Γbar`. -/
def IsP1Feasible (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : Prop :=
  Sx ∈ ch.feasibleCovs ∧ ch.crb Sx ≤ ↑Γbar

theorem isP1Feasible_def (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.IsP1Feasible Γbar Sx = (Sx ∈ ch.feasibleCovs ∧ ch.crb Sx ≤ ↑Γbar) :=
  rfl

@[simp, grind =]
theorem isP1Feasible_iff (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.IsP1Feasible Γbar Sx ↔ Sx ∈ ch.feasibleCovs ∧ ch.crb Sx ≤ ↑Γbar :=
  Iff.rfl

theorem isP1Feasible_iff_posDef (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.IsP1Feasible Γbar Sx ↔
      Sx.PosDef ∧ ch.crbReal Sx ≤ Γbar ∧ ch.powerTrace Sx ≤ ch.power := by
  rw [isP1Feasible_iff, mem_feasibleCovs_iff]
  constructor
  · rintro ⟨⟨hPsd, hPow⟩, hCrb⟩
    obtain ⟨hPos, hReal⟩ := (ch.crb_le_coe_iff_of_posSemidef hPsd Γbar).mp hCrb
    exact ⟨hPos, hReal, hPow⟩
  · rintro ⟨hPos, hReal, hPow⟩
    refine ⟨⟨hPos.posSemidef, hPow⟩, ?_⟩
    rw [ch.crb_eq_coe_of_posDef hPos, WithTop.coe_le_coe]
    exact hReal

/-- Optimal achievable multicast rate under transmit power budget `ch.power` and CRB threshold
`Γbar`. -/
noncomputable def p1OptRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (Γbar : ℝ) : ℝ :=
  sSup (ch.rate hK '' {Sx | ch.IsP1Feasible Γbar Sx})

theorem p1OptRate_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) (Γbar : ℝ) :
    ch.p1OptRate hK Γbar = sSup (ch.rate hK '' {Sx | ch.IsP1Feasible Γbar Sx}) :=
  rfl

/-- Normalized trace-inverse upper bound `\Gamma = \frac{\bar{\Gamma} L}{N_r \sigma_r^2}`
corresponding to CRB threshold `Γbar`. -/
noncomputable def crbTraceBound (ch : MulticastISACChannel) (Γbar : ℝ) : ℝ :=
  Γbar * ch.radarSamples / (ch.nr * ch.sigmaRSq)

theorem crbTraceBound_def (ch : MulticastISACChannel) (Γbar : ℝ) :
    ch.crbTraceBound Γbar = Γbar * ch.radarSamples / (ch.nr * ch.sigmaRSq) :=
  rfl

@[simp, grind =]
theorem crbTraceBound_apply (ch : MulticastISACChannel) (Γbar : ℝ) :
    ch.crbTraceBound Γbar = Γbar * ch.radarSamples / (ch.nr * ch.sigmaRSq) :=
  rfl

theorem crbReal_le_iff_trace_inv_le (ch : MulticastISACChannel)
    (hNr : 0 < ch.nr) (hL : 0 < ch.radarSamples) (hσr : 0 < ch.sigmaRSq)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (Γbar : ℝ) :
    ch.crbReal Sx ≤ Γbar ↔ (Sx⁻¹).trace.re ≤ ch.crbTraceBound Γbar := by
  rw [crbReal_def, crbTraceBound_def]
  have hNr_pos : (0 : ℝ) < ch.nr := Nat.cast_pos.mpr hNr
  have hL_pos : (0 : ℝ) < ch.radarSamples := Nat.cast_pos.mpr hL
  have h1 : (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * (Sx⁻¹).trace.re ≤ Γbar ↔
      (Sx⁻¹).trace.re ≤ Γbar / ((ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples) := by
    rw [mul_comm, le_div_iff₀ (by positivity)]
  have h2 : Γbar / ((ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples) =
      Γbar * ch.radarSamples / (ch.nr * ch.sigmaRSq) := by
    field_simp
  rwa [h2] at h1

theorem crbReal_lt_iff_trace_inv_lt (ch : MulticastISACChannel)
    (hNr : 0 < ch.nr) (hL : 0 < ch.radarSamples) (hσr : 0 < ch.sigmaRSq)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (Γbar : ℝ) :
    ch.crbReal Sx < Γbar ↔ (Sx⁻¹).trace.re < ch.crbTraceBound Γbar := by
  rw [crbReal_def, crbTraceBound_def]
  have hNr_pos : (0 : ℝ) < ch.nr := Nat.cast_pos.mpr hNr
  have hL_pos : (0 : ℝ) < ch.radarSamples := Nat.cast_pos.mpr hL
  have h1 : (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * (Sx⁻¹).trace.re < Γbar ↔
      (Sx⁻¹).trace.re < Γbar / ((ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples) := by
    rw [mul_comm, lt_div_iff₀ (by positivity)]
  have h2 : Γbar / ((ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples) =
      Γbar * ch.radarSamples / (ch.nr * ch.sigmaRSq) := by
    field_simp
  rwa [h2] at h1

/-- Epigraph feasibility predicate requiring positive-definite `Sx`, channel quadratic forms at
least `t`, normalized trace-inverse at most `ch.crbTraceBound Γbar`, and transmit power at most
`ch.power`. -/
def IsP11Feasible (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) : Prop :=
  Sx.PosDef ∧ (∀ k : Fin ch.numUsers, t ≤ ch.channelQuad Sx k) ∧
    (Sx⁻¹).trace.re ≤ ch.crbTraceBound Γbar ∧ ch.powerTrace Sx ≤ ch.power

theorem isP11Feasible_def (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) :
    ch.IsP11Feasible Γbar Sx t =
      (Sx.PosDef ∧ (∀ k : Fin ch.numUsers, t ≤ ch.channelQuad Sx k) ∧
        (Sx⁻¹).trace.re ≤ ch.crbTraceBound Γbar ∧ ch.powerTrace Sx ≤ ch.power) :=
  rfl

@[simp, grind =]
theorem isP11Feasible_iff (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) :
    ch.IsP11Feasible Γbar Sx t ↔
      Sx.PosDef ∧ (∀ k : Fin ch.numUsers, t ≤ ch.channelQuad Sx k) ∧
        (Sx⁻¹).trace.re ≤ ch.crbTraceBound Γbar ∧ ch.powerTrace Sx ≤ ch.power :=
  Iff.rfl

/-- Strict Slater interior feasibility of the epigraph constraints whenever `ch.IsWellPosed` and
`ch.crbMin < Γbar`. -/
theorem exists_p11Slater (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin < Γbar) :
    ∃ (Sx₀ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t₀ : ℝ),
      Sx₀.PosDef ∧ (∀ k : Fin ch.numUsers, t₀ < ch.channelQuad Sx₀ k) ∧
        (Sx₀⁻¹).trace.re < ch.crbTraceBound Γbar ∧ ch.powerTrace Sx₀ < ch.power := by
  have hNt : (0 : ℝ) < ch.nt := Nat.cast_pos.mpr hWell.nt_pos
  have hNr : (0 : ℝ) < ch.nr := Nat.cast_pos.mpr hWell.nr_pos
  have hL : (0 : ℝ) < ch.radarSamples := Nat.cast_pos.mpr hWell.radarSamples_pos
  have hσr : 0 < ch.sigmaRSq := hWell.sigmaRSq_pos
  have hP : 0 < ch.power := hWell.power_pos
  have hΓ_pos : 0 < Γbar := lt_trans (ch.crbMin_pos hWell) hΓ
  let low : ℝ := ch.nt * ch.nr * ch.sigmaRSq / (Γbar * ch.radarSamples)
  let high : ℝ := ch.power / ch.nt
  have hlow_pos : 0 < low := by positivity
  have hlow_lt_high : low < high := by
    rw [div_lt_div_iff₀ (by positivity) hNt]
    have h1 : ch.crbMin * (ch.radarSamples * ch.power) < Γbar * (ch.radarSamples * ch.power) :=
      mul_lt_mul_of_pos_right hΓ (by positivity)
    rw [crbMin_def, div_mul_cancel₀ _ (by positivity)] at h1
    nlinarith
  let c : ℝ := (low + high) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hlow_lt_c : low < c := by dsimp only [c]; linarith
  have hc_lt_high : c < high := by dsimp only [c]; linarith
  let Sx₀ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := (c : ℝ) • 1
  refine ⟨Sx₀, -1, Matrix.PosDef.one.smul hc_pos, fun k ↦ ?_, ?_, ?_⟩
  · have hnn : 0 ≤ ch.channelQuad Sx₀ k :=
      ch.channelQuad_nonneg (Matrix.PosDef.one.smul hc_pos).posSemidef k
    linarith
  · have hinv : Sx₀⁻¹ = (c⁻¹ : ℝ) • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc_pos.ne',
        one_smul]
    rw [hinv, trace_smul, trace_one, Fintype.card_fin]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, crbTraceBound_apply]
    have hinv_lt : c⁻¹ * ch.nt < low⁻¹ * ch.nt :=
      mul_lt_mul_of_pos_right (inv_strictAnti₀ hlow_pos hlow_lt_c) hNt
    have hlow_eq : low⁻¹ * ch.nt = Γbar * ch.radarSamples / (ch.nr * ch.sigmaRSq) := by
      dsimp only [low]
      field_simp
    rwa [hlow_eq] at hinv_lt
  · rw [powerTrace_smul, powerTrace_one]
    have hmul : c * ch.nt < high * ch.nt := mul_lt_mul_of_pos_right hc_lt_high hNt
    have hhigh_eq : high * ch.nt = ch.power := by
      dsimp only [high]
      field_simp
    rwa [hhigh_eq] at hmul

/-- Compactness of the trace-inverse-and-power-constrained positive-definite covariance set
`{Sx | Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ Γ ∧ ch.powerTrace Sx ≤ ch.power}`. -/
theorem isCompact_p11CovSet (ch : MulticastISACChannel) (Γ : ℝ) :
    IsCompact {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ |
      Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ Γ ∧ ch.powerTrace Sx ≤ ch.power} := by
  have heq :
      {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ |
        Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ Γ ∧ ch.powerTrace Sx ≤ ch.power} =
      ch.feasibleCovs ∩ {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ |
        Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ Γ} := by
    ext Sx
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_feasibleCovs_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.posSemidef, h3⟩, h1, h2⟩,
      fun ⟨⟨_, h3⟩, h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  exact ch.isCompact_feasibleCovs.inter_right (isClosed_posDef_trace_inv_le Γ)

/-- Existence of an optimal epigraph pair `(SxStar, tStar)` minimizing `-t` over
`ch.IsP11Feasible Γbar` whenever `ch.IsWellPosed` and `ch.crbMin ≤ Γbar`. -/
theorem exists_p11Optimal (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin ≤ Γbar) :
    ∃ (SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (tStar : ℝ),
      ch.IsP11Feasible Γbar SxStar tStar ∧
        ∀ Sx t, ch.IsP11Feasible Γbar Sx t → -tStar ≤ -t := by
  set hK := hWell.numUsers_pos
  let S : Set (Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
    {Sx | Sx.PosDef ∧ (Sx⁻¹).trace.re ≤ ch.crbTraceBound Γbar ∧ ch.powerTrace Sx ≤ ch.power}
  have hS_compact : IsCompact S := ch.isCompact_p11CovSet (ch.crbTraceBound Γbar)
  have hSen_mem : ch.sensingCov ∈ S := by
    refine ⟨ch.sensingCov_posDef hWell.nt_pos hWell.power_pos, ?_,
      (ch.sensingCov_mem_feasibleCovs hWell.power_pos.le).2⟩
    rw [← ch.crbReal_le_iff_trace_inv_le hWell.nr_pos hWell.radarSamples_pos hWell.sigmaRSq_pos,
      ch.crbReal_sensingCov_eq_crbMin hWell.nt_pos hWell.power_pos]
    exact hΓ
  let qMin : Matrix (Fin ch.nt) (Fin ch.nt) ℂ → ℝ := fun Sx ↦
    Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad Sx k
  have hq_cont : Continuous qMin :=
    Continuous.finset_inf'_apply ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ ch.continuous_channelQuad k
  obtain ⟨SxStar, hStar_mem, hStar_max⟩ :=
    hS_compact.exists_isMaxOn ⟨ch.sensingCov, hSen_mem⟩ hq_cont.continuousOn
  refine ⟨SxStar, qMin SxStar,
    ⟨hStar_mem.1, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k), hStar_mem.2.1, hStar_mem.2.2⟩,
    fun Sx t hFeas ↦ ?_⟩
  rw [isP11Feasible_iff] at hFeas
  have ht_le : t ≤ qMin Sx := Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ hFeas.2.1 k
  have hq_le : qMin Sx ≤ qMin SxStar := hStar_max ⟨hFeas.1, hFeas.2.2.1, hFeas.2.2.2⟩
  linarith

private lemma rate_le_logb_of_inf_le (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    {t : ℝ}
    (hle : (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
      ch.channelQuad Sx k) ≤ t) :
    ch.rate hK Sx ≤ Real.logb 2 (1 + t / ch.sigmaSq) := by
  rw [ch.rate_eq_logb_one_add_inf' hK hSx hσ]
  set q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad Sx k
  have hq_nn : 0 ≤ q :=
    Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ch.channelQuad_nonneg hSx k
  have hpos1 : 0 < 1 + q / ch.sigmaSq := by
    have hdiv : 0 ≤ q / ch.sigmaSq := div_nonneg hq_nn hσ.le
    linarith
  have harg : 1 + q / ch.sigmaSq ≤ 1 + t / ch.sigmaSq :=
    add_le_add_right (div_le_div_of_nonneg_right hle hσ.le) 1
  exact (Real.logb_le_logb one_lt_two hpos1 (lt_of_lt_of_le hpos1 harg)).mpr harg

/-- Existence of a CRB-feasible transmit covariance `SxStar` attaining `ch.p1OptRate hK Γbar`
whenever `ch.IsWellPosed` and `ch.crbMin ≤ Γbar`. -/
theorem exists_p1Optimal (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin ≤ Γbar) :
    ∃ SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ,
      ch.IsP1Feasible Γbar SxStar ∧
        ch.rate hWell.numUsers_pos SxStar = ch.p1OptRate hWell.numUsers_pos Γbar := by
  set hK := hWell.numUsers_pos
  obtain ⟨SxStar, tStar, hFeas11, hOpt11⟩ := ch.exists_p11Optimal hWell hΓ
  have hFeas1 : ch.IsP1Feasible Γbar SxStar := by
    rw [isP1Feasible_iff_posDef]
    rw [isP11Feasible_iff] at hFeas11
    rw [← ch.crbReal_le_iff_trace_inv_le hWell.nr_pos hWell.radarSamples_pos hWell.sigmaRSq_pos]
      at hFeas11
    exact ⟨hFeas11.1, hFeas11.2.2.1, hFeas11.2.2.2⟩
  have hMax1 : ∀ Sx, ch.IsP1Feasible Γbar Sx → ch.rate hK Sx ≤ ch.rate hK SxStar := by
    intro Sx hSx
    rw [isP1Feasible_iff_posDef,
      ch.crbReal_le_iff_trace_inv_le hWell.nr_pos hWell.radarSamples_pos hWell.sigmaRSq_pos] at hSx
    let q : ℝ := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad Sx k
    have hq_le_t : q ≤ tStar := by
      linarith [hOpt11 Sx q ⟨hSx.1, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k), hSx.2.1, hSx.2.2⟩]
    have ht_le_qStar : tStar ≤
        Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad SxStar k :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ hFeas11.2.1 k
    rw [ch.rate_eq_logb_one_add_inf' hK hFeas11.1.posSemidef hWell.sigmaSq_pos]
    exact ch.rate_le_logb_of_inf_le hK hWell.sigmaSq_pos hSx.1.posSemidef
      (le_trans hq_le_t ht_le_qStar)
  refine ⟨SxStar, hFeas1, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨ch.rate hK SxStar, ?_⟩ ⟨SxStar, hFeas1, rfl⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact hMax1 Sx hSx
  · refine csSup_le ⟨ch.rate hK SxStar, ⟨SxStar, hFeas1, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact hMax1 Sx hSx

/-- Exact equivalence between CRB-constrained multicast rate maximization and its epigraph
reformulation: for any epigraph-optimal pair `(SxStar, tStar)`,
`ch.p1OptRate hK Γbar = Real.logb 2 (1 + tStar / ch.sigmaSq)`. -/
theorem p1_equiv_p11 (ch : MulticastISACChannel) (hWell : ch.IsWellPosed) {Γbar : ℝ}
    {SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {tStar : ℝ}
    (hFeas : ch.IsP11Feasible Γbar SxStar tStar)
    (hOpt : ∀ Sx t, ch.IsP11Feasible Γbar Sx t → -tStar ≤ -t) :
    ch.p1OptRate hWell.numUsers_pos Γbar = Real.logb 2 (1 + tStar / ch.sigmaSq) := by
  set hK := hWell.numUsers_pos
  let qStar : ℝ :=
    Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad SxStar k
  have ht_le_q : tStar ≤ qStar :=
    Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ hFeas.2.1 k
  have hq_le_t : qStar ≤ tStar := by
    linarith [hOpt SxStar qStar
      ⟨hFeas.1, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k), hFeas.2.2.1, hFeas.2.2.2⟩]
  have ht_eq : tStar = qStar := le_antisymm ht_le_q hq_le_t
  have hFeas1 : ch.IsP1Feasible Γbar SxStar := by
    rw [isP1Feasible_iff_posDef,
      ch.crbReal_le_iff_trace_inv_le hWell.nr_pos hWell.radarSamples_pos hWell.sigmaRSq_pos]
    exact ⟨hFeas.1, hFeas.2.2.1, hFeas.2.2.2⟩
  have hrate_eq : ch.rate hK SxStar = Real.logb 2 (1 + tStar / ch.sigmaSq) := by
    rw [ch.rate_eq_logb_one_add_inf' hK hFeas.1.posSemidef hWell.sigmaSq_pos]
    change Real.logb 2 (1 + qStar / ch.sigmaSq) = _
    rw [ht_eq]
  have hle_star : ∀ Sx, ch.IsP1Feasible Γbar Sx → ch.rate hK Sx ≤ ch.rate hK SxStar := by
    intro Sx hSx
    rw [isP1Feasible_iff_posDef,
      ch.crbReal_le_iff_trace_inv_le hWell.nr_pos hWell.radarSamples_pos hWell.sigmaRSq_pos] at hSx
    let q : ℝ := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad Sx k
    have hq_le : q ≤ tStar := by
      linarith [hOpt Sx q ⟨hSx.1, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k), hSx.2.1, hSx.2.2⟩]
    rw [hrate_eq]
    exact ch.rate_le_logb_of_inf_le hK hWell.sigmaSq_pos hSx.1.posSemidef hq_le
  rw [← hrate_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨ch.rate hK SxStar, ⟨SxStar, hFeas1, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact hle_star Sx hSx
  · refine le_csSup ⟨ch.rate hK SxStar, ?_⟩ ⟨SxStar, hFeas1, rfl⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact hle_star Sx hSx

/-- Every Pareto boundary point `(Γbar, ch.p1OptRate hK Γbar)` for `ch.crbMin ≤ Γbar` lies in
`ch.crRegion hK`. -/
theorem p1BoundaryPoint_mem_crRegion (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin ≤ Γbar) :
    (Γbar, ch.p1OptRate hWell.numUsers_pos Γbar) ∈ ch.crRegion hWell.numUsers_pos := by
  obtain ⟨SxStar, hFeas, hRate⟩ := ch.exists_p1Optimal hWell hΓ
  rw [isP1Feasible_iff] at hFeas
  rw [mem_crRegion_iff]
  exact ⟨SxStar, hFeas.1, hFeas.2, le_of_eq hRate.symm⟩

/-- Monotonicity of `ch.p1OptRate hK` with respect to the CRB threshold `Γbar`. -/
theorem p1OptRate_mono (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) {Γbar₁ Γbar₂ : ℝ} (hle : Γbar₁ ≤ Γbar₂) :
    ch.p1OptRate hK Γbar₁ ≤ ch.p1OptRate hK Γbar₂ := by
  rw [p1OptRate_def, p1OptRate_def]
  have hsub : ch.rate hK '' {Sx | ch.IsP1Feasible Γbar₁ Sx} ⊆
      ch.rate hK '' {Sx | ch.IsP1Feasible Γbar₂ Sx} := by
    rintro _ ⟨Sx, hSx, rfl⟩
    exact ⟨Sx, ⟨hSx.1, le_trans hSx.2 (WithTop.coe_le_coe.mpr hle)⟩, rfl⟩
  have hBdd : BddAbove (ch.rate hK '' {Sx | ch.IsP1Feasible Γbar₂ Sx}) := by
    refine ⟨Real.logb 2 (1 + ch.power *
      (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq), ?_⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact ch.rate_le_bound hK hSx.1.1 hSx.1.2 hσ
  by_cases hne : (ch.rate hK '' {Sx | ch.IsP1Feasible Γbar₁ Sx}).Nonempty
  · exact csSup_le_csSup hBdd hne hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    by_cases hne2 : (ch.rate hK '' {Sx | ch.IsP1Feasible Γbar₂ Sx}).Nonempty
    · obtain ⟨r, hr⟩ := hne2
      rcases hr with ⟨Sx, hSx, rfl⟩
      exact le_trans (ch.rate_nonneg hK hSx.1.1 hσ) (le_csSup hBdd ⟨Sx, hSx, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne2
      rw [hne2, Real.sSup_empty]

/-- At the minimum CRB threshold `Γbar = ch.crbMin`, the CRB-constrained optimal rate equals
`ch.sensingRate hK`. -/
theorem p1OptRate_at_crbMin (ch : MulticastISACChannel) (hWell : ch.IsWellPosed) :
    ch.p1OptRate hWell.numUsers_pos ch.crbMin = ch.sensingRate hWell.numUsers_pos := by
  set hK := hWell.numUsers_pos
  have hset : {Sx | ch.IsP1Feasible ch.crbMin Sx} = {ch.sensingCov} := by
    ext Sx
    simp only [isP1Feasible_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hFeas, hCrb⟩
      have hge :=
        ch.crbMin_le_crb hWell.radarSamples_pos hWell.sigmaRSq_pos.le hWell.power_pos hFeas
      exact (ch.crb_eq_crbMin_iff hWell.nt_pos hWell.nr_pos hWell.radarSamples_pos
        hWell.sigmaRSq_pos hWell.power_pos hFeas).mp (le_antisymm hCrb hge)
    · rintro rfl
      exact ⟨ch.sensingCov_mem_feasibleCovs hWell.power_pos.le,
        le_of_eq (ch.crb_sensingCov_eq_crbMin hWell.nt_pos hWell.power_pos)⟩
  rw [p1OptRate_def, hset, Set.image_singleton, csSup_singleton, sensingRate_def]

/-- Whenever `ch.crbCom hK ≤ ↑Γbar`, the CRB-constrained optimal rate equals `ch.maxRate hK`. -/
theorem p1OptRate_eq_maxRate_of_crbCom_le (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbCom hWell.numUsers_pos ≤ ↑Γbar) :
    ch.p1OptRate hWell.numUsers_pos Γbar = ch.maxRate hWell.numUsers_pos := by
  set hK := hWell.numUsers_pos
  have hlt : ch.crbCom hK < ⊤ := lt_of_le_of_lt hΓ (WithTop.coe_lt_top Γbar)
  obtain ⟨SxCom, hFeas, hMax, hCrb⟩ := ch.exists_rateMaxCov_crb_eq_crbCom hK hWell.nr_pos
    hWell.radarSamples_pos hWell.sigmaSq_pos hWell.sigmaRSq_pos hlt
  have hFeas1 : ch.IsP1Feasible Γbar SxCom := ⟨hFeas, hCrb ▸ hΓ⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨ch.rate hK SxCom, ⟨SxCom, hFeas1, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact ch.rate_le_maxRate hK hWell.sigmaSq_pos hSx.1
  · rw [← hMax]
    refine le_csSup ⟨ch.maxRate hK, ?_⟩ ⟨SxCom, hFeas1, rfl⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact ch.rate_le_maxRate hK hWell.sigmaSq_pos hSx.1

/-- Strict monotonicity of `ch.p1OptRate hK` on the tradeoff range below `ch.crbCom hK`. -/
theorem p1OptRate_strictMonoOn_crb (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γ₁ Γ₂ : ℝ} (hΓ₁ : ch.crbMin ≤ Γ₁) (h12 : Γ₁ < Γ₂)
    (hCom : (Γ₁ : WithTop ℝ) < ch.crbCom hWell.numUsers_pos) :
    ch.p1OptRate hWell.numUsers_pos Γ₁ < ch.p1OptRate hWell.numUsers_pos Γ₂ := by
  set hK := hWell.numUsers_pos
  obtain ⟨Sx₁, hFeas₁, hRate₁⟩ := ch.exists_p1Optimal hWell hΓ₁
  obtain ⟨hPos₁, hCrb₁, hPow₁⟩ := (ch.isP1Feasible_iff_posDef Γ₁ Sx₁).mp hFeas₁
  have hRate₁_lt : ch.rate hK Sx₁ < ch.maxRate hK := by
    refine lt_of_le_of_ne (ch.rate_le_maxRate hK hWell.sigmaSq_pos hFeas₁.1) fun heq ↦ ?_
    have hle := ch.crbCom_le_of_isMaxRate hK hWell.radarSamples_pos hWell.sigmaRSq_pos.le
      hFeas₁.1 heq
    exact not_le_of_gt hCom (le_trans hle hFeas₁.2)
  obtain ⟨SxM, hFeasM, hRateM⟩ :=
    ch.exists_rateMaxCov hK hWell.sigmaSq_pos hWell.power_pos.le
  let qMin : Matrix (Fin ch.nt) (Fin ch.nt) ℂ → ℝ := fun S ↦
    Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad S k
  have hqMin_lt : qMin Sx₁ < qMin SxM := by
    by_contra! hle
    have hrate_le : ch.rate hK SxM ≤ ch.rate hK Sx₁ := by
      rw [ch.rate_eq_logb_one_add_inf' hK hFeasM.1 hWell.sigmaSq_pos,
        ch.rate_eq_logb_one_add_inf' hK hPos₁.posSemidef hWell.sigmaSq_pos]
      have hnn : 0 ≤ qMin SxM :=
        Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ch.channelQuad_nonneg hFeasM.1 k
      have hpos : 0 < 1 + qMin SxM / ch.sigmaSq := by
        have := div_nonneg hnn hWell.sigmaSq_pos.le
        linarith
      have harg : 1 + qMin SxM / ch.sigmaSq ≤ 1 + qMin Sx₁ / ch.sigmaSq :=
        add_le_add_right (div_le_div_of_nonneg_right hle hWell.sigmaSq_pos.le) 1
      exact (Real.logb_le_logb one_lt_two hpos (lt_of_lt_of_le hpos harg)).mpr harg
    linarith
  let mix : ℝ → Matrix (Fin ch.nt) (Fin ch.nt) ℂ := fun t ↦ (1 - t) • Sx₁ + t • SxM
  have hmix_cont : Continuous mix :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcrb_contAt : ContinuousAt (fun t ↦ ch.crbReal (mix t)) 0 := by
    have h0 : mix 0 = Sx₁ := by simp [mix]
    have hinv : ContinuousAt (fun M : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦ ch.crbReal M) (mix 0) :=
      ((continuous_const.mul continuous_re_trace).continuousAt.comp
        (by rw [h0]; exact continuousAt_inv_of_posDef hPos₁))
    exact hinv.comp hmix_cont.continuousAt
  have hlt_at0 : ch.crbReal (mix 0) < Γ₂ := by
    have h0 : mix 0 = Sx₁ := by simp [mix]
    rw [h0]
    exact lt_of_le_of_lt hCrb₁ h12
  have hev_crb := Metric.tendsto_nhds.mp hcrb_contAt.tendsto (Γ₂ - ch.crbReal (mix 0))
    (sub_pos.mpr hlt_at0)
  rw [Metric.eventually_nhds_iff] at hev_crb
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_crb
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hCrb_mix : ch.crbReal (mix ε) ≤ Γ₂ := by
    have hdist : dist ε 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_δ
    have hbound := hδ hdist
    rw [Real.dist_eq, abs_lt] at hbound
    linarith
  have hPos_mix : (mix ε).PosDef :=
    (hPos₁.smul (by linarith : 0 < 1 - ε)).add_posSemidef (hFeasM.1.smul hε_pos.le)
  have hPow_mix : ch.powerTrace (mix ε) ≤ ch.power := by
    dsimp only [mix]
    rw [powerTrace_add, powerTrace_smul, powerTrace_smul]
    calc
      (1 - ε) * ch.powerTrace Sx₁ + ε * ch.powerTrace SxM
          ≤ (1 - ε) * ch.power + ε * ch.power :=
            add_le_add (mul_le_mul_of_nonneg_left hPow₁ (by linarith))
              (mul_le_mul_of_nonneg_left hFeasM.2 hε_pos.le)
      _ = ch.power := by ring
  have hFeas_mix : ch.IsP1Feasible Γ₂ (mix ε) :=
    (ch.isP1Feasible_iff_posDef Γ₂ (mix ε)).mpr ⟨hPos_mix, hCrb_mix, hPow_mix⟩
  have hqMin_mix_gt : qMin Sx₁ < qMin (mix ε) := by
    refine (Finset.lt_inf'_iff ⟨⟨0, hK⟩, Finset.mem_univ _⟩).mpr fun k _ ↦ ?_
    have hk₁ : qMin Sx₁ ≤ ch.channelQuad Sx₁ k := Finset.inf'_le _ (Finset.mem_univ k)
    have hkM : qMin SxM ≤ ch.channelQuad SxM k := Finset.inf'_le _ (Finset.mem_univ k)
    have hquad_eq : ch.channelQuad (mix ε) k =
        (1 - ε) * ch.channelQuad Sx₁ k + ε * ch.channelQuad SxM k := by
      simp only [mix, channelQuad_add, channelQuad_smul]
    have hquad_ge : (1 - ε) * qMin Sx₁ + ε * qMin SxM ≤ ch.channelQuad (mix ε) k := by
      rw [hquad_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hk₁ (by linarith))
        (mul_le_mul_of_nonneg_left hkM hε_pos.le)
    have hgap : 0 < ε * (qMin SxM - qMin Sx₁) := mul_pos hε_pos (sub_pos.mpr hqMin_lt)
    linarith
  have hRate_lt_mix : ch.rate hK Sx₁ < ch.rate hK (mix ε) := by
    rw [ch.rate_eq_logb_one_add_inf' hK hPos₁.posSemidef hWell.sigmaSq_pos,
      ch.rate_eq_logb_one_add_inf' hK hPos_mix.posSemidef hWell.sigmaSq_pos]
    have hnn : 0 ≤ qMin Sx₁ :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
        ch.channelQuad_nonneg hPos₁.posSemidef k
    have hpos : 0 < 1 + qMin Sx₁ / ch.sigmaSq := by
      have := div_nonneg hnn hWell.sigmaSq_pos.le
      linarith
    have harg : 1 + qMin Sx₁ / ch.sigmaSq < 1 + qMin (mix ε) / ch.sigmaSq :=
      add_lt_add_right (div_lt_div_of_pos_right hqMin_mix_gt hWell.sigmaSq_pos) 1
    have hpos2 : 0 < 1 + qMin (mix ε) / ch.sigmaSq := lt_trans hpos harg
    simp only [Real.logb]
    exact div_lt_div_of_pos_right (Real.log_lt_log hpos harg) (Real.log_pos one_lt_two)
  have hBdd2 : BddAbove (ch.rate hK '' {S | ch.IsP1Feasible Γ₂ S}) := by
    refine ⟨ch.maxRate hK, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact ch.rate_le_maxRate hK hWell.sigmaSq_pos hS.1
  rw [← hRate₁]
  exact lt_of_lt_of_le hRate_lt_mix (le_csSup hBdd2 ⟨mix ε, hFeas_mix, rfl⟩)

/-- Epigraph characterization of the achievable CRB--rate region `\mathcal{C}(P)` in terms of
`ch.p1OptRate`. -/
theorem mem_crRegion_iff_p1OptRate (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    (p : ℝ × ℝ) :
    p ∈ ch.crRegion hWell.numUsers_pos ↔
      ch.crbMin ≤ p.1 ∧ p.2 ≤ ch.p1OptRate hWell.numUsers_pos p.1 := by
  set hK := hWell.numUsers_pos
  constructor
  · intro hp
    rw [mem_crRegion_iff] at hp
    obtain ⟨Sx, hFeas, hCrb, hRate⟩ := hp
    have hmin : (ch.crbMin : WithTop ℝ) ≤ ↑p.1 :=
      le_trans (ch.crbMin_le_crb hWell.radarSamples_pos hWell.sigmaRSq_pos.le hWell.power_pos
        hFeas) hCrb
    have hBdd : BddAbove (ch.rate hK '' {S | ch.IsP1Feasible p.1 S}) := by
      refine ⟨ch.maxRate hK, ?_⟩
      rintro _ ⟨S, hS, rfl⟩
      exact ch.rate_le_maxRate hK hWell.sigmaSq_pos hS.1
    refine ⟨WithTop.coe_le_coe.mp hmin, le_trans hRate ?_⟩
    exact le_csSup hBdd ⟨Sx, ⟨hFeas, hCrb⟩, rfl⟩
  · rintro ⟨hmin, hrate⟩
    exact ch.crRegion_upward_rightward_closed hK
      (ch.p1BoundaryPoint_mem_crRegion hWell hmin) le_rfl hrate

/-- Complete Pareto boundary characterization of `\mathcal{C}(P)`: a point `p ∈ ℝ × ℝ` is Pareto
optimal in `ch.crRegion hK` if and only if `ch.crbMin ≤ p.1`, `(p.1 : WithTop ℝ) ≤ ch.crbCom hK`,
and `p.2 = ch.p1OptRate hK p.1`. -/
theorem isParetoOptimal_crRegion_iff (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    (p : ℝ × ℝ) :
    (p ∈ ch.crRegion hWell.numUsers_pos ∧
        ∀ q ∈ ch.crRegion hWell.numUsers_pos, q.1 ≤ p.1 → p.2 ≤ q.2 → q = p) ↔
      ch.crbMin ≤ p.1 ∧ (p.1 : WithTop ℝ) ≤ ch.crbCom hWell.numUsers_pos ∧
        p.2 = ch.p1OptRate hWell.numUsers_pos p.1 := by
  set hK := hWell.numUsers_pos
  constructor
  · rintro ⟨hp, hPar⟩
    obtain ⟨hmin, hle_opt⟩ := (ch.mem_crRegion_iff_p1OptRate hWell p).mp hp
    refine ⟨hmin, ?_, ?_⟩
    · by_contra! hgt
      have hlt : ch.crbCom hK < ⊤ := lt_of_lt_of_le hgt le_top
      obtain ⟨SxCom, hFeas, hMax, hCrb⟩ := ch.exists_rateMaxCov_crb_eq_crbCom hK hWell.nr_pos
        hWell.radarSamples_pos hWell.sigmaSq_pos hWell.sigmaRSq_pos hlt
      have hPosCom : SxCom.PosDef := by
        have hunit : IsUnit SxCom := by
          classical
          by_contra hnu
          rw [ch.crb_eq_top_of_not_isUnit hnu] at hCrb
          exact hlt.ne hCrb.symm
        exact posDef_of_posSemidef_of_isUnit hFeas.1 hunit
      have hCrb_lt : ch.crbReal SxCom < p.1 := by
        rw [ch.crb_eq_coe_of_posDef hPosCom] at hCrb
        rw [← hCrb] at hgt
        exact WithTop.coe_lt_coe.mp hgt
      have hq_mem : (ch.crbReal SxCom, ch.maxRate hK) ∈ ch.crRegion hK := by
        rw [mem_crRegion_iff]
        exact ⟨SxCom, hFeas, by rw [ch.crb_eq_coe_of_posDef hPosCom], le_of_eq hMax.symm⟩
      have hp_le_max : p.2 ≤ ch.maxRate hK := by
        obtain ⟨Sx, hFeasP, _, hRateP⟩ := (ch.mem_crRegion_iff hK p).mp hp
        exact le_trans hRateP (ch.rate_le_maxRate hK hWell.sigmaSq_pos hFeasP)
      have hEq := hPar (ch.crbReal SxCom, ch.maxRate hK) hq_mem hCrb_lt.le hp_le_max
      have h1 := congrArg Prod.fst hEq
      linarith
    · have hbd_mem : (p.1, ch.p1OptRate hK p.1) ∈ ch.crRegion hK :=
        ch.p1BoundaryPoint_mem_crRegion hWell hmin
      have hEq := hPar (p.1, ch.p1OptRate hK p.1) hbd_mem le_rfl hle_opt
      exact (congrArg Prod.snd hEq).symm
  · rintro ⟨hmin, hle_com, hr_eq⟩
    refine ⟨(ch.mem_crRegion_iff_p1OptRate hWell p).mpr ⟨hmin, le_of_eq hr_eq⟩, ?_⟩
    intro q hq hq1 hq2
    obtain ⟨hq_min, hq_le_opt⟩ := (ch.mem_crRegion_iff_p1OptRate hWell q).mp hq
    have hopt_mono : ch.p1OptRate hK q.1 ≤ ch.p1OptRate hK p.1 :=
      ch.p1OptRate_mono hK hWell.sigmaSq_pos hq1
    have hq2_eq : q.2 = p.2 := le_antisymm (le_trans hq_le_opt (hr_eq ▸ hopt_mono)) hq2
    have hq1_eq : q.1 = p.1 := by
      refine le_antisymm hq1 ?_
      by_contra! hlt
      have hlt_com : (q.1 : WithTop ℝ) < ch.crbCom hK :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hle_com
      have hstrict := ch.p1OptRate_strictMonoOn_crb hWell hq_min hlt hlt_com
      linarith
    exact Prod.ext hq1_eq hq2_eq

end MulticastISACChannel

end Papers.arxiv_2205_15615
