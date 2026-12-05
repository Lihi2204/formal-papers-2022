module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.ConvexTilting
public import Papers.arxiv_2204_08059.PencilHQT
public import Papers.arxiv_2204_08059.TrajectoryWhitening

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Data.EReal.Operations

/-!
# Effective Cumulant Domain, Asymptotic CGF Regularity, and Divergence Outside Closure

This module establishes the spectral characterization of the effective domain `Λ`, convergence and
regularity of the asymptotic cumulant generating function `φ`, convergence of finite-horizon CGF
derivatives, endpoint limits and finiteness, and divergence outside the closure of `Λ` under
standard Lean axioms.

## Main declarations

- `xiMinus`, `xiPlus`, `xiMinus_le_xiPlus`, `lem_lambdaset`, `effectiveDomainSet_subset_Iic_xi`,
  `openEffectiveDomain_eq_strict_xi`, `openEffectiveDomain_subset_effectiveDomainSet`,
  `convex_effectiveDomainSet`, `lambdaMinus_lt_zero`, `zero_lt_lambdaPlus`,
  `zero_mem_openEffectiveDomain`, `closure_openEffectiveDomain_eq`,
  `closure_effectiveDomainSet_eq`
- `prop_cgf`, `prop_cgf_ereal`, `asymptoticCGF_zero`, `convexOn_asymptoticCGF`,
  `differentiableAt_asymptoticCGF`, `differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain`,
  `continuousOn_deriv_asymptoticCGF`, `tendsto_deriv_cgf`
- `tendsto_slopePlus_asymptoticCGF`, `tendsto_slopeMinus_asymptoticCGF`,
  `tendsto_cgfPlus_asymptoticCGF`, `tendsto_cgfMinus_asymptoticCGF`, `bot_lt_cgfPlus_of_lt_top`,
  `cgfPlus_lt_top_of_lt_top`, `bot_lt_cgfMinus_of_bot_lt`, `cgfMinus_lt_top_of_bot_lt`
- `tendsto_erealCGF_top_of_not_mem_closure`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1 (`lines 428–455`): `prop_cgf`, `convexOn_asymptoticCGF`,
    `differentiableAt_asymptoticCGF`, endpoint slope/CGF limits and finiteness.
  - Section 2.2 (, , ,
    , lines 1179–1391): `xiMinus`, `xiPlus`, `lem_lambdaset`, interval
    characterizations, `prop_cgf`, `asymptoticCGF_zero`, `convexOn_asymptoticCGF`,
    `differentiableAt_asymptoticCGF`, `continuousOn_deriv_asymptoticCGF`, `tendsto_deriv_cgf`,
    `tendsto_erealCGF_top_of_not_mem_closure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder Interval

/-! ### 1. Generalized Rayleigh Extrema and Effective-Domain Characterization -/

section EffectiveDomainCharacterization

/-- Asymptotic lower generalized Rayleigh extremum
`ξ_- := lim_{N → ∞} inf_{z ≠ 0} Re⟨z, M_N z⟩ / Re⟨z, Σ_N⁻¹ z⟩`. -/
def xiMinus {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (liminf (fun N : ℕ ↦
    ((sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) : ℝ) : EReal)) atTop).toReal

theorem xiMinus_def {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    xiMinus S S₀ L U R V =
      (liminf (fun N : ℕ ↦
        ((sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) : ℝ) : EReal)) atTop).toReal := by rfl

/-- Asymptotic upper generalized Rayleigh extremum
`ξ_+ := lim_{N → ∞} sup_{z ≠ 0} Re⟨z, M_N z⟩ / Re⟨z, Σ_N⁻¹ z⟩`. -/
def xiPlus {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (limsup (fun N : ℕ ↦
    ((sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) : ℝ) : EReal)) atTop).toReal

theorem xiPlus_def {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    xiPlus S S₀ L U R V =
      (limsup (fun N : ℕ ↦
        ((sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) : ℝ) : EReal)) atTop).toReal := by rfl

private lemma nonempty_ne_zero_block {d : ℕ} [NeZero d] (N : ℕ) :
    ({z : EuclideanSpace ℂ (Fin (N + 2) × Fin d) | z ≠ 0}).Nonempty := by
  let p₀ : Fin (N + 2) × Fin d := (⟨0, Nat.succ_pos _⟩, ⟨0, NeZero.pos d⟩)
  refine ⟨EuclideanSpace.single p₀ 1, fun hz ↦ ?_⟩
  have h1 : (EuclideanSpace.single p₀ (1 : ℂ)).ofLp p₀ = 0 := by simp [hz]
  simp at h1

private lemma abs_re_inner_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    open scoped Matrix.Norms.L2Operator in
    |(inner ℂ z (A.toEuclideanLin z)).re| ≤ ‖A‖ * ‖z‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  calc |(inner ℂ z (A.toEuclideanLin z)).re|
      ≤ ‖inner ℂ z (A.toEuclideanLin z)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖z‖ * ‖A.toEuclideanLin z‖ := norm_inner_le_norm z (A.toEuclideanLin z)
    _ = ‖z‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A z‖ := by rw [Matrix.toEuclideanCLM_apply]
    _ ≤ ‖z‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖z‖) := by
        gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm z
    _ = ‖A‖ * ‖z‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private lemma inner_sub_smul_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (A B : Matrix ι ι ℝ) (z : EuclideanSpace ℂ ι) :
    (inner ℂ z (((a • A - b • B).map Complex.ofRealHom).toEuclideanLin z)).re =
      a * (inner ℂ z ((A.map Complex.ofRealHom).toEuclideanLin z)).re -
      b * (inner ℂ z ((B.map Complex.ofRealHom).toEuclideanLin z)).re := by
  have hm : (a • A - b • B).map Complex.ofRealHom =
      (a : ℂ) • A.map Complex.ofRealHom - (b : ℂ) • B.map Complex.ofRealHom := by
    ext i j; simp [Complex.ofReal_sub, Complex.ofReal_mul]
  rw [hm, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private lemma genRayleigh_mul_lt_of_posDef {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {N : ℕ} {a b : ℝ}
    (hpd : ((a • invTrajectoryCov S S₀ N - b • quadMatrix L U R V N).map
      Complex.ofRealHom).PosDef)
    {z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)} (hz : z ≠ 0) :
    b * genRayleigh S S₀ L U R V N z < a := by
  have : Nonempty (Fin (N + 2) × Fin d) := ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, NeZero.pos d⟩)⟩
  have hray := (posDef_iff_rayleighMin_pos hpd.isHermitian).mp hpd
  have hden := inner_invTrajectoryCov_pos_of_ne_zero (S := S) hS₀ N hz
  have hq : 0 < (inner ℂ z (((a • invTrajectoryCov S S₀ N - b • quadMatrix L U R V N).map
      Complex.ofRealHom).toEuclideanLin z)).re :=
    lt_of_lt_of_le (mul_pos hray (sq_pos_of_pos (norm_pos_iff.mpr hz)))
      (rayleighMin_mul_norm_sq_le _ z)
  rw [inner_sub_smul_re] at hq
  rw [genRayleigh_def, mul_div_assoc', div_lt_iff₀ hden]
  linarith

private lemma le_rayleighMin_pencil_of_genRayleigh_le {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {N : ℕ}
    {a b ε σ : ℝ} (hε : 0 ≤ ε)
    (hσ : σ ≤ rayleighMin ((invTrajectoryCov S S₀ N).map Complex.ofRealHom))
    (hbound : ∀ z : EuclideanSpace ℂ (Fin (N + 2) × Fin d),
      z ≠ 0 → b * genRayleigh S S₀ L U R V N z ≤ a - ε) :
    ε * σ ≤ rayleighMin
      ((a • invTrajectoryCov S S₀ N - b • quadMatrix L U R V N).map Complex.ofRealHom) := by
  have : Nonempty (Fin (N + 2) × Fin d) := ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, NeZero.pos d⟩)⟩
  rw [le_rayleighMin_iff]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hden := inner_invTrajectoryCov_pos_of_ne_zero (S := S) hS₀ N hz
    have hge : σ * ‖z‖ ^ 2 ≤ (inner ℂ z
        ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re :=
      (mul_le_mul_of_nonneg_right hσ (sq_nonneg _)).trans (rayleighMin_mul_norm_sq_le _ z)
    have hray := hbound z hz
    rw [genRayleigh_def, mul_div_assoc', div_le_iff₀ hden] at hray
    rw [inner_sub_smul_re]
    nlinarith [mul_le_mul_of_nonneg_left hge hε]

private lemma hqtMatrix_posDef_of_subseq {d : ℕ} [NeZero d]
    {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    {q : ℝ} (hq : 0 < q) (Ns : ℕ → ℕ) (hNs_top : Tendsto Ns atTop atTop)
    (hNs_ge : ∀ k : ℕ, 1 ≤ Ns k ∧ q ≤ rayleighMin (hqtMatrix A D B E (Ns k))) :
    q ≤ hqtSymbolInf D E ∧ (hqtLimitBoundary A D B E).PosDef ∧
      ∀ᶠ N in atTop, (hqtMatrix A D B E N).PosDef := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hpart : ∀ k : ℕ, 1 ≤ Ns k ∧ q ≤ rayleighMin (hqtBulk D E (Ns k)) ∧
      q ≤ rayleighMin (hqtBoundary A D B E (Ns k)) := fun k ↦ by
    obtain ⟨hN1, hQ⟩ := hNs_ge k
    obtain ⟨hT, _, hS⟩ := lem_primo_part1 hD hN1 hq hQ
    exact ⟨hN1, hT, hS⟩
  have hbulk_all : ∀ N : ℕ, 1 ≤ N → q ≤ rayleighMin (hqtBulk D E N) :=
    lem_secondo_part1 D E ⟨Ns, hNs_top, fun k ↦ ⟨(hpart k).1, (hpart k).2.1⟩⟩
  have hq_sym : q ≤ hqtSymbolInf D E := (lem_secondo_part2 D E q).mp hbulk_all
  obtain ⟨hS_lim, _, _⟩ := lem_terzo_part2 hA hD hB (lt_of_lt_of_le hq hq_sym)
  have hq_lim : q ≤ rayleighMin (hqtLimitBoundary A D B E) :=
    ge_of_tendsto (((continuous_rayleighMin.tendsto _).comp hS_lim).comp hNs_top)
      (Eventually.of_forall fun k ↦ (hpart k).2.2)
  have hSinf_pd : (hqtLimitBoundary A D B E).PosDef :=
    (posDef_iff_rayleighMin_pos
      (isHermitian_hqtLimitBoundary hA hD hB (lt_of_lt_of_le hq hq_sym))).mpr
      (lt_of_lt_of_le hq hq_lim)
  have hS_ev_pd : ∀ᶠ N in atTop, (hqtBoundary A D B E N).PosDef :=
    posDef_of_tendsto_posDef (Eventually.of_forall fun N ↦ isHermitian_hqtBoundary hA hD hB E N)
      hS_lim hSinf_pd
  refine ⟨hq_sym, hSinf_pd, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hS_ev_pd] with N hN hSN
  have : Nonempty (Fin N × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, NeZero.pos d⟩)⟩
  have hT_pd : (hqtBulk D E N).PosDef :=
    (posDef_iff_rayleighMin_pos (isHermitian_hqtBulk hD E N)).mpr
      (lt_of_lt_of_le hq (hbulk_all N hN))
  exact (lem_primo_part2 hN hT_pd hSN).1

private lemma tendsto_scaled_sSup_genRayleigh {d : ℕ} [NeZero d]
    (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (lam₀ : ℝ) :
    ∃ ξ₀ : ℝ, Tendsto (fun N : ℕ ↦
      sSup ((fun z ↦ lam₀ * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0})) atTop (𝓝 ξ₀) := by
  open scoped Matrix.Norms.L2Operator in
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hQ_seq : IsHQTSeq fun N ↦ (quadMatrix L U R V N).map Complex.ofRealHom := by
    simpa only [zero_smul, neg_smul, one_smul, zero_sub, neg_neg] using
      isHQTSeq_pencil 0 (-1) hS₀_symm hL hU hR S V
  obtain ⟨C, hC_nn, hC_norm⟩ := lem_norm_of_isHQTSeq hQ_seq
  obtain ⟨σ, hσ_pos, hσ_bound⟩ := lem_sigma hS hS₀
  let g : ℕ → ℝ := fun N ↦ sSup ((fun z ↦ lam₀ * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0})
  let B : ℝ := |lam₀| * (C / σ)
  have hgen_bound : ∀ N : ℕ, 1 ≤ N →
      ∀ {z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)}, z ≠ 0 →
        |lam₀ * genRayleigh S S₀ L U R V N z| ≤ B := by
    intro N hN z hz
    have hden_pos := inner_invTrajectoryCov_pos_of_ne_zero (S := S) hS₀ N hz
    have hden_ge : σ * ‖z‖ ^ 2 ≤
        (inner ℂ z ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re :=
      (mul_le_mul_of_nonneg_right (hσ_bound N hN) (sq_nonneg _)).trans
        (rayleighMin_mul_norm_sq_le _ z)
    have hnum_le :
        |(inner ℂ z ((quadMatrix L U R V N).map Complex.ofRealHom |>.toEuclideanLin z)).re| ≤
          C * ‖z‖ ^ 2 :=
      (abs_re_inner_le_l2_opNorm _ z).trans
        (mul_le_mul_of_nonneg_right (hC_norm N hN) (sq_nonneg _))
    have hray_abs : |genRayleigh S S₀ L U R V N z| ≤ C / σ := by
      rw [genRayleigh_def, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hσ_pos]
      calc |(inner ℂ z ((quadMatrix L U R V N).map Complex.ofRealHom |>.toEuclideanLin z)).re| * σ
          ≤ (C * ‖z‖ ^ 2) * σ := mul_le_mul_of_nonneg_right hnum_le hσ_pos.le
        _ = C * (σ * ‖z‖ ^ 2) := by ring
        _ ≤ C * (inner ℂ z
              ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re :=
            mul_le_mul_of_nonneg_left hden_ge hC_nn
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hray_abs (abs_nonneg lam₀)
  have hg_bound : ∀ N : ℕ, 1 ≤ N → -B ≤ g N ∧ g N ≤ B := by
    intro N hN
    obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) N
    have hne : ((fun z ↦ lam₀ * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0}).Nonempty :=
      ⟨_, ⟨z₀, hz₀, rfl⟩⟩
    have hbdd : BddAbove ((fun z ↦ lam₀ * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0}) :=
      ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hgen_bound N hN hz)).2⟩
    refine ⟨(abs_le.mp (hgen_bound N hN hz₀)).1.trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩),
      csSup_le hne ?_⟩
    rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hgen_bound N hN hz)).2
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop g :=
    ⟨-B, (eventually_ge_atTop 1).mono fun N hN ↦ (hg_bound N hN).1⟩
  have hbdd_hi : IsBoundedUnder (· ≤ ·) atTop g :=
    ⟨B, (eventually_ge_atTop 1).mono fun N hN ↦ (hg_bound N hN).2⟩
  let ξ₀ : ℝ := liminf g atTop
  have hls_le_ξ₀ : limsup g atTop ≤ ξ₀ := by
    by_contra hnot
    let ξ : ℝ := (ξ₀ + limsup g atTop) / 2
    let ε : ℝ := (ξ - ξ₀) / 2
    have hlt : ξ₀ < limsup g atTop := lt_of_not_ge hnot
    have hξ_lt : ξ < limsup g atTop := by dsimp [ξ]; linarith
    have hε_pos : 0 < ε := by dsimp [ε, ξ]; linarith
    have hli_lt : liminf g atTop < ξ - ε := by dsimp [ε, ξ, ξ₀]; linarith
    have hfreq : ∃ᶠ N in atTop, 1 ≤ N ∧ g N < ξ - ε :=
      ((frequently_lt_of_liminf_lt hbdd_hi.isCoboundedUnder_ge hli_lt).and_eventually
        (eventually_ge_atTop 1)).mono fun N hN ↦ ⟨hN.2, hN.1⟩
    have hnext : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ g N < ξ - ε :=
      fun M ↦ (frequently_atTop.mp hfreq) M
    classical
    let Ns : ℕ → ℕ := Nat.rec (Nat.find (hnext 1)) fun _ prev ↦ Nat.find (hnext (prev + 1))
    have hNs_prop : ∀ k : ℕ, 1 ≤ Ns k ∧ g (Ns k) < ξ - ε := fun k ↦ by
      induction k with
      | zero => exact (Nat.find_spec (hnext 1)).2
      | succ k _ => exact (Nat.find_spec (hnext (Ns k + 1))).2
    have hNs_strict : StrictMono Ns := strictMono_nat_of_lt_succ fun k ↦ by
      have hk := (Nat.find_spec (hnext (Ns k + 1))).1
      change Ns k < Nat.find (hnext (Ns k + 1)); omega
    have hNs_ray : ∀ k : ℕ, 1 ≤ Ns k ∧ ε * σ ≤ rayleighMin (hqtMatrix
        (toComplexMatrix (ξ • (S₀⁻¹ + Sᵀ * S) - lam₀ • L))
        (toComplexMatrix (ξ • (1 + Sᵀ * S) - lam₀ • U))
        (toComplexMatrix (ξ • 1 - lam₀ • R))
        (toComplexMatrix (-(ξ • S + lam₀ • V))) (Ns k)) := by
      intro k
      refine ⟨(hNs_prop k).1, ?_⟩
      rw [← pencil_eq_hqtMatrix ξ lam₀ S S₀ L U R V (Ns k)]
      refine le_rayleighMin_pencil_of_genRayleigh_le hS₀ hε_pos.le
        (hσ_bound (Ns k) (hNs_prop k).1) fun z hz ↦ ?_
      have hbdd :
          BddAbove ((fun w ↦ lam₀ * genRayleigh S S₀ L U R V (Ns k) w) '' {w | w ≠ 0}) :=
        ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.mp (hgen_bound (Ns k) (hNs_prop k).1 hw)).2⟩
      exact ((le_csSup hbdd ⟨z, hz, rfl⟩).trans_lt (hNs_prop k).2).le
    have hpd_ev := (hqtMatrix_posDef_of_subseq (isHermitian_pencilLeft hS₀_symm hL S ξ lam₀)
      (isHermitian_pencilBulk hU S ξ lam₀) (isHermitian_pencilRight hR ξ lam₀)
      (mul_pos hε_pos hσ_pos) Ns hNs_strict.tendsto_atTop hNs_ray).2.2
    have hls_le : limsup g atTop ≤ ξ := by
      refine Filter.limsup_le_of_le hbdd_lo.isCoboundedUnder_le ?_
      filter_upwards [eventually_ge_atTop 1, hpd_ev] with N _ hpd
      rw [← pencil_eq_hqtMatrix ξ lam₀ S S₀ L U R V N] at hpd
      obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) N
      refine csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (genRayleigh_mul_lt_of_posDef hS₀ hpd hz).le
    exact absurd (hls_le.trans_lt hξ_lt) (lt_irrefl _)
  exact ⟨ξ₀, tendsto_of_le_liminf_of_limsup_le (le_refl ξ₀) hls_le_ξ₀⟩

private lemma tendsto_sInf_sSup_genRayleigh {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Tendsto (fun N : ℕ ↦ sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})) atTop
        (𝓝 (xiMinus S S₀ L U R V)) ∧
      Tendsto (fun N : ℕ ↦ sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})) atTop
        (𝓝 (xiPlus S S₀ L U R V)) ∧
      xiMinus S S₀ L U R V ≤ xiPlus S S₀ L U R V := by
  obtain ⟨ξp, hξp⟩ := tendsto_scaled_sSup_genRayleigh S S₀ L U R V hS hS₀ hL hU hR 1
  obtain ⟨ξm, hξm⟩ := tendsto_scaled_sSup_genRayleigh S S₀ L U R V hS hS₀ hL hU hR (-1)
  have hsup_eq : (fun N : ℕ ↦ sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})) =
      fun N ↦ sSup ((fun z ↦ 1 * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0}) := by ext N; simp
  have hinf_eq : (fun N : ℕ ↦ -sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})) =
      fun N ↦ sSup ((fun z ↦ -1 * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0}) := by
    ext N
    have hlo := genRayleigh_bddBelow (S := S) (S₀ := S₀) (L := L) (U := U) (R := R) (V := V)
      hS₀ hL hU hR N
    obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) N
    refine le_antisymm ?_ (csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_)
    · rw [neg_le]; refine le_csInf ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_; rintro _ ⟨z, hz, rfl⟩
      rw [neg_le]
      refine le_csSup ⟨-(sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})), ?_⟩
        ⟨z, hz, by simp⟩
      rintro _ ⟨w, hw, rfl⟩; simp only [neg_one_mul, neg_le_neg_iff]
      exact csInf_le hlo ⟨w, hw, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; simp only [neg_one_mul, neg_le_neg_iff]
      exact csInf_le hlo ⟨z, hz, rfl⟩
  have ht_sup : Tendsto (fun N : ℕ ↦ sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}))
      atTop (𝓝 (xiPlus S S₀ L U R V)) := by
    have ht1 : Tendsto (fun N : ℕ ↦ sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}))
        atTop (𝓝 ξp) := by rwa [hsup_eq]
    have hxiP : xiPlus S S₀ L U R V = ξp := by
      rw [xiPlus_def, (EReal.tendsto_coe.mpr ht1).limsup_eq, EReal.toReal_coe]
    rwa [hxiP]
  have ht_inf : Tendsto (fun N : ℕ ↦ sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}))
      atTop (𝓝 (xiMinus S S₀ L U R V)) := by
    have ht1 : Tendsto (fun N : ℕ ↦ sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}))
        atTop (𝓝 (-ξm)) := by
      have h := hξm.neg
      have h' :
          (fun N : ℕ ↦ -sSup ((fun z ↦ -1 * genRayleigh S S₀ L U R V N z) '' {z | z ≠ 0})) =
            fun N ↦ sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) := by
        ext N; have hN := congr_fun hinf_eq N; linarith
      rwa [h'] at h
    have hxiM : xiMinus S S₀ L U R V = -ξm := by
      rw [xiMinus_def, (EReal.tendsto_coe.mpr ht1).liminf_eq, EReal.toReal_coe]
    rwa [hxiM]
  refine ⟨ht_inf, ht_sup, le_of_tendsto_of_tendsto ht_inf ht_sup (Eventually.of_forall fun N ↦ ?_)⟩
  obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) N
  exact (csInf_le (genRayleigh_bddBelow hS₀ hL hU hR N) ⟨z₀, hz₀, rfl⟩).trans
    (le_csSup (genRayleigh_bddAbove hS₀ hL hU hR N) ⟨z₀, hz₀, rfl⟩)

/-- Ordering `ξ_- ≤ ξ_+` between the asymptotic generalized Rayleigh extrema. -/
theorem xiMinus_le_xiPlus {d : ℕ} [NeZero d] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    xiMinus S S₀ L U R V ≤ xiPlus S S₀ L U R V :=
  (tendsto_sInf_sSup_genRayleigh hS hS₀ hL hU hR).2.2

/-- Existence of the limits `ξ_-` and `ξ_+` of the generalized Rayleigh infima and suprema and
spectral characterization of the effective domain `Λ`. -/
theorem lem_lambdaset {d : ℕ} [NeZero d] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Tendsto (fun N : ℕ ↦ sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})) atTop
        (𝓝 (xiMinus S S₀ L U R V)) ∧
      Tendsto (fun N : ℕ ↦ sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0})) atTop
        (𝓝 (xiPlus S S₀ L U R V)) ∧
      (∀ lam ∈ effectiveDomainSet S S₀ L U R V,
        lam * xiMinus S S₀ L U R V ≤ 1 ∧ lam * xiPlus S S₀ L U R V ≤ 1) ∧
      (∀ lam : ℝ,
        lam * xiMinus S S₀ L U R V < 1 → lam * xiPlus S S₀ L U R V < 1 →
        lam ∈ effectiveDomainSet S S₀ L U R V) := by
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  obtain ⟨ht_inf, ht_sup, _⟩ := tendsto_sInf_sSup_genRayleigh hS hS₀ hL hU hR
  refine ⟨ht_inf, ht_sup, ?_, ?_⟩
  · intro lam hmem
    have hpd_ev := posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR hmem
    have hbound_ev : ∀ᶠ N in atTop,
        lam * sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ 1 ∧
        lam * sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ 1 := by
      filter_upwards [hpd_ev] with N hpd
      have hstrict : ∀ z : EuclideanSpace ℂ (Fin (N + 2) × Fin d), z ≠ 0 →
          lam * genRayleigh S S₀ L U R V N z < 1 := fun z hz ↦
        genRayleigh_mul_lt_of_posDef hS₀
          (by simpa only [one_smul] using posDef_map_ofRealHom_iff.mpr hpd) hz
      obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) N
      have hne : (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}).Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
      have hinf_le_sup : sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤
          sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) :=
        (csInf_le (genRayleigh_bddBelow hS₀ hL hU hR N) ⟨z₀, hz₀, rfl⟩).trans
          (le_csSup (genRayleigh_bddAbove hS₀ hL hU hR N) ⟨z₀, hz₀, rfl⟩)
      rcases lt_trichotomy lam 0 with hlam | rfl | hlam
      · have hinf_ge : lam⁻¹ ≤ sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) := by
          refine le_csInf hne ?_; rintro _ ⟨z, hz, rfl⟩
          have h1 : lam * genRayleigh S S₀ L U R V N z ≤ 1 := (hstrict z hz).le
          rw [← neg_mul_neg] at h1
          have h2 := (le_div_iff₀' (neg_pos.mpr hlam)).mpr h1
          nlinarith [inv_mul_cancel₀ hlam.ne]
        have h1 : lam * sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ 1 :=
          (mul_le_mul_of_nonpos_left hinf_ge hlam.le).trans_eq (mul_inv_cancel₀ hlam.ne)
        exact ⟨h1, (mul_le_mul_of_nonpos_left hinf_le_sup hlam.le).trans h1⟩
      · simp
      · have hsup_le : sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ lam⁻¹ := by
          refine csSup_le hne ?_; rintro _ ⟨z, hz, rfl⟩
          exact le_of_lt (by rw [← one_div, lt_div_iff₀' hlam]; exact hstrict z hz)
        have h1 : lam * sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hsup_le hlam.le).trans_eq (mul_inv_cancel₀ hlam.ne')
        exact ⟨(mul_le_mul_of_nonneg_left hinf_le_sup hlam.le).trans h1, h1⟩
    exact ⟨le_of_tendsto (ht_inf.const_mul lam) (hbound_ev.mono fun _ h ↦ h.1),
      le_of_tendsto (ht_sup.const_mul lam) (hbound_ev.mono fun _ h ↦ h.2)⟩
  · intro lam h1 h2
    obtain ⟨σ, hσ_pos, hσ_bound⟩ := lem_sigma hS hS₀
    let ε : ℝ := (1 - max (lam * xiMinus S S₀ L U R V) (lam * xiPlus S S₀ L U R V)) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith [max_lt h1 h2]
    have hinf_ev :
        ∀ᶠ N in atTop, lam * sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ 1 - ε :=
      (ht_inf.const_mul lam).eventually (Iic_mem_nhds (by
        dsimp only [ε]; linarith [le_max_left (lam * xiMinus S S₀ L U R V)
          (lam * xiPlus S S₀ L U R V)]))
    have hsup_ev :
        ∀ᶠ N in atTop, lam * sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) ≤ 1 - ε :=
      (ht_sup.const_mul lam).eventually (Iic_mem_nhds (by
        dsimp only [ε]; linarith [le_max_right (lam * xiMinus S S₀ L U R V)
          (lam * xiPlus S S₀ L U R V)]))
    have hA := isHermitian_pencilLeft hS₀_symm hL S 1 lam
    have hD := isHermitian_pencilBulk hU S 1 lam
    have hB := isHermitian_pencilRight hR 1 lam
    simp only [one_smul] at hA hD hB
    have hev_ray : ∀ᶠ N in atTop, 1 ≤ N ∧ ε * σ ≤ rayleighMin (hqtMatrix
        (toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L)) (toComplexMatrix (1 + Sᵀ * S - lam • U))
        (toComplexMatrix (1 - lam • R)) (toComplexMatrix (-(S + lam • V))) N) := by
      filter_upwards [eventually_ge_atTop 1, hinf_ev, hsup_ev] with N hN hN_inf hN_sup
      refine ⟨hN, ?_⟩
      rw [← pencil_one_eq_hqtMatrix lam S S₀ L U R V N]
      simpa only [one_smul] using le_rayleighMin_pencil_of_genRayleigh_le (a := 1) hS₀ hε_pos.le
        (hσ_bound N hN) fun z hz ↦ by
        rcases le_or_gt 0 lam with hnn | hneg
        · exact (mul_le_mul_of_nonneg_left
            (le_csSup (genRayleigh_bddAbove hS₀ hL hU hR N) ⟨z, hz, rfl⟩) hnn).trans hN_sup
        · exact (mul_le_mul_of_nonpos_left
            (csInf_le (genRayleigh_bddBelow hS₀ hL hU hR N) ⟨z, hz, rfl⟩) hneg.le).trans hN_inf
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_ray
    obtain ⟨hq_sym, hSinf_pd, _⟩ := hqtMatrix_posDef_of_subseq hA hD hB (mul_pos hε_pos hσ_pos)
      (fun k ↦ k + N₀) (tendsto_add_atTop_nat N₀) (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k))
    rw [mem_effectiveDomainSet_iff, ← hqtSymbolInf_pencil_one]
    rw [posDef_hqtLimitBoundary_iff, hqtLimitLeft_pencil_one, hqtLimitRight_pencil_one] at hSinf_pd
    exact ⟨lt_of_lt_of_le (mul_pos hε_pos hσ_pos) hq_sym, hSinf_pd.1, hSinf_pd.2⟩

private lemma ereal_Ioo_iff_mul_lt {ξm ξp : ℝ} (hξ : ξm ≤ ξp) (lam : ℝ) :
    ((if ξm < 0 then ((ξm⁻¹ : ℝ) : EReal) else ⊥) < (lam : EReal) ∧
      (lam : EReal) < (if 0 < ξp then ((ξp⁻¹ : ℝ) : EReal) else ⊤)) ↔
      lam * ξm < 1 ∧ lam * ξp < 1 := by
  constructor
  · rintro ⟨ha, hb⟩; refine ⟨?_, ?_⟩
    · by_cases hm : ξm < 0
      · simp only [hm, ↓reduceIte, EReal.coe_lt_coe_iff] at ha
        exact (mul_lt_mul_of_neg_right ha hm).trans_eq (inv_mul_cancel₀ hm.ne)
      · rcases le_or_gt lam 0 with hl | hl
        · exact (mul_nonpos_of_nonpos_of_nonneg hl (not_lt.mp hm)).trans_lt zero_lt_one
        · rcases eq_or_lt_of_le (not_lt.mp hm) with rfl | hm_pos
          · simp
          · have hp : 0 < ξp := hm_pos.trans_le hξ
            simp only [hp, ↓reduceIte, EReal.coe_lt_coe_iff] at hb
            exact (mul_le_mul_of_nonneg_left hξ hl.le).trans_lt
              ((mul_lt_mul_of_pos_right hb hp).trans_eq (inv_mul_cancel₀ hp.ne'))
    · by_cases hp : 0 < ξp
      · simp only [hp, ↓reduceIte, EReal.coe_lt_coe_iff] at hb
        exact (mul_lt_mul_of_pos_right hb hp).trans_eq (inv_mul_cancel₀ hp.ne')
      · rcases le_or_gt 0 lam with hl | hl
        · exact (mul_nonpos_of_nonneg_of_nonpos hl (not_lt.mp hp)).trans_lt zero_lt_one
        · rcases eq_or_lt_of_le (not_lt.mp hp) with rfl | hp_neg
          · simp
          · have hm : ξm < 0 := hξ.trans_lt hp_neg
            simp only [hm, ↓reduceIte, EReal.coe_lt_coe_iff] at ha
            exact (mul_le_mul_of_nonpos_left hξ hl.le).trans_lt
              ((mul_lt_mul_of_neg_right ha hm).trans_eq (inv_mul_cancel₀ hm.ne))
  · rintro ⟨hm, hp⟩; refine ⟨?_, ?_⟩
    · split_ifs with hξm
      · rw [EReal.coe_lt_coe_iff]
        simpa [mul_assoc, mul_inv_cancel₀ hξm.ne] using
          mul_lt_mul_of_neg_right hm (inv_neg''.mpr hξm)
      · exact EReal.bot_lt_coe lam
    · split_ifs with hξp
      · rw [EReal.coe_lt_coe_iff]
        simpa [mul_assoc, mul_inv_cancel₀ hξp.ne'] using
          mul_lt_mul_of_pos_right hp (inv_pos.mpr hξp)
      · exact EReal.coe_lt_top lam

private lemma ereal_Icc_iff_mul_le {ξm ξp : ℝ} (hξ : ξm ≤ ξp) (lam : ℝ) :
    ((if ξm < 0 then ((ξm⁻¹ : ℝ) : EReal) else ⊥) ≤ (lam : EReal) ∧
      (lam : EReal) ≤ (if 0 < ξp then ((ξp⁻¹ : ℝ) : EReal) else ⊤)) ↔
      lam * ξm ≤ 1 ∧ lam * ξp ≤ 1 := by
  constructor
  · rintro ⟨ha, hb⟩; refine ⟨?_, ?_⟩
    · by_cases hm : ξm < 0
      · simp only [hm, ↓reduceIte, EReal.coe_le_coe_iff] at ha
        exact (mul_le_mul_of_nonpos_right ha hm.le).trans_eq (inv_mul_cancel₀ hm.ne)
      · rcases le_or_gt lam 0 with hl | hl
        · exact (mul_nonpos_of_nonpos_of_nonneg hl (not_lt.mp hm)).trans zero_le_one
        · rcases eq_or_lt_of_le (not_lt.mp hm) with rfl | hm_pos
          · simp
          · have hp : 0 < ξp := hm_pos.trans_le hξ
            simp only [hp, ↓reduceIte, EReal.coe_le_coe_iff] at hb
            exact (mul_le_mul_of_nonneg_left hξ hl.le).trans
              ((mul_le_mul_of_nonneg_right hb hp.le).trans_eq (inv_mul_cancel₀ hp.ne'))
    · by_cases hp : 0 < ξp
      · simp only [hp, ↓reduceIte, EReal.coe_le_coe_iff] at hb
        exact (mul_le_mul_of_nonneg_right hb hp.le).trans_eq (inv_mul_cancel₀ hp.ne')
      · rcases le_or_gt 0 lam with hl | hl
        · exact (mul_nonpos_of_nonneg_of_nonpos hl (not_lt.mp hp)).trans zero_le_one
        · rcases eq_or_lt_of_le (not_lt.mp hp) with rfl | hp_neg
          · simp
          · have hm : ξm < 0 := hξ.trans_lt hp_neg
            simp only [hm, ↓reduceIte, EReal.coe_le_coe_iff] at ha
            exact (mul_le_mul_of_nonpos_left hξ hl.le).trans
              ((mul_le_mul_of_nonpos_right ha hm.le).trans_eq (inv_mul_cancel₀ hm.ne))
  · rintro ⟨hm, hp⟩; refine ⟨?_, ?_⟩
    · split_ifs with hξm
      · rw [EReal.coe_le_coe_iff]
        simpa [mul_assoc, mul_inv_cancel₀ hξm.ne] using
          mul_le_mul_of_nonpos_right hm (inv_neg''.mpr hξm).le
      · exact bot_le
    · split_ifs with hξp
      · rw [EReal.coe_le_coe_iff]
        simpa [mul_assoc, mul_inv_cancel₀ hξp.ne'] using
          mul_le_mul_of_nonneg_right hp (inv_pos.mpr hξp).le
      · exact le_top

private lemma lambdaMinus_lambdaPlus_eq_xi {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    lambdaMinus S S₀ L U R V =
        (if xiMinus S S₀ L U R V < 0 then (((xiMinus S S₀ L U R V)⁻¹ : ℝ) : EReal) else ⊥) ∧
      lambdaPlus S S₀ L U R V =
        (if 0 < xiPlus S S₀ L U R V then (((xiPlus S S₀ L U R V)⁻¹ : ℝ) : EReal) else ⊤) := by
  have hle := xiMinus_le_xiPlus (V := V) hS hS₀ hL hU hR
  obtain ⟨_, _, hsub, hsup⟩ := lem_lambdaset hS hS₀ hL hU hR
  let a₀ : EReal :=
    if xiMinus S S₀ L U R V < 0 then (((xiMinus S S₀ L U R V)⁻¹ : ℝ) : EReal) else ⊥
  let b₀ : EReal :=
    if 0 < xiPlus S S₀ L U R V then (((xiPlus S S₀ L U R V)⁻¹ : ℝ) : EReal) else ⊤
  have ha₀_neg : a₀ < 0 := by
    dsimp [a₀]; split_ifs with h
    · exact EReal.coe_neg'.mpr (inv_neg''.mpr h)
    · exact EReal.bot_lt_coe 0
  have hb₀_pos : 0 < b₀ := by
    dsimp [b₀]; split_ifs with h
    · exact EReal.coe_pos.mpr (inv_pos.mpr h)
    · exact EReal.coe_lt_top 0
  refine ⟨?_, ?_⟩
  · rw [lambdaMinus_def]
    refine le_antisymm ?_
      (le_sInf fun _ ⟨lam, hlam, h⟩ ↦ h ▸ ((ereal_Icc_iff_mul_le hle lam).mpr (hsub lam hlam)).1)
    by_contra hlt
    obtain ⟨t, hta, hts⟩ :=
      EReal.exists_between_coe_real (lt_min (ha₀_neg.trans hb₀_pos) (lt_of_not_ge hlt))
    have ht_mem : t ∈ effectiveDomainSet S S₀ L U R V :=
      let ⟨h1, h2⟩ := (ereal_Ioo_iff_mul_lt hle t).mp ⟨hta, lt_of_lt_of_le hts (min_le_left _ _)⟩
      hsup t h1 h2
    have hle_t : sInf (((↑) : ℝ → EReal) '' effectiveDomainSet S S₀ L U R V) ≤ (t : EReal) :=
      sInf_le ⟨t, ht_mem, rfl⟩
    exact not_lt_of_ge hle_t (lt_of_lt_of_le hts (min_le_right _ _))
  · rw [lambdaPlus_def]
    refine le_antisymm
      (sSup_le fun _ ⟨lam, hlam, h⟩ ↦ h ▸ ((ereal_Icc_iff_mul_le hle lam).mpr (hsub lam hlam)).2)
      ?_
    by_contra hlt
    obtain ⟨t, hts, htb⟩ :=
      EReal.exists_between_coe_real (max_lt (ha₀_neg.trans hb₀_pos) (lt_of_not_ge hlt))
    have ht_mem : t ∈ effectiveDomainSet S S₀ L U R V :=
      let ⟨h1, h2⟩ := (ereal_Ioo_iff_mul_lt hle t).mp ⟨lt_of_le_of_lt (le_max_left _ _) hts, htb⟩
      hsup t h1 h2
    have hge_t : (t : EReal) ≤ sSup (((↑) : ℝ → EReal) '' effectiveDomainSet S S₀ L U R V) :=
      le_sSup ⟨t, ht_mem, rfl⟩
    exact not_lt_of_ge hge_t (lt_of_le_of_lt (le_max_right _ _) hts)

/-- Inclusion `Λ ⊆ {λ | λ ξ_- ≤ 1 ∧ λ ξ_+ ≤ 1}`. -/
theorem effectiveDomainSet_subset_Iic_xi {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    effectiveDomainSet S S₀ L U R V ⊆
      {lam : ℝ | lam * xiMinus S S₀ L U R V ≤ 1 ∧ lam * xiPlus S S₀ L U R V ≤ 1} :=
  (lem_lambdaset hS hS₀ hL hU hR).2.2.1

/-- Spectral characterization `(λ_-, λ_+) = {λ | λ ξ_- < 1 ∧ λ ξ_+ < 1}`. -/
theorem openEffectiveDomain_eq_strict_xi {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    openEffectiveDomain S S₀ L U R V =
      {lam : ℝ | lam * xiMinus S S₀ L U R V < 1 ∧ lam * xiPlus S S₀ L U R V < 1} := by
  obtain ⟨ha, hb⟩ := lambdaMinus_lambdaPlus_eq_xi (V := V) hS hS₀ hL hU hR
  ext lam; rw [mem_openEffectiveDomain_iff, ha, hb]
  exact ereal_Ioo_iff_mul_lt (xiMinus_le_xiPlus (V := V) hS hS₀ hL hU hR) lam

/-- Inclusion `(λ_-, λ_+) ⊆ Λ`. -/
theorem openEffectiveDomain_subset_effectiveDomainSet {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    openEffectiveDomain S S₀ L U R V ⊆ effectiveDomainSet S S₀ L U R V := by
  intro lam hmem
  rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR] at hmem
  exact (lem_lambdaset hS hS₀ hL hU hR).2.2.2 lam hmem.1 hmem.2

/-- Convexity of the effective domain `Λ`. -/
theorem convex_effectiveDomainSet {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Convex ℝ (effectiveDomainSet S S₀ L U R V) := by
  intro x hx y hy u v hu hv huv
  rcases eq_or_ne x y with rfl | hxy
  · have h1 : u • x + v • x = x := by rw [← add_smul, huv, one_smul]
    rwa [h1]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_add] at huv; subst huv; simpa using hy
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [add_zero] at huv; subst huv; simpa using hx
  have hx_le := effectiveDomainSet_subset_Iic_xi hS hS₀ hL hU hR hx
  have hy_le := effectiveDomainSet_subset_Iic_xi hS hS₀ hL hU hR hy
  have hstrict : ∀ ξ : ℝ, x * ξ ≤ 1 → y * ξ ≤ 1 → (u * x + v * y) * ξ < 1 := by
    intro ξ h1 h2
    have hnot : ¬ (x * ξ = 1 ∧ y * ξ = 1) := by
      rintro ⟨h1', h2'⟩; have hξ0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at h1'
      exact hxy (mul_right_cancel₀ hξ0 (h1'.trans h2'.symm))
    have hsum : u * (x * ξ) + v * (y * ξ) < u * 1 + v * 1 := by
      rcases lt_or_eq_of_le h1 with h1lt | h1eq
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1lt hu_pos)
          (mul_le_mul_of_nonneg_left h2 hv)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hu)
          (mul_lt_mul_of_pos_left (lt_of_le_of_ne h2 fun h2eq ↦ hnot ⟨h1eq, h2eq⟩) hv_pos)
    linarith
  exact (lem_lambdaset hS hS₀ hL hU hR).2.2.2 _
    (hstrict _ hx_le.1 hy_le.1) (hstrict _ hx_le.2 hy_le.2)

/-- Strict negativity `λ_- < 0` of the lower endpoint of `Λ`. -/
theorem lambdaMinus_lt_zero {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    lambdaMinus S S₀ L U R V < 0 := by
  rw [(lambdaMinus_lambdaPlus_eq_xi hS hS₀ hL hU hR).1]
  split_ifs with h
  · exact EReal.coe_neg'.mpr (inv_neg''.mpr h)
  · exact EReal.bot_lt_coe 0

/-- Strict positivity `0 < λ_+` of the upper endpoint of `Λ`. -/
theorem zero_lt_lambdaPlus {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    0 < lambdaPlus S S₀ L U R V := by
  rw [(lambdaMinus_lambdaPlus_eq_xi hS hS₀ hL hU hR).2]
  split_ifs with h
  · exact EReal.coe_pos.mpr (inv_pos.mpr h)
  · exact EReal.coe_lt_top 0

/-- Containment `0 ∈ (λ_-, λ_+)`. -/
theorem zero_mem_openEffectiveDomain {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    (0 : ℝ) ∈ openEffectiveDomain S S₀ L U R V := by
  rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR]; simp

/-- Closure characterization `closure (λ_-, λ_+) = {λ | λ ξ_- ≤ 1 ∧ λ ξ_+ ≤ 1}`. -/
theorem closure_openEffectiveDomain_eq {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    closure (openEffectiveDomain S S₀ L U R V) =
      {lam : ℝ | lam * xiMinus S S₀ L U R V ≤ 1 ∧ lam * xiPlus S S₀ L U R V ≤ 1} := by
  obtain ⟨ha, hb⟩ := lambdaMinus_lambdaPlus_eq_xi (V := V) hS hS₀ hL hU hR
  have hle := xiMinus_le_xiPlus (V := V) hS hS₀ hL hU hR
  let C : Set ℝ := {lam : ℝ | lam * xiMinus S S₀ L U R V ≤ 1 ∧ lam * xiPlus S S₀ L U R V ≤ 1}
  have hC_closed : IsClosed C := by
    have heq : C = {lam : ℝ | lambdaMinus S S₀ L U R V ≤ (lam : EReal) ∧
        (lam : EReal) ≤ lambdaPlus S S₀ L U R V} := by
      ext lam; simp only [Set.mem_ofPred_eq, C]; rw [ha, hb, ereal_Icc_iff_mul_le hle lam]
    rw [heq]; exact isClosed_Icc.preimage continuous_coe_real_ereal
  refine le_antisymm (closure_minimal ?_ hC_closed) ?_
  · intro lam hlam
    rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR] at hlam
    exact ⟨hlam.1.le, hlam.2.le⟩
  · intro lam hlam
    let t : ℕ → ℝ := fun n ↦ (1 - ((n + 2 : ℝ)⁻¹)) * lam
    have ht_mem : ∀ n : ℕ, t n ∈ openEffectiveDomain S S₀ L U R V := fun n ↦ by
      rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR]
      have h0 : (0 : ℝ) < 1 - (n + 2 : ℝ)⁻¹ := by
        have : (n + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
      have h1 : 1 - (n + 2 : ℝ)⁻¹ < 1 := by
        have : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
        linarith
      have hscale : ∀ ξ : ℝ, lam * ξ ≤ 1 → t n * ξ < 1 := fun ξ hξ ↦ by
        change (1 - (n + 2 : ℝ)⁻¹) * lam * ξ < 1; rw [mul_assoc]
        rcases le_or_gt (lam * ξ) 0 with hneg | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos h0.le hneg).trans_lt zero_lt_one
        · exact (mul_lt_mul_of_pos_right h1 hpos).trans_le (by simpa using hξ)
      exact ⟨hscale _ hlam.1, hscale _ hlam.2⟩
    have ht_lim : Tendsto t atTop (𝓝 lam) := by
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hmul : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * lam) atTop
          (𝓝 ((1 - 0) * lam)) :=
        (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)).mul_const lam
      simpa [t] using hmul
    exact mem_closure_of_tendsto ht_lim (Eventually.of_forall ht_mem)

/-- Closure equality `closure Λ = closure (λ_-, λ_+)`. -/
theorem closure_effectiveDomainSet_eq {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    closure (effectiveDomainSet S S₀ L U R V) = closure (openEffectiveDomain S S₀ L U R V) := by
  refine le_antisymm ?_
    (closure_mono (openEffectiveDomain_subset_effectiveDomainSet hS hS₀ hL hU hR))
  rw [← closure_closure (s := openEffectiveDomain S S₀ L U R V)]
  exact closure_mono (by
    rw [closure_openEffectiveDomain_eq hS hS₀ hL hU hR]
    exact effectiveDomainSet_subset_Iic_xi hS hS₀ hL hU hR)

end EffectiveDomainCharacterization

/-! ### 2. Asymptotic CGF Convergence, Regularity, Derivatives, and Endpoints -/

section CGFRegularityAndEndpoints

/-- For every `λ ∈ (λ_-, λ_+)`, the scaled finite-horizon cumulant generating function
converges to `asymptoticCGF S U V λ`. -/
theorem prop_cgf {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ openEffectiveDomain S S₀ L U R V) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (lam * quadraticFunctional L U R V X N ω) ∂P))
      atTop (𝓝 (asymptoticCGF S U V lam)) :=
  tendsto_finiteCGF_of_mem_effectiveDomain hchain hS₀ hL hU hR
    (openEffectiveDomain_subset_effectiveDomainSet hS hS₀ hL hU hR hmem)

/-- `EReal` form of `prop_cgf`: for every `λ ∈ (λ_-, λ_+)`, the `ENNReal.log` finite-horizon
scaled CGF converges to `(asymptoticCGF S U V λ : EReal)`. -/
theorem prop_cgf_ereal {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ openEffectiveDomain S S₀ L U R V) :
    Tendsto
      (fun N : ℕ ↦
        (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadraticFunctional L U R V X N ω)) ∂P))
      atTop (𝓝 ((asymptoticCGF S U V lam : ℝ) : EReal)) :=
  tendsto_erealCGF_of_mem_effectiveDomain hchain hS₀ hL hU hR
    (openEffectiveDomain_subset_effectiveDomainSet hS hS₀ hL hU hR hmem)

/-- Normalization `φ(0) = 0` for every stable drift matrix `S`. -/
theorem asymptoticCGF_zero {d : ℕ} {S U V : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) :
    asymptoticCGF S U V 0 = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [asymptoticCGF_def, Matrix.det_isEmpty]
  · have : NeZero d := ⟨hd.ne'⟩
    have hsym_eq : ∀ θ : ℝ, symbolMatrix S U V 0 θ = symbolMatrix S 0 0 0 θ :=
      fun θ ↦ by simp [symbolMatrix_def]
    have hcgf_eq : asymptoticCGF S U V 0 = asymptoticCGF S 0 0 0 := by
      simp [asymptoticCGF_def, hsym_eq]
    rw [hcgf_eq]
    have h0 : (0 : ℝ) ∈ openEffectiveDomain S 1 0 0 0 0 :=
      zero_mem_openEffectiveDomain hS Matrix.PosDef.one isSymm_zero isSymm_zero isSymm_zero
    have ht := prop_cgf (isCenteredGaussMarkovChain_canonicalChain S 1) hS Matrix.PosDef.one
      isSymm_zero isSymm_zero isSymm_zero h0
    have hzero : (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (0 *
        quadraticFunctional 0 0 0 0 (canonicalChain S) N ω) ∂canonicalChainMeasure 1)) =
        fun _ ↦ (0 : ℝ) := by ext N; simp
    rw [hzero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma openEffectiveDomain_eq_Ioo {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    openEffectiveDomain S S₀ L U R V =
      {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V} := by
  ext lam; exact mem_openEffectiveDomain_iff S S₀ L U R V lam

private lemma convex_openEffectiveDomain {d : ℕ} {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} :
    Convex ℝ (openEffectiveDomain S S₀ L U R V) := by
  intro x hx y hy u v hu hv huv
  rw [mem_openEffectiveDomain_iff] at hx hy ⊢
  have hmin : min x y ≤ u * x + v * y :=
    calc min x y = u * min x y + v * min x y := by linear_combination -(min x y) * huv
      _ ≤ u * x + v * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) hu)
          (mul_le_mul_of_nonneg_left (min_le_right x y) hv)
  have hmax : u * x + v * y ≤ max x y :=
    calc u * x + v * y ≤ u * max x y + v * max x y := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left x y) hu)
          (mul_le_mul_of_nonneg_left (le_max_right x y) hv)
      _ = max x y := by linear_combination (max x y) * huv
  refine ⟨lt_of_lt_of_le ?_ (EReal.coe_le_coe_iff.2 hmin),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hmax) ?_⟩
  · rcases min_choice x y with h | h <;> simp [h, hx.1, hy.1]
  · rcases max_choice x y with h | h <;> simp [h, hx.2, hy.2]

/-- Convexity of the asymptotic cumulant generating function `φ` on `(λ_-, λ_+)`. -/
theorem convexOn_asymptoticCGF {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    ConvexOn ℝ (openEffectiveDomain S S₀ L U R V) (asymptoticCGF S U V) := by
  refine ⟨convex_openEffectiveDomain, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hchain := isCenteredGaussMarkovChain_canonicalChain S S₀
  have hcomb : u * x + v * y ∈ openEffectiveDomain S S₀ L U R V :=
    convex_openEffectiveDomain hx hy hu hv huv
  have hsub := openEffectiveDomain_subset_effectiveDomainSet (V := V) hS hS₀ hL hU hR
  have hx_ev := posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR (hsub hx)
  have hy_ev := posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR (hsub hy)
  let f : ℕ → ℝ → ℝ := fun M lam ↦
    ((M + 2 : ℝ)⁻¹) * Real.log (∫ ω, Real.exp (lam *
      quadraticFunctional L U R V (canonicalChain S) (M + 2) ω) ∂canonicalChainMeasure S₀)
  have ht_f_x : Tendsto (fun M ↦ f M x) atTop (𝓝 (asymptoticCGF S U V x)) := by
    dsimp only [f]; simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (prop_cgf hchain hS hS₀ hL hU hR hx).comp (tendsto_add_atTop_nat 2)
  have ht_f_y : Tendsto (fun M ↦ f M y) atTop (𝓝 (asymptoticCGF S U V y)) := by
    dsimp only [f]; simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (prop_cgf hchain hS hS₀ hL hU hR hy).comp (tendsto_add_atTop_nat 2)
  have ht_f_c : Tendsto (fun M ↦ f M (u * x + v * y)) atTop
      (𝓝 (asymptoticCGF S U V (u * x + v * y))) := by
    dsimp only [f]; simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (prop_cgf hchain hS hS₀ hL hU hR hcomb).comp (tendsto_add_atTop_nat 2)
  refine le_of_tendsto_of_tendsto ht_f_c ((ht_f_x.const_mul u).add (ht_f_y.const_mul v)) ?_
  filter_upwards [hx_ev, hy_ev] with M hMx hMy
  exact (convexOn_finiteCGF hchain hS₀ hL hU hR M).2 hMx hMy hu hv huv

/-- Differentiability of `asymptoticCGF S U V` at every `λ₀` with `0 < symbolInf S U V λ₀`. -/
theorem differentiableAt_asymptoticCGF {d : ℕ} {S U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.IsSymm) {lam₀ : ℝ} (hf : 0 < symbolInf S U V lam₀) :
    DifferentiableAt ℝ (asymptoticCGF S U V) lam₀ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hr : ∀ A : Matrix (Fin 0) (Fin 0) ℂ, rayleighMin A = 0 := fun A ↦ by
      have hset : {z : EuclideanSpace ℂ (Fin 0) | z ≠ 0} = ∅ := by
        ext z; simp [Subsingleton.elim z 0]
      simp [rayleighMin_def, hset]
    have him : (fun _ : ℝ ↦ (0 : ℝ)) '' Set.Icc 0 (2 * Real.pi) = {0} :=
      (Set.nonempty_Icc.mpr (by positivity)).image_const 0
    have hzero : symbolInf S U V lam₀ = 0 := by
      rw [symbolInf_def, show (fun θ ↦ rayleighMin (symbolMatrix S U V lam₀ θ)) = fun _ ↦ 0
        from funext fun _ ↦ hr _, him, csInf_singleton]
    linarith
  · have : NeZero d := ⟨hd.ne'⟩; have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    open scoped Matrix.Norms.L2Operator in
    let K : ℝ := ‖toComplexMatrix U‖ + ‖toComplexMatrix V‖ + ‖(toComplexMatrix V)ᴴ‖
    have hK_nn : 0 ≤ K := by positivity
    have hdiff_norm : ∀ lam₁ lam₂ θ : ℝ,
        ‖symbolMatrix S U V lam₁ θ - symbolMatrix S U V lam₂ θ‖ ≤ K * |lam₁ - lam₂| := by
      intro lam₁ lam₂ θ
      let B₀ : Matrix (Fin d) (Fin d) ℂ :=
        toComplexMatrix U + Complex.exp (-Complex.I * (θ : ℂ)) • toComplexMatrix V +
          Complex.exp (Complex.I * (θ : ℂ)) • (toComplexMatrix V)ᴴ
      have hsub : symbolMatrix S U V lam₁ θ - symbolMatrix S U V lam₂ θ =
          ((lam₂ - lam₁ : ℝ) : ℂ) • B₀ := by
        rw [symbolMatrix_def, symbolMatrix_def]; push_cast; rw [sub_smul]; abel
      have hB₀ : ‖B₀‖ ≤ K := by
        have he1 : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have he2 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
        calc ‖B₀‖
            ≤ ‖toComplexMatrix U + Complex.exp (-Complex.I * (θ : ℂ)) • toComplexMatrix V‖ +
                ‖Complex.exp (Complex.I * (θ : ℂ)) • (toComplexMatrix V)ᴴ‖ := norm_add_le _ _
          _ ≤ (‖toComplexMatrix U‖ +
                ‖Complex.exp (-Complex.I * (θ : ℂ)) • toComplexMatrix V‖) +
                ‖Complex.exp (Complex.I * (θ : ℂ)) • (toComplexMatrix V)ᴴ‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = K := by rw [norm_smul, norm_smul, he1, he2, one_mul, one_mul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hB₀ (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hsym_lip : ∀ lam₁ lam₂ : ℝ,
        |symbolInf S U V lam₁ - symbolInf S U V lam₂| ≤ K * |lam₁ - lam₂| := by
      have hhalf : ∀ a b : ℝ, symbolInf S U V a - symbolInf S U V b ≤ K * |a - b| := by
        intro a b
        have hle : symbolInf S U V a - K * |a - b| ≤ symbolInf S U V b := by
          simp_rw [symbolInf_def]
          have hne : ((fun θ : ℝ ↦ rayleighMin (symbolMatrix S U V b θ)) ''
              Set.Icc 0 (2 * Real.pi)).Nonempty := ⟨_, ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩⟩
          refine le_csInf hne ?_; rintro _ ⟨θ, hθ, rfl⟩
          have hcont : Continuous fun t : ℝ ↦ rayleighMin (symbolMatrix S U V a t) := by
            rw [show (fun t : ℝ ↦ rayleighMin (symbolMatrix S U V a t)) =
                fun t ↦ rayleighMin (hqtSymbol (toComplexMatrix (1 + Sᵀ * S - a • U))
                  (toComplexMatrix (-(S + a • V))) t) from
              funext fun t ↦ congrArg rayleighMin (hqtSymbol_pencil_one _ _ _ _ t).symm]
            exact continuous_rayleighMin.comp (continuous_hqtSymbol _ _)
          have ha_le := csInf_le (isCompact_Icc.image hcont).bddBelow ⟨θ, hθ, rfl⟩
          have hr_le := (abs_le.mp ((abs_rayleighMin_sub_le (symbolMatrix S U V a θ)
            (symbolMatrix S U V b θ)).trans (hdiff_norm a b θ))).2
          linarith
        linarith
      intro lam₁ lam₂; rw [abs_sub_le_iff]
      exact ⟨hhalf lam₁ lam₂, by simpa [abs_sub_comm] using hhalf lam₂ lam₁⟩
    let δ : ℝ := symbolInf S U V lam₀ / (2 * (K + 1))
    have hδ_pos : 0 < δ := by positivity
    have hdet_pos : ∀ p ∈ Metric.ball lam₀ δ ×ˢ ([[0, 2 * Real.pi]] : Set ℝ),
        (symbolMatrix S U V p.1 p.2).det.re ≠ 0 := by
      rintro ⟨lam, θ⟩ ⟨hlam, _⟩
      have hdist : |lam₀ - lam| < δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hlam; exact hlam
      have hsub := (abs_le.mp (hsym_lip lam₀ lam)).2
      have hK_lt : K * |lam₀ - lam| < symbolInf S U V lam₀ / 2 :=
        (mul_le_mul_of_nonneg_left hdist.le hK_nn).trans_lt
          ((mul_lt_mul_of_pos_right (lt_add_one K) hδ_pos).trans_eq (by dsimp [δ]; field_simp))
      have hinf_pos : 0 < symbolInf S U V lam := by linarith
      rw [← hqtSymbolInf_pencil_one] at hinf_pos
      have hD : (toComplexMatrix (1 + Sᵀ * S - lam • U)).IsHermitian := by
        simpa only [one_smul] using isHermitian_pencilBulk hU S 1 lam
      have hpd := posDef_hqtSymbol_of_hqtSymbolInf_pos hD hinf_pos θ
      rw [hqtSymbol_pencil_one] at hpd
      exact ne_of_gt (Complex.pos_iff.mp hpd.det_pos).1
    have hentry_cd : ∀ a b : Fin d,
        ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ symbolMatrix S U V p.1 p.2 a b) := by
      intro a b
      have hce : ContDiff ℝ 1 (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
        (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
      have hcm : ContDiff ℝ 1 (fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ))) :=
        (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
      have hA : ∀ i j : Fin d, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
          (1 - Complex.exp (Complex.I * (p.2 : ℂ)) • (toComplexMatrix S)ᴴ) i j) := fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        exact contDiff_const.sub ((hce.comp contDiff_snd).mul contDiff_const)
      have hB : ∀ i j : Fin d, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
          (1 - Complex.exp (-Complex.I * (p.2 : ℂ)) • toComplexMatrix S) i j) := fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        exact contDiff_const.sub ((hcm.comp contDiff_snd).mul contDiff_const)
      have hP : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
          ((1 - Complex.exp (Complex.I * (p.2 : ℂ)) • (toComplexMatrix S)ᴴ) *
            (1 - Complex.exp (-Complex.I * (p.2 : ℂ)) • toComplexMatrix S)) a b) := by
        simp only [Matrix.mul_apply]; exact ContDiff.sum fun k _ ↦ (hA a k).mul (hB k b)
      have hC : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
          ((p.1 : ℂ) • (toComplexMatrix U +
            Complex.exp (-Complex.I * (p.2 : ℂ)) • toComplexMatrix V +
            Complex.exp (Complex.I * (p.2 : ℂ)) • (toComplexMatrix V)ᴴ)) a b) := by
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          ((contDiff_const.add ((hcm.comp contDiff_snd).mul contDiff_const)).add
            ((hce.comp contDiff_snd).mul contDiff_const))
      simpa only [symbolMatrix_def, Matrix.sub_apply] using hP.sub hC
    have hre_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (symbolMatrix S U V p.1 p.2).det.re) := by
      refine Complex.reCLM.contDiff.comp ?_
      simp_rw [Matrix.det_apply]
      refine ContDiff.sum fun σ _ ↦ ?_
      have hperm : (fun p : ℝ × ℝ ↦
          Equiv.Perm.sign σ • ∏ i : Fin d, symbolMatrix S U V p.1 p.2 (σ i) i) =
          fun p : ℝ × ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin d, symbolMatrix S U V p.1 p.2 (σ i) i := by
        ext p; rw [Units.smul_def, zsmul_eq_mul]
      rw [hperm]; exact contDiff_const.mul (contDiff_prod fun i _ ↦ hentry_cd (σ i) i)
    have hlog_cd : ContDiffOn ℝ 1
        (Function.uncurry fun lam θ : ℝ ↦ Real.log (symbolMatrix S U V lam θ).det.re)
        (Metric.ball lam₀ δ ×ˢ ([[0, 2 * Real.pi]] : Set ℝ)) :=
      Real.contDiffOn_log.comp hre_cd.contDiffOn hdet_pos
    have hdiff_int : DifferentiableAt ℝ
        (fun lam : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (symbolMatrix S U V lam θ).det.re)
        lam₀ :=
      (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (Metric.ball_mem_nhds lam₀ hδ_pos) hlog_cd).differentiableAt
    rw [show asymptoticCGF S U V = fun lam : ℝ ↦ -(1 / (4 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (symbolMatrix S U V lam θ).det.re
      from funext fun lam ↦ asymptoticCGF_def S U V lam]
    exact hdiff_int.const_mul (-(1 / (4 * Real.pi)))

/-- Differentiability of `asymptoticCGF S U V` at every `λ₀ ∈ (λ_-, λ_+)`. -/
theorem differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam₀ : ℝ}
    (hmem : lam₀ ∈ openEffectiveDomain S S₀ L U R V) :
    DifferentiableAt ℝ (asymptoticCGF S U V) lam₀ := by
  have hsub := openEffectiveDomain_subset_effectiveDomainSet (V := V) hS hS₀ hL hU hR hmem
  rw [mem_effectiveDomainSet_iff] at hsub
  exact differentiableAt_asymptoticCGF hU hsub.1

private lemma convexOn_asymptoticCGF_Ioo {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    ConvexOn ℝ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V} (asymptoticCGF S U V) := by
  rw [← openEffectiveDomain_eq_Ioo]; exact convexOn_asymptoticCGF hS hS₀ hL hU hR

private lemma differentiableAt_asymptoticCGF_Ioo {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    ∀ x ∈ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V},
      DifferentiableAt ℝ (asymptoticCGF S U V) x := fun _ hx ↦
  differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR
    ((openEffectiveDomain_eq_Ioo S S₀ L U R V).symm ▸ hx)

/-- Continuity of `deriv (asymptoticCGF S U V)` on `(λ_-, λ_+)`. -/
theorem continuousOn_deriv_asymptoticCGF {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    ContinuousOn (deriv (asymptoticCGF S U V)) (openEffectiveDomain S S₀ L U R V) := by
  rw [openEffectiveDomain_eq_Ioo]
  exact continuousOn_deriv_of_convexOn (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    (differentiableAt_asymptoticCGF_Ioo hS hS₀ hL hU hR)

/-- Convergence of derivatives: for every `x₀ ∈ (λ_-, λ_+)`, the finite-horizon CGF derivative
converges to `φ'(x₀)`. -/
theorem tendsto_deriv_cgf {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {x₀ : ℝ}
    (hx₀ : x₀ ∈ openEffectiveDomain S S₀ L U R V) :
    Tendsto (fun N : ℕ ↦ deriv (fun t : ℝ ↦
        (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * quadraticFunctional L U R V X N ω) ∂P)) x₀)
      atTop (𝓝 (deriv (asymptoticCGF S U V) x₀)) := by
  have hopen : IsOpen (openEffectiveDomain S S₀ L U R V) := by
    rw [openEffectiveDomain_eq_Ioo]; exact isOpen_Ioo.preimage continuous_coe_real_ereal
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hx₀)
  let a' : ℝ := x₀ - δ / 2; let b' : ℝ := x₀ + δ / 2
  have ha'_mem : a' ∈ openEffectiveDomain S S₀ L U R V := hδ <| by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [a']
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith
  have hb'_mem : b' ∈ openEffectiveDomain S S₀ L U R V := hδ <| by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [b']
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
  have hsub := openEffectiveDomain_subset_effectiveDomainSet (V := V) hS hS₀ hL hU hR
  have ha'_ev := posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR (hsub ha'_mem)
  have hb'_ev := posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR (hsub hb'_mem)
  have hx₀_ev := posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR (hsub hx₀)
  let J : Set ℝ := {x : ℝ | (a' : EReal) < (x : EReal) ∧ (x : EReal) < (b' : EReal)}
  have hJ_sub : J ⊆ openEffectiveDomain S S₀ L U R V := fun x hx ↦ hδ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hx1 := EReal.coe_lt_coe_iff.mp hx.1; have hx2 := EReal.coe_lt_coe_iff.mp hx.2
    dsimp [a', b'] at hx1 hx2; exact ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ → ℝ := fun M t ↦ ((M + 2 : ℝ)⁻¹) *
    Real.log (∫ ω, Real.exp (t * quadraticFunctional L U R V X (M + 2) ω) ∂P)
  have hconv_J : ∀ᶠ M in atTop, ConvexOn ℝ J (f M) := by
    filter_upwards [ha'_ev, hb'_ev] with M hMa hMb
    have hsub_pos : J ⊆ {lam : ℝ | (invTrajectoryCov S S₀ M - lam • quadMatrix L U R V M).PosDef} :=
      fun x hx ↦ by
        have hx1 := EReal.coe_lt_coe_iff.mp hx.1; have hx2 := EReal.coe_lt_coe_iff.mp hx.2
        have hlen : 0 < b' - a' := by dsimp [a', b']; linarith
        let u : ℝ := (b' - x) / (b' - a'); let v : ℝ := (x - a') / (b' - a')
        have hcomb : u • a' + v • b' = x := by
          change u * a' + v * b' = x; dsimp [u, v]; field_simp; ring
        rw [← hcomb]
        exact (convex_posDef_invTrajectoryCov_sub_smul S S₀ L U R V M) hMa hMb
          (div_nonneg (sub_nonneg.mpr hx2.le) hlen.le)
          (div_nonneg (sub_nonneg.mpr hx1.le) hlen.le) (by dsimp [u, v]; field_simp; ring)
    exact (convexOn_finiteCGF hchain hS₀ hL hU hR M).subset hsub_pos
      (convex_Ioo a' b' |> fun h ↦ by convert h using 1; ext x; simp [J, EReal.coe_lt_coe_iff])
  have hpt : ∀ x ∈ J, Tendsto (fun M ↦ f M x) atTop (𝓝 (asymptoticCGF S U V x)) := fun x hx ↦ by
    dsimp only [f]; simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (prop_cgf hchain hS hS₀ hL hU hR (hJ_sub hx)).comp (tendsto_add_atTop_nat 2)
  have hx₀_J : x₀ ∈ J := ⟨EReal.coe_lt_coe_iff.mpr (by dsimp [a']; linarith),
    EReal.coe_lt_coe_iff.mpr (by dsimp [b']; linarith)⟩
  have hdiff_f : ∀ᶠ M in atTop, DifferentiableAt ℝ (f M) x₀ :=
    hx₀_ev.mono fun M hMx ↦ (hasDerivAt_finiteCGF hchain hS₀ hL hU hR M hMx).differentiableAt
  have hlim := (tendsto_deriv_of_eventually_convexOn_tendsto hconv_J hpt hx₀_J hdiff_f
    (differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR hx₀)).2
  refine (hlim.comp (tendsto_sub_atTop_nat 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have heq : f (N - 2) = fun t : ℝ ↦
      (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * quadraticFunctional L U R V X N ω) ∂P) := by
    ext t; dsimp [f]
    rw [show ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) by rw [Nat.cast_sub hN]; ring, Nat.sub_add_cancel hN]
  rw [Function.comp_apply, heq]

/-- Right endpoint slope limit `lim_{λ ↑ λ_+} φ'(λ) = slopePlus`. -/
theorem tendsto_slopePlus_asymptoticCGF {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Tendsto (fun lam : ℝ ↦ ((deriv (asymptoticCGF S U V) lam : ℝ) : EReal))
      (Filter.comap ((↑) : ℝ → EReal)
        (𝓝[Set.Ioo (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)]
          (lambdaPlus S S₀ L U R V)))
      (𝓝 (slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
        (asymptoticCGF S U V))) :=
  tendsto_deriv_slopePlus
    ((lambdaMinus_lt_zero hS hS₀ hL hU hR).trans (zero_lt_lambdaPlus hS hS₀ hL hU hR))
    (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    (differentiableAt_asymptoticCGF_Ioo hS hS₀ hL hU hR)

/-- Left endpoint slope limit `lim_{λ ↓ λ_-} φ'(λ) = slopeMinus`. -/
theorem tendsto_slopeMinus_asymptoticCGF {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Tendsto (fun lam : ℝ ↦ ((deriv (asymptoticCGF S U V) lam : ℝ) : EReal))
      (Filter.comap ((↑) : ℝ → EReal)
        (𝓝[Set.Ioo (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)]
          (lambdaMinus S S₀ L U R V)))
      (𝓝 (slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
        (asymptoticCGF S U V))) :=
  tendsto_deriv_slopeMinus
    ((lambdaMinus_lt_zero hS hS₀ hL hU hR).trans (zero_lt_lambdaPlus hS hS₀ hL hU hR))
    (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    (differentiableAt_asymptoticCGF_Ioo hS hS₀ hL hU hR)

/-- Right endpoint CGF limit `lim_{λ ↑ λ_+} φ(λ) = cgfPlus`. -/
theorem tendsto_cgfPlus_asymptoticCGF {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Tendsto (fun lam : ℝ ↦ (asymptoticCGF S U V lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal)
        (𝓝[Set.Ioo (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)]
          (lambdaPlus S S₀ L U R V)))
      (𝓝 (cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V))) :=
  tendsto_cgfPlus (lambdaMinus_lt_zero hS hS₀ hL hU hR) (zero_lt_lambdaPlus hS hS₀ hL hU hR)
    (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)

/-- Left endpoint CGF limit `lim_{λ ↓ λ_-} φ(λ) = cgfMinus`. -/
theorem tendsto_cgfMinus_asymptoticCGF {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    Tendsto (fun lam : ℝ ↦ (asymptoticCGF S U V lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal)
        (𝓝[Set.Ioo (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)]
          (lambdaMinus S S₀ L U R V)))
      (𝓝 (cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V))) :=
  tendsto_cgfMinus (lambdaMinus_lt_zero hS hS₀ hL hU hR) (zero_lt_lambdaPlus hS hS₀ hL hU hR)
    (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)

private lemma cgfPlus_finite_aux {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (hb : lambdaPlus S S₀ L U R V < ⊤)
    (hslope : slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < ⊤) :
    ⊥ < cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) ∧
      cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) < ⊤ := by
  have hbot : ⊥ < slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) := by
    have h0 : (0 : ℝ) ∈ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V} :=
      (openEffectiveDomain_eq_Ioo S S₀ L U R V).symm ▸
        zero_mem_openEffectiveDomain (V := V) hS hS₀ hL hU hR
    rw [slopePlus_def]
    exact (EReal.bot_lt_coe _).trans_le (le_sSup ⟨_, ⟨0, h0, rfl⟩, rfl⟩)
  let w : ℝ := (slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
    (asymptoticCGF S U V)).toReal + 1
  have hw : slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < (w : EReal) := by
    rw [← EReal.coe_toReal hslope.ne hbot.ne', EReal.coe_lt_coe_iff]; dsimp [w]; linarith
  have hres := (intervalLegendre_of_slopePlus_lt (lambdaMinus_lt_zero hS hS₀ hL hU hR)
    (zero_lt_lambdaPlus hS hS₀ hL hU hR) (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    (differentiableAt_asymptoticCGF_Ioo hS hS₀ hL hU hR) (asymptoticCGF_zero hS) hw).2 hb
  exact ⟨hres.1, hres.2.1⟩

/-- Lower finiteness `⊥ < φ_+` whenever `λ_+ < +∞` and `d_+ < +∞`. -/
theorem bot_lt_cgfPlus_of_lt_top {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (hb : lambdaPlus S S₀ L U R V < ⊤)
    (hslope : slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < ⊤) :
    ⊥ < cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) :=
  (cgfPlus_finite_aux hS hS₀ hL hU hR hb hslope).1

/-- Upper finiteness `φ_+ < +∞` whenever `λ_+ < +∞` and `d_+ < +∞`. -/
theorem cgfPlus_lt_top_of_lt_top {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (hb : lambdaPlus S S₀ L U R V < ⊤)
    (hslope : slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < ⊤) :
    cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) < ⊤ :=
  (cgfPlus_finite_aux hS hS₀ hL hU hR hb hslope).2

private lemma cgfMinus_finite_aux {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (ha : ⊥ < lambdaMinus S S₀ L U R V)
    (hslope : ⊥ < slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V)) :
    ⊥ < cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) ∧
      cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) < ⊤ := by
  have htop : slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < ⊤ := by
    have h0 : (0 : ℝ) ∈ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V} :=
      (openEffectiveDomain_eq_Ioo S S₀ L U R V).symm ▸
        zero_mem_openEffectiveDomain (V := V) hS hS₀ hL hU hR
    rw [slopeMinus_def]
    have hs : sInf (((↑) : ℝ → EReal) '' (deriv (asymptoticCGF S U V) ''
        {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
          (lam : EReal) < lambdaPlus S S₀ L U R V})) ≤
        ((deriv (asymptoticCGF S U V) 0 : ℝ) : EReal) := sInf_le ⟨_, ⟨0, h0, rfl⟩, rfl⟩
    exact hs.trans_lt (EReal.coe_lt_top _)
  let w : ℝ := (slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
    (asymptoticCGF S U V)).toReal - 1
  have hw : (w : EReal) < slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) := by
    rw [← EReal.coe_toReal htop.ne hslope.ne', EReal.coe_lt_coe_iff]; dsimp [w]; linarith
  have hres := (intervalLegendre_of_lt_slopeMinus (lambdaMinus_lt_zero hS hS₀ hL hU hR)
    (zero_lt_lambdaPlus hS hS₀ hL hU hR) (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    (differentiableAt_asymptoticCGF_Ioo hS hS₀ hL hU hR) (asymptoticCGF_zero hS) hw).2 ha
  exact ⟨hres.1, hres.2.1⟩

/-- Lower finiteness `⊥ < φ_-` whenever `-∞ < λ_-` and `-∞ < d_-`. -/
theorem bot_lt_cgfMinus_of_bot_lt {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (ha : ⊥ < lambdaMinus S S₀ L U R V)
    (hslope : ⊥ < slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V)) :
    ⊥ < cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) :=
  (cgfMinus_finite_aux hS hS₀ hL hU hR ha hslope).1

/-- Upper finiteness `φ_- < +∞` whenever `-∞ < λ_-` and `-∞ < d_-`. -/
theorem cgfMinus_lt_top_of_bot_lt {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (ha : ⊥ < lambdaMinus S S₀ L U R V)
    (hslope : ⊥ < slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V)) :
    cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) < ⊤ :=
  (cgfMinus_finite_aux hS hS₀ hL hU hR ha hslope).2

end CGFRegularityAndEndpoints

/-! ### 3. Divergence Outside the Closure of `Λ` -/

section DivergenceOutsideClosure

/-- Divergence outside `closure Λ`: for every `λ ∉ closure Λ`, the scaled finite-horizon
cumulant generating function diverges to `+∞`. -/
theorem tendsto_erealCGF_top_of_not_mem_closure {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hnot : lam ∉ closure (effectiveDomainSet S S₀ L U R V)) :
    Tendsto
      (fun N : ℕ ↦
        (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadraticFunctional L U R V X N ω)) ∂P))
      atTop (𝓝 ⊤) := by
  rw [closure_effectiveDomainSet_eq hS hS₀ hL hU hR,
    closure_openEffectiveDomain_eq hS hS₀ hL hU hR] at hnot
  simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
  obtain ⟨ht_inf, ht_sup, hxi_le⟩ := tendsto_sInf_sSup_genRayleigh hS hS₀ hL hU hR
  have hlam_ne : lam ≠ 0 := by rintro rfl; simp only [zero_mul] at hnot; norm_num at hnot
  have hnot_pd_ev :
      ∀ᶠ M in atTop, ¬ (invTrajectoryCov S S₀ M - lam • quadMatrix L U R V M).PosDef := by
    have hex_ev : ∀ᶠ M in atTop,
        ∃ z : EuclideanSpace ℂ (Fin (M + 2) × Fin d),
          z ≠ 0 ∧ 1 < lam * genRayleigh S S₀ L U R V M z := by
      rcases lt_or_gt_of_ne hlam_ne with hlam | hlam
      · have h1 : 1 < lam * xiMinus S S₀ L U R V := hnot.elim id fun h2 ↦
          h2.trans_le (mul_le_mul_of_nonpos_left hxi_le hlam.le)
        filter_upwards [(ht_inf.const_mul lam).eventually (Ioi_mem_nhds h1)] with M hM
        have hlt_inv : sInf (genRayleigh S S₀ L U R V M '' {z | z ≠ 0}) < lam⁻¹ := by
          have h2 := (div_lt_iff₀' (neg_pos.mpr hlam)).mpr (by linarith :
            1 < (-lam) * (-sInf (genRayleigh S S₀ L U R V M '' {z | z ≠ 0})))
          rw [one_div, show (-lam)⁻¹ = -lam⁻¹ by field_simp] at h2; linarith
        obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) M
        have hne : (genRayleigh S S₀ L U R V M '' {z | z ≠ 0}).Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
        obtain ⟨_, ⟨z, hz, rfl⟩, hzl⟩ := exists_lt_of_csInf_lt hne hlt_inv
        exact ⟨z, hz, by simpa [mul_inv_cancel₀ hlam.ne] using mul_lt_mul_of_neg_left hzl hlam⟩
      · have h1 : 1 < lam * xiPlus S S₀ L U R V := hnot.elim
          (fun h1 ↦ h1.trans_le (mul_le_mul_of_nonneg_left hxi_le hlam.le)) id
        filter_upwards [(ht_sup.const_mul lam).eventually (Ioi_mem_nhds h1)] with M hM
        have hlt_inv : lam⁻¹ < sSup (genRayleigh S S₀ L U R V M '' {z | z ≠ 0}) := by
          rw [← one_div, div_lt_iff₀' hlam]; exact hM
        obtain ⟨z₀, hz₀⟩ := nonempty_ne_zero_block (d := d) M
        have hne : (genRayleigh S S₀ L U R V M '' {z | z ≠ 0}).Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
        obtain ⟨_, ⟨z, hz, rfl⟩, hzl⟩ := exists_lt_of_lt_csSup hne hlt_inv
        exact ⟨z, hz, by simpa [mul_inv_cancel₀ hlam.ne'] using mul_lt_mul_of_pos_left hzl hlam⟩
    filter_upwards [hex_ev] with M ⟨z, hz, hz_gt⟩ hpd
    exact absurd (genRayleigh_mul_lt_of_posDef hS₀
      (by simpa only [one_smul] using posDef_map_ofRealHom_iff.mpr hpd) hz) (not_lt_of_gt hz_gt)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2, (tendsto_sub_atTop_nat 2).eventually hnot_pd_ev] with
    N hN hnot_pd
  have hlog := lem_gauss_int (V := V) hchain hS₀ hL hU hR (N - 2) lam
  simp only [hnot_pd, ↓reduceIte, Nat.sub_add_cancel hN] at hlog
  rw [hlog, EReal.coe_mul_top_of_pos (by positivity)]

end DivergenceOutsideClosure

end Papers.arxiv_2204_08059
