module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.MercerRKHS
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic
import PaperLib.InformationTheory.Coding.SpherePacking
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Minimax Lower Bounds for RKHS Nonparametric Regression under Covariate Shift

This module formalizes the minimax risk lower bounds for reproducing kernel Hilbert space
regression under uniformly bounded covariate shift (`Theorem 2` and Appendix A of Ma, Pathak,
and Wainwright) under standard Lean axioms:

1. **Localized ellipses and metric packing** (`inLocalizedEllipse`,
   `not_packing_lemma_unguarded_radius`, `exists_localizedEllipse_packing`).
2. **Homoscedastic Gaussian observation laws and covariate-shift lower-bound instance**
   (`obsSampleMeasure`, `klDiv_obsSampleMeasure`, `lowerBoundTarget`, `lowerBoundSource`,
   `lowerBoundLR`, `lowerBoundEigenfun`, `isBoundedLR_lowerBound`,
   `orthonormal_lowerBoundEigenfun`).
3. **Minimax lower bounds and kernel-family corollaries** (`not_minimax_lower_bound_unguarded`,
   `minimaxRisk_lower_bound`, `minimax_lower_bound`, `minimax_lower_bound_regular`,
   `minimax_lower_bound_integral`, `minimax_lower_bound_finiteRank`,
   `minimax_lower_bound_polyDecay`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Localized Ellipse and Gilbert-Varshamov Packing Lemma -/

/-- Membership of a sequence `θ : ℕ → ℝ` in the `r`-localized Mercer ellipse
$\mathcal{E}(r) = \{\theta : \sum_{j=0}^\infty \theta_j^2 / \min(r^2, \mu_j) \le 1\}$,
guarded by vanishing of coordinates where $\min(r^2, \mu_j) = 0$. -/
def inLocalizedEllipse (μ : ℕ → ℝ) (r : ℝ) (θ : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, min (r ^ 2) (μ j) = 0 → θ j = 0) ∧
    Summable (fun j : ℕ ↦ θ j ^ 2 / min (r ^ 2) (μ j)) ∧
    (∑' j : ℕ, θ j ^ 2 / min (r ^ 2) (μ j)) ≤ 1

/-- Definitional characterization of `inLocalizedEllipse`. -/
@[simp]
theorem inLocalizedEllipse_iff (μ : ℕ → ℝ) (r : ℝ) (θ : ℕ → ℝ) :
    inLocalizedEllipse μ r θ ↔ (∀ j : ℕ, min (r ^ 2) (μ j) = 0 → θ j = 0) ∧
      Summable (fun j : ℕ ↦ θ j ^ 2 / min (r ^ 2) (μ j)) ∧
      (∑' j : ℕ, θ j ^ 2 / min (r ^ 2) (μ j)) ≤ 1 := by rfl

/-- The zero sequence belongs to `inLocalizedEllipse μ r` for all `μ` and `r`. -/
theorem inLocalizedEllipse_zero (μ : ℕ → ℝ) (r : ℝ) : inLocalizedEllipse μ r 0 := by
  simp [inLocalizedEllipse_iff]

/-- Every sequence in `inLocalizedEllipse μ r` (`0 < r`) belongs to the unit Mercer ellipsoid
`RKHS.InMercerEllipsoid μ 1` and has squared `ℓ^2` norm at most `r ^ 2`. -/
theorem inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 {μ : ℕ → ℝ}
    (hμ : RKHS.IsMercerEigenvalueSeq μ) {r : ℝ} (hr : 0 < r) {θ : ℕ → ℝ}
    (hθ : inLocalizedEllipse μ r θ) :
    RKHS.InMercerEllipsoid μ 1 θ ∧
      Summable (fun j : ℕ ↦ θ j ^ 2) ∧ (∑' j : ℕ, θ j ^ 2) ≤ r ^ 2 := by
  obtain ⟨hzero, hsum, htsum⟩ := hθ
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hzero_μ (j : ℕ) (hj : μ j = 0) : θ j = 0 := hzero j (by rw [hj, min_eq_right hr2.le])
  have hle_div (j : ℕ) : θ j ^ 2 / μ j ≤ θ j ^ 2 / min (r ^ 2) (μ j) := by
    rcases (hμ.nonneg j).eq_or_lt with hj0 | hj_pos
    · simp [hzero_μ j hj0.symm]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (lt_min hr2 hj_pos) (min_le_right _ _)
  have hsum_div := Summable.of_nonneg_of_le (fun j ↦ div_nonneg (sq_nonneg _) (hμ.nonneg j))
    hle_div hsum
  have hell : RKHS.InMercerEllipsoid μ 1 θ := (RKHS.inMercerEllipsoid_def μ 1 θ).mpr
    ⟨zero_le_one, hzero_μ, hsum_div,
      by simpa using (hsum_div.tsum_le_tsum hle_div hsum).trans htsum⟩
  have hle_sq (j : ℕ) : θ j ^ 2 ≤ r ^ 2 * (θ j ^ 2 / min (r ^ 2) (μ j)) := by
    rcases (le_min hr2.le (hμ.nonneg j)).eq_or_lt with hmin0 | hmin_pos
    · simp [hzero j hmin0.symm]
    · rw [mul_comm]; exact (div_mul_cancel₀ (θ j ^ 2) hmin_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hsum_sq := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_sq (hsum.mul_left (r ^ 2))
  refine ⟨hell, hsum_sq, (hsum_sq.tsum_le_tsum hle_sq (hsum.mul_left (r ^ 2))).trans ?_⟩
  rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left htsum hr2.le).trans_eq (mul_one _)

private lemma tsum_sub_sq_le_two_add_two {θ₁ θ₂ : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hsum₁ : Summable (fun j : ℕ ↦ θ₁ j ^ 2)) (hsum₂ : Summable (fun j : ℕ ↦ θ₂ j ^ 2))
    (h₁ : (∑' j : ℕ, θ₁ j ^ 2) ≤ B₁) (h₂ : (∑' j : ℕ, θ₂ j ^ 2) ≤ B₂) :
    Summable (fun j : ℕ ↦ (θ₁ j - θ₂ j) ^ 2) ∧
      (∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) ≤ 2 * B₁ + 2 * B₂ := by
  have hpt (j : ℕ) : (θ₁ j - θ₂ j) ^ 2 ≤ 2 * θ₁ j ^ 2 + 2 * θ₂ j ^ 2 := by
    nlinarith [sq_nonneg (θ₁ j + θ₂ j)]
  have hrhs := (hsum₁.mul_left 2).add (hsum₂.mul_left 2)
  have hsub := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hrhs
  refine ⟨hsub, (hsub.tsum_le_tsum hpt hrhs).trans ?_⟩
  rw [Summable.tsum_add (hsum₁.mul_left 2) (hsum₂.mul_left 2), tsum_mul_left, tsum_mul_left]
  linarith

/-- Any two sequences in `inLocalizedEllipse μ r` (`0 < r`) have squared `ℓ^2` distance at most
`4 * r ^ 2`. -/
theorem tsum_sub_sq_le_four_mul_sq_of_inLocalizedEllipse {μ : ℕ → ℝ}
    (hμ : RKHS.IsMercerEigenvalueSeq μ) {r : ℝ} (hr : 0 < r) {θ₁ θ₂ : ℕ → ℝ}
    (hθ₁ : inLocalizedEllipse μ r θ₁) (hθ₂ : inLocalizedEllipse μ r θ₂) :
    Summable (fun j : ℕ ↦ (θ₁ j - θ₂ j) ^ 2) ∧ (∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) ≤ 4 * r ^ 2 := by
  obtain ⟨_, hsum₁, hle₁⟩ := inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 hμ hr hθ₁
  obtain ⟨_, hsum₂, hle₂⟩ := inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 hμ hr hθ₂
  obtain ⟨hsub, hbd⟩ := tsum_sub_sq_le_two_add_two hsum₁ hsum₂ hle₁ hle₂
  exact ⟨hsub, hbd.trans_eq (by ring)⟩

private lemma isRegularEigenvalues_half_pow_succ :
    RKHS.IsRegularEigenvalues (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
  set μ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hμ : RKHS.IsMercerEigenvalueSeq μ := (RKHS.isMercerEigenvalueSeq_def μ).mpr
    ⟨fun _ ↦ by positivity, fun _ _ hab ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.add_le_add_right hab 1),
     (RKHS.isMercerEigenvalueSeq_half_pow.summable.mul_left (1 / 2)).congr fun j ↦ by
       dsimp [μ]; ring⟩
  refine (RKHS.isRegularEigenvalues_def μ 1).mpr ⟨hμ, zero_lt_one, fun δ hδ ↦ ?_⟩
  set d := RKHS.criticalDim μ δ
  have hd1 : 1 ≤ d := RKHS.one_le_criticalDim hμ hδ
  have hμd : (1 / 2 : ℝ) ^ d ≤ δ ^ 2 := by
    have heig := RKHS.eigenvalue_criticalDim_sub_one_le hμ hδ
    dsimp [μ] at heig; rwa [Nat.sub_add_cancel hd1] at heig
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + d + 1)) ((1 / 2 : ℝ) ^ d) :=
    ((hg.mul_left ((1 / 2 : ℝ) ^ (d + 1))).congr_fun fun m ↦ by
      rw [← pow_add]; congr 1; omega).trans_eq (by norm_num; ring)
  have htail : HasSum (fun k : ℕ ↦ if d ≤ k then μ k else 0) ((1 / 2 : ℝ) ^ d) := by
    rw [← hasSum_nat_add_iff' d, Finset.sum_eq_zero fun k hk ↦ by
      simp [Nat.not_le.mpr (Finset.mem_range.mp hk)], sub_zero]
    exact hgeom.congr_fun fun m ↦ by simp [μ]
  rw [htail.tsum_eq]
  nlinarith [sq_nonneg δ, (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)]

/-- Counterexample refuting the unguarded radius range $r \in (0, \delta_n]$ in the localized
ellipse packing lemma when $\delta_n^2 > \mu_0$: for $\mu_j = 2^{-(j+1)}$ (satisfying both
`RKHS.IsMercerEigenvalueSeq` and `RKHS.IsRegularEigenvalues μ 1`) and $\delta_n = r = 10$, every
pair in `inLocalizedEllipse μ r` has squared $\ell^2$ distance at most $2 < r^2 / 4 = 25$, so no
packing satisfying $\log M \ge d(\delta_n) / 64$ exists. -/
theorem not_packing_lemma_unguarded_radius :
    ∃ (μ : ℕ → ℝ) (δ_n r : ℝ),
      RKHS.IsMercerEigenvalueSeq μ ∧ RKHS.IsRegularEigenvalues μ 1 ∧ 0 < r ∧ r ≤ δ_n ∧
      (∀ θ₁ θ₂ : ℕ → ℝ, inLocalizedEllipse μ r θ₁ → inLocalizedEllipse μ r θ₂ →
        (∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) ≤ 2 ∧ 2 < r ^ 2 / 4) ∧
      ¬ ∃ S : Finset (ℕ → ℝ),
          (RKHS.criticalDim μ δ_n : ℝ) / 64 ≤ Real.log S.card ∧
            (∀ θ ∈ S, inLocalizedEllipse μ r θ) ∧
            (S : Set (ℕ → ℝ)).Pairwise
              (fun θ₁ θ₂ ↦ r ^ 2 / 4 ≤ ∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) := by
  let μ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hreg : RKHS.IsRegularEigenvalues μ 1 := isRegularEigenvalues_half_pow_succ
  have hμ : RKHS.IsMercerEigenvalueSeq μ := hreg.isMercer
  have hpair_le (θ₁ θ₂ : ℕ → ℝ) (h₁ : inLocalizedEllipse μ 10 θ₁)
      (h₂ : inLocalizedEllipse μ 10 θ₂) : (∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) ≤ 2 := by
    obtain ⟨hell₁, hsum₁, _⟩ := inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 hμ (by norm_num) h₁
    obtain ⟨hell₂, hsum₂, _⟩ := inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 hμ (by norm_num) h₂
    have hl₁ : (∑' j : ℕ, θ₁ j ^ 2) ≤ 1 / 2 := by
      simpa [RKHS.l2NormSqSeq_def, μ] using RKHS.l2NormSqSeq_le_of_inMercerEllipsoid hμ hell₁
    have hl₂ : (∑' j : ℕ, θ₂ j ^ 2) ≤ 1 / 2 := by
      simpa [RKHS.l2NormSqSeq_def, μ] using RKHS.l2NormSqSeq_le_of_inMercerEllipsoid hμ hell₂
    exact (tsum_sub_sq_le_two_add_two hsum₁ hsum₂ hl₁ hl₂).2.trans_eq (by norm_num)
  refine ⟨μ, 10, 10, hμ, hreg, by norm_num, le_rfl,
    fun θ₁ θ₂ h₁ h₂ ↦ ⟨hpair_le θ₁ θ₂ h₁ h₂, by norm_num⟩, fun ⟨S, hlog, hS_mem, hS_pair⟩ ↦ ?_⟩
  have hcard_le : S.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hne⟩ := Finset.one_lt_card_iff.mp hgt
    linarith [hS_pair hθ₁ hθ₂ hne, hpair_le θ₁ θ₂ (hS_mem θ₁ hθ₁) (hS_mem θ₂ hθ₂)]
  have hlog_zero : Real.log (S.card : ℝ) = 0 := by interval_cases S.card <;> simp
  have hd1 : (1 : ℝ) ≤ (RKHS.criticalDim μ 10 : ℝ) := by
    exact_mod_cast RKHS.one_le_criticalDim hμ (by norm_num)
  linarith

private lemma half_le_log_two_and_le_one :
    (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 ∧ Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp1_low : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨by simpa using Real.log_le_log (Real.exp_pos _) hexp_half,
    by simpa using Real.log_le_log zero_lt_two hexp1_low, ?_⟩
  calc Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 4 := (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2).trans_eq (by norm_num)

private lemma exists_hypercube_packing {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Finset (Fin m → Bool),
      2 ≤ C.card ∧ (m : ℝ) / 16 ≤ Real.log C.card ∧
        (C : Set (Fin m → Bool)).Pairwise (fun u v ↦ m / 16 < hammingDist u v) := by
  classical
  set t₀ : ℕ := m / 16
  let valid : Finset (Finset (Fin m → Bool)) := Finset.univ.powerset.filter fun A ↦
    A.Nonempty ∧ (A : Set (Fin m → Bool)).Pairwise (fun u v ↦ t₀ < hammingDist u v)
  have h0_mem : ({fun _ : Fin m ↦ false} : Finset (Fin m → Bool)) ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.singleton_nonempty _, by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _⟩
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image valid Finset.card ⟨_, h0_mem⟩
  obtain ⟨_, hC_ne, hC_pair⟩ := Finset.mem_filter.mp hC_mem
  have hcov : TauCeti.coveringRadius (C : Set (Fin m → Bool)) ≤ t₀ := by
    rw [TauCeti.coveringRadius_le_iff (Finset.coe_nonempty.mpr hC_ne)]
    intro y; by_contra hnot; push Not at hnot
    have hy_gt : ∀ c ∈ C, t₀ < hammingDist c y := fun c hc ↦
      Nat.lt_of_not_ge fun hle ↦ hnot c hc (TauCeti.mem_hammingBall.mpr hle)
    have hy_notMem : y ∉ C := fun hyC ↦ by simpa using hy_gt y hyC
    have hins_mem : insert y C ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.insert_nonempty y C, by
        rw [Finset.coe_insert]
        exact hC_pair.insert fun c hc _ ↦
          ⟨by simpa [hammingDist_comm] using hy_gt c hc, hy_gt c hc⟩⟩
    have hle_card := hC_max (insert y C) hins_mem
    rw [Finset.card_insert_of_notMem hy_notMem] at hle_card; omega
  have hgv_nat := TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le
    (Finset.coe_nonempty.mpr hC_ne) hcov
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.card_coe_set_eq,
    TauCeti.hammingBallVolume_def] at hgv_nat
  have hgv_real : (2 : ℝ) ^ m ≤ (C.card : ℝ) * ∑ j ∈ Finset.range (t₀ + 1), (m.choose j : ℝ) := by
    simpa using (show ((2 ^ m : ℕ) : ℝ) ≤
      ((C.card * ∑ j ∈ Finset.range (t₀ + 1), m.choose j * (2 - 1) ^ j : ℕ) : ℝ) by
        exact_mod_cast hgv_nat)
  have hbinom_le : (∑ j ∈ Finset.range (t₀ + 1), (m.choose j : ℝ)) ≤
      (3 : ℝ) ^ t₀ * (4 / 3 : ℝ) ^ m := by
    have hstep1 : ∑ j ∈ Finset.range (t₀ + 1), (m.choose j : ℝ) ≤
        (3 : ℝ) ^ t₀ * ∑ j ∈ Finset.range (t₀ + 1), (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ t₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ t₀ * (1 / 3 : ℝ) ^ j := by
        calc (1 : ℝ) = (3 : ℝ) ^ j * (1 / 3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hj_le) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (m.choose j))]
    have hstep2 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j ↦ (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j)
      (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self m 16))) fun _ _ _ ↦ by positivity
    have hbinom_eq : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j =
        (4 / 3 : ℝ) ^ m := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hstep1.trans (by rw [← hbinom_eq]; exact mul_le_mul_of_nonneg_left hstep2 (by positivity))
  have hcard_mul : (3 / 2 : ℝ) ^ m ≤ (C.card : ℝ) * (3 : ℝ) ^ t₀ := by
    have h1 := mul_le_mul_of_nonneg_right
      (hgv_real.trans (mul_le_mul_of_nonneg_left hbinom_le (Nat.cast_nonneg _)))
      (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m)
    have hlhs : (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ m = (3 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    have hrhs : (C.card : ℝ) * ((3 : ℝ) ^ t₀ * (4 / 3 : ℝ) ^ m) * (3 / 4 : ℝ) ^ m =
        (C.card : ℝ) * (3 : ℝ) ^ t₀ := by
      rw [show (C.card : ℝ) * ((3 : ℝ) ^ t₀ * (4 / 3 : ℝ) ^ m) * (3 / 4 : ℝ) ^ m =
        (C.card : ℝ) * (3 : ℝ) ^ t₀ * ((4 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ m) by ring, ← mul_pow]
      norm_num
    rwa [hlhs, hrhs] at h1
  have hpow16 : (((3 / 2 : ℝ) ^ 16 / 3) ^ m) ≤ (C.card : ℝ) ^ 16 := by
    have hp := pow_le_pow_left₀ (by positivity) hcard_mul 16
    have hl : ((3 / 2 : ℝ) ^ m) ^ 16 = ((3 / 2 : ℝ) ^ 16) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]
    have hr : ((C.card : ℝ) * (3 : ℝ) ^ t₀) ^ 16 = (C.card : ℝ) ^ 16 * (3 : ℝ) ^ (16 * t₀) := by
      rw [mul_pow, ← pow_mul, mul_comm t₀ 16]
    rw [hl, hr] at hp; rw [div_pow, div_le_iff₀ (by positivity)]
    exact hp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le m 16)) (by positivity))
  have hbase_gt : (4 : ℝ) < (3 / 2 : ℝ) ^ 16 / 3 := by norm_num
  have hcard2 : 2 ≤ C.card := by
    by_contra hlt2
    have hc1 : (C.card : ℝ) ^ 16 ≤ 1 :=
      pow_le_one₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : C.card ≤ 1))
    linarith [(pow_le_pow_left₀ (by norm_num) hbase_gt.le 1).trans
      (pow_le_pow_right₀ (by norm_num) hm)]
  have hexp_le : Real.exp m ≤ (C.card : ℝ) ^ 16 := by
    calc Real.exp m = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul]; simp
      _ ≤ 4 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le half_le_log_two_and_le_one.2.2 m
      _ ≤ (C.card : ℝ) ^ 16 := (pow_le_pow_left₀ (by norm_num) hbase_gt.le m).trans hpow16
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog
  exact ⟨C, hcard2, by linarith, hC_pair⟩

private def hypercubeEllipseEmbed (m : ℕ) (r : ℝ) (u : Fin m → Bool) (k : ℕ) : ℝ :=
  if hk : k < m then if u ⟨k, hk⟩ then r / Real.sqrt m else -(r / Real.sqrt m) else 0

/-- Localized ellipse packing lemma: for any Mercer eigenvalue sequence `μ`, any threshold `δ_n`,
and any radius `0 < r ≤ δ_n` satisfying `r ^ 2 ≤ μ 0`, there exists a finite subset `S` of
`inLocalizedEllipse μ r` with `2 ≤ S.card`, `criticalDim μ δ_n / 64 ≤ log S.card`, and pairwise
squared `ℓ^2` separation at least `r ^ 2 / 4`. -/
theorem exists_localizedEllipse_packing {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {r δ_n : ℝ} (hr : 0 < r) (hrδ : r ≤ δ_n) (hrμ : r ^ 2 ≤ μ 0) :
    ∃ S : Finset (ℕ → ℝ),
      2 ≤ S.card ∧ (RKHS.criticalDim μ δ_n : ℝ) / 64 ≤ Real.log S.card ∧
        (∀ θ ∈ S, inLocalizedEllipse μ r θ) ∧
        (S : Set (ℕ → ℝ)).Pairwise (fun θ₁ θ₂ ↦ r ^ 2 / 4 ≤ ∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) := by
  classical
  have hδ_pos : 0 < δ_n := lt_of_lt_of_le hr hrδ
  have hr2_le_δ2 : r ^ 2 ≤ δ_n ^ 2 := pow_le_pow_left₀ hr.le hrδ 2
  set d_n := RKHS.criticalDim μ δ_n
  have hd1 : 1 ≤ d_n := RKHS.one_le_criticalDim hμ hδ_pos
  rcases eq_or_lt_of_le hd1 with hd_eq1 | hd_gt1
  · let θ_pos : ℕ → ℝ := fun j ↦ if j = 0 then r else 0
    let θ_neg : ℕ → ℝ := fun j ↦ if j = 0 then -r else 0
    have hne : θ_pos ≠ θ_neg := fun h ↦ by
      have := congrFun h 0; dsimp [θ_pos, θ_neg] at this; linarith
    let S : Finset (ℕ → ℝ) := {θ_pos, θ_neg}
    have hcard : S.card = 2 := Finset.card_pair hne
    have hmin0 : min (r ^ 2) (μ 0) = r ^ 2 := min_eq_left hrμ
    have hmem_ell (s : ℝ) (hs : s ^ 2 = r ^ 2) :
        inLocalizedEllipse μ r (fun j ↦ if j = 0 then s else 0) := by
      refine (inLocalizedEllipse_iff _ _ _).mpr ⟨fun j hj ↦ ?_,
        summable_of_ne_finset_zero (s := {0}) fun j hj ↦
          by simp [Finset.notMem_singleton.mp hj], ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0; rw [hmin0] at hj; exfalso; nlinarith
        · simp [hj0]
      · rw [tsum_eq_single 0 (fun j hj0 ↦ by simp [hj0])]
        simp [hmin0, hs, div_self (sq_pos_of_pos hr).ne']
    refine ⟨S, by omega, by rw [← hd_eq1, hcard]; linarith [half_le_log_two_and_le_one.1],
      fun θ hθ ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hθ with rfl | hθ'
      · exact hmem_ell r rfl
      · rw [Finset.mem_singleton.mp hθ']; exact hmem_ell (-r) (neg_sq r)
    · intro θ₁ hθ₁ θ₂ hθ₂ h12
      have hpair : (θ₁ = θ_pos ∧ θ₂ = θ_neg) ∨ (θ₁ = θ_neg ∧ θ₂ = θ_pos) := by
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hθ₁ hθ₂
        rcases hθ₁ with rfl | rfl <;> rcases hθ₂ with rfl | rfl <;> tauto
      have htsum : (∑' j : ℕ, (θ₁ j - θ₂ j) ^ 2) = 4 * r ^ 2 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (rw [tsum_eq_single 0 (fun j hj0 ↦ by simp [θ_pos, θ_neg, hj0])];
            dsimp [θ_pos, θ_neg]; ring)
      rw [htsum]; nlinarith [sq_pos_of_pos hr]
  · set m := d_n - 1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    obtain ⟨C, hC_card, hC_log, hC_pair⟩ := exists_hypercube_packing hm1
    have hinj : Function.Injective (hypercubeEllipseEmbed m r) := fun u v huv ↦ by
      ext ⟨k, hk⟩; have hk_eq := congrFun huv k
      simp only [hypercubeEllipseEmbed, hk, ↓reduceDIte] at hk_eq
      have ha_pos : 0 < r / Real.sqrt m := div_pos hr (Real.sqrt_pos.mpr hm_pos)
      cases hu : u ⟨k, hk⟩ <;> cases hv : v ⟨k, hk⟩
      · rfl
      · exfalso; simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hk_eq; linarith
      · exfalso; simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hk_eq; linarith
      · rfl
    let S := C.image (hypercubeEllipseEmbed m r)
    have hS_card : S.card = C.card := Finset.card_image_of_injective C hinj
    refine ⟨S, hS_card ▸ hC_card, ?_, fun θ hθ ↦ ?_, ?_⟩
    · rw [hS_card]
      have hd_le_2m : (d_n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : d_n ≤ 2 * m)
      linarith
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hθ
      have hmin_eq (k : ℕ) (hk : k < m) : min (r ^ 2) (μ k) = r ^ 2 :=
        min_eq_left (hr2_le_δ2.trans (RKHS.lt_eigenvalue_of_lt_criticalDim_sub_one μ δ_n hk).le)
      have hterm_sq (k : ℕ) (hk : k < m) : (hypercubeEllipseEmbed m r u k) ^ 2 = r ^ 2 / m := by
        simp only [hypercubeEllipseEmbed, hk, ↓reduceDIte]
        split_ifs <;> simp [div_pow, Real.sq_sqrt hm_pos.le]
      have hzero_out (k : ℕ) (hk : k ∉ Finset.range m) : hypercubeEllipseEmbed m r u k = 0 := by
        have hk' : ¬ k < m := fun hlt ↦ hk (Finset.mem_range.mpr hlt)
        simp [hypercubeEllipseEmbed, hk']
      refine (inLocalizedEllipse_iff _ _ _).mpr ⟨fun k hk0 ↦ ?_,
        summable_of_ne_finset_zero (s := Finset.range m) fun k hk ↦ by simp [hzero_out k hk], ?_⟩
      · by_cases hk : k < m
        · rw [hmin_eq k hk] at hk0; exfalso; nlinarith [sq_pos_of_pos hr]
        · simp [hypercubeEllipseEmbed, hk]
      · rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by simp [hzero_out k hk]]
        refine le_of_eq ((Finset.sum_congr (g := fun _ ↦ 1 / (m : ℝ)) rfl fun k hk ↦ ?_).trans ?_)
        · rw [hterm_sq k (Finset.mem_range.mp hk), hmin_eq k (Finset.mem_range.mp hk)]; field_simp
        · simp [mul_inv_cancel₀ hm_pos.ne']
    · intro θ₁ hθ₁ θ₂ hθ₂ hne
      obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hθ₁
      obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hθ₂
      have hham_gt : m / 16 < hammingDist u v := hC_pair huC hvC fun h ↦ hne (congrArg _ h)
      have h2a_sq : (2 * (r / Real.sqrt m)) ^ 2 = 4 * r ^ 2 / m := by
        rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]; ring
      have htsum_eq : (∑' k : ℕ,
          (hypercubeEllipseEmbed m r u k - hypercubeEllipseEmbed m r v k) ^ 2) =
          (hammingDist u v : ℝ) * (4 * r ^ 2 / m) := by
        rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
          have hk' : ¬ k < m := fun hlt ↦ hk (Finset.mem_range.mpr hlt)
          simp [hypercubeEllipseEmbed, hk'],
          ← Fin.sum_univ_eq_sum_range (fun k ↦
            (hypercubeEllipseEmbed m r u k - hypercubeEllipseEmbed m r v k) ^ 2) m]
        have hfin : ∑ i : Fin m,
            (hypercubeEllipseEmbed m r u i.1 - hypercubeEllipseEmbed m r v i.1) ^ 2 =
            ∑ i : Fin m, if u i ≠ v i then 4 * r ^ 2 / m else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [hypercubeEllipseEmbed, i.2, ↓reduceDIte]
            cases hu : u i <;> cases hv : v i <;> simp <;> nlinarith [h2a_sq]
        rw [hfin, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hdiv := Nat.lt_mul_div_succ m (by norm_num : 0 < 16)
      have hle_real : (m : ℝ) ≤ 16 * (hammingDist u v : ℝ) := by
        exact_mod_cast (by omega : m ≤ 16 * hammingDist u v)
      rw [htsum_eq]
      calc r ^ 2 / 4 = ((m : ℝ) / 16) * (4 * r ^ 2 / m) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### 2. Observed Sample Distribution and Covariate-Shift Lower-Bound Instance -/

/-- Joint distribution of the observed regression sample $(x, y) \in X^n \times \mathbb{R}^n$
with $x_i \stackrel{\mathrm{i.i.d.}}{\sim} P$ and $y_i = f^*(x_i) + w_i$,
$w_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2)$. -/
def obsSampleMeasure {X : Type*} [MeasurableSpace X] (P : Measure X) (f_star : X → ℝ) (σ : ℝ)
    (n : ℕ) : Measure ((Fin n → X) × (Fin n → ℝ)) :=
  (sampleMeasure P (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n).map
    (fun xw ↦ (xw.1, obsResponse f_star xw.1 xw.2))

/-- Definitional formula for `obsSampleMeasure`. -/
theorem obsSampleMeasure_def {X : Type*} [MeasurableSpace X] (P : Measure X) (f_star : X → ℝ)
    (σ : ℝ) (n : ℕ) : obsSampleMeasure P f_star σ n =
      (sampleMeasure P (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n).map
        (fun xw ↦ (xw.1, obsResponse f_star xw.1 xw.2)) := by rfl

private lemma measurable_obsPairMap {X : Type*} [MeasurableSpace X] {n : ℕ} {f_star : X → ℝ}
    (hf : Measurable f_star) :
    Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.1, obsResponse f_star xw.1 xw.2)) :=
  measurable_fst.prodMk (measurable_obsResponse hf)

private lemma measurable_obsResponse_right {X : Type*} {n : ℕ} (f : X → ℝ) (x : Fin n → X) :
    Measurable (fun w : Fin n → ℝ ↦ obsResponse f x w) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp only [obsResponse_apply]
    exact measurable_add.comp (measurable_const.prodMk (measurable_pi_apply i))

/-- When `P` is a probability measure and `f_star` is measurable, `obsSampleMeasure P f_star σ n`
is a probability measure. -/
theorem isProbabilityMeasure_obsSampleMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {f_star : X → ℝ} (hf : Measurable f_star) (σ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (obsSampleMeasure P f_star σ n) :=
  ⟨by rw [obsSampleMeasure_def, Measure.map_apply (measurable_obsPairMap hf) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Lebesgue integral transfer for `obsSampleMeasure` against measurable nonnegative functions. -/
theorem lintegral_obsSampleMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    {f_star : X → ℝ} (hf : Measurable f_star) (σ : ℝ) (n : ℕ)
    {g : (Fin n → X) × (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ xy, g xy ∂(obsSampleMeasure P f_star σ n) =
      ∫⁻ xw, g (xw.1, obsResponse f_star xw.1 xw.2) ∂(sampleMeasure P
        (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n) := by
  rw [obsSampleMeasure_def, lintegral_map hg (measurable_obsPairMap hf)]

/-- Bochner integral transfer for `obsSampleMeasure` when `f_star` is measurable. -/
theorem integral_obsSampleMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    {f_star : X → ℝ} (hf : Measurable f_star) (σ : ℝ) (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin n → X) × (Fin n → ℝ) → E}
    (hg : AEStronglyMeasurable g (obsSampleMeasure P f_star σ n)) :
    ∫ xy, g xy ∂(obsSampleMeasure P f_star σ n) =
      ∫ xw, g (xw.1, obsResponse f_star xw.1 xw.2) ∂(sampleMeasure P
        (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n) := by
  rw [obsSampleMeasure_def, integral_map (measurable_obsPairMap hf).aemeasurable hg]

private def obsResponseKernel {X : Type*} [MeasurableSpace X] (f : X → ℝ) (σ : ℝ) (n : ℕ) :
    Kernel (Fin n → X) (Fin n → ℝ) :=
  Kernel.map (Kernel.id ×ₖ noiseSampleKernel
    (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n)
    (fun xw ↦ obsResponse f xw.1 xw.2)

private lemma isMarkovKernel_obsResponseKernel {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (σ : ℝ) (n : ℕ) : IsMarkovKernel (obsResponseKernel f σ n) :=
  Kernel.IsMarkovKernel.map _ (measurable_obsResponse hf)

private lemma pi_gaussianReal_map_obsResponse {X : Type*} {n : ℕ} (f : X → ℝ) (σ : ℝ)
    (x : Fin n → X) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
      (fun w ↦ obsResponse f x w) =
      Measure.pi (fun i : Fin n ↦ gaussianReal (f (x i)) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hc : (fun w : Fin n → ℝ ↦ obsResponse f x w) = fun w i ↦ w i + f (x i) := by
    ext w i; simp [obsResponse_apply, add_comm]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 v)
    (f := fun (i : Fin n) (u : ℝ) ↦ u + f (x i))
    (fun i ↦ (measurable_add_const (f (x i))).aemeasurable)
  rw [hc, hpi]; congr 1; ext i; rw [gaussianReal_map_add_const, zero_add]

private lemma obsResponseKernel_apply {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (σ : ℝ) (n : ℕ) (x : Fin n → X) : obsResponseKernel f σ n x =
      Measure.pi (fun i : Fin n ↦ gaussianReal (f (x i)) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  dsimp [obsResponseKernel]
  rw [Kernel.map_apply _ (measurable_obsResponse hf), Kernel.prod_apply, Kernel.id_apply,
    noiseSampleKernel_apply, Measure.dirac_prod,
    Measure.map_map (measurable_obsResponse hf) measurable_prodMk_left]
  simpa only [Kernel.const_apply, Function.comp_def] using pi_gaussianReal_map_obsResponse f σ x

private lemma obsSampleMeasure_eq_compProd {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f) (σ : ℝ) (n : ℕ) :
    obsSampleMeasure P f σ n = (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ obsResponseKernel f σ n := by
  have _ : IsMarkovKernel (obsResponseKernel f σ n) := isMarkovKernel_obsResponseKernel hf σ n
  ext s hs; rw [obsSampleMeasure_def, Measure.map_apply (measurable_obsPairMap hf) hs,
    sampleMeasure_apply_eq_lintegral P _ n ((measurable_obsPairMap hf) hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_; simp only [Kernel.const_apply]
  rw [obsResponseKernel_apply hf σ n x, ← pi_gaussianReal_map_obsResponse f σ x,
    Measure.map_apply (measurable_obsResponse_right f x) (hs.preimage measurable_prodMk_left)]; rfl

/-- Exact Kullback-Leibler divergence between observed sample distributions under homoscedastic
Gaussian noise:
$\mathrm{KL}(P_{f_1}^{(n)} \,\|\, P_{f_2}^{(n)}) = \frac{n}{2\sigma^2}\|f_1 - f_2\|_{L^2(P)}^2$. -/
theorem klDiv_obsSampleMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {f₁ f₂ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (hint : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) P) :
    InformationTheory.klDiv (obsSampleMeasure P f₁ σ n) (obsSampleMeasure P f₂ σ n) =
      ENNReal.ofReal (((n : ℝ) / (2 * σ ^ 2)) * l2ErrorSq P f₁ f₂) := by
  have _ : IsMarkovKernel (obsResponseKernel f₁ σ n) := isMarkovKernel_obsResponseKernel hf₁ σ n
  have _ : IsMarkovKernel (obsResponseKernel f₂ σ n) := isMarkovKernel_obsResponseKernel hf₂ σ n
  rw [obsSampleMeasure_eq_compProd P hf₁ σ n, obsSampleMeasure_eq_compProd P hf₂ σ n,
    TauCeti.klDiv_compProd_right]
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have : (v : ℝ) = 0 := congrArg NNReal.toReal hv0; dsimp [v] at this; nlinarith
  have hkl_x (x : Fin n → X) :
      InformationTheory.klDiv (obsResponseKernel f₁ σ n x) (obsResponseKernel f₂ σ n x) =
        ∑ i : Fin n, ENNReal.ofReal ((f₁ (x i) - f₂ (x i)) ^ 2 / (2 * σ ^ 2)) := by
    rw [obsResponseKernel_apply hf₁ σ n x, obsResponseKernel_apply hf₂ σ n x,
      InformationTheory.klDiv_pi_gaussianReal (fun i ↦ f₁ (x i)) (fun i ↦ f₂ (x i))
        (fun _ ↦ hv_ne) (fun _ ↦ hv_ne)]
    have hsimp (i : Fin n) :
        2⁻¹ * (Real.log ((v : ℝ) / v) + ((v : ℝ) + (f₁ (x i) - f₂ (x i)) ^ 2) / v - 1) =
          (f₁ (x i) - f₂ (x i)) ^ 2 / (2 * σ ^ 2) := by
      change 2⁻¹ * (Real.log (σ ^ 2 / σ ^ 2) + (σ ^ 2 + (f₁ (x i) - f₂ (x i)) ^ 2) / σ ^ 2 - 1) = _
      rw [div_self (sq_pos_of_pos hσ).ne', Real.log_one, zero_add]; field_simp; ring
    simp_rw [Finset.mul_sum, hsimp]; exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
  simp_rw [hkl_x]
  have hmeas_term : ∀ i ∈ (Finset.univ : Finset (Fin n)), Measurable (fun x : Fin n → X ↦
      ENNReal.ofReal ((f₁ (x i) - f₂ (x i)) ^ 2 / (2 * σ ^ 2))) := fun i _ ↦
    (((measurable_sub.comp ((hf₁.comp (measurable_pi_apply i)).prodMk
      (hf₂.comp (measurable_pi_apply i)))).pow_const 2).div_const _).ennreal_ofReal
  rw [lintegral_finsetSum Finset.univ hmeas_term]
  have hcoord (i : Fin n) : (∫⁻ x, ENNReal.ofReal ((f₁ (x i) - f₂ (x i)) ^ 2 / (2 * σ ^ 2))
      ∂(Measure.pi fun _ : Fin n ↦ P)) = ENNReal.ofReal (l2ErrorSq P f₁ f₂ / (2 * σ ^ 2)) := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
    have hg_meas : Measurable (fun z : X ↦ ENNReal.ofReal ((f₁ z - f₂ z) ^ 2 / (2 * σ ^ 2))) :=
      (((measurable_sub.comp (hf₁.prodMk hf₂)).pow_const 2).div_const _).ennreal_ofReal
    rw [← lintegral_map hg_meas (measurable_pi_apply i), hmp.map_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const (2 * σ ^ 2))
        (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_div, l2ErrorSq_def]
  simp_rw [hcoord]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; congr 1; ring

/-- Target distribution $\mathbb{Q} = \mathrm{Unif}(\{\pm 1\}^{\mathbb{N}})$ for the minimax
lower-bound construction on $X = \mathbb{N} \to \mathbb{R}$. -/
def lowerBoundTarget : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional formula for `lowerBoundTarget`. -/
theorem lowerBoundTarget_def :
    lowerBoundTarget = Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) := by
  rfl

/-- `lowerBoundTarget` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureLowerBoundTarget : IsProbabilityMeasure lowerBoundTarget := by
  rw [lowerBoundTarget_def]; infer_instance

/-- Source distribution $\mathbb{P}_B = (1 - 1/B)\delta_0 + (1/B)\mathbb{Q}$ on `ℕ → ℝ`
achieving worst-case $B$-bounded covariate shift. -/
def lowerBoundSource (B : ℝ) : Measure (ℕ → ℝ) :=
  ENNReal.ofReal (1 - 1 / B) • Measure.dirac (0 : ℕ → ℝ) + ENNReal.ofReal (1 / B) • lowerBoundTarget

/-- Definitional formula for `lowerBoundSource`. -/
theorem lowerBoundSource_def (B : ℝ) : lowerBoundSource B =
    ENNReal.ofReal (1 - 1 / B) • Measure.dirac (0 : ℕ → ℝ) +
      ENNReal.ofReal (1 / B) • lowerBoundTarget := by rfl

/-- `lowerBoundSource B` is a probability measure whenever `1 ≤ B`. -/
theorem isProbabilityMeasure_lowerBoundSource {B : ℝ} (hB : 1 ≤ B) :
    IsProbabilityMeasure (lowerBoundSource B) := by
  refine ⟨?_⟩; rw [lowerBoundSource_def]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h1 : 0 ≤ 1 - 1 / B := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hB)
  rw [← ENNReal.ofReal_add h1 (by positivity), sub_add_cancel, ENNReal.ofReal_one]

/-- Explicit Radon-Nikodym likelihood ratio $\rho_B(x) = B \mathbf{1}_{\{x_0 \neq 0\}}$ of
`lowerBoundTarget` with respect to `lowerBoundSource B`. -/
def lowerBoundLR (B : ℝ) (x : ℕ → ℝ) : ℝ := if x 0 = 0 then 0 else B

/-- Unapplied definitional formula for `lowerBoundLR`. -/
theorem lowerBoundLR_def (B : ℝ) : lowerBoundLR B = fun x : ℕ → ℝ ↦ if x 0 = 0 then 0 else B := by
  rfl

/-- Pointwise evaluation formula for `lowerBoundLR`. -/
@[simp]
theorem lowerBoundLR_apply (B : ℝ) (x : ℕ → ℝ) : lowerBoundLR B x = if x 0 = 0 then 0 else B := by
  rfl

/-- The pair `(lowerBoundSource B, lowerBoundTarget)` has `B`-bounded likelihood ratio
`lowerBoundLR B` for every `1 ≤ B` (including the unshifted boundary case `B = 1`). -/
theorem isBoundedLR_lowerBound {B : ℝ} (hB : 1 ≤ B) :
    IsBoundedLR (lowerBoundSource B) lowerBoundTarget (lowerBoundLR B) B := by
  have hB_pos : 0 < B := by linarith
  have hmeas : Measurable (lowerBoundLR B) := by
    rw [lowerBoundLR_def]
    exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 0))
      measurable_const measurable_const
  refine ⟨⟨hmeas, fun x ↦ by simp only [lowerBoundLR_apply]; split_ifs <;> linarith, ?_⟩,
    hB, fun x ↦ by simp only [lowerBoundLR_apply]; split_ifs <;> linarith⟩
  ext s hs
  rw [withDensity_apply _ hs, lowerBoundSource_def, Measure.restrict_add, lintegral_add_measure,
    Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure]
  have hdirac_zero :
      (∫⁻ x in s, ENNReal.ofReal (lowerBoundLR B x) ∂Measure.dirac (0 : ℕ → ℝ)) = 0 := by
    refine nonpos_iff_eq_zero.mp ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    rw [lintegral_dirac' 0 hmeas.ennreal_ofReal]; simp
  have hnull : lowerBoundTarget {x : ℕ → ℝ | x 0 = 0} = 0 := by
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) (0 : ℕ)
    have hpre : {x : ℕ → ℝ | x 0 = 0} = (@Function.eval ℕ (fun _ ↦ ℝ) 0) ⁻¹' {(0 : ℝ)} := rfl
    rw [lowerBoundTarget_def, hpre,
      hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet,
      TauCeti.Probability.rademacherMeasure_singleton 0]; norm_num
  have hae : (fun x : ℕ → ℝ ↦ ENNReal.ofReal (lowerBoundLR B x)) =ᵐ[lowerBoundTarget.restrict s]
      fun _ ↦ ENNReal.ofReal B := by
    refine ae_restrict_of_ae (ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull))
    by_cases hx0 : x 0 = 0
    · exact hx0
    · exfalso; exact hx (by simp [hx0])
  rw [hdirac_zero, smul_zero, zero_add, lintegral_congr_ae hae, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hB_pos.ne', ENNReal.ofReal_one,
    one_mul]

/-- Clamped coordinate eigenfunctions $\phi_j(x) = \max(-1, \min(1, x_j))$ on `ℕ → ℝ`, agreeing
with $x_j$ on $\{\pm 1\}^{\mathbb{N}}$, vanishing at $0$, and uniformly bounded by $1$. -/
def lowerBoundEigenfun (j : ℕ) (x : ℕ → ℝ) : ℝ := max (-1) (min 1 (x j))

/-- Unapplied definitional formula for `lowerBoundEigenfun`. -/
theorem lowerBoundEigenfun_def (j : ℕ) :
    lowerBoundEigenfun j = fun x : ℕ → ℝ ↦ max (-1) (min 1 (x j)) := by rfl

/-- Pointwise evaluation formula for `lowerBoundEigenfun`. -/
@[simp]
theorem lowerBoundEigenfun_apply (j : ℕ) (x : ℕ → ℝ) :
    lowerBoundEigenfun j x = max (-1) (min 1 (x j)) := by rfl

/-- Every eigenfunction `lowerBoundEigenfun j` vanishes at the origin `0 : ℕ → ℝ`. -/
theorem lowerBoundEigenfun_zero (j : ℕ) : lowerBoundEigenfun j 0 = 0 := by simp

/-- Measurability of `lowerBoundEigenfun j` for every `j : ℕ`. -/
theorem measurable_lowerBoundEigenfun (j : ℕ) : Measurable (lowerBoundEigenfun j) := by
  rw [lowerBoundEigenfun_def]
  exact measurable_const.max (measurable_const.min (measurable_pi_apply j))

/-- Uniform `1`-boundedness `IsEigenfunBounded lowerBoundEigenfun`. -/
theorem isEigenfunBounded_lowerBoundEigenfun : IsEigenfunBounded lowerBoundEigenfun := by
  rw [isEigenfunBounded_iff]
  exact fun _ _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Orthonormality of `lowerBoundEigenfun` in $L^2(\mathrm{lowerBoundTarget})$. -/
theorem orthonormal_lowerBoundEigenfun (j k : ℕ) :
    ∫ x, lowerBoundEigenfun j x * lowerBoundEigenfun k x ∂lowerBoundTarget =
      if j = k then 1 else 0 := by
  let clamp : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hclamp_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have heq : ∫ x, lowerBoundEigenfun j x * lowerBoundEigenfun j x ∂lowerBoundTarget =
        ∫ t, clamp t * clamp t ∂(lowerBoundTarget.map (Function.eval j)) := by
      rw [integral_map (measurable_pi_apply j).aemeasurable]
      · rfl
      · rw [lowerBoundTarget_def, hmp.map_eq]
        exact (hclamp_meas.mul hclamp_meas).aestronglyMeasurable
    rw [heq, lowerBoundTarget_def, hmp.map_eq, TauCeti.Probability.integral_rademacherMeasure]
    norm_num [clamp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    have hindep_all : iIndepFun (fun m (x : ℕ → ℝ) ↦ clamp (x m)) lowerBoundTarget := by
      rw [lowerBoundTarget_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun _ ↦ clamp) (fun _ ↦ hclamp_meas)
    have hindep_jk : IndepFun (lowerBoundEigenfun j) (lowerBoundEigenfun k) lowerBoundTarget :=
      hindep_all.indepFun hjk
    rw [hindep_jk.integral_fun_mul_eq_mul_integral
      (measurable_lowerBoundEigenfun j).aestronglyMeasurable
      (measurable_lowerBoundEigenfun k).aestronglyMeasurable]
    have hmean_j : ∫ x, lowerBoundEigenfun j x ∂lowerBoundTarget = 0 := by
      have heq : ∫ x, lowerBoundEigenfun j x ∂lowerBoundTarget =
          ∫ t, clamp t ∂(lowerBoundTarget.map (Function.eval j)) := by
        rw [integral_map (measurable_pi_apply j).aemeasurable]
        · rfl
        · rw [lowerBoundTarget_def, hmp.map_eq]; exact hclamp_meas.aestronglyMeasurable
      rw [heq, lowerBoundTarget_def, hmp.map_eq, TauCeti.Probability.integral_rademacherMeasure]
      norm_num [clamp]
    rw [hmean_j, zero_mul]

/-- Canonical `MercerSystem` on `(lowerBoundTarget, μ, lowerBoundEigenfun)` for any Mercer
eigenvalue sequence `μ`. -/
theorem lowerBoundMercerSystem {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ) :
    MercerSystem lowerBoundTarget μ lowerBoundEigenfun :=
  MercerSystem.of_bounded hμ measurable_lowerBoundEigenfun orthonormal_lowerBoundEigenfun
    ((isEigenfunBounded_iff lowerBoundEigenfun).mp isEigenfunBounded_lowerBoundEigenfun)

/-- Exact scaling identity
`l2ErrorSq (lowerBoundSource B) f₁ f₂ = (1 / B) * l2ErrorSq lowerBoundTarget f₁ f₂`
for any `1 ≤ B` and any two functions `f₁, f₂` in a `MercerRKHS` over
`(lowerBoundTarget, μ, lowerBoundEigenfun)`. -/
theorem l2ErrorSq_lowerBoundSource_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (ℕ → ℝ) ℝ] {μ : ℕ → ℝ}
    (hM : MercerRKHS H lowerBoundTarget μ lowerBoundEigenfun) {B : ℝ} (hB : 1 ≤ B) (f₁ f₂ : H) :
    l2ErrorSq (lowerBoundSource B) f₁ f₂ = (1 / B) * l2ErrorSq lowerBoundTarget f₁ f₂ ∧
      Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) (lowerBoundSource B) := by
  have hB_pos : 0 < B := by linarith
  have hf_zero (f : H) : f (0 : ℕ → ℝ) = 0 := by rw [hM.apply_eq_tsum f 0]; simp
  have hmeas_diff : Measurable (fun x : ℕ → ℝ ↦ (f₁ x - f₂ x) ^ 2) :=
    (measurable_sub.comp ((hM.measurable_apply f₁).prodMk (hM.measurable_apply f₂))).pow_const 2
  have hint_Q : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) lowerBoundTarget := by
    simpa using hM.integrable_sq_apply (f₁ - f₂)
  have hae_dirac : (fun _ : ℕ → ℝ ↦ (0 : ℝ)) =ᵐ[Measure.dirac (0 : ℕ → ℝ)]
      fun x ↦ (f₁ x - f₂ x) ^ 2 := by
    refine ae_iff.mpr ?_
    have hset : {x : ℕ → ℝ | ¬ (0 : ℝ) = (f₁ x - f₂ x) ^ 2} =
        (fun x : ℕ → ℝ ↦ (f₁ x - f₂ x) ^ 2) ⁻¹' ({0}ᶜ : Set ℝ) := by ext x; simp [eq_comm]
    change (Measure.dirac (0 : ℕ → ℝ)) {x : ℕ → ℝ | ¬ (0 : ℝ) = (f₁ x - f₂ x) ^ 2} = 0
    rw [hset, Measure.dirac_apply' 0 ((measurableSet_singleton 0).compl.preimage hmeas_diff)]
    simp [hf_zero f₁, hf_zero f₂]
  have hint_dirac : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) (Measure.dirac (0 : ℕ → ℝ)) :=
    (integrable_const (0 : ℝ)).congr hae_dirac
  have hint_P : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) (lowerBoundSource B) := by
    rw [lowerBoundSource_def]
    exact (hint_dirac.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint_Q.smul_measure ENNReal.ofReal_ne_top)
  have hint0 : ∫ x, (f₁ x - f₂ x) ^ 2 ∂(Measure.dirac (0 : ℕ → ℝ)) = 0 := by
    rw [← integral_congr_ae hae_dirac, integral_const, smul_zero]
  refine ⟨?_, hint_P⟩
  rw [l2ErrorSq_def, lowerBoundSource_def,
    integral_add_measure (hint_dirac.smul_measure ENNReal.ofReal_ne_top)
      (hint_Q.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, hint0, smul_zero, zero_add,
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / B), l2ErrorSq_def]

/-! ### 3. Main Theorem 2 (`ThmLowerBound`), Unguarded Counterexample, and Corollaries -/

/-- Borel measurable space on `MercerSpace S` induced by its Hilbert norm topology. -/
instance instMeasurableSpaceMercerSpace {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (S : MercerSystem Q μ φ) : MeasurableSpace (MercerSpace S) :=
  borel (MercerSpace S)

/-- `MercerSpace S` is a Borel space with respect to its Hilbert norm topology. -/
instance instBorelSpaceMercerSpace {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (S : MercerSystem Q μ φ) : BorelSpace (MercerSpace S) := ⟨rfl⟩

private lemma measurable_mercerRKHS_eval_joint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    [MeasurableSpace H] [OpensMeasurableSpace H] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) : Measurable (fun fx : H × X ↦ fx.1 fx.2) := by
  have hcoord (j : ℕ) : Measurable (fun f : H ↦ mercerCoord hM f j) := by
    refine Continuous.measurable ?_; simp only [mercerCoord_apply]; split_ifs with hj
    · exact continuous_const.mul (continuous_const.inner continuous_id)
    · exact continuous_const
  have hpart (N : ℕ) :
      Measurable (fun fx : H × X ↦ ∑ j ∈ Finset.range N, mercerCoord hM fx.1 j * φ j fx.2) := by
    induction N with
    | zero => simp [measurable_const]
    | succ K ih =>
      simp_rw [Finset.sum_range_succ]; exact measurable_add.comp (ih.prodMk
        (measurable_mul.comp (((hcoord K).comp measurable_fst).prodMk
          ((hM.measurable_eigenfun K).comp measurable_snd))))
  exact measurable_of_tendsto_metrizable hpart
    (tendsto_pi_nhds.mpr fun fx ↦ (hM.hasSum_mercerCoord_mul_eigenfun fx.1 fx.2).tendsto_sum_nat)

private lemma measurable_obsSampleJointMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    [MeasurableSpace H] [OpensMeasurableSpace H] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) (n : ℕ) :
    Measurable (fun fxw : H × ((Fin n → X) × (Fin n → ℝ)) ↦
      (fxw.2.1, obsResponse fxw.1 fxw.2.1 fxw.2.2)) := by
  refine (measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  simp only [obsResponse_apply]
  have hx_i : Measurable (fun fxw : H × ((Fin n → X) × (Fin n → ℝ)) ↦ fxw.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hw_i : Measurable (fun fxw : H × ((Fin n → X) × (Fin n → ℝ)) ↦ fxw.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact ((measurable_mercerRKHS_eval_joint hM).comp (measurable_fst.prodMk hx_i)).add hw_i

/-- Markov observation kernel sending each parameter `θ : {f : H // ‖f‖ ≤ 1}` in the unit RKHS
ball to its observed sample distribution `obsSampleMeasure P θ.1 σ n`. -/
def obsSampleKernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] (P : Measure X) (σ : ℝ) (n : ℕ) :
    Kernel {f : H // ‖f‖ ≤ 1} ((Fin n → X) × (Fin n → ℝ)) :=
  (Kernel.map (Kernel.id ×ₖ Kernel.const H (sampleMeasure P
      (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n))
    (fun fxw ↦ (fxw.2.1, obsResponse fxw.1 fxw.2.1 fxw.2.2))).comap
    Subtype.val measurable_subtype_coe

/-- Definitional formula for `obsSampleKernel`. -/
theorem obsSampleKernel_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] (P : Measure X) (σ : ℝ)
    (n : ℕ) : obsSampleKernel H P σ n =
      (Kernel.map (Kernel.id ×ₖ Kernel.const H (sampleMeasure P
          (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n))
        (fun fxw ↦ (fxw.2.1, obsResponse fxw.1 fxw.2.1 fxw.2.2))).comap
        Subtype.val measurable_subtype_coe := by rfl

/-- `obsSampleKernel H P σ n` is a Markov kernel whenever `P` is a probability measure and `H`
admits a `MercerRKHS` expansion with measurable open sets. -/
theorem isMarkovKernel_obsSampleKernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] [MeasurableSpace H]
    [OpensMeasurableSpace H] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) (P : Measure X) [IsProbabilityMeasure P] (σ : ℝ) (n : ℕ) :
    IsMarkovKernel (obsSampleKernel H P σ n) := by
  rw [obsSampleKernel_def]
  have _ : IsMarkovKernel (Kernel.map (Kernel.id ×ₖ Kernel.const H (sampleMeasure P
      (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) n))
      (fun fxw ↦ (fxw.2.1, obsResponse fxw.1 fxw.2.1 fxw.2.2))) :=
    Kernel.IsMarkovKernel.map _ (measurable_obsSampleJointMap hM n)
  infer_instance

/-- Pointwise evaluation of `obsSampleKernel H P σ n` at `θ : {f : H // ‖f‖ ≤ 1}` equals
`obsSampleMeasure P θ.1 σ n`. -/
theorem obsSampleKernel_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] [MeasurableSpace H]
    [OpensMeasurableSpace H] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) (P : Measure X) [IsProbabilityMeasure P] (σ : ℝ) (n : ℕ)
    (θ : {f : H // ‖f‖ ≤ 1}) : obsSampleKernel H P σ n θ = obsSampleMeasure P θ.1 σ n := by
  rw [obsSampleKernel_def, Kernel.comap_apply,
    Kernel.map_apply _ (measurable_obsSampleJointMap hM n), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_obsSampleJointMap hM n) measurable_prodMk_left]; rfl

/-- Squared $L^2(Q)$ prediction loss `ℓ(θ, g) = ENNReal.ofReal (l2ErrorSq Q g θ.1)` on the unit
RKHS ball `{f : H // ‖f‖ ≤ 1}`. -/
def rkhsL2Loss (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : Type*}
    [MeasurableSpace X] [RKHS ℝ H X ℝ] (Q : Measure X) (θ : {f : H // ‖f‖ ≤ 1}) (g : H) : ℝ≥0∞ :=
  ENNReal.ofReal (l2ErrorSq Q g θ.1)

/-- Unapplied definitional formula for `rkhsL2Loss`. -/
theorem rkhsL2Loss_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : Type*}
    [MeasurableSpace X] [RKHS ℝ H X ℝ] (Q : Measure X) :
    rkhsL2Loss H Q = fun (θ : {f : H // ‖f‖ ≤ 1}) (g : H) ↦ ENNReal.ofReal (l2ErrorSq Q g θ.1) := by
  rfl

/-- Pointwise evaluation formula for `rkhsL2Loss`. -/
@[simp]
theorem rkhsL2Loss_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : Type*}
    [MeasurableSpace X] [RKHS ℝ H X ℝ] (Q : Measure X) (θ : {f : H // ‖f‖ ≤ 1}) (g : H) :
    rkhsL2Loss H Q θ g = ENNReal.ofReal (l2ErrorSq Q g θ.1) := by rfl

private lemma measurable_rkhsL2Loss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] [MeasurableSpace H]
    [OpensMeasurableSpace H] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) (θ : {f : H // ‖f‖ ≤ 1}) : Measurable (rkhsL2Loss H Q θ) :=
  (hM.continuous_l2ErrorSq_left θ.1).measurable.ennreal_ofReal

private lemma l2ErrorSq_coe_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] (Q : Measure X) (f : H) :
    l2ErrorSq Q f ((0 : H) : X → ℝ) = l2ErrorSq Q f 0 := by simp [l2ErrorSq_def]

private lemma isLossSeparated_rkhsL2Loss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] {Q : Measure X} {μ : ℕ → ℝ}
    {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) {θ₀ θ₁ : {f : H // ‖f‖ ≤ 1}} {s : ℝ}
    (hs : s ≤ l2ErrorSq Q θ₀.1 θ₁.1) :
    ProbabilityTheory.IsLossSeparated (rkhsL2Loss H Q) (ENNReal.ofReal (s / 4)) θ₀ θ₁ := by
  rw [ProbabilityTheory.isLossSeparated_iff]; intro g
  set T := CFC.sqrt hM.targetCovOp
  have hsub : T (θ₀.1 - θ₁.1) = -(T (g - θ₀.1)) + T (g - θ₁.1) := by
    rw [← map_neg, ← map_add]; congr 1; abel
  have hnorm : ‖T (θ₀.1 - θ₁.1)‖ ≤ ‖T (g - θ₀.1)‖ + ‖T (g - θ₁.1)‖ :=
    hsub ▸ (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have hsq : l2ErrorSq Q θ₀.1 θ₁.1 ≤ 2 * l2ErrorSq Q g θ₀.1 + 2 * l2ErrorSq Q g θ₁.1 := by
    rw [← hM.norm_cfcSqrt_targetCovOp_sub_sq, ← hM.norm_cfcSqrt_targetCovOp_sub_sq,
      ← hM.norm_cfcSqrt_targetCovOp_sub_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
      sq_nonneg (‖T (g - θ₀.1)‖ - ‖T (g - θ₁.1)‖)]
  have hmax : s / 4 ≤ max (l2ErrorSq Q g θ₀.1) (l2ErrorSq Q g θ₁.1) := by
    linarith [le_max_left (l2ErrorSq Q g θ₀.1) (l2ErrorSq Q g θ₁.1),
      le_max_right (l2ErrorSq Q g θ₀.1) (l2ErrorSq Q g θ₁.1)]
  rw [rkhsL2Loss_apply, rkhsL2Loss_apply, ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal hmax

private def mercerRKHSMkFn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] {Q : Measure X} {μ : ℕ → ℝ}
    {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) {R : ℝ} (θ : ℕ → ℝ)
    (hθ : RKHS.InMercerEllipsoid μ R θ) : H :=
  hM.basis.repr.symm ⟨fun j ↦ θ j.1 / Real.sqrt (μ j.1),
    memℓp_gen ((hθ.summable_div.comp_injective Subtype.val_injective).congr fun j ↦ by
      simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        sq_abs, div_pow, Real.sq_sqrt j.2.le])⟩

private lemma mercerCoord_mercerRKHSMkFn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] {Q : Measure X} {μ : ℕ → ℝ}
    {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) {R : ℝ} (θ : ℕ → ℝ)
    (hθ : RKHS.InMercerEllipsoid μ R θ) : mercerCoord hM (mercerRKHSMkFn hM θ hθ) = θ := by
  ext k; rw [mercerCoord_apply]; by_cases hk : 0 < μ k
  · simp only [hk, ↓reduceDIte, ← hM.basis.repr_apply_apply, mercerRKHSMkFn,
      LinearIsometryEquiv.apply_symm_apply]
    exact mul_div_cancel₀ (θ k) (Real.sqrt_pos.mpr hk).ne'
  · simp only [hk, ↓reduceDIte]
    exact (hθ.eq_zero_of_eigenvalue_eq_zero
      (le_antisymm (not_lt.mp hk) (hM.mercer_eigenvalues.nonneg k))).symm

private lemma norm_mercerRKHSMkFn_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ] {Q : Measure X} {μ : ℕ → ℝ}
    {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) {R : ℝ} (θ : ℕ → ℝ)
    (hθ : RKHS.InMercerEllipsoid μ R θ) : ‖mercerRKHSMkFn hM θ hθ‖ ≤ R := by
  refine (hM.inMercerEllipsoid_mercerCoord_iff hθ.radius_nonneg _).mp ?_
  rwa [mercerCoord_mercerRKHSMkFn]

private lemma sq_min_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a (Real.sqrt b)) ^ 2 = min (a ^ 2) b := by
  rcases le_total a (Real.sqrt b) with h | h
  · rw [min_eq_left h, min_eq_left ((pow_le_pow_left₀ ha h 2).trans_eq (Real.sq_sqrt hb))]
  · rw [min_eq_right h, Real.sq_sqrt hb,
      min_eq_right ((Real.sq_sqrt hb) ▸ pow_le_pow_left₀ (Real.sqrt_nonneg b) h 2)]

/-- Critical bias-variance rate functional
$\inf_{\delta > 0} \{\delta^2 + \sigma^2 B d(\delta) / n\}$ governing minimax estimation error
under $B$-bounded covariate shift. -/
def minimaxCriticalRate (μ : ℕ → ℝ) (σ B : ℝ) (n : ℕ) : ℝ :=
  sInf ((fun δ : ℝ ↦ δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) / n) '' Set.Ioi 0)

/-- Definitional formula for `minimaxCriticalRate`. -/
theorem minimaxCriticalRate_def (μ : ℕ → ℝ) (σ B : ℝ) (n : ℕ) : minimaxCriticalRate μ σ B n =
    sInf ((fun δ : ℝ ↦ δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) / n) '' Set.Ioi 0) := by rfl

/-- Nonnegativity of `minimaxCriticalRate` for `0 ≤ B`. -/
theorem minimaxCriticalRate_nonneg (μ : ℕ → ℝ) (σ : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ minimaxCriticalRate μ σ B n := by
  rw [minimaxCriticalRate_def]; refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨_, _, rfl⟩; positivity

/-- Upper bound evaluating `minimaxCriticalRate` at any positive radius `0 < δ`. -/
theorem minimaxCriticalRate_le (μ : ℕ → ℝ) (σ : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    minimaxCriticalRate μ σ B n ≤ δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) / n := by
  rw [minimaxCriticalRate_def]; refine csInf_le ⟨0, ?_⟩ ⟨δ, hδ, rfl⟩
  rintro _ ⟨_, _, rfl⟩; positivity

/-- Counterexample refuting the unguarded statement of `Theorem 2`
without capping by $\mu_0$: for every proposed universal constant $c > 0$, taking
$\mu_j = 2^{-j}$ (`RKHS.IsRegularEigenvalues μ 1`, $\mu_0 = 1$), $B = 1$, $n = 1$, and
$\sigma = \sqrt{2 / c}$, the constant zero estimator incurs worst-case risk at most $1$ across
the entire unit RKHS ball, whereas $c \inf_{\delta > 0} \{\delta^2 + \sigma^2 B d(\delta) / n\}
\ge 2 > 1$. -/
theorem not_minimax_lower_bound_unguarded (c : ℝ) (hc : 0 < c) :
    ∃ (μ : ℕ → ℝ) (σ B : ℝ) (n : ℕ),
      RKHS.IsRegularEigenvalues μ 1 ∧ 1 ≤ B ∧ 0 < σ ∧ 1 ≤ n ∧
      (∀ (X : Type*) [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q] (ρ : X → ℝ) (φ : ℕ → X → ℝ)
        (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H X ℝ] [MeasurableSpace H] [OpensMeasurableSpace H],
        IsBoundedLR P Q ρ B → MercerRKHS H Q μ φ →
          ProbabilityTheory.minimaxRisk (rkhsL2Loss H Q) (obsSampleKernel H P σ n) ≤ 1 ∧
            ¬ ENNReal.ofReal (c * minimaxCriticalRate μ σ B n) ≤
              ProbabilityTheory.minimaxRisk (rkhsL2Loss H Q) (obsSampleKernel H P σ n)) := by
  let μ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j
  have hreg : RKHS.IsRegularEigenvalues μ 1 := RKHS.isRegularEigenvalues_half_pow
  have hμ : RKHS.IsMercerEigenvalueSeq μ := hreg.isMercer
  let σ : ℝ := Real.sqrt (2 / c)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 / c := Real.sq_sqrt (by positivity)
  have hrate_ge : 2 / c ≤ minimaxCriticalRate μ σ 1 1 := by
    rw [minimaxCriticalRate_def]; refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_; rintro _ ⟨δ, hδ, rfl⟩
    have hd1 : (1 : ℝ) ≤ (RKHS.criticalDim μ δ : ℝ) := by
      exact_mod_cast RKHS.one_le_criticalDim hμ hδ
    rw [hσ_sq]; nlinarith [sq_nonneg δ, show (0 : ℝ) < 2 / c by positivity]
  have hc_rate : 2 ≤ c * minimaxCriticalRate μ σ 1 1 := by
    calc (2 : ℝ) = c * (2 / c) := by field_simp
      _ ≤ c * minimaxCriticalRate μ σ 1 1 := mul_le_mul_of_nonneg_left hrate_ge hc.le
  refine ⟨μ, σ, 1, 1, hreg, le_rfl, hσ_pos, le_rfl, ?_⟩
  intro X _ P Q _ _ ρ φ H _ _ _ _ _ _ _ hM
  have _ : IsMarkovKernel (obsSampleKernel H P σ 1) := isMarkovKernel_obsSampleKernel hM P σ 1
  let κ₀ : Kernel ((Fin 1 → X) × (Fin 1 → ℝ)) H :=
    Kernel.deterministic (fun _ ↦ (0 : H)) measurable_const
  have hrisk_le : ProbabilityTheory.minimaxRisk (rkhsL2Loss H Q) (obsSampleKernel H P σ 1) ≤ 1 := by
    refine (ProbabilityTheory.minimaxRisk_le_iSup_estimatorRisk _ _ κ₀).trans (iSup_le fun θ ↦ ?_)
    rw [ProbabilityTheory.estimatorRisk_def, Kernel.deterministic_comp_eq_map,
      Kernel.map_apply _ measurable_const, obsSampleKernel_apply hM P σ 1 θ,
      lintegral_map (measurable_rkhsL2Loss hM θ) measurable_const]
    have herr_le : l2ErrorSq Q (0 : H) θ.1 ≤ 1 := by
      have hell := (hM.inMercerEllipsoid_mercerCoord_iff zero_le_one θ.1).mpr θ.2
      rw [l2ErrorSq_comm, l2ErrorSq_coe_zero_right, hM.l2ErrorSq_zero_eq_l2NormSqSeq]
      simpa [μ] using RKHS.l2NormSqSeq_le_of_inMercerEllipsoid hμ hell
    have _ := isProbabilityMeasure_obsSampleMeasure P (hM.measurable_apply θ.1) σ 1
    calc (∫⁻ _, rkhsL2Loss H Q θ (0 : H) ∂obsSampleMeasure P θ.1 σ 1)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂obsSampleMeasure P θ.1 σ 1 :=
          lintegral_mono fun _ ↦ by simpa [rkhsL2Loss_apply] using ENNReal.ofReal_le_ofReal herr_le
      _ = 1 := by simp
  refine ⟨hrisk_le, fun hcontra ↦ ?_⟩
  have h2_le_1 : (2 : ℝ≥0∞) ≤ 1 := by
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (c * minimaxCriticalRate μ σ 1 1) := ENNReal.ofReal_le_ofReal hc_rate
      _ ≤ ProbabilityTheory.minimaxRisk (rkhsL2Loss H Q) (obsSampleKernel H P σ 1) := hcontra
      _ ≤ 1 := hrisk_le
  norm_num at h2_le_1

/-- Decision-theoretic minimax lower bound (`Theorem 2`) for arbitrary
Markov-kernel estimators on any `MercerRKHS` over `(lowerBoundTarget, μ, lowerBoundEigenfun)`
under `B`-bounded covariate shift (`lowerBoundSource B`), valid with universal constant
`1 / 32768`. -/
theorem minimaxRisk_lower_bound_of_mercerRKHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (ℕ → ℝ) ℝ] [MeasurableSpace H]
    [OpensMeasurableSpace H] {μ : ℕ → ℝ} (hM : MercerRKHS H lowerBoundTarget μ lowerBoundEigenfun)
    {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((1 / 32768 : ℝ) * min (μ 0) (minimaxCriticalRate μ σ B n)) ≤
      ProbabilityTheory.minimaxRisk (rkhsL2Loss H lowerBoundTarget)
        (obsSampleKernel H (lowerBoundSource B) σ n) := by
  have _ : IsProbabilityMeasure (lowerBoundSource B) := isProbabilityMeasure_lowerBoundSource hB
  have _ : IsMarkovKernel (obsSampleKernel H (lowerBoundSource B) σ n) :=
    isMarkovKernel_obsSampleKernel hM (lowerBoundSource B) σ n
  have hμ : RKHS.IsMercerEigenvalueSeq μ := hM.mercer_eigenvalues
  have hB_pos : 0 < B := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set I := min (μ 0) (minimaxCriticalRate μ σ B n)
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hI0 : I ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hle := minimaxCriticalRate_le μ 0 hB_pos.le n (Real.sqrt_pos.mpr hε)
      rw [Real.sq_sqrt hε.le] at hle
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at hle
      linarith [min_le_right (μ 0) (minimaxCriticalRate μ 0 B n)]
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le
  · rcases le_or_gt I 0 with hI_np | hI_pos
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le
    · have hI_le_μ0 : I ≤ μ 0 := min_le_left _ _
      set δ_s := Real.sqrt (I / 2)
      have hδ_pos : 0 < δ_s := Real.sqrt_pos.mpr (by positivity)
      have hδ_sq : δ_s ^ 2 = I / 2 := Real.sq_sqrt (by positivity)
      have hδ_le_μ0 : δ_s ^ 2 ≤ μ 0 := by linarith
      set d_s := RKHS.criticalDim μ δ_s
      have hI_half_le : I / 2 ≤ σ ^ 2 * B * (d_s : ℝ) / n := by
        linarith [min_le_right (μ 0) (minimaxCriticalRate μ σ B n),
          minimaxCriticalRate_le μ σ hB_pos.le n hδ_pos]
      let θ₀ : {f : H // ‖f‖ ≤ 1} := ⟨0, by simp⟩
      have hkl_pair (u v : {f : H // ‖f‖ ≤ 1}) {R_ub β : ℝ}
          (hl2 : l2ErrorSq lowerBoundTarget u.1 v.1 ≤ R_ub)
          (hβ : ((n : ℝ) / (2 * σ ^ 2)) * (1 / B * R_ub) ≤ β) :
          InformationTheory.klDiv (obsSampleKernel H (lowerBoundSource B) σ n u)
            (obsSampleKernel H (lowerBoundSource B) σ n v) ≤ ENNReal.ofReal β := by
        obtain ⟨hl2_P, hint_P⟩ := l2ErrorSq_lowerBoundSource_eq hM hB u.1 v.1
        rw [obsSampleKernel_apply hM, obsSampleKernel_apply hM,
          klDiv_obsSampleMeasure (lowerBoundSource B) (hM.measurable_apply u.1)
            (hM.measurable_apply v.1) hσ_pos n hint_P, hl2_P]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl2 (by positivity)) (by positivity)).trans hβ)
      rcases le_or_gt d_s 512 with hd_le | hd_gt
      · have hd_real : (d_s : ℝ) ≤ 512 := by exact_mod_cast hd_le
        have hsnr_ge : I / 2048 ≤ σ ^ 2 * B / (2 * n) := by
          have hmul : σ ^ 2 * B * (d_s : ℝ) / n ≤ σ ^ 2 * B * 512 / n := by gcongr
          have hrew : σ ^ 2 * B * 512 / n = 1024 * (σ ^ 2 * B / (2 * n)) := by ring
          linarith
        set r := min δ_s (Real.sqrt (σ ^ 2 * B / (2 * n)))
        have hr_pos : 0 < r := lt_min hδ_pos (Real.sqrt_pos.mpr (by positivity))
        have hr_sq_eq : r ^ 2 = min (δ_s ^ 2) (σ ^ 2 * B / (2 * n)) :=
          sq_min_sqrt hδ_pos.le (by positivity)
        have hr_sq_ge : I / 2048 ≤ r ^ 2 := hr_sq_eq ▸ le_min (by linarith) hsnr_ge
        have hr_sq_le_snr : r ^ 2 ≤ σ ^ 2 * B / (2 * n) := hr_sq_eq ▸ min_le_right _ _
        have hr_sq_le_μ0 : r ^ 2 ≤ μ 0 := hr_sq_eq ▸ (min_le_left _ _).trans hδ_le_μ0
        have hμ0_pos : 0 < μ 0 := lt_of_lt_of_le (sq_pos_of_pos hr_pos) hr_sq_le_μ0
        let s₁ : ℕ → ℝ := fun k ↦ if k = 0 then r else 0
        have hs₁_ell : RKHS.InMercerEllipsoid μ 1 s₁ := by
          refine RKHS.InMercerEllipsoid.of_support_lt 1 zero_le_one
            (fun k hk ↦ by simp [s₁, Nat.ne_of_gt hk])
            (fun k hk hk0 ↦ by rcases Nat.lt_one_iff.mp hk with rfl; linarith) ?_
          rw [Finset.sum_range_one]; simp only [s₁, ↓reduceIte, one_pow]
          exact (div_le_one hμ0_pos).mpr hr_sq_le_μ0
        let θ₁ : {f : H // ‖f‖ ≤ 1} :=
          ⟨mercerRKHSMkFn hM s₁ hs₁_ell, norm_mercerRKHSMkFn_le hM s₁ hs₁_ell⟩
        have hl2_01 : l2ErrorSq lowerBoundTarget θ₀.1 θ₁.1 = r ^ 2 := by
          rw [hM.l2ErrorSq_eq_l2NormSqSeq, RKHS.l2NormSqSeq_def,
            mercerCoord_mercerRKHSMkFn hM s₁ hs₁_ell,
            tsum_eq_single 0 (fun j hj0 ↦ by simp [θ₀, s₁, hj0])]; simp [θ₀, s₁]
        have hkl_le := hkl_pair θ₀ θ₁ (β := 1 / 4) (hl2_01.le.trans hr_sq_le_snr)
          (le_of_eq (by field_simp; ring))
        have hlecam := ProbabilityTheory.le_cam_minimaxRisk_lower_bound_of_klDiv_le
          (P := obsSampleKernel H (lowerBoundSource B) σ n) (ℓ := rkhsL2Loss H lowerBoundTarget)
          (L := r ^ 2 / 4) (by positivity) (isLossSeparated_rkhsL2Loss hM hl2_01.ge)
          (measurable_rkhsL2Loss hM θ₀) (β := 1 / 4) (by norm_num) hkl_le
        refine (ENNReal.ofReal_le_ofReal ?_).trans hlecam
        have hsqrt_le : Real.sqrt ((1 / 4 : ℝ) / 2) ≤ 1 / 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hmax_ge : (1 / 2 : ℝ) ≤ max (1 - Real.sqrt ((1 / 4 : ℝ) / 2)) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        nlinarith [sq_pos_of_pos hr_pos]
      · have hd_pos : (0 : ℝ) < d_s := by exact_mod_cast (by omega : 0 < d_s)
        set r := min δ_s (Real.sqrt (σ ^ 2 * B * (d_s : ℝ) / (512 * n)))
        have hr_pos : 0 < r := lt_min hδ_pos (Real.sqrt_pos.mpr (by positivity))
        have hr_sq_eq : r ^ 2 = min (δ_s ^ 2) (σ ^ 2 * B * (d_s : ℝ) / (512 * n)) :=
          sq_min_sqrt hδ_pos.le (by positivity)
        have hr_sq_ge : I / 1024 ≤ r ^ 2 := by
          rw [hr_sq_eq]; refine le_min (by linarith) ?_
          have : σ ^ 2 * B * (d_s : ℝ) / (512 * n) = (σ ^ 2 * B * (d_s : ℝ) / n) / 512 := by ring
          linarith
        have hr_sq_le : r ^ 2 ≤ σ ^ 2 * B * (d_s : ℝ) / (512 * n) := hr_sq_eq ▸ min_le_right _ _
        obtain ⟨S_seq, hS_card, hS_log, hS_mem, hS_pair⟩ :=
          exists_localizedEllipse_packing hμ hr_pos (min_le_left _ _)
            ((hr_sq_eq ▸ min_le_left _ _).trans hδ_le_μ0)
        classical
        let toBall : (ℕ → ℝ) → {f : H // ‖f‖ ≤ 1} := fun s ↦
          if hs : RKHS.InMercerEllipsoid μ 1 s then
            ⟨mercerRKHSMkFn hM s hs, norm_mercerRKHSMkFn_le hM s hs⟩ else θ₀
        have htoBall_coord : ∀ s ∈ S_seq, mercerCoord hM (toBall s).1 = s := fun s hs ↦ by
          have hell := (inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 hμ hr_pos (hS_mem s hs)).1
          simp only [toBall, hell, ↓reduceDIte]; exact mercerCoord_mercerRKHSMkFn hM s hell
        have hinjOn : Set.InjOn toBall (S_seq : Set (ℕ → ℝ)) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
          rw [← htoBall_coord s₁ hs₁, ← htoBall_coord s₂ hs₂, heq]
        let S : Finset {f : H // ‖f‖ ≤ 1} := S_seq.image toBall
        have hcard_eq : S.card = S_seq.card := Finset.card_image_of_injOn hinjOn
        have hsep_S : ProbabilityTheory.IsPairwiseLossSeparated (rkhsL2Loss H lowerBoundTarget)
            (ENNReal.ofReal (r ^ 2 / 16)) (S : Set {f : H // ‖f‖ ≤ 1}) := by
          rw [ProbabilityTheory.isPairwiseLossSeparated_def]; intro u hu v hv huv
          obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hv
          have hl2_uv : r ^ 2 / 4 ≤ l2ErrorSq lowerBoundTarget (toBall s₁).1 (toBall s₂).1 := by
            rw [hM.l2ErrorSq_eq_l2NormSqSeq, RKHS.l2NormSqSeq_def,
              htoBall_coord s₁ hs₁, htoBall_coord s₂ hs₂]
            exact hS_pair hs₁ hs₂ fun h ↦ huv (congrArg toBall h)
          simpa [show (r ^ 2 / 4) / 4 = r ^ 2 / 16 by ring] using
            isLossSeparated_rkhsL2Loss hM hl2_uv
        have hkl_S : ∀ u ∈ S, InformationTheory.klDiv
            (obsSampleKernel H (lowerBoundSource B) σ n u)
            (obsSampleKernel H (lowerBoundSource B) σ n θ₀) ≤ ENNReal.ofReal ((d_s : ℝ) / 1024) :=
          fun u hu ↦ by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨_, _, hl2_s⟩ :=
              inLocalizedEllipse_imp_inMercerEllipsoid_and_l2 hμ hr_pos (hS_mem s hs)
            have hl2_Q : l2ErrorSq lowerBoundTarget (toBall s).1 θ₀.1 ≤ r ^ 2 := by
              rw [l2ErrorSq_coe_zero_right, hM.l2ErrorSq_zero_eq_l2NormSqSeq,
                RKHS.l2NormSqSeq_def, htoBall_coord s hs]; exact hl2_s
            exact hkl_pair (toBall s) θ₀ (β := (d_s : ℝ) / 1024) (hl2_Q.trans hr_sq_le)
              (le_of_eq (by field_simp; ring))
        have hfano := ProbabilityTheory.fano_minimaxRisk_lower_bound_of_klDiv_le
          (P := obsSampleKernel H (lowerBoundSource B) σ n) (ℓ := rkhsL2Loss H lowerBoundTarget)
          (S := S) (L := r ^ 2 / 16) (hcard_eq ▸ hS_card) (by positivity) hsep_S
          (fun u _ ↦ measurable_rkhsL2Loss hM u) θ₀ (β := (d_s : ℝ) / 1024) (by positivity) hkl_S
        refine (ENNReal.ofReal_le_ofReal ?_).trans hfano
        have hd_512 : (512 : ℝ) ≤ (d_s : ℝ) := by exact_mod_cast (by omega : 512 ≤ d_s)
        have hlog2_le : Real.log 2 ≤ 1 := half_le_log_two_and_le_one.2.1
        have hlogS_ge : (d_s : ℝ) / 64 ≤ Real.log S.card := by rwa [hcard_eq]
        have hlogS_pos : 0 < Real.log S.card := lt_of_lt_of_le (by positivity) hlogS_ge
        have hratio_le : ((d_s : ℝ) / 1024 + Real.log 2) / Real.log S.card ≤ 1 / 2 := by
          rw [div_le_iff₀ hlogS_pos]; linarith
        have hmax_ge : (1 / 2 : ℝ) ≤
            max (1 - ((d_s : ℝ) / 1024 + Real.log 2) / Real.log S.card) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        nlinarith [sq_pos_of_pos hr_pos]

/-- Decision-theoretic minimax lower bound (`Theorem 2`) on the canonical
Mercer RKHS `MercerSpace (lowerBoundMercerSystem hμ)` over all Markov-kernel estimators. -/
theorem minimaxRisk_lower_bound {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((1 / 32768 : ℝ) * min (μ 0) (minimaxCriticalRate μ σ B n)) ≤
      ProbabilityTheory.minimaxRisk
        (rkhsL2Loss (MercerSpace (lowerBoundMercerSystem hμ)) lowerBoundTarget)
        (obsSampleKernel (MercerSpace (lowerBoundMercerSystem hμ)) (lowerBoundSource B) σ n) :=
  minimaxRisk_lower_bound_of_mercerRKHS
    (mercerRKHSMercerSpace (lowerBoundMercerSystem hμ)) hB hσ hn

/-- Deterministic-estimator minimax lower bound (`Theorem 2`): for every
`1 ≤ B`, every Mercer eigenvalue sequence `μ`, every `0 ≤ σ` and `1 ≤ n`, and every measurable
estimator `f_hat` into `MercerSpace (lowerBoundMercerSystem hμ)`, the worst-case expected squared
$L^2(\mathrm{lowerBoundTarget})$ error over the unit RKHS ball is at least
`(1 / 32768) * min (μ 0) (minimaxCriticalRate μ σ B n)`. -/
theorem minimax_lower_bound {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n)
    {f_hat : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) → MercerSpace (lowerBoundMercerSystem hμ)}
    (hf_hat : Measurable f_hat) :
    ENNReal.ofReal ((1 / 32768 : ℝ) * min (μ 0) (minimaxCriticalRate μ σ B n)) ≤
      ⨆ f_star : {f : MercerSpace (lowerBoundMercerSystem hμ) // ‖f‖ ≤ 1},
        ∫⁻ xy, ENNReal.ofReal (l2ErrorSq lowerBoundTarget (f_hat xy) f_star.1)
          ∂(obsSampleMeasure (lowerBoundSource B) f_star.1 σ n) := by
  let Sys := lowerBoundMercerSystem hμ
  let hM := mercerRKHSMercerSpace Sys
  have _ : IsProbabilityMeasure (lowerBoundSource B) := isProbabilityMeasure_lowerBoundSource hB
  have _ : IsMarkovKernel (obsSampleKernel (MercerSpace Sys) (lowerBoundSource B) σ n) :=
    isMarkovKernel_obsSampleKernel hM (lowerBoundSource B) σ n
  refine (minimaxRisk_lower_bound hμ hB hσ hn).trans
    ((ProbabilityTheory.minimaxRisk_le_iSup_estimatorRisk _ _
      (Kernel.deterministic f_hat hf_hat)).trans (iSup_mono fun θ ↦ ?_))
  rw [ProbabilityTheory.estimatorRisk_def, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ hf_hat, obsSampleKernel_apply hM (lowerBoundSource B) σ n θ,
    lintegral_map (measurable_rkhsL2Loss hM θ) hf_hat]; rfl

/-- Regular-kernel specialization of `minimax_lower_bound` matching Theorem 2
(`CovariateShift.tex:1022-1035`) on `RKHS.IsRegularEigenvalues μ c_reg`. -/
theorem minimax_lower_bound_regular {μ : ℕ → ℝ} {c_reg : ℝ}
    (hreg : RKHS.IsRegularEigenvalues μ c_reg) {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ}
    (hn : 1 ≤ n) {f_hat : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) →
      MercerSpace (lowerBoundMercerSystem hreg.isMercer)} (hf_hat : Measurable f_hat) :
    ENNReal.ofReal ((1 / 32768 : ℝ) * min (μ 0) (minimaxCriticalRate μ σ B n)) ≤
      ⨆ f_star : {f : MercerSpace (lowerBoundMercerSystem hreg.isMercer) // ‖f‖ ≤ 1},
        ∫⁻ xy, ENNReal.ofReal (l2ErrorSq lowerBoundTarget (f_hat xy) f_star.1)
          ∂(obsSampleMeasure (lowerBoundSource B) f_star.1 σ n) :=
  minimax_lower_bound hreg.isMercer hB hσ hn hf_hat

/-- Real-valued Bochner-integral corollary of `minimax_lower_bound` when the estimator risk is
integrable on the unit RKHS ball and bounded above over `{f_star | ‖f_star‖ ≤ 1}`. -/
theorem minimax_lower_bound_integral {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n)
    {f_hat : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) → MercerSpace (lowerBoundMercerSystem hμ)}
    (hf_hat : Measurable f_hat)
    (hint : ∀ f_star : MercerSpace (lowerBoundMercerSystem hμ), ‖f_star‖ ≤ 1 →
      Integrable (fun xy ↦ l2ErrorSq lowerBoundTarget (f_hat xy) f_star)
        (obsSampleMeasure (lowerBoundSource B) f_star σ n))
    (hbdd : BddAbove ((fun f_star : MercerSpace (lowerBoundMercerSystem hμ) ↦
      ∫ xy, l2ErrorSq lowerBoundTarget (f_hat xy) f_star
        ∂(obsSampleMeasure (lowerBoundSource B) f_star σ n)) '' {f_star | ‖f_star‖ ≤ 1})) :
    (1 / 32768 : ℝ) * min (μ 0) (minimaxCriticalRate μ σ B n) ≤
      sSup ((fun f_star : MercerSpace (lowerBoundMercerSystem hμ) ↦
        ∫ xy, l2ErrorSq lowerBoundTarget (f_hat xy) f_star
          ∂(obsSampleMeasure (lowerBoundSource B) f_star σ n)) '' {f_star | ‖f_star‖ ≤ 1}) := by
  set S_risk := (fun f_star : MercerSpace (lowerBoundMercerSystem hμ) ↦
    ∫ xy, l2ErrorSq lowerBoundTarget (f_hat xy) f_star
      ∂(obsSampleMeasure (lowerBoundSource B) f_star σ n)) '' {f_star | ‖f_star‖ ≤ 1}
  have hsSup_nn : 0 ≤ sSup S_risk :=
    le_trans (integral_nonneg fun _ ↦ l2ErrorSq_nonneg _ _ _) (le_csSup hbdd ⟨0, by simp, rfl⟩)
  refine (ENNReal.ofReal_le_ofReal_iff hsSup_nn).mp
    ((minimax_lower_bound hμ hB hσ hn hf_hat).trans (iSup_le fun θ ↦ ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint θ.1 θ.2)
    (Filter.Eventually.of_forall fun _ ↦ l2ErrorSq_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨θ.1, θ.2, rfl⟩)

/-- Minimax lower bound for finite-rank kernels: if `1 ≤ D`, `μ j = 0` for `D ≤ j`, and
`σ ^ 2 * B * D / n ≤ μ (D - 1)`, then `μ` is regular and the minimax risk under `B`-bounded
covariate shift is at least `(1 / 32768) * σ ^ 2 * B * D / n`. -/
theorem minimax_lower_bound_finiteRank {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {D : ℕ} (hD_pos : 1 ≤ D) (hD_zero : ∀ j : ℕ, D ≤ j → μ j = 0)
    {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n)
    (hSNR : σ ^ 2 * B * (D : ℝ) / n ≤ μ (D - 1))
    {f_hat : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) → MercerSpace (lowerBoundMercerSystem hμ)}
    (hf_hat : Measurable f_hat) :
    RKHS.IsRegularEigenvalues μ (max 1 ((D : ℝ) - 1)) ∧
      ENNReal.ofReal ((1 / 32768 : ℝ) * (σ ^ 2 * B * (D : ℝ) / n)) ≤
        ⨆ f_star : {f : MercerSpace (lowerBoundMercerSystem hμ) // ‖f‖ ≤ 1},
          ∫⁻ xy, ENNReal.ofReal (l2ErrorSq lowerBoundTarget (f_hat xy) f_star.1)
            ∂(obsSampleMeasure (lowerBoundSource B) f_star.1 σ n) := by
  have hB_nn : 0 ≤ B := by linarith
  have hD_sub : ((D - 1 : ℕ) : ℝ) ≤ max 1 ((D : ℝ) - 1) := by
    rw [Nat.cast_sub hD_pos, Nat.cast_one]; exact le_max_right _ _
  have hreg : RKHS.IsRegularEigenvalues μ (max 1 ((D : ℝ) - 1)) :=
    RKHS.isRegularEigenvalues_of_finiteRank hμ hD_zero
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hD_sub
  refine ⟨hreg, ?_⟩
  have hrate : σ ^ 2 * B * (D : ℝ) / n ≤ min (μ 0) (minimaxCriticalRate μ σ B n) := by
    refine le_min (hSNR.trans (hμ.le_zero (D - 1))) ?_
    rw [minimaxCriticalRate_def]; refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩; dsimp only
    set d := RKHS.criticalDim μ δ
    rcases le_or_gt D d with hDd | hdD
    · have hd_real : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hDd
      have hmul : σ ^ 2 * B * (D : ℝ) / n ≤ σ ^ 2 * B * (d : ℝ) / n := by gcongr
      linarith [sq_nonneg δ]
    · have hd1 : 1 ≤ d := RKHS.one_le_criticalDim hμ hδ
      have hμ_le := (hμ.antitone (by omega : d - 1 ≤ D - 1)).trans
        (RKHS.eigenvalue_criticalDim_sub_one_le hμ hδ)
      linarith [show 0 ≤ σ ^ 2 * B * (d : ℝ) / n by positivity]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrate (by norm_num))).trans
    (minimax_lower_bound_regular hreg hB hσ hn hf_hat)

/-- Minimax lower bound for polynomially decaying kernels: if `1 / 2 < α`, `0 < c₁`,
`c₁ * (j + 1) ^ (-(2 * α)) ≤ μ j` for all `j`, and `(σ ^ 2 * B / n) ^ (2 * α / (2 * α + 1)) ≤ c₁`,
then the minimax risk under `B`-bounded covariate shift is at least
`(1 / 32768) * min 1 c₁ * (σ ^ 2 * B / n) ^ (2 * α / (2 * α + 1))`. -/
theorem minimax_lower_bound_polyDecay {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {α c₁ : ℝ} (hα : 1 / 2 < α) (hc₁ : 0 < c₁)
    (hμ_lower : ∀ j : ℕ, c₁ * ((j + 1 : ℝ) ^ (-(2 * α))) ≤ μ j)
    {B σ : ℝ} (hB : 1 ≤ B) (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n)
    (hSNR : (σ ^ 2 * B / n) ^ (2 * α / (2 * α + 1)) ≤ c₁)
    {f_hat : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) → MercerSpace (lowerBoundMercerSystem hμ)}
    (hf_hat : Measurable f_hat) :
    ENNReal.ofReal ((1 / 32768 : ℝ) * min 1 c₁ * (σ ^ 2 * B / n) ^ (2 * α / (2 * α + 1))) ≤
      ⨆ f_star : {f : MercerSpace (lowerBoundMercerSystem hμ) // ‖f‖ ≤ 1},
        ∫⁻ xy, ENNReal.ofReal (l2ErrorSq lowerBoundTarget (f_hat xy) f_star.1)
          ∂(obsSampleMeasure (lowerBoundSource B) f_star.1 σ n) := by
  have hB_pos : 0 < B := by linarith
  have h2α_pos : 0 < 2 * α := by linarith
  have hexp_pos : 0 < 2 * α / (2 * α + 1) := div_pos h2α_pos (by linarith)
  set S := σ ^ 2 * B / n
  set R := S ^ (2 * α / (2 * α + 1))
  have hS_nn : 0 ≤ S := by positivity
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hS_nn _
  have hμ0_ge : c₁ ≤ μ 0 := by simpa using hμ_lower 0
  have hmin_c1 : min 1 c₁ ≤ c₁ ^ (1 / (2 * α)) := by
    rcases le_total 1 c₁ with h1c | hc1
    · rw [min_eq_left h1c]
      simpa using Real.rpow_le_rpow zero_le_one h1c (by positivity : 0 ≤ 1 / (2 * α))
    · rw [min_eq_right hc1]
      have hexp_le1 : 1 / (2 * α) ≤ 1 := (div_le_one h2α_pos).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_ge hc₁ hc1 hexp_le1
  have hrate : min 1 c₁ * R ≤ min (μ 0) (minimaxCriticalRate μ σ B n) := by
    refine le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hR_nn).trans
      ((one_mul R).le.trans (hSNR.trans hμ0_ge))) ?_
    rw [minimaxCriticalRate_def]; refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩; dsimp only
    rw [show σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) / n = S * (RKHS.criticalDim μ δ : ℝ) by
      dsimp [S]; ring]
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · have hR0 : R = 0 := by dsimp [R]; rw [← hS0, Real.zero_rpow hexp_pos.ne']
      rw [hR0, mul_zero]; positivity
    · set d := RKHS.criticalDim μ δ
      have hd1 : 1 ≤ d := RKHS.one_le_criticalDim hμ hδ
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      rcases le_or_gt R (δ ^ 2) with hR_le | hR_gt
      · calc min 1 c₁ * R ≤ 1 * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR_nn
          _ ≤ δ ^ 2 + S * (d : ℝ) := by linarith [mul_nonneg hS_nn hd_pos.le]
      · have hd_eig : c₁ * ((d : ℝ) ^ (-(2 * α))) ≤ δ ^ 2 := by
          have h1 := hμ_lower (d - 1)
          have hsub : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd1
          rw [hsub] at h1; exact h1.trans (RKHS.eigenvalue_criticalDim_sub_one_le hμ hδ)
        have hc1_le_mul : c₁ ≤ R * (d : ℝ) ^ (2 * α) := by
          have hm := mul_le_mul_of_nonneg_right (hd_eig.trans hR_gt.le)
            (Real.rpow_nonneg hd_pos.le (2 * α))
          rwa [mul_assoc, ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hm
        have hpow := Real.rpow_le_rpow hc₁.le hc1_le_mul (by positivity : 0 ≤ 1 / (2 * α))
        rw [Real.mul_rpow hR_nn (Real.rpow_nonneg hd_pos.le _),
          ← Real.rpow_mul hS_nn, ← Real.rpow_mul hd_pos.le,
          show (2 * α / (2 * α + 1)) * (1 / (2 * α)) = 1 / (2 * α + 1) by field_simp,
          mul_one_div_cancel h2α_pos.ne', Real.rpow_one] at hpow
        have hSd : c₁ ^ (1 / (2 * α)) * R ≤ S * (d : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hpow hR_nn
          have hrhs : S ^ (1 / (2 * α + 1)) * (d : ℝ) * R = S * (d : ℝ) := by
            calc S ^ (1 / (2 * α + 1)) * (d : ℝ) * R
                = (S ^ (1 / (2 * α + 1)) * S ^ (2 * α / (2 * α + 1))) * (d : ℝ) := by
                  dsimp [R]; ring
              _ = S ^ ((1 + 2 * α) / (2 * α + 1)) * (d : ℝ) := by
                  rw [← Real.rpow_add hS_pos, add_div]
              _ = S * (d : ℝ) := by
                  rw [show (1 + 2 * α) / (2 * α + 1) = 1 by field_simp; ring, Real.rpow_one]
          rwa [hrhs] at hm
        linarith [(mul_le_mul_of_nonneg_right hmin_c1 hR_nn).trans hSd, sq_nonneg δ]
  have hmul_le : (1 / 32768 : ℝ) * min 1 c₁ * R ≤
      (1 / 32768 : ℝ) * min (μ 0) (minimaxCriticalRate μ σ B n) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrate (by norm_num)
  exact (ENNReal.ofReal_le_ofReal hmul_le).trans (minimax_lower_bound hμ hB hσ hn hf_hat)

end

end Papers.arxiv_2205_02986
