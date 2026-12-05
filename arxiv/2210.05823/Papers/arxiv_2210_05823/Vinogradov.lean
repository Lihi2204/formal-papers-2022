module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Papers.arxiv_2210_05823.AnalyticLp
public import Papers.arxiv_2210_05823.PeakedBlaschke
public import Papers.arxiv_2210_05823.SchurNeumann

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Vinogradov's Universal Interpolation Theorems for $\ell^p_A$

Vinogradov's characterization of universal interpolation sequences for $\ell^p_A$ ($1 < p < \infty$)
in Stolz domains and sufficient radial-monotonicity / tail-sum criteria in Section 3 of Raymond
Cheng and Christopher Felder,
*On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.summable_and_tsum_tail_le_iff_sum_range_le`: equivalence between the
  `Summable`-guarded tail-sum bound $\sum_{k=0}^\infty (1 - \|z_{n+k}\|) \le A (1 - \|z_n\|)$ and
  uniform partial-sum bounds on $B(0, 1)$.
* `Papers.arxiv_2210_05823.vinogradov_monotone_sum_range_universalInterp`,
  `Papers.arxiv_2210_05823.vinogradov_monotone_tail_universalInterp`: Vinogradov's
  monotone-modulus tail-sum theorem.
* `Papers.arxiv_2210_05823.vinogradov_stolz_universalInterp_iff`: Vinogradov's Stolz-domain
  characterization of universal interpolation sequences for $\ell^p_A$.
* `Papers.arxiv_2210_05823.dyadicRadialSeq`,
  `Papers.arxiv_2210_05823.isUniversalInterpSeq_dyadicRadial`: concrete non-vacuity witness
  showing $z_k = 1 - 2^{-(k+1)}$ is universally interpolating for every $\ell^p_A$
  ($1 < p < \infty$).

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{bnd-cond}`,
  lines 507--510): `vinogradov_stolz_universalInterp_iff`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{bnd-cond}`,
  lines 512--523): `summable_and_tsum_tail_le_iff_sum_range_le`,
  `vinogradov_monotone_sum_range_universalInterp`, `vinogradov_monotone_tail_universalInterp`,
  `dyadicRadialSeq`, `isUniversalInterpSeq_dyadicRadial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

private noncomputable abbrev seqLp (p : ℝ) := lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)

/-! ### Section 1: Tail-Sum Equivalence and Theorem 3.12 -/

section MonotoneTailTheorem

/-- On $B(0, 1)$, the `Summable`-guarded tail-sum condition
$\sum_{k=0}^\infty (1 - \|z_{n+k}\|) \le A (1 - \|z_n\|)$ is equivalent to uniform bounds on all
finite partial sums $\sum_{k < N} (1 - \|z_{n+k}\|) \le A (1 - \|z_n\|)$. -/
theorem summable_and_tsum_tail_le_iff_sum_range_le
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {A : ℝ} :
    (Summable (fun k : ℕ ↦ 1 - ‖z k‖) ∧
        ∀ n : ℕ, (∑' k : ℕ, (1 - ‖z (n + k)‖)) ≤ A * (1 - ‖z n‖)) ↔
      (∀ n N : ℕ, (∑ k ∈ Finset.range N, (1 - ‖z (n + k)‖)) ≤ A * (1 - ‖z n‖)) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 - ‖z k‖ := fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz k)).le
  constructor
  · rintro ⟨hsum, htail⟩ n N
    have hshift : Summable (fun k : ℕ ↦ 1 - ‖z (n + k)‖) :=
      hsum.comp_injective (add_right_injective n)
    exact (hshift.sum_le_tsum (Finset.range N) fun k _ ↦ hnn (n + k)).trans (htail n)
  · intro hpart
    have hsum : Summable (fun k : ℕ ↦ 1 - ‖z k‖) :=
      summable_of_sum_range_le hnn (by simpa using hpart 0)
    refine ⟨hsum, fun n ↦ ?_⟩
    have hshift : Summable (fun k : ℕ ↦ 1 - ‖z (n + k)‖) :=
      hsum.comp_injective (add_right_injective n)
    exact le_of_tendsto' hshift.hasSum.tendsto_sum_nat (hpart n)

private lemma hasDyadicBandBound_of_monotone_sum_range
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (_hmono : ∀ k : ℕ, ‖z k‖ ≤ ‖z (k + 1)‖)
    {A : ℝ} (hpart : ∀ n N : ℕ, (∑ k ∈ Finset.range N, (1 - ‖z (n + k)‖)) ≤ A * (1 - ‖z n‖)) :
    1 ≤ A ∧ HasDyadicBandBound (fun k ↦ 1 - ‖z k‖) (2 * A) := by
  let d : ℕ → ℝ := fun k ↦ 1 - ‖z k‖
  have hd0 : 0 < d 0 := sub_pos.mpr (mem_ball_zero_iff.mp (hz 0))
  have hA1 : 1 ≤ A := by
    have h := hpart 0 1; simp only [Finset.range_one, Finset.sum_singleton, add_zero] at h
    exact le_of_mul_le_mul_right (by simpa [d] using h) hd0
  refine ⟨hA1, hasDyadicBandBound_iff.mpr fun t ht F hF ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  let n₀ : ℕ := F.min' hne
  let N : ℕ := F.sup id - n₀ + 1
  have hsub : F ⊆ (Finset.range N).image (fun k ↦ n₀ + k) := fun j hj ↦ by
    have hge : n₀ ≤ j := Finset.min'_le F j hj
    have hle : j ≤ F.sup id := Finset.le_sup (f := id) hj
    refine Finset.mem_image.mpr ⟨j - n₀, Finset.mem_range.mpr ?_, Nat.add_sub_of_le hge⟩
    dsimp [N]; omega
  have hdn₀ : d n₀ ≤ t := (hF n₀ (Finset.min'_mem F hne)).2
  have hchain : (F.card : ℝ) * (t / 2) ≤ (2 * A) * (t / 2) := by
    calc (F.card : ℝ) * (t / 2)
        = ∑ _ ∈ F, (t / 2) := by simp
      _ ≤ ∑ j ∈ F, d j := Finset.sum_le_sum fun j hj ↦ (hF j hj).1.le
      _ ≤ ∑ j ∈ (Finset.range N).image (fun k ↦ n₀ + k), d j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            sub_nonneg.mpr (mem_ball_zero_iff.mp (hz j)).le
      _ = ∑ k ∈ Finset.range N, d (n₀ + k) :=
          Finset.sum_image fun a _ b _ hab ↦ add_left_cancel hab
      _ ≤ A * d n₀ := hpart n₀ N
      _ ≤ A * t := mul_le_mul_of_nonneg_left hdn₀ (by linarith)
      _ = (2 * A) * (t / 2) := by ring
  exact le_of_mul_le_mul_right hchain (half_pos ht)

/-- **Vinogradov's Monotone-Modulus Theorem** (`\label{mainvino2}`, partial-sum form): if
$z : \mathbb{N} \to B(0, 1)$ has nondecreasing moduli $\|z_k\| \le \|z_{k+1}\|$, uniform
tail-partial-sum bounds $\sum_{k < N} (1 - \|z_{n+k}\|) \le A (1 - \|z_n\|)$, and uniform
pseudohyperbolic separation $\rho_2(z_j, z_k) \ge \gamma > 0$ ($j \ne k$), then $z$ is a universal
interpolation sequence for $\ell^p_A$ ($1 < p < \infty$, $1 / p + 1 / q = 1$). -/
theorem vinogradov_monotone_sum_range_universalInterp {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmono : ∀ k : ℕ, ‖z k‖ ≤ ‖z (k + 1)‖)
    {A : ℝ} (hpart : ∀ n N : ℕ, (∑ k ∈ Finset.range N, (1 - ‖z (n + k)‖)) ≤ A * (1 - ‖z n‖))
    {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    LpAnalytic.IsUniversalInterpSeq p q z := by
  obtain ⟨hA1, hband⟩ := hasDyadicBandBound_of_monotone_sum_range hz hmono hpart
  exact isUniversalInterpSeq_of_dyadicBandBound_and_sep hpq hz (by linarith) hγ hband hsep

/-- **Vinogradov's Monotone-Modulus Theorem** (`\label{mainvino2}`, `Summable`-guarded tail-sum
form): if $z : \mathbb{N} \to B(0, 1)$ has nondecreasing moduli $\|z_k\| \le \|z_{k+1}\|$,
$\sum_{k=0}^\infty (1 - \|z_k\|) < \infty$ with
$\sum_{k=0}^\infty (1 - \|z_{n+k}\|) \le A (1 - \|z_n\|)$, and uniform pseudohyperbolic
separation $\rho_2(z_j, z_k) \ge \gamma > 0$ ($j \ne k$), then $z$ is a universal interpolation
sequence for $\ell^p_A$ ($1 < p < \infty$, $1 / p + 1 / q = 1$). -/
theorem vinogradov_monotone_tail_universalInterp {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmono : ∀ k : ℕ, ‖z k‖ ≤ ‖z (k + 1)‖)
    (hsum : Summable (fun k : ℕ ↦ 1 - ‖z k‖))
    {A : ℝ} (htail : ∀ n : ℕ, (∑' k : ℕ, (1 - ‖z (n + k)‖)) ≤ A * (1 - ‖z n‖))
    {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    LpAnalytic.IsUniversalInterpSeq p q z := by
  have hpart := (summable_and_tsum_tail_le_iff_sum_range_le hz).mp ⟨hsum, htail⟩
  exact vinogradov_monotone_sum_range_universalInterp hpq hz hmono hpart hγ hsep

end MonotoneTailTheorem

/-! ### Section 2: Stolz-Domain Packing and Theorem 3.11 -/

section StolzTheorem

private lemma hasDyadicBandBound_of_stolz_and_sep
    {ω : ℂ} {M : ℝ} {z : ℕ → ℂ} (hz_stolz : ∀ k : ℕ, z k ∈ Complex.stolzRegion ω M)
    {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    0 < M ∧ HasDyadicBandBound (fun k ↦ 1 - ‖z k‖) ((4 * M / γ + 1) ^ 2) := by
  have hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1 := fun k ↦ (Complex.mem_stolzRegion_iff.mp (hz_stolz k)).1
  have hstolz_dist : ∀ k : ℕ, ‖ω - z k‖ < M * (1 - ‖z k‖) :=
    fun k ↦ (Complex.mem_stolzRegion_iff.mp (hz_stolz k)).2
  have hM : 0 < M := by
    have hd0 : 0 < 1 - ‖z 0‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz 0))
    have h0 : 0 < M * (1 - ‖z 0‖) := (norm_nonneg _).trans_lt (hstolz_dist 0)
    exact pos_of_mul_pos_left h0 hd0.le
  refine ⟨hM, hasDyadicBandBound_iff.mpr fun t ht F hF ↦ ?_⟩
  let r : ℝ := γ * t / 4
  have hr : 0 < r := by positivity
  let R : ℝ := (M + γ / 4) * t
  have hR : 0 < R := by positivity
  have hdisj : (F : Set ℕ).PairwiseDisjoint fun j ↦ ball (z j) r := fun j hj k hk hjk ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro w hwj hwk
    rw [mem_ball] at hwj hwk
    have htri : dist (z j) (z k) ≤ dist w (z j) + dist w (z k) := dist_triangle_left _ _ _
    have hdk : t / 2 < 1 - ‖z k‖ := (hF k hk).1
    have hden_ge : 1 - ‖z k‖ ≤ ‖1 - starRingEnd ℂ (z k) * z j‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z k) * z j)
      rw [norm_one, norm_mul, norm_conj] at htri
      have hzj_le : ‖z j‖ ≤ 1 := (mem_ball_zero_iff.mp (hz j)).le
      nlinarith [norm_nonneg (z k)]
    have hden_pos : 0 < ‖1 - starRingEnd ℂ (z k) * z j‖ :=
      (sub_pos.mpr (mem_ball_zero_iff.mp (hz k))).trans_le hden_ge
    have hdist : γ * (t / 2) ≤ dist (z j) (z k) := by
      calc γ * (t / 2) ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) * (1 - ‖z k‖) :=
            mul_le_mul (hsep j k hjk) hdk.le (half_pos ht).le
              (TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k))
        _ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) * ‖1 - starRingEnd ℂ (z k) * z j‖ :=
            mul_le_mul_of_nonneg_left hden_ge
              (TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k))
        _ = ‖z j - z k‖ := by
            rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_mul_cancel₀ _ hden_pos.ne']
        _ = dist (z j) (z k) := (dist_eq_norm _ _).symm
    dsimp [r] at hwj hwk; linarith
  have hsub : (⋃ j ∈ F, ball (z j) r) ⊆ ball ω R := by
    refine iUnion₂_subset fun j hj w hw ↦ ?_
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have h1 : ‖w - ω‖ ≤ ‖w - z j‖ + ‖ω - z j‖ := by
      have : w - ω = (w - z j) + (z j - ω) := by ring
      rw [this]
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (z j) ω])
    have h2 : ‖ω - z j‖ < M * t :=
      (hstolz_dist j).trans_le (mul_le_mul_of_nonneg_left (hF j hj).2 hM.le)
    dsimp [r, R] at hw ⊢; linarith
  have hvol_le : ∑ j ∈ F, volume (ball (z j) r) ≤ volume (ball ω R) := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact measure_mono hsub
  simp only [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hreal : (F.card : ℝ) * (r ^ 2 * Real.pi) ≤ R ^ 2 * Real.pi := by
    have htop : ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
      Nat.cast_nonneg, hr.le, hR.le] using ENNReal.toReal_mono htop hvol_le
  have hsq_le : (F.card : ℝ) * r ^ 2 ≤ R ^ 2 := by
    rw [← mul_assoc] at hreal
    exact le_of_mul_le_mul_right hreal Real.pi_pos
  have hquot : R / r = 4 * M / γ + 1 := by
    dsimp [R, r]; field_simp [hγ.ne', ht.ne']
  rw [← hquot, div_pow, le_div_iff₀ (sq_pos_of_pos hr)]
  exact hsq_le

private lemma exists_uniform_unit_interpolant {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hinterp : LpAnalytic.IsUniversalInterpSeq p q z) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∃ f : LpAnalytic p, ‖f‖ ≤ B ∧
      f (z j) * (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = 1 ∧
      ∀ k : ℕ, k ≠ j → f (z k) = 0 := by
  classical
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨hz, _, hsurj⟩ := (LpAnalytic.isUniversalInterpSeq_iff).mp hinterp
  let wt : ℕ → ℂ := fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
  have hwt_ne : ∀ k : ℕ, wt k ≠ 0 := fun k ↦ by
    have hd : 0 < 1 - ‖z k‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz k))
    have h1 : 0 < 1 - ‖z k‖ ^ q :=
      hd.trans_le (one_sub_rpow_bounds (norm_nonneg (z k)) (mem_ball_zero_iff.mp (hz k)) hq).1
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1 _).ne'
  let K : Submodule ℂ (LpAnalytic p) :=
    { carrier := {f : LpAnalytic p | ∀ k : ℕ, f (z k) = 0}
      add_mem' := fun hf hg k ↦ by simp [hf k, hg k]
      zero_mem' := fun _ ↦ by simp
      smul_mem' := fun c _ hf k ↦ by simp [hf k] }
  have hK_closed : IsClosed (K : Set (LpAnalytic p)) := by
    have heq : (K : Set (LpAnalytic p)) =
        ⋂ k : ℕ, (LpAnalytic.evalCLM p (z k) (hz k)) ⁻¹' {0} := by
      ext f; simp [K, LpAnalytic.evalCLM_apply]
    rw [heq]
    exact isClosed_iInter fun k ↦
      isClosed_singleton.preimage (LpAnalytic.evalCLM p (z k) (hz k)).continuous
  let _ : IsClosed (K : Set (LpAnalytic p)) := hK_closed
  have huniq : ∀ {f g : LpAnalytic p},
      (∀ k : ℕ, f (z k) * wt k = g (z k) * wt k) →
      Submodule.Quotient.mk (p := K) f = Submodule.Quotient.mk (p := K) g := fun hfg ↦ by
    rw [Submodule.Quotient.eq]; intro k
    simp only [LpAnalytic.sub_apply, sub_eq_zero]
    exact mul_right_cancel₀ (hwt_ne k) (hfg k)
  let Ψ : seqLp p →ₗ[ℂ] (LpAnalytic p ⧸ K) :=
    { toFun := fun w ↦ Submodule.Quotient.mk (Classical.choose (hsurj w))
      map_add' := fun u v ↦ by
        refine huniq fun k ↦ ?_
        have hu := Classical.choose_spec (hsurj u) k
        have hv := Classical.choose_spec (hsurj v) k
        have huv := Classical.choose_spec (hsurj (u + v)) k
        dsimp only [wt]
        rw [LpAnalytic.add_apply, add_mul, hu, hv, huv, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        refine huniq fun k ↦ ?_
        have hu := Classical.choose_spec (hsurj u) k
        have hcu := Classical.choose_spec (hsurj (c • u)) k
        have hcu_val : ((c • u : seqLp p) k : ℂ) = c * (u k : ℂ) := by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        dsimp only [wt]
        rw [RingHom.id_apply, LpAnalytic.smul_apply, mul_assoc, hu, hcu, hcu_val] }
  have hΨ_spec : ∀ (w : seqLp p) (f : LpAnalytic p),
      Submodule.Quotient.mk (p := K) f = Ψ w → ∀ k : ℕ, f (z k) * wt k = w k := fun w f hf k ↦ by
    have hmem : f - Classical.choose (hsurj w) ∈ K := (Submodule.Quotient.eq K).mp hf
    have h0 := hmem k; simp only [LpAnalytic.sub_apply, sub_eq_zero] at h0
    rw [h0]; exact Classical.choose_spec (hsurj w) k
  have hΨ_cont : Continuous Ψ := by
    refine Ψ.continuous_of_seq_closed_graph fun u w q₀ hu hΨu ↦ ?_
    obtain ⟨f₀, rfl⟩ := Submodule.Quotient.mk_surjective K q₀
    have hex_fn : ∀ n : ℕ, ∃ f : LpAnalytic p,
        Submodule.Quotient.mk (p := K) f = Ψ (u n) ∧
        ‖f - f₀‖ < ‖Ψ (u n) - Submodule.Quotient.mk (p := K) f₀‖ + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      obtain ⟨g, hg_mk, hg_norm⟩ :=
        Submodule.Quotient.norm_mk_lt (Ψ (u n) - Submodule.Quotient.mk (p := K) f₀)
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      refine ⟨f₀ + g, ?_, ?_⟩
      · rw [Submodule.Quotient.mk_add, hg_mk]; abel
      · simpa using hg_norm
    choose fn hfn_mk hfn_norm using hex_fn
    have hfn_tendsto : Tendsto fn atTop (𝓝 f₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hrhs : Tendsto (fun n : ℕ ↦
          ‖Ψ (u n) - Submodule.Quotient.mk (p := K) f₀‖ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 + 0)) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hΨu).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1))
      rw [add_zero] at hrhs
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hfn_norm n).le) hrhs
    have hfw : ∀ k : ℕ, f₀ (z k) * wt k = w k := fun k ↦ by
      have h1 : Tendsto (fun n : ℕ ↦ fn n (z k) * wt k) atTop (𝓝 (f₀ (z k) * wt k)) := by
        simpa only [Function.comp_def, LpAnalytic.evalCLM_apply] using
          (((LpAnalytic.evalCLM p (z k) (hz k)).continuous.tendsto f₀).comp hfn_tendsto).mul_const
            (wt k)
      have h2 : Tendsto (fun n : ℕ ↦ u n k) atTop (𝓝 (w k)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.mp hu)
        simpa [Pi.sub_apply] using
          lp.norm_apply_le_norm (ENNReal.ofReal_pos.mpr hp0).ne' (u n - w) k
      have heq : (fun n : ℕ ↦ fn n (z k) * wt k) = (fun n : ℕ ↦ u n k) :=
        funext fun n ↦ hΨ_spec (u n) (fn n) (hfn_mk n) k
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    exact huniq fun k ↦ (hfw k).trans (Classical.choose_spec (hsurj w) k).symm
  let Ψ_clm : seqLp p →L[ℂ] (LpAnalytic p ⧸ K) := ⟨Ψ, hΨ_cont⟩
  refine ⟨‖Ψ_clm‖ + 1, by positivity, fun j ↦ ?_⟩
  let ej : seqLp p := lp.single (ENNReal.ofReal p) j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej, lp.norm_single (ENNReal.ofReal_pos.mpr hp0)]
  obtain ⟨fj, hfj_mk, hfj_norm⟩ := Submodule.Quotient.norm_mk_lt (Ψ ej) zero_lt_one
  have hfj_le : ‖fj‖ ≤ ‖Ψ_clm‖ + 1 := by
    have h1 : ‖Ψ_clm ej‖ ≤ ‖Ψ_clm‖ := by
      simpa [hej_norm] using Ψ_clm.le_opNorm ej
    change ‖Ψ ej‖ ≤ ‖Ψ_clm‖ at h1
    linarith
  refine ⟨fj, hfj_le, ?_, fun k hkj ↦ ?_⟩
  · simpa [ej, lp.single_apply, wt] using hΨ_spec ej fj hfj_mk j
  · have h0 : fj (z k) * wt k = 0 := by
      simpa [ej, lp.single_apply, hkj] using hΨ_spec ej fj hfj_mk k
    exact mul_eq_zero.mp h0 |>.resolve_right (hwt_ne k)

private lemma uniform_pseudoHyperbolic_lower_bound_of_universalInterp
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hinterp : LpAnalytic.IsUniversalInterpSeq p q z) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  let _ : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨hz, _, _⟩ := (LpAnalytic.isUniversalInterpSeq_iff).mp hinterp
  obtain ⟨B, hB, hunit⟩ := exists_uniform_unit_interpolant hpq hinterp
  let d : ℕ → ℝ := fun k ↦ 1 - ‖z k‖
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sub_pos.mpr (mem_ball_zero_iff.mp (hz k))
  set C_sep : ℝ := (3 / 32 : ℝ) * (4 * (5 * q / 3)) ^ (-(1 / q)) / B
  have hC_sep : 0 < C_sep := by positivity
  refine ⟨min (1 / 4) C_sep, lt_min (by norm_num) hC_sep, fun j k hjk ↦ ?_⟩
  by_cases hlt : TauCeti.pseudoHyperbolicExpr (z j) (z k) < 1 / 4
  · refine le_trans (min_le_right _ _) ?_
    obtain ⟨fj, hfj_norm, hfj_diag, hfj_zero⟩ := hunit j
    have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hz j)).le (mem_ball_zero_iff.mp (hz k))
    have hden_upper : ‖1 - starRingEnd ℂ (z k) * z j‖ ≤ 2 * d k + ‖z j - z k‖ := by
      have hid : 1 - starRingEnd ℂ (z k) * z j =
          ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ (z k) * (z k - z j) := by
        have hzk : starRingEnd ℂ (z k) * z k = (‖z k‖ : ℂ) ^ 2 := by
          simpa using Complex.conj_mul' (z k)
        push_cast; rw [← hzk]; ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (mem_ball_zero_iff.mp (hz k))).le, norm_mul, norm_conj, norm_sub_rev]
      have h1 : 1 - ‖z k‖ ^ 2 ≤ 2 * d k := by
        have := mem_ball_zero_iff.mp (hz k); dsimp [d]; nlinarith [norm_nonneg (z k)]
      have h2 : ‖z k‖ * ‖z j - z k‖ ≤ 1 * ‖z j - z k‖ :=
        mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp (hz k)).le (norm_nonneg _)
      linarith
    have hdiff_lt : ‖z j - z k‖ < (2 / 3) * d k := by
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_lt_iff₀ hden_pos] at hlt
      linarith
    have hdj_lt : d j < (5 / 3) * d k := by
      have htri : ‖z k‖ - ‖z j‖ ≤ ‖z j - z k‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (z k) (z j)
      dsimp [d]; linarith
    let rk : ℝ := (3 / 4) * d k
    have hrk : 0 < rk := by dsimp [rk]; linarith [hd_pos k]
    have hsub_ball : closedBall (z k) rk ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have : ‖w‖ ≤ ‖z k‖ + ‖w - z k‖ := by
        simpa using norm_add_le (z k) (w - z k)
      dsimp [d, rk] at hw ⊢; linarith [hd_pos k]
    have hbound_disk : ∀ w ∈ closedBall (z k) rk,
        ‖fj w‖ ≤ B * (d k / 4) ^ (-(1 / q)) := fun w hw ↦ by
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hsub_ball hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hdw : d k / 4 ≤ 1 - ‖w‖ := by
        have : ‖w‖ ≤ ‖z k‖ + ‖w - z k‖ := by
          simpa using norm_add_le (z k) (w - z k)
        dsimp [d, rk] at hw ⊢; linarith
      have h1wq_pos : 0 < 1 - ‖w‖ ^ q :=
        (by linarith [hd_pos k] : 0 < d k / 4).trans_le
          (hdw.trans (one_sub_rpow_bounds (norm_nonneg w) (mem_ball_zero_iff.mp hw_ball) hq).1)
      have hev := (LpAnalytic.evalCLM p w hw_ball).le_opNorm fj
      rw [LpAnalytic.evalCLM_apply, LpAnalytic.norm_evalCLM hpq w hw_ball, one_div_mul_eq_div,
        le_div_iff₀ (Real.rpow_pos_of_pos h1wq_pos _)] at hev
      have hrpow_le : (1 - ‖w‖ ^ q) ^ (-(1 / q)) ≤ (d k / 4) ^ (-(1 / q)) := by
        rw [Real.rpow_neg h1wq_pos.le, Real.rpow_neg (by linarith [hd_pos k])]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hd_pos k]) _)
          (Real.rpow_le_rpow (by linarith [hd_pos k])
            (hdw.trans (one_sub_rpow_bounds (norm_nonneg w) (mem_ball_zero_iff.mp hw_ball) hq).1)
            (by positivity))
      calc ‖fj w‖ = ‖fj w‖ * ((1 - ‖w‖ ^ q) ^ (1 / q) * (1 - ‖w‖ ^ q) ^ (-(1 / q))) := by
            rw [← Real.rpow_add h1wq_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (‖fj w‖ * (1 - ‖w‖ ^ q) ^ (1 / q)) * (1 - ‖w‖ ^ q) ^ (-(1 / q)) := by ring
        _ ≤ ‖fj‖ * (d k / 4) ^ (-(1 / q)) :=
            mul_le_mul hev hrpow_le (Real.rpow_nonneg h1wq_pos.le _) (norm_nonneg _)
        _ ≤ B * (d k / 4) ^ (-(1 / q)) :=
            mul_le_mul_of_nonneg_right hfj_norm (Real.rpow_nonneg (by linarith [hd_pos k]) _)
    have hds_diff : DifferentiableOn ℂ (dslope fj (z k)) (ball (0 : ℂ) 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds (hz k))).mpr fj.differentiableOn
    have hds_front : ∀ w ∈ frontier (ball (z k) rk),
        ‖dslope fj (z k) w‖ ≤ (B * (d k / 4) ^ (-(1 / q))) / rk := fun w hw ↦ by
      rw [frontier_ball (z k) hrk.ne', mem_sphere, dist_eq_norm] at hw
      have hw_ne : w ≠ z k := fun heq ↦ hrk.ne' (by simpa [heq] using hw.symm)
      rw [dslope_of_ne fj hw_ne, slope_def_field, hfj_zero k hjk.symm, sub_zero, norm_div, hw]
      exact div_le_div_of_nonneg_right
        (hbound_disk w (by rw [mem_closedBall, dist_eq_norm, hw])) hrk.le
    have hzj_in : z j ∈ ball (z k) rk := by
      rw [mem_ball, dist_eq_norm]; dsimp [rk]; linarith [hd_pos k]
    have hds_zj : ‖dslope fj (z k) (z j)‖ ≤ (B * (d k / 4) ^ (-(1 / q))) / rk :=
      norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ((hds_diff.mono (closure_ball_subset_closedBall.trans hsub_ball)).diffContOnCl)
        hds_front (subset_closure hzj_in)
    have hfzj_upper : ‖fj (z j)‖ ≤
        ((32 / 9 : ℝ) * B * (d k / 4) ^ (-(1 / q))) * TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
      have hid := sub_smul_dslope fj (z k) (z j)
      rw [hfj_zero k hjk.symm, sub_zero, smul_eq_mul] at hid
      have h1 : ‖fj (z j)‖ ≤ ‖z j - z k‖ * ((B * (d k / 4) ^ (-(1 / q))) / rk) := by
        rw [← hid, norm_mul]
        exact mul_le_mul_of_nonneg_left hds_zj (norm_nonneg _)
      have h2 : ‖z j - z k‖ ≤ ((8 / 3 : ℝ) * d k) * TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
        calc ‖z j - z k‖
            = ‖1 - starRingEnd ℂ (z k) * z j‖ *
                (‖z j - z k‖ / ‖1 - starRingEnd ℂ (z k) * z j‖) :=
              (mul_div_cancel₀ _ hden_pos.ne').symm
          _ ≤ ((8 / 3 : ℝ) * d k) * (‖z j - z k‖ / ‖1 - starRingEnd ℂ (z k) * z j‖) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) hden_pos.le)
      calc ‖fj (z j)‖ ≤ ‖z j - z k‖ * ((B * (d k / 4) ^ (-(1 / q))) / rk) := h1
        _ ≤ (((8 / 3 : ℝ) * d k) * TauCeti.pseudoHyperbolicExpr (z j) (z k)) *
              ((B * (d k / 4) ^ (-(1 / q))) / rk) :=
            mul_le_mul_of_nonneg_right h2
              (div_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (by linarith [hd_pos k]) _)) hrk.le)
        _ = ((32 / 9 : ℝ) * B * (d k / 4) ^ (-(1 / q))) *
              TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
            dsimp [rk]; field_simp [(hd_pos k).ne']; ring
    have h1zjq_pos : 0 < 1 - ‖z j‖ ^ q := (hd_pos j).trans_le
      (one_sub_rpow_bounds (norm_nonneg (z j)) (mem_ball_zero_iff.mp (hz j)) hq).1
    have hfzj_lower : ((5 * q / 3) * d k) ^ (-(1 / q)) ≤ ‖fj (z j)‖ := by
      have hnorm1 : ‖fj (z j)‖ * (1 - ‖z j‖ ^ q) ^ (1 / q) = 1 := by
        have := congrArg norm hfj_diag
        rwa [norm_mul, norm_one, Complex.norm_of_nonneg (Real.rpow_nonneg h1zjq_pos.le _)] at this
      have h1zjq_le : 1 - ‖z j‖ ^ q ≤ (5 * q / 3) * d k := by
        have h1 := (one_sub_rpow_bounds (norm_nonneg (z j)) (mem_ball_zero_iff.mp (hz j)) hq).2
        nlinarith [hd_pos k]
      calc ((5 * q / 3) * d k) ^ (-(1 / q))
          ≤ (1 - ‖z j‖ ^ q) ^ (-(1 / q)) := by
            rw [Real.rpow_neg (mul_nonneg (by positivity) (hd_pos k).le),
              Real.rpow_neg h1zjq_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos h1zjq_pos _)
              (Real.rpow_le_rpow h1zjq_pos.le h1zjq_le (by positivity))
        _ = ‖fj (z j)‖ := by
            rw [Real.rpow_neg h1zjq_pos.le]
            exact inv_eq_of_mul_eq_one_right (by linarith)
    have hcomb := hfzj_lower.trans hfzj_upper
    have hrpow_id : ((5 * q / 3) * d k) ^ (-(1 / q)) =
        (4 * (5 * q / 3)) ^ (-(1 / q)) * (d k / 4) ^ (-(1 / q)) := by
      have h4 : (5 * q / 3) * d k = (4 * (5 * q / 3)) * (d k / 4) := by ring
      rw [h4, Real.mul_rpow (by positivity) (by linarith [hd_pos k])]
    rw [hrpow_id] at hcomb
    have hcancel : (4 * (5 * q / 3)) ^ (-(1 / q)) ≤
        ((32 / 9 : ℝ) * B) * TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
      le_of_mul_le_mul_right (hcomb.trans_eq (by ring))
        (Real.rpow_pos_of_pos (by linarith [hd_pos k]) (-(1 / q)))
    have hmul : ((32 / 9 : ℝ) * B) * TauCeti.pseudoHyperbolicExpr (z j) (z k) =
        (32 / 9 : ℝ) * (TauCeti.pseudoHyperbolicExpr (z j) (z k) * B) := by ring
    rw [hmul] at hcancel
    have hpow_pos : 0 < (4 * (5 * q / 3)) ^ (-(1 / q)) := by positivity
    dsimp [C_sep]
    rw [div_le_iff₀ hB]
    linarith
  · exact le_trans (min_le_left _ _) (not_lt.mp hlt)

/-- **Vinogradov's Stolz-Domain Theorem**: a sequence $z : \mathbb{N} \to
S(\omega, M)$ in a Stolz angle ($1 < p < \infty$, $1 / p + 1 / q = 1$) is a universal
interpolation sequence for $\ell^p_A$ if and only if it is uniformly separated. -/
theorem vinogradov_stolz_universalInterp_iff {p q : ℝ} (hpq : p.HolderConjugate q)
    {ω : ℂ} {M : ℝ} {z : ℕ → ℂ} (hz_stolz : ∀ k : ℕ, z k ∈ Complex.stolzRegion ω M) :
    LpAnalytic.IsUniversalInterpSeq p q z ↔ Complex.IsUniformlySeparatedSeq z := by
  have hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1 := fun k ↦ (Complex.mem_stolzRegion_iff.mp (hz_stolz k)).1
  constructor
  · intro hinterp
    obtain ⟨γ, hγ, hsep⟩ := uniform_pseudoHyperbolic_lower_bound_of_universalInterp hpq hinterp
    obtain ⟨hM, hband⟩ := hasDyadicBandBound_of_stolz_and_sep hz_stolz hγ hsep
    exact (prod_pseudoHyperbolic_ge_and_isUniformlySeparated_of_dyadicBandBound
      hz (by positivity) hγ hband hsep).2
  · intro hsep_seq
    obtain ⟨_, δ, hδ, hprod⟩ := Complex.isUniformlySeparatedSeq_iff.mp hsep_seq
    have hsep : ∀ j k : ℕ, j ≠ k → δ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
      fun j k hjk ↦ by
        obtain ⟨hmult, hle⟩ := hprod k
        refine hle.trans ?_
        have hle_ev : ∀ᶠ s : Finset {i : ℕ // i ≠ k} in Filter.atTop,
            (∏ i ∈ s, TauCeti.pseudoHyperbolicExpr (z i.1) (z k)) ≤
              TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
          filter_upwards [Filter.eventually_ge_atTop ({⟨j, hjk⟩} : Finset {i : ℕ // i ≠ k})]
            with s hs
          have hmem : (⟨j, hjk⟩ : {i : ℕ // i ≠ k}) ∈ s := hs (Finset.mem_singleton_self _)
          rw [← Finset.mul_prod_erase s _ hmem]
          exact mul_le_of_le_one_right (TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k))
            ((Finset.prod_le_prod₀
              (fun i _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg (z i.1) (z k))
              fun i _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
                (mem_ball_zero_iff.mp (hz i.1)) (mem_ball_zero_iff.mp (hz k))).le).trans_eq
              Finset.prod_const_one)
        exact le_of_tendsto hmult.hasProd hle_ev
    obtain ⟨hM, hband⟩ := hasDyadicBandBound_of_stolz_and_sep hz_stolz hδ hsep
    exact isUniversalInterpSeq_of_dyadicBandBound_and_sep hpq hz (by positivity) hδ hband hsep

end StolzTheorem

/-! ### Section 3: Non-Vacuity Witness (`z_k = 1 - 2^{-(k+1)}`) -/

section NonVacuityWitness

/-- Explicit dyadic radial sequence $z_k = 1 - 2^{-(k+1)} \in B(0, 1)$. -/
noncomputable def dyadicRadialSeq (k : ℕ) : ℂ :=
  ((1 - (2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ)

theorem dyadicRadialSeq_def (k : ℕ) :
    dyadicRadialSeq k = ((1 - (2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) := by rfl

theorem dyadicRadialSeq_mem_ball (k : ℕ) : dyadicRadialSeq k ∈ ball (0 : ℂ) 1 := by
  have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [dyadicRadialSeq_def, mem_ball_zero_iff, Complex.norm_of_nonneg (by linarith)]
  linarith

/-- Non-vacuity witness for Vinogradov's theorems: $z_k = 1 - 2^{-(k+1)}$ is a universal
interpolation sequence for every $\ell^p_A$ ($1 < p < \infty$). -/
theorem isUniversalInterpSeq_dyadicRadial {p q : ℝ} (hpq : p.HolderConjugate q) :
    LpAnalytic.IsUniversalInterpSeq p q dyadicRadialSeq := by
  have hnorm : ∀ k : ℕ, ‖dyadicRadialSeq k‖ = 1 - (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    have hpow_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [dyadicRadialSeq_def, Complex.norm_of_nonneg (by linarith)]
  have hd : ∀ k : ℕ, 1 - ‖dyadicRadialSeq k‖ = (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    rw [hnorm k]; ring
  refine vinogradov_monotone_sum_range_universalInterp hpq dyadicRadialSeq_mem_ball
    (fun k ↦ ?_) (A := 2) (fun n N ↦ ?_) (γ := 1 / 3) (by norm_num) (fun j k hjk ↦ ?_)
  · rw [hnorm k, hnorm (k + 1)]
    have : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    linarith
  · simp_rw [hd]
    have hfactor : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (n + k + 1) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ k :=
      fun k ↦ by rw [← pow_add]; ring_nf
    simp_rw [hfactor, ← Finset.mul_sum]
    calc (2 : ℝ)⁻¹ ^ (n + 1) * ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k
        ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have h0 : 0 ≤ (2 : ℝ)⁻¹ ^ N := by positivity
          have hqeq : ((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ N) := by ring
          linarith
      _ = 2 * (2 : ℝ)⁻¹ ^ (n + 1) := by ring
  · wlog hlt : j < k generalizing j k
    · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
      calc (1 / 3 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr (dyadicRadialSeq k) (dyadicRadialSeq j) :=
            this k j hjk.symm hgt
        _ = TauCeti.pseudoHyperbolicExpr (dyadicRadialSeq j) (dyadicRadialSeq k) := by
            rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
              TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
            congr 1; rw [← norm_conj (1 - starRingEnd ℂ (dyadicRadialSeq j) * dyadicRadialSeq k)]
            simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
              mul_comm]
    set a : ℝ := 1 - (2 : ℝ)⁻¹ ^ (j + 1)
    set b : ℝ := 1 - (2 : ℝ)⁻¹ ^ (k + 1)
    have ha0 : 0 ≤ a := by
      dsimp [a]
      linarith [pow_le_one₀ (n := j + 1) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ ≤ 1)]
    have ha1 : a < 1 := by
      dsimp [a]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) by positivity]
    have hb0 : 0 ≤ b := by
      dsimp [b]
      linarith [pow_le_one₀ (n := k + 1) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ ≤ 1)]
    have hb1 : b < 1 := by
      dsimp [b]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
    have hpow_step : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ (j + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_half : (2 : ℝ)⁻¹ ^ (j + 2) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
      rw [pow_succ]; ring
    have hsub_ge : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) ≤ b - a := by dsimp [a, b]; linarith
    have hden_pos : 0 < 1 - b * a := by nlinarith
    have hden_le : 1 - b * a ≤ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
      have : 1 - b * a = (1 - b) + b * (1 - a) := by ring
      rw [this]
      have h1b : 1 - b = (2 : ℝ)⁻¹ ^ (k + 1) := by dsimp [b]; ring
      have h1a : 1 - a = (2 : ℝ)⁻¹ ^ (j + 1) := by dsimp [a]; ring
      rw [h1b, h1a]; nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) by positivity]
    have hcoe_j : dyadicRadialSeq j = (a : ℂ) := rfl
    have hcoe_k : dyadicRadialSeq k = (b : ℂ) := rfl
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hcoe_j, hcoe_k]
    have hnum_eq : ‖(a : ℂ) - (b : ℂ)‖ = b - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith), neg_sub]
    have hden_eq : ‖1 - starRingEnd ℂ (b : ℂ) * (a : ℂ)‖ = 1 - b * a := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg hden_pos.le]
    rw [hnum_eq, hden_eq, le_div_iff₀ hden_pos]
    linarith

end NonVacuityWitness

end Papers.arxiv_2210_05823

end
