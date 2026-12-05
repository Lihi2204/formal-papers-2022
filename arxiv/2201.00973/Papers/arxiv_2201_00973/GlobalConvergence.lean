module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun and Jorge Nocedal, "A Trust
   Region Method for the Optimization of Noisy Functions", arXiv:2201.00973,
   https://arxiv.org/abs/2201.00973. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2201_00973.ModelRatioBounds

/-!
# Global Convergence to Critical Region and Level-Set Containment

Formalization of Section 3.4 and the noiseless convergence limit of Section 5 of Sun and Nocedal,
*A Trust Region Method for the Optimization of Noisy Functions* (`arXiv:2201.00973`), proving
infinitely-often visitation of the critical region `C₁`, slack and `liminf` stationarity bounds,
full-sequence noiseless convergence `‖g (x k)‖ → 0`, and excursion containment in the level set
`C₂` (both in `ℝ` under boundedness of `f` on `C₁` and unconditionally in `EReal`).

## Main declarations

- **Critical region & gradient-noise helpers**:
  - `Papers.arxiv_2201_00973.criticalRegion₁`, `Papers.arxiv_2201_00973.criticalRegion₁_def`,
    `Papers.arxiv_2201_00973.mem_criticalRegion₁_iff`,
    `Papers.arxiv_2201_00973.criticalRegion₁_zero_noise`.
  - `Papers.arxiv_2201_00973.not_mem_criticalRegion₁_imp_gTilde_gt_εg_pos`,
    `Papers.arxiv_2201_00973.not_mem_criticalRegion₁_imp_gTilde_gt_add_mu`.
- **Theorem 3.6, slack/liminf bounds & noiseless convergence**:
  - `Papers.arxiv_2201_00973.frequently_accepted_of_radius_lower_bound`,
    `Papers.arxiv_2201_00973.frequently_mem_criticalRegion₁`,
    `Papers.arxiv_2201_00973.frequently_mem_criticalRegion₁_filter`.
  - `Papers.arxiv_2201_00973.frequently_norm_grad_le_add_of_pos`,
    `Papers.arxiv_2201_00973.liminf_norm_grad_le`,
    `Papers.arxiv_2201_00973.tendsto_norm_grad_zero_of_zero_noise`.
- **Proposition 1, Corollary 2, level set `C₂` & Theorem 3.7**:
  - `Papers.arxiv_2201_00973.noisyEval_sub_lt_of_accepted`,
    `Papers.arxiv_2201_00973.trustRegionRadius_ge_on_Ico`.
  - `Papers.arxiv_2201_00973.levelSetG`, `Papers.arxiv_2201_00973.levelSetG_def`,
    `Papers.arxiv_2201_00973.levelSetG_nonneg`, `Papers.arxiv_2201_00973.levelSetG_zero_noise`.
  - `Papers.arxiv_2201_00973.levelSetC₂`, `Papers.arxiv_2201_00973.levelSetC₂_def`,
    `Papers.arxiv_2201_00973.mem_levelSetC₂_iff`,
    `Papers.arxiv_2201_00973.levelSetC₂EReal`, `Papers.arxiv_2201_00973.levelSetC₂EReal_def`,
    `Papers.arxiv_2201_00973.mem_levelSetC₂EReal_iff`,
    `Papers.arxiv_2201_00973.levelSetC₂EReal_eq_levelSetC₂`.
  - `Papers.arxiv_2201_00973.two_mul_add_max_le_levelSetG`,
    `Papers.arxiv_2201_00973.f_le_anchor_add_of_mem_criticalRegion₁`,
    `Papers.arxiv_2201_00973.mem_levelSetC₂_of_mem_criticalRegion₁`,
    `Papers.arxiv_2201_00973.mem_levelSetC₂EReal_of_mem_criticalRegion₁`,
    `Papers.arxiv_2201_00973.eventually_mem_levelSetC₂`,
    `Papers.arxiv_2201_00973.eventually_mem_levelSetC₂_filter`,
    `Papers.arxiv_2201_00973.eventually_mem_levelSetC₂EReal`.
- **Hypothesis-sharpness counterexamples**:
  - `Papers.arxiv_2201_00973.counterexample_c₀_eq_c₁`,
    `Papers.arxiv_2201_00973.counterexample_zero_noise_never_visits_C₁`.

## Source correspondence

- `main.tex`, Section 3.4 (`Global Convergence Theorems`) and
  Section 5 (`Final Remarks`):
  - `\label{eq:C1}`: `criticalRegion₁`.
  - `\label{thm:GCT1}`: `frequently_mem_criticalRegion₁`, `frequently_mem_criticalRegion₁_filter`,
    `frequently_norm_grad_le_add_of_pos`, `liminf_norm_grad_le`.
  - `\label{acceptedstep}`: `noisyEval_sub_lt_of_accepted`.
  - `\label{tr-lbcor2}`: `trustRegionRadius_ge_on_Ico`.
  - `\label{eq:Gdef}`, `\label{eq:c2def}`: `levelSetG`, `levelSetC₂`, `levelSetC₂EReal`.
  - `\label{thm:GCT2i}`: `f_le_anchor_add_of_mem_criticalRegion₁`,
    `mem_levelSetC₂_of_mem_criticalRegion₁`, `mem_levelSetC₂EReal_of_mem_criticalRegion₁`,
    `eventually_mem_levelSetC₂`, `eventually_mem_levelSetC₂_filter`,
    `eventually_mem_levelSetC₂EReal`.
  - Section 5 (line 738): `tendsto_norm_grad_zero_of_zero_noise`.
-/

@[expose] public section

open scoped InnerProductSpace
open Optimization

namespace Papers.arxiv_2201_00973

/-! ### Critical region, Theorem 1, slack/liminf bounds, and noiseless convergence -/

section CriticalRegionDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Critical region `C₁ = {x | ‖g x‖ ≤ (r + 1) εg + β / 2}` for noisy trust-region global
convergence. -/
noncomputable def criticalRegion₁ (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ)
    (g : E → E) : Set E :=
  {x : E | ‖g x‖ ≤ (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2}

/-- Definitional equality unfolding `Optimization.criticalRegion₁`. -/
theorem criticalRegion₁_def (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) (g : E → E) :
    criticalRegion₁ cfg εf εg L_B L g =
      {x : E | ‖g x‖ ≤ (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2} := rfl

/-- Membership characterization for `Optimization.criticalRegion₁`. -/
@[simp, grind =]
theorem mem_criticalRegion₁_iff (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) (g : E → E)
    (x : E) :
    x ∈ criticalRegion₁ cfg εf εg L_B L g ↔
      ‖g x‖ ≤ (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2 := Iff.rfl

/-- In the noiseless case `εf = 0, εg = 0`, `criticalRegion₁` collapses to `{x | ‖g x‖ ≤ 0}`. -/
theorem criticalRegion₁_zero_noise (cfg : NoisyTrustRegionParams) (L_B L : ℝ) (g : E → E) :
    criticalRegion₁ cfg 0 0 L_B L g = {x : E | ‖g x‖ ≤ 0} := by
  ext x
  simp [trBeta_zero_εf]

/-- Outside `criticalRegion₁` when `0 < εg`, the noisy gradient satisfies
`cfg.relaxConst * εg + trGamma cfg εf εg L_B L (εg / 2) < ‖gTilde x‖`. -/
theorem not_mem_criticalRegion₁_imp_gTilde_gt_εg_pos {cfg : NoisyTrustRegionParams}
    {εf εg L_B L : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hcfg : cfg.IsAdmissible)
    (hεg : 0 < εg) {x : E} (hx : x ∉ criticalRegion₁ cfg εf εg L_B L g) :
    cfg.relaxConst * εg + trGamma cfg εf εg L_B L (εg / 2) < ‖gTilde x‖ := by
  rw [mem_criticalRegion₁_iff, not_le] at hx
  have hdiff := hnoise.norm_g_sub_norm_gTilde_le x
  have heta := trEta_add_half_mul_eq_half_trBeta cfg εf εg L_B L
  have hr : 1 < cfg.relaxConst := NoisyTrustRegionParams.one_lt_relaxConst hcfg
  rw [trGamma_def]
  nlinarith

/-- If `‖g x‖ > (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2 + μ`, then
`cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ < ‖gTilde x‖`. -/
theorem not_mem_criticalRegion₁_imp_gTilde_gt_add_mu {cfg : NoisyTrustRegionParams}
    {εf εg L_B L μ : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hcfg : cfg.IsAdmissible)
    {x : E} (hx : (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2 + μ < ‖g x‖) :
    cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ < ‖gTilde x‖ := by
  have hdiff := hnoise.norm_g_sub_norm_gTilde_le x
  have heta := trEta_add_half_mul_eq_half_trBeta cfg εf εg L_B L
  have hr_nonneg : 0 ≤ cfg.relaxConst := (NoisyTrustRegionParams.relaxConst_pos hcfg).le
  have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) * cfg.relaxConst * εg := by positivity [hnoise.εg_nonneg]
  rw [trGamma_def]
  linarith

private lemma trGamma_half_pos {cfg : NoisyTrustRegionParams} {εf εg L_B L : ℝ}
    (hcfg : cfg.IsAdmissible) (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hL_B : 0 < L_B) (hL : 0 ≤ L)
    (hpos : 0 < εf ∨ 0 < εg) : 0 < trGamma cfg εf εg L_B L (εg / 2) := by
  rcases hεg.eq_or_lt with hεg0 | hεg_pos
  · have hεf_pos : 0 < εf := by rcases hpos with h | h <;> linarith
    simpa [← hεg0, trGamma_zero] using trEta_pos_of_εf_pos hcfg hεf_pos 0 hL_B hL
  · exact trGamma_pos_of_pos hcfg hεf εg hL_B.le hL (half_pos hεg_pos)

private lemma not_mem_criticalRegion₁_imp_gTilde_gt_half {cfg : NoisyTrustRegionParams}
    {εf εg L_B L : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hcfg : cfg.IsAdmissible)
    {x : E} (hx : x ∉ criticalRegion₁ cfg εf εg L_B L g) :
    cfg.relaxConst * εg + trGamma cfg εf εg L_B L (εg / 2) < ‖gTilde x‖ := by
  rcases hnoise.εg_nonneg.eq_or_lt with hεg0 | hεg
  · rw [mem_criticalRegion₁_iff, not_le] at hx
    have hnoise0 : IsNoisyOraclePair εf 0 f fTilde g gTilde := hεg0 ▸ hnoise
    have hx' : (cfg.relaxConst + 1) * 0 + trBeta cfg εf 0 L_B L / 2 + 0 < ‖g x‖ := by
      simpa [← hεg0] using hx
    simpa [← hεg0, trGamma_zero] using not_mem_criticalRegion₁_imp_gTilde_gt_add_mu hnoise0 hcfg hx'
  · exact not_mem_criticalRegion₁_imp_gTilde_gt_εg_pos hnoise hcfg hεg hx

private lemma f_eq_fTilde_of_zero_noise {f fTilde : E → ℝ} {g gTilde : E → E}
    (hnoise : IsNoisyOraclePair 0 0 f fTilde g gTilde) (y : E) : fTilde y = f y := by
  have h := hnoise.abs_f_sub_le y
  rwa [abs_nonpos_iff, sub_eq_zero] at h

private lemma g_eq_gTilde_of_zero_noise {f fTilde : E → ℝ} {g gTilde : E → E}
    (hnoise : IsNoisyOraclePair 0 0 f fTilde g gTilde) (y : E) : gTilde y = g y := by
  have h := hnoise.norm_g_sub_le y
  rwa [norm_le_zero_iff, sub_eq_zero] at h

end CriticalRegionDefs

section CriticalRegionAndTheorem1

private lemma antitoneOn_le_of_step (u : ℕ → ℝ) {K₀ : ℕ}
    (hmono : ∀ k ≥ K₀, u (k + 1) ≤ u k) {a b : ℕ} (ha : K₀ ≤ a) (hab : a ≤ b) :
    u b ≤ u a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (hmono b (ha.trans hab)).trans ih

private lemma not_bddBelow_of_jump (u : ℕ → ℝ) {K₀ : ℕ} {c : ℝ} (hc : 0 < c)
    (hjump : ∀ N ≥ K₀, ∃ M ≥ N, u M ≤ u N - c) : ¬ BddBelow (Set.range u) := by
  intro ⟨M₀, hM₀⟩
  have hsub : ∀ n : ℕ, ∃ k ≥ K₀, u k ≤ u K₀ - n * c := fun n ↦ by
    induction n with
    | zero => exact ⟨K₀, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨k₁, hk₁, hu₁⟩ := ih
      obtain ⟨k₂, hk₂, hu₂⟩ := hjump k₁ hk₁
      exact ⟨k₂, hk₁.trans hk₂, by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((u K₀ - M₀) / c)
  obtain ⟨k, _, huk⟩ := hsub n
  have hM₀_le : M₀ ≤ u k := hM₀ ⟨k, rfl⟩
  have hlt : u K₀ - M₀ < n * c := (div_lt_iff₀ hc).mp hn
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Infinitely many accepted steps under a uniform radius lower bound**: if `cfg.c₀ < cfg.c₁`
and `Δ k > d > 0` for all `k ≥ K₀`, then accepted steps `cfg.c₀ < ρ k` occur infinitely often
for `k ≥ K₀`. -/
theorem frequently_accepted_of_radius_lower_bound {cfg : NoisyTrustRegionParams} {εf d : ℝ}
    {fTilde : E → ℝ} {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (hd : 0 < d) {K₀ : ℕ}
    (hΔ : ∀ k ≥ K₀, d < Δ k) :
    ∀ N ≥ K₀, ∃ k ≥ N,
      cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) := by
  intro N hN
  by_contra! hno
  have hshrink : ∀ m : ℕ, Δ (N + m) = Δ N / cfg.ν ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, hrun.radius_succ_eq (N + m),
        noisyTRRadiusNext_of_lt ((hno (N + m) (Nat.le_add_right N m)).trans_lt hc₀₁), ih, pow_succ,
        div_div]
  have hΔN_pos : 0 < Δ N := hrun.radius_pos hcfg N
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Δ N / d) hcfg.one_lt_ν
  have hm_lt : Δ N / cfg.ν ^ m < d :=
    (div_lt_iff₀ (pow_pos hcfg.ν_pos m)).mpr ((div_lt_iff₀' hd).mp hm)
  have hm_gt : d < Δ N / cfg.ν ^ m := by
    rw [← hshrink m]; exact hΔ (N + m) (hN.trans (Nat.le_add_right N m))
  linarith

private lemma point_succ_of_accepted {cfg : NoisyTrustRegionParams} {εf : ℝ} {fTilde : E → ℝ}
    {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) {k : ℕ}
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) :
    x (k + 1) = x k + p k := by
  rw [hrun.point_succ_eq k, noisyTRPointNext_of_gt hacc]

private lemma fTilde_succ_of_rejected {cfg : NoisyTrustRegionParams} {εf : ℝ} {fTilde : E → ℝ}
    {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) {k : ℕ}
    (hrej : noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) ≤ cfg.c₀) :
    fTilde (x (k + 1)) = fTilde (x k) := by
  rw [hrun.point_succ_eq k, noisyTRPointNext_of_le hrej]

private lemma modelRed_nonneg_of_cauchy {cfg : NoisyTrustRegionParams} {εf : ℝ} {fTilde : E → ℝ}
    {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (k : ℕ) :
    0 ≤ quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
      quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) := by
  rw [quadraticModel_self]
  have hcd := (hrun.isCauchyDecrease k).nonpos
  have hdiff : fTilde (x k) - quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) =
      -quadraticModel 0 (gTilde (x k)) (B k) 0 (p k) := by
    rw [quadraticModel_def, quadraticModel_def, sub_zero, zero_add]; ring
  linarith

private lemma not_bddBelow_of_radius_lb_and_accepted_drop {cfg : NoisyTrustRegionParams}
    {εf d c : ℝ} {fTilde : E → ℝ} {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E}
    {Δ : ℕ → ℝ} (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (hd : 0 < d) (hc : 0 < c)
    {K₀ : ℕ} (hΔ : ∀ k ≥ K₀, d < Δ k)
    (hred : ∀ k ≥ K₀,
      cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) →
      c < fTilde (x k) - fTilde (x k + p k))
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) : False := by
  have hmono : ∀ k ≥ K₀, fTilde (x (k + 1)) ≤ fTilde (x k) := fun k hk ↦ by
    by_cases hacc :
        cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)
    · have hk_red := hred k hk hacc
      rw [point_succ_of_accepted hrun hacc]; linarith
    · exact (fTilde_succ_of_rejected hrun (not_lt.mp hacc)).le
  have hjump : ∀ N ≥ K₀, ∃ M ≥ N, fTilde (x M) ≤ fTilde (x N) - c := fun N hN ↦ by
    obtain ⟨k, hk, hacc⟩ := frequently_accepted_of_radius_lower_bound hcfg hc₀₁ hrun hd hΔ N hN
    have hk_red := hred k (hN.trans hk) hacc
    have hle_N := antitoneOn_le_of_step (fun j ↦ fTilde (x j)) hmono hN hk
    refine ⟨k + 1, hk.trans (Nat.le_succ k), ?_⟩
    rw [point_succ_of_accepted hrun hacc]; linarith
  exact not_bddBelow_of_jump (fun k ↦ fTilde (x k)) hc hjump hlow

private lemma false_of_forall_gTilde_gt_trGamma_of_pos {cfg : NoisyTrustRegionParams}
    {L L_B εf εg μ : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E}
    {x p : ℕ → E} {Δ : ℕ → ℝ} (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hB : ∀ k : ℕ, ‖B k‖ < L_B)
    (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hμ : 0 < μ) (K : ℕ)
    (hg : ∀ k ≥ K, cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ < ‖gTilde (x k)‖) : False := by
  have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  have hc₀_pos : 0 < cfg.c₀ := hcfg.c₀_pos
  set γ : ℝ := trGamma cfg εf εg L_B L μ
  have hγ_pos : 0 < γ := trGamma_pos_of_pos hcfg hnoise.εf_nonneg εg hL_B.le hf.nonneg hμ
  obtain ⟨K₀, hK₀_ge, hΔ⟩ := exists_forall_trustRegionRadius_gt hf hnoise hB hcfg hrun hγ_pos K hg
  set d : ℝ := γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)
  set c : ℝ := (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
    (μ * trBeta cfg εf εg L_B L + μ ^ 2)
  have hc_pos : 0 < c := by
    have hbeta := trBeta_nonneg cfg εf εg L_B L
    have hterm : 0 < μ * trBeta cfg εf εg L_B L + μ ^ 2 := by positivity
    positivity
  exact not_bddBelow_of_radius_lb_and_accepted_drop hcfg hc₀₁ hrun (div_pos hγ_pos (by positivity))
    hc_pos hΔ (fun k hk hacc ↦ noisyFunRed_of_accepted hcfg hrun (hB k) hnoise.εf_nonneg
      hnoise.εg_nonneg hf.nonneg hμ (hg k (hK₀_ge.trans hk)) (hΔ k hk).le hacc) hlow

/-- **Global convergence to the critical region**: assuming `L`-Lipschitz gradient, bounded noise
`(εf, εg)` with `0 < εf ∨ 0 < εg`, `‖B k‖ < L_B`, admissible parameters with `cfg.c₀ < cfg.c₁`,
a noisy trust-region trajectory (`IsNoisyTrustRegionRun`), and `fTilde (x k)` bounded below,
the iterates enter `criticalRegion₁` infinitely often. -/
theorem frequently_mem_criticalRegion₁ {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hpos : 0 < εf ∨ 0 < εg) :
    ∀ K : ℕ, ∃ k ≥ K, x k ∈ criticalRegion₁ cfg εf εg L_B L g := by
  by_contra! htail
  obtain ⟨K, hK⟩ := htail
  rcases hnoise.εg_nonneg.eq_or_lt with hεg0 | hεg
  · have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
    have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
    have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
    have hν_pos : 0 < cfg.ν := hcfg.ν_pos
    have hc₀_pos : 0 < cfg.c₀ := hcfg.c₀_pos
    have hεf : 0 < εf := by rcases hpos with h | h <;> linarith
    set γ : ℝ := trEta cfg εf 0 L_B L
    have hγ_pos : 0 < γ := trEta_pos_of_εf_pos hcfg hεf 0 hL_B hf.nonneg
    have hg : ∀ k ≥ K, cfg.relaxConst * εg + γ < ‖gTilde (x k)‖ := fun k hk ↦ by
      simpa [← hεg0, γ, trGamma_zero] using
        not_mem_criticalRegion₁_imp_gTilde_gt_half hnoise hcfg (hK k hk)
    obtain ⟨K₀, hK₀_ge, hΔ⟩ := exists_forall_trustRegionRadius_gt hf hnoise hB hcfg hrun hγ_pos K hg
    set d : ℝ := γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)
    have hd_pos : 0 < d := div_pos hγ_pos (by positivity)
    obtain ⟨δ₁, hδ₁_gt, hδ₁_le⟩ := hrun.exists_min_radius_gt_of_pos hcfg hd_pos
    set d₀ : ℝ := min δ₁ (γ / L_B)
    have hL_B_lt : L_B < cfg.ν * cfg.relaxConst * modelErrorConst L_B L := by
      have h1 : L_B ≤ 2 * modelErrorConst L_B L := by rw [modelErrorConst_def]; linarith [hf.nonneg]
      have h2 := mul_lt_mul_of_pos_right (NoisyTrustRegionParams.two_lt_relaxConst hcfg) hM_pos
      have h3 := lt_mul_of_one_lt_left (mul_pos hr_pos hM_pos) hcfg.one_lt_ν
      linarith
    have hd₀_gt : d < d₀ := lt_min hδ₁_gt (div_lt_div_of_pos_left hγ_pos hL_B hL_B_lt)
    exact not_bddBelow_of_radius_lb_and_accepted_drop hcfg hc₀₁ hrun hd_pos (by positivity) hΔ
      (fun k hk hacc ↦ noisyFunRed_of_accepted_of_radius_ge hcfg hrun (hB k) hεf hf.nonneg
        (by simpa [← hεg0] using hg k (hK₀_ge.trans hk)) hd₀_gt
        (le_trans (min_le_left _ _) (hδ₁_le k (hΔ k hk))) (min_le_right _ _) hacc) hlow
  · exact false_of_forall_gTilde_gt_trGamma_of_pos hf hnoise hB hcfg hc₀₁ hrun hlow (half_pos hεg)
      K fun k hk ↦ not_mem_criticalRegion₁_imp_gTilde_gt_εg_pos hnoise hcfg hεg (hK k hk)

/-- Filter `Filter.Frequently` form of `Optimization.frequently_mem_criticalRegion₁`. -/
theorem frequently_mem_criticalRegion₁_filter {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hpos : 0 < εf ∨ 0 < εg) :
    ∃ᶠ k in Filter.atTop, x k ∈ criticalRegion₁ cfg εf εg L_B L g :=
  Filter.frequently_atTop.mpr
    (frequently_mem_criticalRegion₁ hf hnoise hB hcfg hc₀₁ hrun hlow hpos)

/-- **Slack critical-region visitation valid for all `εf ≥ 0, εg ≥ 0`** (including
`εf = εg = 0`): for any `μ > 0`, `‖g (x k)‖ ≤ (cfg.relaxConst + 1) * εg + trBeta / 2 + μ`
infinitely often. -/
theorem frequently_norm_grad_le_add_of_pos {cfg : NoisyTrustRegionParams} {L L_B εf εg μ : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hμ : 0 < μ) :
    ∀ K : ℕ, ∃ k ≥ K,
      ‖g (x k)‖ ≤ (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2 + μ := by
  by_contra! htail
  obtain ⟨K, hK⟩ := htail
  exact false_of_forall_gTilde_gt_trGamma_of_pos hf hnoise hB hcfg hc₀₁ hrun hlow hμ K
    fun k hk ↦ not_mem_criticalRegion₁_imp_gTilde_gt_add_mu hnoise hcfg (hK k hk)

/-- **`liminf` stationarity bound valid for all `εf ≥ 0, εg ≥ 0`**:
`Filter.liminf (fun k ↦ ‖g (x k)‖) Filter.atTop ≤ (cfg.relaxConst + 1) * εg + trBeta / 2`. -/
theorem liminf_norm_grad_le {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ} {f fTilde : E → ℝ}
    {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) :
    Filter.liminf (fun k ↦ ‖g (x k)‖) Filter.atTop ≤
      (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2 := by
  refine le_of_forall_pos_le_add fun μ hμ ↦ Filter.liminf_le_of_frequently_le ?_ ?_
  · exact Filter.frequently_atTop.mpr
      (frequently_norm_grad_le_add_of_pos hf hnoise hB hcfg hc₀₁ hrun hlow hμ)
  · exact Filter.isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg (g (x k))⟩

private lemma zero_noise_model_red_ge {cfg : NoisyTrustRegionParams} {L_B c : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hnoise : IsNoisyOraclePair 0 0 f fTilde g gTilde) (hB : ‖B k‖ < L_B)
    (hcfg : cfg.IsAdmissible) (hrun : IsNoisyTrustRegionRun cfg 0 fTilde gTilde B x p Δ)
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst 0 fTilde gTilde (B k) (x k) (p k))
    (hc_pos : 0 < c) (hc_Δ : c ≤ Δ k) (hc_g : c ≤ ‖g (x k)‖ / L_B) (hg_pos : 0 < ‖g (x k)‖) :
    cfg.c₀ * ((1 / 2 : ℝ) * ‖g (x k)‖ * c) ≤ f (x k) - f (x (k + 1)) := by
  have hred_model :
      (1 / 2 : ℝ) * ‖g (x k)‖ * c ≤
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
          quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) := by
    rw [quadraticModel_self, g_eq_gTilde_of_zero_noise hnoise (x k)]
    have hbase :=
      quadraticModel_decrease_ge_of_isCauchyDecrease (fTilde (x k)) (hrun.isCauchyDecrease k)
    rw [g_eq_gTilde_of_zero_noise hnoise (x k)] at hbase
    have hcauchy_ge := (le_min hc_Δ hc_g).trans (le_cauchyMinStep_of_opNorm_lt hB)
    have hmul := mul_le_mul_of_nonneg_left hcauchy_ge
      (show 0 ≤ (1 / 2 : ℝ) * ‖g (x k)‖ by positivity)
    linarith
  have hden_pos :
      0 < quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) :=
    lt_of_lt_of_le (by positivity) hred_model
  have hrat := hacc
  rw [noisyTrustRegionRatio_def, mul_zero, add_zero, add_zero, lt_div_iff₀ hden_pos] at hrat
  rw [← f_eq_fTilde_of_zero_noise hnoise (x k), ← f_eq_fTilde_of_zero_noise hnoise (x (k + 1)),
    point_succ_of_accepted hrun hacc]
  have h1 := mul_le_mul_of_nonneg_left hred_model hcfg.c₀_pos.le
  linarith

private lemma f_succ_le_of_zero_noise {cfg : NoisyTrustRegionParams} {f fTilde : E → ℝ}
    {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hnoise : IsNoisyOraclePair 0 0 f fTilde g gTilde) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg 0 fTilde gTilde B x p Δ) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  rw [← f_eq_fTilde_of_zero_noise hnoise (x (k + 1)), ← f_eq_fTilde_of_zero_noise hnoise (x k)]
  by_cases hacc :
      cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst 0 fTilde gTilde (B k) (x k) (p k)
  · have hden_nonneg := modelRed_nonneg_of_cauchy hrun k
    have hden_ne :
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
          quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) ≠ 0 := fun h0 ↦ by
      have hrat := hacc
      rw [noisyTrustRegionRatio_def, mul_zero, add_zero, add_zero, h0, div_zero] at hrat
      linarith [hcfg.c₀_pos]
    have hden_pos := lt_of_le_of_ne hden_nonneg (Ne.symm hden_ne)
    have hrat := hacc
    rw [noisyTrustRegionRatio_def, mul_zero, add_zero, add_zero, lt_div_iff₀ hden_pos] at hrat
    have hmul_pos := mul_pos hcfg.c₀_pos hden_pos
    rw [point_succ_of_accepted hrun hacc]; linarith
  · exact (fTilde_succ_of_rejected hrun (not_lt.mp hacc)).le

/-- **Noiseless full-sequence convergence**: when `εf = 0` and `εg = 0` (under `HasLipschitzGrad`,
`∀ k, ‖B k‖ < L_B`, `cfg.IsAdmissible`, `cfg.c₀ < cfg.c₁`, `IsNoisyTrustRegionRun`, and
`BddBelow`), `‖g (x k)‖ → 0` along the entire sequence `k → ∞`. -/
theorem tendsto_norm_grad_zero_of_zero_noise {cfg : NoisyTrustRegionParams} {L L_B : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair 0 0 f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg 0 fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) :
    Filter.Tendsto (fun k ↦ ‖g (x k)‖) Filter.atTop (nhds 0) := by
  rcases hf.nonneg.eq_or_lt with hL0 | hL_pos
  · have hconst : ∀ k : ℕ, ‖g (x k)‖ = ‖g (x 0)‖ := fun k ↦ by
      have hlip := hf.lipschitz (x k) (x 0)
      rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip; rw [hlip]
    have hzero : ‖g (x 0)‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun μ hμ ↦ ?_) (norm_nonneg _)
      obtain ⟨k, _, hk⟩ := frequently_norm_grad_le_add_of_pos hf hnoise hB hcfg hc₀₁ hrun hlow hμ 0
      rw [trBeta_zero_εf] at hk
      simp only [mul_zero, zero_add, abs_zero, zero_div] at hk
      simpa [hconst k] using hk
    simp only [hconst, hzero]; exact tendsto_const_nhds
  · by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
    have hf_mono : ∀ k ≥ 0, f (x (k + 1)) ≤ f (x k) :=
      fun k _ ↦ f_succ_le_of_zero_noise hnoise hcfg hrun k
    set c : ℝ := min (cfg.c₀ * ε ^ 2 / (8 * L_B)) (cfg.c₀ * ε ^ 2 / (8 * L))
    have hc_pos : 0 < c := by have hc₀ := hcfg.c₀_pos; exact lt_min (by positivity) (by positivity)
    have hlow_f : BddBelow (Set.range fun k ↦ f (x k)) := by
      simpa only [f_eq_fTilde_of_zero_noise hnoise] using hlow
    have hjump : ∀ N ≥ 0, ∃ M ≥ N, f (x M) ≤ f (x N) - c := fun N _ ↦ by
      obtain ⟨K, hNK, hK⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK
      have hex_ret : ∃ m : ℕ, K < m ∧ ‖g (x m)‖ ≤ ε / 2 := by
        obtain ⟨m, hm, hgm⟩ := frequently_norm_grad_le_add_of_pos hf hnoise hB hcfg hc₀₁ hrun hlow
          (half_pos hε) (K + 1)
        rw [trBeta_zero_εf] at hgm
        simp only [mul_zero, zero_add, abs_zero, zero_div] at hgm
        exact ⟨m, Nat.lt_of_succ_le hm, hgm⟩
      classical
      let M : ℕ := Nat.find hex_ret
      obtain ⟨hKM, hM_le⟩ := Nat.find_spec hex_ret
      have hIco_gt : ∀ k ∈ Set.Ico K M, ε / 2 < ‖g (x k)‖ := fun k ⟨hk_ge, hk_lt⟩ ↦ by
        rcases hk_ge.eq_or_lt with rfl | hKk
        · linarith
        · by_contra! hle; exact Nat.find_min hex_ret hk_lt ⟨hKk, hle⟩
      have hdrop_KM : c ≤ f (x K) - f (x M) := by
        by_cases hex_big : ∃ k ∈ Set.Ico K M,
            cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst 0 fTilde gTilde (B k) (x k) (p k) ∧
              ε / (2 * L_B) ≤ Δ k
        · obtain ⟨k, hk_mem, hacc, hΔk⟩ := hex_big
          have hgk := hIco_gt k hk_mem
          have hc_div : ε / (2 * L_B) ≤ ‖g (x k)‖ / L_B := by
            rw [show ε / (2 * L_B) = (ε / 2) / L_B by ring]
            exact div_le_div_of_nonneg_right hgk.le hL_B.le
          have hred := zero_noise_model_red_ge hnoise (hB k) hcfg hrun hacc (by positivity) hΔk
            hc_div ((half_pos hε).trans hgk)
          have hmul : (1 / 2 : ℝ) * (ε / 2) * (ε / (2 * L_B)) ≤
              (1 / 2 : ℝ) * ‖g (x k)‖ * (ε / (2 * L_B)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgk.le (by norm_num))
              (div_nonneg hε.le (by positivity))
          have h2 := mul_le_mul_of_nonneg_left hmul hcfg.c₀_pos.le
          have heq : cfg.c₀ * ((1 / 2 : ℝ) * (ε / 2) * (ε / (2 * L_B))) =
              cfg.c₀ * ε ^ 2 / (8 * L_B) := by ring
          have hk_ge := antitoneOn_le_of_step (fun j ↦ f (x j)) hf_mono (Nat.zero_le K) hk_mem.1
          have hk1_le := antitoneOn_le_of_step (fun j ↦ f (x j)) hf_mono (Nat.zero_le (k + 1))
            hk_mem.2
          exact (min_le_left _ _).trans (by linarith)
        · push Not at hex_big
          have hstep_disp : ∀ k ∈ Set.Ico K M,
              (cfg.c₀ * ε / 4) * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := fun k hk_mem ↦ by
            by_cases hacc :
                cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst 0 fTilde gTilde (B k) (x k) (p k)
            · have hΔ_lt := hex_big k hk_mem hacc
              have hgk := hIco_gt k hk_mem
              have hΔ_pos : 0 < Δ k := hrun.radius_pos hcfg k
              have hΔ_div : Δ k ≤ ‖g (x k)‖ / L_B := hΔ_lt.le.trans (by
                rw [show ε / (2 * L_B) = (ε / 2) / L_B by ring]
                exact div_le_div_of_nonneg_right hgk.le hL_B.le)
              have hred := zero_noise_model_red_ge hnoise (hB k) hcfg hrun hacc hΔ_pos le_rfl
                hΔ_div ((half_pos hε).trans hgk)
              have hc₀ := hcfg.c₀_pos
              have h3 := mul_le_mul_of_nonneg_left (hrun.norm_step_le k)
                (show 0 ≤ cfg.c₀ * ε / 4 by positivity)
              have h4 : (cfg.c₀ * ε / 4) * Δ k ≤ cfg.c₀ * ((1 / 2 : ℝ) * ‖g (x k)‖ * Δ k) := by
                have h4' : ε / 4 ≤ (1 / 2 : ℝ) * ‖g (x k)‖ := by linarith
                calc (cfg.c₀ * ε / 4) * Δ k = cfg.c₀ * ((ε / 4) * Δ k) := by ring
                  _ ≤ cfg.c₀ * (((1 / 2 : ℝ) * ‖g (x k)‖) * Δ k) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4' hΔ_pos.le) hc₀.le
                  _ = cfg.c₀ * ((1 / 2 : ℝ) * ‖g (x k)‖ * Δ k) := by ring
              rw [point_succ_of_accepted hrun hacc] at hred ⊢; rw [add_sub_cancel_left]; linarith
            · rw [hrun.point_succ_eq k, noisyTRPointNext_of_le (not_lt.mp hacc)]; simp
          have hsum_drop :
              (cfg.c₀ * ε / 4) * ∑ k ∈ Finset.Ico K M, ‖x (k + 1) - x k‖ ≤
                ∑ k ∈ Finset.Ico K M, (f (x k) - f (x (k + 1))) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun k hk ↦ hstep_disp k (Finset.mem_Ico.mp hk)
          have htel : ∑ k ∈ Finset.Ico K M, (f (x k) - f (x (k + 1))) = f (x K) - f (x M) := by
            have h := Finset.sum_Ico_sub (fun k ↦ -f (x k)) hKM.le
            simp only [sub_neg_eq_add] at h
            linarith [show ∑ k ∈ Finset.Ico K M, (f (x k) - f (x (k + 1))) =
              ∑ k ∈ Finset.Ico K M, (-f (x (k + 1)) + f (x k)) from
              Finset.sum_congr rfl fun k _ ↦ by ring]
          have htri : ‖x M - x K‖ ≤ ∑ k ∈ Finset.Ico K M, ‖x (k + 1) - x k‖ := by
            rw [← Finset.sum_Ico_sub (fun k ↦ x k) hKM.le]; exact norm_sum_le _ _
          have hdist_x : ε / (2 * L) ≤ ‖x M - x K‖ := by
            have hlip := hf.lipschitz (x K) (x M)
            have hsub := norm_sub_norm_le (g (x K)) (g (x M))
            rw [norm_sub_rev (x K) (x M)] at hlip
            rw [div_le_iff₀ (by positivity)]; linarith
          have hc₀ := hcfg.c₀_pos
          have h1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ cfg.c₀ * ε / 4)
          have h2 := mul_le_mul_of_nonneg_left hdist_x (by positivity : 0 ≤ cfg.c₀ * ε / 4)
          have heq : (cfg.c₀ * ε / 4) * (ε / (2 * L)) = cfg.c₀ * ε ^ 2 / (8 * L) := by
            field_simp [hL_pos.ne']; ring
          exact (min_le_right _ _).trans (by linarith)
      have hf_NK := antitoneOn_le_of_step (fun j ↦ f (x j)) hf_mono (Nat.zero_le N) hNK
      exact ⟨M, hNK.trans hKM.le, by linarith⟩
    exact not_bddBelow_of_jump (fun j ↦ f (x j)) hc_pos hjump hlow_f

end CriticalRegionAndTheorem1

/-! ### Proposition 1, Corollary 2, level set `C₂`, and Theorem 2 -/

section LevelSetDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Excursion constant `G` for the level-set containment bound. -/
noncomputable def levelSetG (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) : ℝ :=
  let γ := trGamma cfg εf εg L_B L (εg / 2)
  ((cfg.relaxConst + 1) * εg + γ +
      (cfg.ν ^ 2 * L * γ) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L)) *
    ((cfg.ν ^ 2 * γ) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L))

/-- Definitional equality unfolding `Optimization.levelSetG`. -/
theorem levelSetG_def (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    levelSetG cfg εf εg L_B L =
      let γ := trGamma cfg εf εg L_B L (εg / 2)
      ((cfg.relaxConst + 1) * εg + γ +
          (cfg.ν ^ 2 * L * γ) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L)) *
        ((cfg.ν ^ 2 * γ) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L)) := rfl

/-- Nonnegativity of `levelSetG` under admissible parameters and nonnegative `εf, εg, L_B, L`. -/
theorem levelSetG_nonneg {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf εg L_B L : ℝ} (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    0 ≤ levelSetG cfg εf εg L_B L := by
  rw [levelSetG_def]
  have hγ : 0 ≤ trGamma cfg εf εg L_B L (εg / 2) := by
    rw [trGamma_def]; exact add_nonneg (trEta_nonneg hcfg hεf εg hL_B hL) (by linarith)
  have hM : 0 ≤ modelErrorConst L_B L := modelErrorConst_nonneg hL_B hL
  have hν_sub : 0 < cfg.ν - 1 := sub_pos.mpr hcfg.one_lt_ν
  have hr : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν : 0 < cfg.ν := hcfg.ν_pos
  positivity

/-- In the noiseless case `εf = 0, εg = 0`, `levelSetG cfg 0 0 L_B L = 0`. -/
@[simp, grind =]
theorem levelSetG_zero_noise (cfg : NoisyTrustRegionParams) (L_B L : ℝ) :
    levelSetG cfg 0 0 L_B L = 0 := by
  rw [levelSetG_def]; simp

/-- Level set `C₂` for excursion containment, defined over `ℝ` via
`sSup (f '' criticalRegion₁ cfg εf εg L_B L g)`. -/
noncomputable def levelSetC₂ (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ)
    (f : E → ℝ) (g : E → E) : Set E :=
  {x : E | f x ≤ sSup (f '' criticalRegion₁ cfg εf εg L_B L g) + 2 * εf +
    max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf)}

/-- Definitional equality unfolding `Optimization.levelSetC₂`. -/
theorem levelSetC₂_def (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) (f : E → ℝ)
    (g : E → E) :
    levelSetC₂ cfg εf εg L_B L f g =
      {x : E | f x ≤ sSup (f '' criticalRegion₁ cfg εf εg L_B L g) + 2 * εf +
        max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf)} := rfl

/-- Membership characterization for `Optimization.levelSetC₂`. -/
@[simp, grind =]
theorem mem_levelSetC₂_iff (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) (f : E → ℝ)
    (g : E → E) (x : E) :
    x ∈ levelSetC₂ cfg εf εg L_B L f g ↔
      f x ≤ sSup (f '' criticalRegion₁ cfg εf εg L_B L g) + 2 * εf +
        max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) := Iff.rfl

/-- Unconditional `EReal` version of `levelSetC₂` using the `CompleteLattice` supremum
`sSup (((↑) : ℝ → EReal) '' (f '' criticalRegion₁ ...))` without requiring `BddAbove`. -/
noncomputable def levelSetC₂EReal (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ)
    (f : E → ℝ) (g : E → E) : Set E :=
  {x : E | (f x : EReal) ≤
    sSup (((↑) : ℝ → EReal) '' (f '' criticalRegion₁ cfg εf εg L_B L g)) +
      ((2 * εf + max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) : ℝ) :
        EReal)}

/-- Definitional equality unfolding `Optimization.levelSetC₂EReal`. -/
theorem levelSetC₂EReal_def (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) (f : E → ℝ)
    (g : E → E) :
    levelSetC₂EReal cfg εf εg L_B L f g =
      {x : E | (f x : EReal) ≤
        sSup (((↑) : ℝ → EReal) '' (f '' criticalRegion₁ cfg εf εg L_B L g)) +
          ((2 * εf + max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) : ℝ) :
            EReal)} := rfl

/-- Membership characterization for `Optimization.levelSetC₂EReal`. -/
@[simp, grind =]
theorem mem_levelSetC₂EReal_iff (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) (f : E → ℝ)
    (g : E → E) (x : E) :
    x ∈ levelSetC₂EReal cfg εf εg L_B L f g ↔
      (f x : EReal) ≤
        sSup (((↑) : ℝ → EReal) '' (f '' criticalRegion₁ cfg εf εg L_B L g)) +
          ((2 * εf + max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) : ℝ) :
            EReal) := Iff.rfl

private lemma sSup_image_coe_ereal_eq {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) :
    sSup (((↑) : ℝ → EReal) '' s) = ((sSup s : ℝ) : EReal) := by
  refine le_antisymm (sSup_le fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ EReal.coe_le_coe (le_csSup hbdd hr))
    ?_
  have ⟨r₀, hr₀⟩ := hne
  have ⟨M, hM⟩ := hbdd
  have hbot : sSup (((↑) : ℝ → EReal) '' s) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot r₀) (le_sSup (Set.mem_image_of_mem _ hr₀))
  have htop : sSup (((↑) : ℝ → EReal) '' s) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (sSup_le fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ EReal.coe_le_coe (hM hr))
  lift sSup (((↑) : ℝ → EReal) '' s) to ℝ using ⟨htop, hbot⟩ with b hb
  refine EReal.coe_le_coe (csSup_le hne fun r hr ↦ EReal.coe_le_coe_iff.mp ?_)
  rw [hb]; exact le_sSup (Set.mem_image_of_mem _ hr)

/-- Whenever `criticalRegion₁` is nonempty and `f '' criticalRegion₁` is bounded above,
`levelSetC₂EReal` agrees with `levelSetC₂`. -/
theorem levelSetC₂EReal_eq_levelSetC₂ (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ)
    (f : E → ℝ) (g : E → E) (hne : (criticalRegion₁ cfg εf εg L_B L g).Nonempty)
    (hbdd : BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g)) :
    levelSetC₂EReal cfg εf εg L_B L f g = levelSetC₂ cfg εf εg L_B L f g := by
  ext x
  rw [mem_levelSetC₂EReal_iff, mem_levelSetC₂_iff,
    sSup_image_coe_ereal_eq (hne.image f) hbdd, ← EReal.coe_add, EReal.coe_le_coe_iff]
  ring_nf

private lemma exists_last_criticalRegion₁_le (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ)
    (g : E → E) (x : ℕ → E) {K k : ℕ} (hK : x K ∈ criticalRegion₁ cfg εf εg L_B L g)
    (hk : K ≤ k) :
    ∃ K' : ℕ, K ≤ K' ∧ K' ≤ k ∧ x K' ∈ criticalRegion₁ cfg εf εg L_B L g ∧
      ∀ j ∈ Set.Ico (K' + 1) k, x j ∉ criticalRegion₁ cfg εf εg L_B L g := by
  classical
  let S : Finset ℕ := (Finset.Icc K k).filter fun j ↦ x j ∈ criticalRegion₁ cfg εf εg L_B L g
  have hS_ne : S.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, hK⟩⟩
  let K' : ℕ := S.max' hS_ne
  have hK'_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  refine ⟨K', (Finset.mem_Icc.mp hK'_mem.1).1, (Finset.mem_Icc.mp hK'_mem.1).2, hK'_mem.2, ?_⟩
  intro j ⟨hj1, hj2⟩ hmem
  have hle : j ≤ K' := S.le_max' j (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hK'_mem.1).1.trans (by omega), hj2.le⟩, hmem⟩)
  omega

end LevelSetDefs

section LevelSetContainmentAndTheorem2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Accepted-step noisy objective upper bound**: whenever step `k` is accepted (`cfg.c₀ < ρ k`)
and `0 ≤ εf`, the noisy objective increases by strictly less than
`cfg.relaxConst * (1 - cfg.c₀) * εf`. -/
theorem noisyEval_sub_lt_of_accepted {cfg : NoisyTrustRegionParams} {εf : ℝ} {fTilde : E → ℝ}
    {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hcfg : cfg.IsAdmissible) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hεf : 0 ≤ εf)
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) :
    fTilde (x (k + 1)) - fTilde (x k) < cfg.relaxConst * (1 - cfg.c₀) * εf := by
  have hm_nonneg := modelRed_nonneg_of_cauchy hrun k
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hden_nonneg := add_nonneg hm_nonneg (mul_nonneg hr_pos.le hεf)
  have hden_ne :
      quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) + cfg.relaxConst * εf ≠ 0 :=
    fun h0 ↦ by
      have hrat := hacc
      rw [noisyTrustRegionRatio_def, h0, div_zero] at hrat
      linarith [hcfg.c₀_pos]
  have hden_pos := lt_of_le_of_ne hden_nonneg (Ne.symm hden_ne)
  have hrat := hacc
  rw [noisyTrustRegionRatio_def, lt_div_iff₀ hden_pos] at hrat
  have hmul := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (a := cfg.relaxConst * εf) hm_nonneg) hcfg.c₀_pos.le
  rw [point_succ_of_accepted hrun hacc]; linarith

/-- **Interval lower bound on trust-region radius**: if `cfg.relaxConst * εg + γ < ‖gTilde (x k)‖`
on `Set.Ico (K + 1) K_hat` and `Δ (K + 1) ≥ γ / (cfg.ν * cfg.relaxConst * M)`, then
`Δ k ≥ γ / (cfg.ν * cfg.relaxConst * M)` for all `k ∈ Set.Ico (K + 1) K_hat`. -/
theorem trustRegionRadius_ge_on_Ico {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (hγ : 0 < γ) (K K_hat : ℕ)
    (hg : ∀ k ∈ Set.Ico (K + 1) K_hat, cfg.relaxConst * εg + γ < ‖gTilde (x k)‖)
    (hinit : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ Δ (K + 1)) :
    ∀ k ∈ Set.Ico (K + 1) K_hat,
      γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ Δ k := by
  intro k ⟨hk_lo, hk_hi⟩
  induction k, hk_lo using Nat.le_induction with
  | base => exact hinit
  | succ k hk ih =>
    have ihk := ih (Nat.lt_of_succ_lt hk_hi)
    have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
    have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
    have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
    by_cases hle : Δ k ≤ γ / (cfg.relaxConst * modelErrorConst L_B L)
    · have hstep := trustRegionRadius_succ_eq_mul_of_le hf hnoise (hB k) hcfg hrun hγ
        (hg k ⟨hk, Nat.lt_of_succ_lt hk_hi⟩) hle
      have hm := mul_le_mul_of_nonneg_left ihk hcfg.ν_pos.le
      have heq : cfg.ν * (γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) =
          γ / (cfg.relaxConst * modelErrorConst L_B L) := by
        field_simp [hcfg.ν_pos.ne', hr_pos.ne', hM_pos.ne']
      have hdiv_le : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤
          γ / (cfg.relaxConst * modelErrorConst L_B L) := by
        rw [show γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) =
            (γ / (cfg.relaxConst * modelErrorConst L_B L)) / cfg.ν by ring]
        exact div_le_self (div_nonneg hγ.le (by positivity)) hcfg.one_lt_ν.le
      linarith
    · have hdiv_lt : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) < Δ k / cfg.ν := by
        rw [show γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) =
            (γ / (cfg.relaxConst * modelErrorConst L_B L)) / cfg.ν by ring]
        exact div_lt_div_of_pos_right (lt_of_not_ge hle) hcfg.ν_pos
      exact hdiv_lt.le.trans (hrun.radius_div_le_succ hcfg k)

/-- Key algebraic comparison bounding `4 * εf + r * (1 - c₀) * εf ≤ 2 * εf + levelSetG`. -/
theorem two_mul_add_max_le_levelSetG {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf εg L_B L : ℝ} (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hL_B : 0 < L_B) (hL : 0 ≤ L) :
    4 * εf + cfg.relaxConst * (1 - cfg.c₀) * εf ≤ 2 * εf + levelSetG cfg εf εg L_B L := by
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  have hν_sub : 0 < cfg.ν - 1 := sub_pos.mpr hcfg.one_lt_ν
  have hc₀_pos : 0 < cfg.c₀ := hcfg.c₀_pos
  have hc₀_lt_one : cfg.c₀ < 1 := hcfg.c₀_lt_one
  have hsub_pos : 0 < 1 - cfg.c₀ := sub_pos.mpr hc₀_lt_one
  have hc₀_lt_c₂ : cfg.c₀ < cfg.c₂ := hcfg.c₀_le_c₁.trans_lt hcfg.c₁_lt_c₂
  have hc₀_inv : 0 < 1 / cfg.c₀ - 1 := sub_pos.mpr ((one_lt_div hc₀_pos).mpr hc₀_lt_one)
  set γ : ℝ := trGamma cfg εf εg L_B L (εg / 2)
  have hγ_nonneg : 0 ≤ γ := by
    dsimp only [γ]; rw [trGamma_def]
    exact add_nonneg (trEta_nonneg hcfg hεf εg hL_B.le hL) (by linarith)
  have hquad :
      2 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf ≤
        ((cfg.relaxConst + 1) * εg + γ) * γ := by
    have heq := trGamma_add_mul_εg_mul_trGamma_eq hcfg hεf εg hL_B.le hL (εg / 2)
    have hbeta := trBeta_nonneg cfg εf εg L_B L
    have hnonneg : 0 ≤ (εg / 2) * trBeta cfg εf εg L_B L + (εg / 2) ^ 2 := by positivity
    have h1 : 2 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf ≤
        (cfg.relaxConst * εg + γ) * γ := by dsimp only [γ]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hγ_nonneg)
  have hG_lb1 :
      ((cfg.relaxConst + 1) * εg + γ) *
          ((cfg.ν ^ 2 * γ) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L)) ≤
        levelSetG cfg εf εg L_B L := by
    rw [levelSetG_def]
    exact mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ (cfg.ν ^ 2 * L * γ) /
        ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L) by positivity]) (by positivity)
  have hG_lb2 :
      ((2 * cfg.ν ^ 3) / (cfg.ν - 1)) * cfg.relaxConst * (1 / cfg.c₀ - 1) * εf ≤
        levelSetG cfg εf εg L_B L := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hquad (sq_nonneg cfg.ν))
      (by positivity : 0 ≤ (cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L)
    have heq_lhs :
        ((2 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf) *
            cfg.ν ^ 2) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L) =
          ((2 * cfg.ν ^ 3) / (cfg.ν - 1)) * cfg.relaxConst * (1 / cfg.c₀ - 1) * εf := by
      field_simp [hν_sub.ne', hr_pos.ne', hM_pos.ne']
    have heq_rhs :
        (((cfg.relaxConst + 1) * εg + γ) * γ * cfg.ν ^ 2) /
            ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L) =
          ((cfg.relaxConst + 1) * εg + γ) *
            ((cfg.ν ^ 2 * γ) / ((cfg.ν - 1) * cfg.relaxConst * modelErrorConst L_B L)) := by ring
    rw [heq_lhs, heq_rhs] at h1
    exact h1.trans hG_lb1
  have hcubic : 27 / 2 ≤ 2 * cfg.ν ^ 3 / (cfg.ν - 1) := by
    rw [le_div_iff₀ hν_sub]; linarith [show 0 ≤ (2 * cfg.ν - 3) ^ 2 * (cfg.ν + 3) by positivity]
  have hr_gt_two : 2 < cfg.relaxConst * (1 / cfg.c₀ - 1) := by
    have h1 : 2 / (1 - cfg.c₀) < cfg.relaxConst := by
      rw [NoisyTrustRegionParams.relaxConst_def]
      exact div_lt_div_of_pos_left zero_lt_two hcfg.one_sub_c₂_pos (by linarith)
    have h2 := mul_lt_mul_of_pos_right h1 hc₀_inv
    have heq : (2 / (1 - cfg.c₀)) * (1 / cfg.c₀ - 1) = 2 / cfg.c₀ := by
      field_simp [hsub_pos.ne', hc₀_pos.ne']
    have h3 : 2 < 2 / cfg.c₀ := by rw [lt_div_iff₀ hc₀_pos]; linarith
    linarith
  have hsub_le_inv : cfg.relaxConst * (1 - cfg.c₀) ≤ cfg.relaxConst * (1 / cfg.c₀ - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    rw [show 1 / cfg.c₀ - 1 = (1 - cfg.c₀) / cfg.c₀ by field_simp [hc₀_pos.ne']]
    exact le_div_self hsub_pos.le hc₀_pos hc₀_lt_one.le
  have hcoeff : 2 + cfg.relaxConst * (1 - cfg.c₀) ≤
      (2 * cfg.ν ^ 3 / (cfg.ν - 1)) * cfg.relaxConst * (1 / cfg.c₀ - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hcubic (mul_nonneg hr_pos.le hc₀_inv.le); linarith
  linarith [mul_le_mul_of_nonneg_right hcoeff hεf]

private lemma fTilde_succ_le_of_not_mem {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    {k : ℕ} (hcfg : cfg.IsAdmissible) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) (hB : ‖B k‖ < L_B) (hL : 0 ≤ L)
    (hnot : x k ∉ criticalRegion₁ cfg εf εg L_B L g)
    (hΔ : trGamma cfg εf εg L_B L (εg / 2) / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤
      Δ k) :
    fTilde (x (k + 1)) ≤ fTilde (x k) := by
  by_cases hacc :
      cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)
  · rw [point_succ_of_accepted hrun hacc]
    have hg := not_mem_criticalRegion₁_imp_gTilde_gt_half hnoise hcfg hnot
    rcases hnoise.εg_nonneg.eq_or_lt with hεg0 | hεg
    · have hg' : cfg.relaxConst * εg + trEta cfg εf εg L_B L < ‖gTilde (x k)‖ := by
        simpa [← hεg0, trGamma_zero] using hg
      have hΔ' : trEta cfg εf εg L_B L / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤
          Δ k := by simpa [← hεg0, trGamma_zero] using hΔ
      linarith [noisyFunRed_pos_of_accepted_zero_mu hcfg hrun hB hnoise.εf_nonneg hnoise.εg_nonneg
        hL hg' hΔ' hacc]
    · have hred := noisyFunRed_of_accepted hcfg hrun hB hnoise.εf_nonneg hnoise.εg_nonneg hL
        (half_pos hεg) hg hΔ hacc
      have hL_B : 0 < L_B := (norm_nonneg (B k)).trans_lt hB
      have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
      have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
      have hbeta := trBeta_nonneg cfg εf εg L_B L
      have hc₀ := hcfg.c₀_pos
      have hν := hcfg.ν_pos
      have hpos :
          0 < (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
            ((εg / 2) * trBeta cfg εf εg L_B L + (εg / 2) ^ 2) := by positivity
      linarith
  · exact (fTilde_succ_of_rejected hrun (not_lt.mp hacc)).le

private lemma fTilde_le_of_Ico {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ) {a b : ℕ} (hab : a ≤ b)
    (hnot : ∀ j ∈ Set.Ico a b, x j ∉ criticalRegion₁ cfg εf εg L_B L g)
    (hΔ : ∀ j ∈ Set.Ico a b,
      trGamma cfg εf εg L_B L (εg / 2) / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤
        Δ j) :
    fTilde (x b) ≤ fTilde (x a) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hstep := fTilde_succ_le_of_not_mem hcfg hnoise hrun (hB b) hf.nonneg
      (hnot b ⟨hab, Nat.lt_succ_self b⟩) (hΔ b ⟨hab, Nat.lt_succ_self b⟩)
    exact hstep.trans (ih (fun j ⟨hj1, hj2⟩ ↦ hnot j ⟨hj1, Nat.lt_succ_of_lt hj2⟩)
      (fun j ⟨hj1, hj2⟩ ↦ hΔ j ⟨hj1, Nat.lt_succ_of_lt hj2⟩))

private lemma f_le_anchor_add_case2 {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    {K k : ℕ} (hK1k : K + 1 < k)
    (hout : ∀ j ∈ Set.Ico (K + 1) k, x j ∉ criticalRegion₁ cfg εf εg L_B L g)
    (hinit_f : f (x (K + 1)) ≤ f (x K) + 2 * εf + cfg.relaxConst * (1 - cfg.c₀) * εf)
    (hγ_pos : 0 < trGamma cfg εf εg L_B L (εg / 2))
    (hg_Ico : ∀ j ∈ Set.Ico (K + 1) k,
      cfg.relaxConst * εg + trGamma cfg εf εg L_B L (εg / 2) < ‖gTilde (x j)‖)
    (hlt_bar : Δ (K + 1) <
      trGamma cfg εf εg L_B L (εg / 2) / (cfg.relaxConst * modelErrorConst L_B L)) :
    f (x k) ≤ f (x K) + 2 * εf +
      max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) := by
  have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
  set γ : ℝ := trGamma cfg εf εg L_B L (εg / 2)
  set barΔ : ℝ := γ / (cfg.relaxConst * modelErrorConst L_B L)
  have hex_m : ∃ m : ℕ, barΔ ≤ cfg.ν ^ m * Δ (K + 1) := by
    have hΔK1_pos : 0 < Δ (K + 1) := hrun.radius_pos hcfg (K + 1)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (barΔ / Δ (K + 1)) hcfg.one_lt_ν
    exact ⟨m, (div_lt_iff₀ hΔK1_pos).mp hm |>.le⟩
  classical
  let l : ℕ := Nat.find hex_m
  have hl_spec : barΔ ≤ cfg.ν ^ l * Δ (K + 1) := Nat.find_spec hex_m
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by
    have hle : barΔ ≤ cfg.ν ^ 0 * Δ (K + 1) := h0 ▸ hl_spec
    simp only [pow_zero, one_mul] at hle; linarith
  have hgrow : ∀ i ≤ l - 1, K + 1 + i ≤ k →
      Δ (K + 1 + i) = cfg.ν ^ i * Δ (K + 1) ∧ f (x (K + 1 + i)) ≤ f (x (K + 1)) := fun i ↦ by
    induction i with
    | zero => exact fun _ _ ↦ ⟨by simp, le_rfl⟩
    | succ i ih =>
      intro hi_le hik
      obtain ⟨ih_Δ, ih_f⟩ := ih (by omega) (by omega)
      have hΔ_lt : Δ (K + 1 + i) < barΔ := by
        rw [ih_Δ]; exact lt_of_not_ge (Nat.find_min hex_m (by omega))
      have hmem : K + 1 + i ∈ Set.Ico (K + 1) k := ⟨by omega, by omega⟩
      have hsucc_Δ := trustRegionRadius_succ_eq_mul_of_le hf hnoise (hB (K + 1 + i)) hcfg hrun
        hγ_pos (hg_Ico (K + 1 + i) hmem) hΔ_lt.le
      have hsucc_f := f_succ_le_of_lt_barDelta hf hnoise hcfg (hB (K + 1 + i)) hrun hγ_pos
        (hg_Ico (K + 1 + i) hmem) hΔ_lt
      refine ⟨?_, hsucc_f.trans ih_f⟩
      rw [show K + 1 + (i + 1) = (K + 1 + i) + 1 by omega, hsucc_Δ, ih_Δ, pow_succ']; ring
  have hmax_r := le_max_right (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf)
  by_cases hk_le : k ≤ K + l
  · have hf_k := (hgrow (k - (K + 1)) (by omega) (by omega)).2
    rw [show K + 1 + (k - (K + 1)) = k by omega] at hf_k; linarith
  · have hKl_lt : K + l < k := lt_of_not_ge hk_le
    obtain ⟨hΔ_Kl, hf_Kl⟩ := hgrow (l - 1) le_rfl (by omega)
    rw [show K + 1 + (l - 1) = K + l by omega] at hΔ_Kl hf_Kl
    have hinit_ge : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ Δ (K + l) := by
      rw [hΔ_Kl]
      have heq_pow : cfg.ν ^ l * Δ (K + 1) = cfg.ν * (cfg.ν ^ (l - 1) * Δ (K + 1)) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
        ring
      rw [heq_pow] at hl_spec
      have hdiv := (div_le_iff₀' hcfg.ν_pos).mpr hl_spec
      have hrew : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) = barΔ / cfg.ν := by
        dsimp only [barΔ]; ring
      linarith
    have hΔ_tail := trustRegionRadius_ge_on_Ico hf hnoise hB hcfg hrun hγ_pos (K + l - 1) k
      (fun j ⟨hj1, hj2⟩ ↦ hg_Ico j ⟨by omega, hj2⟩)
      (by rw [show K + l - 1 + 1 = K + l by omega]; exact hinit_ge)
    rw [show K + l - 1 + 1 = K + l by omega] at hΔ_tail
    have hred := fTilde_le_of_Ico hf hnoise hB hcfg hrun hKl_lt.le
      (fun j ⟨hj1, hj2⟩ ↦ hout j ⟨by omega, hj2⟩) hΔ_tail
    have halg := two_mul_add_max_le_levelSetG hcfg hnoise.εf_nonneg hnoise.εg_nonneg hL_B hf.nonneg
    have hmax_l := le_max_left (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf)
    linarith [hnoise.f_le_fTilde_add (x k), hnoise.fTilde_le_f_add (x (K + l))]

private lemma f_le_anchor_add_of_not_mem_Ico {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    {K k : ℕ} (hK : x K ∈ criticalRegion₁ cfg εf εg L_B L g) (hk : K ≤ k)
    (hout : ∀ j ∈ Set.Ico (K + 1) k, x j ∉ criticalRegion₁ cfg εf εg L_B L g) :
    f (x k) ≤ f (x K) + 2 * εf +
      max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) := by
  have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hG_nonneg := levelSetG_nonneg hcfg hnoise.εf_nonneg hnoise.εg_nonneg hL_B.le hf.nonneg
  have hmax_nonneg := hG_nonneg.trans (le_max_left _ (cfg.relaxConst * (1 - cfg.c₀) * εf))
  have hmax_r := le_max_right (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf)
  rcases hk.eq_or_lt with rfl | hKk
  · linarith [hnoise.εf_nonneg]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hKk) with hk1 | hK1k
  · rw [← hk1]
    by_cases hacc :
        cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B K) (x K) (p K)
    · have hsub := noisyEval_sub_lt_of_accepted hcfg hrun hnoise.εf_nonneg hacc
      linarith [hnoise.f_le_fTilde_add (x (K + 1)), hnoise.fTilde_le_f_add (x K)]
    · rw [hrun.point_succ_eq K, noisyTRPointNext_of_le (not_lt.mp hacc)]
      linarith [hnoise.εf_nonneg]
  · have hacc_K :
        cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B K) (x K) (p K) := by
      by_contra! hrej
      have heq : x (K + 1) = x K := by rw [hrun.point_succ_eq K, noisyTRPointNext_of_le hrej]
      exact hout (K + 1) ⟨le_rfl, hK1k⟩ (heq ▸ hK)
    have hinit_fTilde := noisyEval_sub_lt_of_accepted hcfg hrun hnoise.εf_nonneg hacc_K
    have hinit_f : f (x (K + 1)) ≤ f (x K) + 2 * εf + cfg.relaxConst * (1 - cfg.c₀) * εf := by
      linarith [hnoise.f_le_fTilde_add (x (K + 1)), hnoise.fTilde_le_f_add (x K)]
    by_cases hzero : εf = 0 ∧ εg = 0
    · obtain ⟨rfl, rfl⟩ := hzero
      have hΔ_triv : ∀ j ∈ Set.Ico (K + 1) k,
          trGamma cfg 0 0 L_B L (0 / 2) / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤
            Δ j := fun j _ ↦ by
        simp only [zero_div, trGamma_zero, trEta_zero_zero]; exact (hrun.radius_pos hcfg j).le
      have hred := fTilde_le_of_Ico hf hnoise hB hcfg hrun hK1k.le hout hΔ_triv
      linarith [hnoise.f_le_fTilde_add (x k), hnoise.fTilde_le_f_add (x K)]
    · have hpos : 0 < εf ∨ 0 < εg := by
        rcases hnoise.εf_nonneg.eq_or_lt with h1 | h1
        · rcases hnoise.εg_nonneg.eq_or_lt with h2 | h2
          · exact absurd ⟨h1.symm, h2.symm⟩ hzero
          · exact Or.inr h2
        · exact Or.inl h1
      set γ : ℝ := trGamma cfg εf εg L_B L (εg / 2)
      have hγ_pos : 0 < γ :=
        trGamma_half_pos hcfg hnoise.εf_nonneg hnoise.εg_nonneg hL_B hf.nonneg hpos
      have hg_Ico : ∀ j ∈ Set.Ico (K + 1) k, cfg.relaxConst * εg + γ < ‖gTilde (x j)‖ :=
        fun j hj ↦ not_mem_criticalRegion₁_imp_gTilde_gt_half hnoise hcfg (hout j hj)
      set barΔ : ℝ := γ / (cfg.relaxConst * modelErrorConst L_B L)
      have hbar_pos : 0 < barΔ := div_pos hγ_pos (by positivity)
      by_cases hcase1 : barΔ ≤ Δ (K + 1)
      · have hinit_ge : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ Δ (K + 1) := by
          have hdiv_le : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ barΔ := by
            dsimp only [barΔ]
            rw [show γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) =
              (γ / (cfg.relaxConst * modelErrorConst L_B L)) / cfg.ν by ring]
            exact div_le_self hbar_pos.le hcfg.one_lt_ν.le
          exact hdiv_le.trans hcase1
        have hΔ_ge := trustRegionRadius_ge_on_Ico hf hnoise hB hcfg hrun hγ_pos K k hg_Ico hinit_ge
        have hred := fTilde_le_of_Ico hf hnoise hB hcfg hrun hK1k.le hout hΔ_ge
        linarith [hnoise.f_le_fTilde_add (x k), hnoise.fTilde_le_f_add (x K)]
      · exact f_le_anchor_add_case2 hf hnoise hB hcfg hrun hK1k hout hinit_f hγ_pos hg_Ico
          (lt_of_not_ge hcase1)

/-- **Excursion bound between visits to `criticalRegion₁`**: if `x K ∈ criticalRegion₁` and
no intermediate iterate in `Set.Ioo K K_hat` belongs to `criticalRegion₁`, then every iterate
`k ∈ Set.Icc K K_hat` satisfies `f (x k) ≤ f (x K) + 2 * εf + max G (r * (1 - c₀) * εf)`. -/
theorem f_le_anchor_add_of_mem_criticalRegion₁ {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    {K K_hat : ℕ} (hK : x K ∈ criticalRegion₁ cfg εf εg L_B L g)
    (hout : ∀ j ∈ Set.Ioo K K_hat, x j ∉ criticalRegion₁ cfg εf εg L_B L g)
    {k : ℕ} (hk : k ∈ Set.Icc K K_hat) :
    f (x k) ≤ f (x K) + 2 * εf +
      max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf) :=
  f_le_anchor_add_of_not_mem_Ico hf hnoise hB hcfg hrun hK hk.1 fun j ⟨hj1, hj2⟩ ↦
    hout j ⟨hj1, hj2.trans_le hk.2⟩

/-- **Unconditional `EReal` level-set containment**: once an iterate enters `criticalRegion₁`, all
subsequent iterates remain in `levelSetC₂EReal` (without requiring `BddAbove`). -/
theorem mem_levelSetC₂EReal_of_mem_criticalRegion₁ {cfg : NoisyTrustRegionParams}
    {L L_B εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E}
    {x p : ℕ → E} {Δ : ℕ → ℝ} (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hB : ∀ k : ℕ, ‖B k‖ < L_B)
    (hcfg : cfg.IsAdmissible) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    {K : ℕ} (hK : x K ∈ criticalRegion₁ cfg εf εg L_B L g) :
    ∀ k ≥ K, x k ∈ levelSetC₂EReal cfg εf εg L_B L f g := by
  intro k hk
  obtain ⟨K', _, hK'k, hK', hout⟩ := exists_last_criticalRegion₁_le cfg εf εg L_B L g x hK hk
  have hf_le := f_le_anchor_add_of_not_mem_Ico hf hnoise hB hcfg hrun hK' hK'k hout
  rw [mem_levelSetC₂EReal_iff]
  set c : ℝ := 2 * εf + max (levelSetG cfg εf εg L_B L) (cfg.relaxConst * (1 - cfg.c₀) * εf)
  have h1 : (f (x k) : EReal) ≤ ((f (x K') + c : ℝ) : EReal) :=
    EReal.coe_le_coe (by simpa [c, add_assoc] using hf_le)
  have h2 : (f (x K') : EReal) ≤
      sSup (((↑) : ℝ → EReal) '' (f '' criticalRegion₁ cfg εf εg L_B L g)) :=
    le_sSup (Set.mem_image_of_mem _ (Set.mem_image_of_mem f hK'))
  calc (f (x k) : EReal) ≤ (f (x K') : EReal) + (c : EReal) := by simpa [EReal.coe_add] using h1
    _ ≤ sSup (((↑) : ℝ → EReal) '' (f '' criticalRegion₁ cfg εf εg L_B L g)) + (c : EReal) := by
        gcongr

/-- **Level-set containment after visiting the critical region**: under `TauCeti.HasLipschitzGrad`,
`IsNoisyOraclePair`, `∀ k, ‖B k‖ < L_B`, `cfg.IsAdmissible`, `IsNoisyTrustRegionRun`, and
`BddAbove (f '' criticalRegion₁ ...)`, once an iterate `x K` lies in `criticalRegion₁`, every
subsequent iterate `x k` (`k ≥ K`) remains in `levelSetC₂`. -/
theorem mem_levelSetC₂_of_mem_criticalRegion₁ {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hbdd : BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g))
    {K : ℕ} (hK : x K ∈ criticalRegion₁ cfg εf εg L_B L g) :
    ∀ k ≥ K, x k ∈ levelSetC₂ cfg εf εg L_B L f g := by
  intro k hk
  have hmem := mem_levelSetC₂EReal_of_mem_criticalRegion₁ hf hnoise hB hcfg hrun hK k hk
  rwa [← levelSetC₂EReal_eq_levelSetC₂ cfg εf εg L_B L f g ⟨x K, hK⟩ hbdd]

/-- **Eventual containment in `levelSetC₂`**: under `TauCeti.HasLipschitzGrad`,
`IsNoisyOraclePair`, `∀ k, ‖B k‖ < L_B`, `cfg.IsAdmissible`, `cfg.c₀ < cfg.c₁`,
`IsNoisyTrustRegionRun`, `BddBelow (Set.range (fTilde ∘ x))`, `0 < εf ∨ 0 < εg`, and
`BddAbove (f '' criticalRegion₁ ...)`, all iterates eventually remain in `levelSetC₂`. -/
theorem eventually_mem_levelSetC₂ {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hpos : 0 < εf ∨ 0 < εg)
    (hbdd : BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g)) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, x k ∈ levelSetC₂ cfg εf εg L_B L f g := by
  obtain ⟨K₀, _, hK₀⟩ := frequently_mem_criticalRegion₁ hf hnoise hB hcfg hc₀₁ hrun hlow hpos 0
  exact ⟨K₀, mem_levelSetC₂_of_mem_criticalRegion₁ hf hnoise hB hcfg hrun hbdd hK₀⟩

/-- Filter `Filter.Eventually` form of `Optimization.eventually_mem_levelSetC₂`. -/
theorem eventually_mem_levelSetC₂_filter {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hpos : 0 < εf ∨ 0 < εg)
    (hbdd : BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g)) :
    ∀ᶠ k in Filter.atTop, x k ∈ levelSetC₂ cfg εf εg L_B L f g :=
  Filter.eventually_atTop.mpr
    (eventually_mem_levelSetC₂ hf hnoise hB hcfg hc₀₁ hrun hlow hpos hbdd)

/-- Filter `Filter.Eventually` form of `EReal` level-set containment without `BddAbove`. -/
theorem eventually_mem_levelSetC₂EReal {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible) (hc₀₁ : cfg.c₀ < cfg.c₁)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hlow : BddBelow (Set.range fun k ↦ fTilde (x k))) (hpos : 0 < εf ∨ 0 < εg) :
    ∀ᶠ k in Filter.atTop, x k ∈ levelSetC₂EReal cfg εf εg L_B L f g := by
  obtain ⟨K₀, _, hK₀⟩ := frequently_mem_criticalRegion₁ hf hnoise hB hcfg hc₀₁ hrun hlow hpos 0
  exact Filter.eventually_atTop.mpr
    ⟨K₀, mem_levelSetC₂EReal_of_mem_criticalRegion₁ hf hnoise hB hcfg hrun hK₀⟩

end LevelSetContainmentAndTheorem2

/-! ### Sharpness counterexamples for `c₀ < c₁` and `0 < εf ∨ 0 < εg` -/

section SharpnessCounterexamples

/-- **Sharpness witness for `c₀ < c₁`**: when `c₀ = c₁ = 1 / 4`, all standing assumptions
(including `cfg.IsAdmissible`, `1`-smoothness, `IsNoisyOraclePair` with `εg = 1 > 0`,
`‖B k‖ < 1`, Cauchy decrease, and boundedness below) hold on `ℝ` for `f x = ‖x‖ ^ 2 / 2`, yet
every iterate stalls at `x k = 100 ∉ criticalRegion₁`. -/
theorem counterexample_c₀_eq_c₁ :
    ∃ (cfg : NoisyTrustRegionParams) (L L_B εf εg : ℝ) (f fTilde : ℝ → ℝ) (g gTilde : ℝ → ℝ)
      (B : ℕ → ℝ →L[ℝ] ℝ) (x p : ℕ → ℝ) (Δ : ℕ → ℝ),
      TauCeti.HasLipschitzGrad L f g ∧
      IsNoisyOraclePair εf εg f fTilde g gTilde ∧
      (∀ k : ℕ, ‖B k‖ < L_B) ∧
      cfg.IsAdmissible ∧
      cfg.c₀ = cfg.c₁ ∧
      IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ ∧
      BddBelow (Set.range fun k ↦ fTilde (x k)) ∧
      (0 < εf ∨ 0 < εg) ∧
      ∀ k : ℕ, x k ∉ criticalRegion₁ cfg εf εg L_B L g := by
  let cfg : NoisyTrustRegionParams := { c₀ := 1 / 4, c₁ := 1 / 4, c₂ := 1 / 2, ν := 2 }
  let f : ℝ → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : ℝ → ℝ := id
  let B : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := fun _ ↦ 100
  let p : ℕ → ℝ := fun _ ↦ -150
  let Δ : ℕ → ℝ := fun _ ↦ 150
  have hcfg : cfg.IsAdmissible := by rw [NoisyTrustRegionParams.isAdmissible_iff]; norm_num [cfg]
  have hr : cfg.relaxConst = 4 := by rw [NoisyTrustRegionParams.relaxConst_def]; norm_num [cfg]
  have hrat : ∀ k : ℕ,
      noisyTrustRegionRatio cfg.relaxConst 0 f g (B k) (x k) (p k) = 1 / 4 := fun k ↦ by
    rw [noisyTrustRegionRatio_def, quadraticModel_self, quadraticModel_def]
    simp only [B, x, p, f, g, zero_apply, mul_zero, add_zero, sub_zero, id_eq,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hrun : IsNoisyTrustRegionRun cfg 0 f g B x p Δ := by
    rw [isNoisyTrustRegionRun_iff]
    refine ⟨by norm_num [Δ], fun k ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [isCauchyDecrease_iff]
      refine ⟨by norm_num [p, Δ], fun t ht0 htΔ ↦ ?_⟩
      rw [quadraticModel_def, quadraticModel_def]
      simp only [B, x, p, g, id_eq, zero_apply, sub_zero, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      have htn : t * 100 ≤ 150 := by
        simpa [x, g, norm_mul, Real.norm_of_nonneg ht0] using htΔ
      linarith
    · rw [hrat k, noisyTRRadiusNext_of_mem ⟨by norm_num [cfg], by norm_num [cfg]⟩]
    · rw [hrat k, noisyTRPointNext_of_le (by norm_num [cfg])]
  have hnot_mem : ∀ k : ℕ, x k ∉ criticalRegion₁ cfg 0 1 1 1 g := fun k ↦ by
    rw [mem_criticalRegion₁_iff, trBeta_zero_εf, hr]; norm_num [x, g]
  refine ⟨cfg, 1, 1, 0, 1, f, f, g, g, B, x, p, Δ, TauCeti.hasLipschitzGrad_half_norm_sq,
    by rw [isNoisyOraclePair_iff]; exact ⟨le_rfl, zero_le_one, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    fun _ ↦ by simp [B], hcfg, rfl, hrun, ⟨f 100, fun _ ⟨_, hk⟩ ↦ hk ▸ le_rfl⟩,
    Or.inr zero_lt_one, hnot_mem⟩

/-- **Sharpness witness for `0 < εf ∨ 0 < εg`**: when `εf = 0` and `εg = 0`, even under
`c₀ < c₁` (`defaultNoisyTRParams`), `1`-smoothness, `‖B k‖ < 3`, and boundedness below on `ℝ`,
the iterates `x k = (1 / 2) ^ k` never enter `criticalRegion₁ cfg 0 0 3 1 g = {0}`. -/
theorem counterexample_zero_noise_never_visits_C₁ :
    ∃ (cfg : NoisyTrustRegionParams) (L L_B : ℝ) (f fTilde : ℝ → ℝ) (g gTilde : ℝ → ℝ)
      (B : ℕ → ℝ →L[ℝ] ℝ) (x p : ℕ → ℝ) (Δ : ℕ → ℝ),
      TauCeti.HasLipschitzGrad L f g ∧
      IsNoisyOraclePair 0 0 f fTilde g gTilde ∧
      (∀ k : ℕ, ‖B k‖ < L_B) ∧
      cfg.IsAdmissible ∧
      cfg.c₀ < cfg.c₁ ∧
      IsNoisyTrustRegionRun cfg 0 fTilde gTilde B x p Δ ∧
      BddBelow (Set.range fun k ↦ fTilde (x k)) ∧
      ∀ k : ℕ, x k ∉ criticalRegion₁ cfg 0 0 L_B L g := by
  let cfg : NoisyTrustRegionParams := defaultNoisyTRParams
  let f : ℝ → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : ℝ → ℝ := id
  let B : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let p : ℕ → ℝ := fun k ↦ -((1 / 2 : ℝ) ^ (k + 1))
  let Δ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have hx_pos : ∀ k : ℕ, 0 < x k := fun k ↦ by positivity
  have hcurv : ∀ k : ℕ, ‖g (x k)‖ ^ 3 ≤ Δ k * ⟪g (x k), B k (g (x k))⟫_ℝ := fun k ↦ by
    simp only [g, B, id_eq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_of_nonneg (hx_pos k).le]
    have hx_le : x k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hΔ_ge : 1 ≤ Δ k := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg (x k)]
  have hcp : ∀ k : ℕ, cauchyPoint (B k) (g (x k)) (Δ k) = p k := fun k ↦ by
    have hg_ne : g (x k) ≠ 0 := (hx_pos k).ne'
    rw [cauchyPoint_of_le (by positivity) hg_ne (hcurv k)]
    simp only [g, B, id_eq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_of_nonneg (hx_pos k).le, p, pow_succ]
    field_simp [(hx_pos k).ne']; ring
  have hrat : ∀ k : ℕ,
      noisyTrustRegionRatio cfg.relaxConst 0 f g (B k) (x k) (p k) = 3 / 2 := fun k ↦ by
    rw [noisyTrustRegionRatio_def, quadraticModel_self, quadraticModel_def]
    simp only [B, g, f, id_eq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, mul_zero, add_zero, sub_zero, Real.norm_eq_abs, sq_abs]
    have hp_eq : p k = -x k / 2 := by simp only [x, p, pow_succ]; ring
    rw [hp_eq]; field_simp [(hx_pos k).ne']; ring
  have hrun : IsNoisyTrustRegionRun cfg 0 f g B x p Δ := by
    rw [isNoisyTrustRegionRun_iff]
    refine ⟨by simp [Δ], fun k ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← hcp k]; exact isCauchyDecrease_cauchyPoint (B k) (g (x k)) (by positivity)
    · rw [hrat k, noisyTRRadiusNext_of_gt defaultNoisyTRParams_isAdmissible
        (by rw [defaultNoisyTRParams_def]; norm_num)]
      simp only [defaultNoisyTRParams_def, Δ, pow_succ']
    · dsimp only [cfg]
      rw [hrat k, noisyTRPointNext_of_gt (by rw [defaultNoisyTRParams_def]; norm_num)]
      simp only [x, p, pow_succ]; ring
  have hB_lt : ∀ k : ℕ, ‖B k‖ < 3 := fun k ↦ by
    have hnorm : ‖B k‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound (B k) zero_le_two fun v ↦ by
      simp [B, mul_comm]
    linarith
  refine ⟨cfg, 1, 3, f, f, g, g, B, x, p, Δ, TauCeti.hasLipschitzGrad_half_norm_sq,
    by rw [isNoisyOraclePair_iff]; exact ⟨le_rfl, le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    hB_lt, defaultNoisyTRParams_isAdmissible,
    by dsimp only [cfg]; rw [defaultNoisyTRParams_def]; norm_num,
    hrun, ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ by dsimp only [f]; positivity⟩, fun k ↦ ?_⟩
  rw [criticalRegion₁_zero_noise]
  simp only [Set.mem_ofPred_eq, not_le, g, id_eq, Real.norm_of_nonneg (hx_pos k).le]
  exact hx_pos k

end SharpnessCounterexamples

end Papers.arxiv_2201_00973

end
