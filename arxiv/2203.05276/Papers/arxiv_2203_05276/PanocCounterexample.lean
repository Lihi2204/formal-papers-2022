module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v4), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_05276.Defs
public import Papers.arxiv_2203_05276.PANOC
public import Papers.arxiv_2203_05276.PanocCounterexampleFn
public import Papers.arxiv_2203_05276.PanocCounterexampleSeg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Counterexample to Unbounded Subsequential Stationarity in Proposition A.1 (`prop:PANOC`)

Completes the formal counterexample showing that Proposition A.1 (`prop:PANOC`,
`TeX/Text/FB/PANOC.tex:69-77`) fails without bounding `{z^k}` or bounding `{γ_k}` away from `0`:
proves the remaining standing assumptions of Assumption 2 (`ass:PANOC`) for `(panocCEPhi,
panocCEPsi)`, proves non-stationarity at the origin `0`, builds the inter-lane transfer segments
across rounds `m` with a discrete crossing near `y = 0`, and glues all rounds into an infinite
unbounded `PANOC+` sequence (`IsPanocPlusSeq`) with `γ k → 0` and a subsequence converging to `0`.
All proofs use only standard Lean axioms.

## Main declarations

- `compositeObj_panocCE_ge_neg_one`, `lowerSemicontinuous_panocCEPsi`,
  `isHighOrderProxBounded_panocCEPsi`, `not_isStationary_compositeObj_zero`: verification of
  Assumption 2 (`ass:PANOC`) and failure of stationarity at `0`.
- `errata_prop_panoc_counterexample`: complete formal counterexample exhibiting an unbounded
  `IsPanocPlusSeq` on `(panocCEPhi, panocCEPsi)` with `γ k → 0`, `z (φSub m) → 0`, and
  `¬ IsStationary (compositeObj panocCEPhi panocCEPsi) 0`.

## Source correspondence

Anchored to `arXiv:2203.05276v4`:

- `ass:PANOC`, `eq:composite_problem` (`TeX/Text/FB/PANOC.tex:5-23`):
  `compositeObj_panocCE_ge_neg_one`, `lowerSemicontinuous_panocCEPsi`,
  `isHighOrderProxBounded_panocCEPsi`.
- `prop:PANOC` (`TeX/Text/FB/PANOC.tex:69-77`): `errata_prop_panoc_counterexample` establishes
  the necessity of the boundedness / stepsize-lower-bound assumption omitted from `prop:PANOC`.

## Formalization Notes

Part 3 of Errata Counterexample 2 for `prop:PANOC` in `arXiv:2203.05276v4`;
see `README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### 1. Remaining Standing Assumptions and Non-Stationarity at Zero -/

section ObjectiveProperties

private abbrev mkZ (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

/-- Global lower bound `-1 ≤ compositeObj panocCEPhi panocCEPsi z` (`ass:PANOC`). -/
theorem compositeObj_panocCE_ge_neg_one (z : EuclideanSpace ℝ (Fin 3)) :
    ((-1 : ℝ) : EReal) ≤ compositeObj panocCEPhi panocCEPsi z := by
  rw [compositeObj_apply]
  simpa using add_le_add (EReal.coe_le_coe_iff.mpr (panocCEPhi_nonneg z)) (panocCEPsi_ge_neg_one z)

/-- `panocCEPsi` is lower semicontinuous on `EuclideanSpace ℝ (Fin 3)` (`ass:PANOC`). -/
theorem lowerSemicontinuous_panocCEPsi : LowerSemicontinuous panocCEPsi := by
  intro z y hy
  have hproj : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  by_cases hlt1 : z 0 < -1
  · filter_upwards [(isOpen_lt hproj continuous_const).mem_nhds hlt1] with w hw
    rw [panocCEPsi_apply, ite_eq_left hw]; rwa [panocCEPsi_apply, ite_eq_left hlt1] at hy
  · by_cases hpos : 0 < z 0
    · filter_upwards [(isOpen_lt continuous_const hproj).mem_nhds hpos] with w hw
      rw [panocCEPsi_apply, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hw)]
      rwa [panocCEPsi_apply, ite_eq_right hlt1, ite_eq_right (not_le.mpr hpos)] at hy
    · rw [panocCEPsi_apply, ite_eq_right hlt1, ite_eq_left (le_of_not_gt hpos)] at hy
      cases y with
      | top => exact absurd hy not_top_lt
      | bot => exact Eventually.of_forall fun w ↦
          (EReal.bot_lt_coe (-1 : ℝ)).trans_le (panocCEPsi_ge_neg_one w)
      | coe r =>
        have hr : r < z 0 := EReal.coe_lt_coe_iff.mp hy
        filter_upwards [(isOpen_lt continuous_const hproj).mem_nhds hr] with w hw
        change (r : EReal) < panocCEPsi w; rw [panocCEPsi_apply]; split_ifs with h1 h2
        · exact EReal.coe_lt_top r
        · exact EReal.coe_lt_coe_iff.mpr hw
        · exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- `panocCEPsi` is prox-bounded of order `2` (`ass:PANOC`). -/
theorem isHighOrderProxBounded_panocCEPsi : IsHighOrderProxBounded panocCEPsi 2 := by
  rw [isHighOrderProxBounded_iff_pos_threshold, highOrderProxThreshold_panocCEPsi]; simp

/-- The origin `0` is NOT a stationary point of `compositeObj panocCEPhi panocCEPsi`. -/
theorem not_isStationary_compositeObj_zero :
    ¬ IsStationary (compositeObj panocCEPhi panocCEPsi) 0 := by
  intro hstat
  rw [isStationary_iff, compositeObj_def,
    mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt
      (contDiff_one_panocCEPhi.contDiffAt (x := (0 : EuclideanSpace ℝ (Fin 3))))] at hstat
  have hgrad0 : gradient panocCEPhi 0 = 0 := by
    rw [gradient_panocCEPhi_eq, panocCEGrad_apply]
    ext i; fin_cases i <;> simp [panocCEHx_apply, panocCEHy_apply]
  rw [hgrad0, sub_zero, mem_innerLimitingSubdiff_iff_exists_seq] at hstat
  rcases hstat with ⟨_, _, u, d, hd_fr, hu_lim, hval_lim, hd_lim⟩
  rw [show (panocCEPsi 0).toReal = 0 by rw [panocCEPsi_apply]; norm_num] at hval_lim
  have hu0_lim : Tendsto (fun n ↦ (u n) 0) atTop (𝓝 (0 : ℝ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto 0).comp hu_lim
  have hd0_lim : Tendsto (fun n ↦ (d n) 0) atTop (𝓝 (0 : ℝ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto 0).comp hd_lim
  obtain ⟨n, hgt, hval, hdlt⟩ := (((tendsto_order.mp hu0_lim).1 (-(1 / 2 : ℝ)) (by norm_num)).and
    (((tendsto_order.mp hval_lim).2 (1 / 2 : ℝ) (by norm_num)).and
      ((tendsto_order.mp hd0_lim).2 (1 / 2 : ℝ) (by norm_num)))).exists
  have hu0_le : (u n) 0 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have h1 : (panocCEPsi (u n)).toReal = 1 := by
      rw [panocCEPsi_apply, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hpos)]; norm_num
    linarith
  rcases (mem_frechetSubdiff_iff_exists_pos.mp (mem_innerFrechetSubdiff_iff.mp (hd_fr n))).2.2
    (1 / 2 : ℝ) (by norm_num) with ⟨δ, hδ, hle⟩
  set t : ℝ := min (1 / 4 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  let q : EuclideanSpace ℝ (Fin 3) := u n - t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hq_sub : q - u n = -(t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by dsimp [q]; abel
  have hq_norm : ‖q - u n‖ = t := by
    rw [hq_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0, mul_one]
  have hq_inner : innerSL ℝ (d n) (q - u n) = -t * (d n) 0 := by
    rw [innerSL_apply_apply, hq_sub, inner_neg_right, inner_smul_right,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
  have hpsi_u : (panocCEPsi (u n)).toReal = (u n) 0 := by
    rw [panocCEPsi_apply, ite_eq_right (by linarith), ite_eq_left hu0_le, EReal.toReal_coe]
  have hpsi_q : panocCEPsi q = (((u n) 0 - t : ℝ) : EReal) := by
    have ht_le : t ≤ 1 / 4 := min_le_left _ _
    have hq0 : q 0 = (u n) 0 - t := by simp [q, EuclideanSpace.single]
    rw [panocCEPsi_apply, hq0, ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have hineq := hle q (hq_norm.symm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ))
  rw [hpsi_u, hq_inner, hq_norm, hpsi_q, EReal.coe_le_coe_iff] at hineq
  nlinarith

end ObjectiveProperties

/-! ### 2. Inter-Lane Transfer Segments, Round Gluing, and Main Counterexample -/

section RoundAndMain

private lemma abs_cos_eq_abs_sin_sub {u₁ u : ℝ} (hcos : Real.cos (2 * Real.pi * u₁) = 0) :
    |Real.cos (2 * Real.pi * u)| = |Real.sin (2 * Real.pi * (u₁ - u))| := by
  have hsin1 : |Real.sin (2 * Real.pi * u₁)| = 1 := by
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * u₁)
    rw [hcos, zero_pow two_ne_zero, add_zero, ← sq_abs] at hsq
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * u₁))]
  rw [show 2 * Real.pi * u = 2 * Real.pi * u₁ - 2 * Real.pi * (u₁ - u) by ring,
    Real.cos_sub, hcos, zero_mul, zero_add, abs_mul, hsin1, one_mul]

private lemma continuous_panocCEQ : Continuous panocCEQ := by
  rw [panocCEQ_def]; fun_prop

private lemma inv_step_ge {a0 a1 γ c2 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) (hγ : 0 < γ)
    (hc2 : 0 < c2) (hle : a1 ≤ a0) (hdiff : a1 ≤ a0 - γ * c2 * a0 ^ 2) :
    1 / a0 + γ * c2 ≤ 1 / a1 := by
  rw [show 1 / a0 + γ * c2 = (1 + γ * c2 * a0) / a0 by field_simp [ha0.ne'],
    div_le_div_iff₀ ha0 ha1]
  nlinarith

private lemma cube_step_le_two {rj rnext γ d : ℝ} (hrj : 1 ≤ rj) (hγ : 0 < γ)
    (hγ0 : γ ≤ panocCEGamma0) (hd : d = γ / (4 * rj ^ 2))
    (hstep : rnext ≤ rj + d) (hrn : 0 ≤ rnext) :
    rnext ^ 3 ≤ rj ^ 3 + 2 := by
  have hd_nn : 0 ≤ d := by rw [hd]; positivity
  have hd_le_r : d ≤ rj := by
    rw [hd, div_le_iff₀ (by positivity), panocCEGamma0_def] at *; nlinarith
  have hcube : rnext ^ 3 ≤ rj ^ 3 + 7 * rj ^ 2 * d := by
    have h1 := pow_le_pow_left₀ hrn hstep 3
    have h2 : d ^ 2 ≤ rj ^ 2 := by nlinarith
    have h3 : d ^ 3 ≤ rj ^ 2 * d := by nlinarith
    have h4 : 3 * rj * d ^ 2 ≤ 3 * rj ^ 2 * d := by nlinarith
    have h5 : (rj + d) ^ 3 = rj ^ 3 + 3 * rj ^ 2 * d + 3 * rj * d ^ 2 + d ^ 3 := by ring
    linarith
  have h7d : 7 * rj ^ 2 * d ≤ 2 := by
    rw [hd, show 7 * rj ^ 2 * (γ / (4 * rj ^ 2)) = 7 * γ / 4 by
      field_simp [show rj ≠ 0 by linarith], panocCEGamma0_def] at *
    linarith
  linarith

private lemma contra_cube_n_bound {r0 rn n c2 c3 γ : ℝ} (hr0 : 0 ≤ r0) (hrn : 1 ≤ rn)
    (hn : 1 ≤ n) (hc2 : 0 < c2) (hc3 : 0 < c3) (hγ : 0 < γ)
    (hrcube : rn ^ 3 ≤ r0 ^ 3 + 2 * n) (hchain : c3 / rn ^ 2 < 1 / (n * (γ * c2))) :
    (c3 * γ * c2) ^ 3 * n < (r0 ^ 3 + 2) ^ 2 := by
  have hlin : (c3 * γ * c2) * n < rn ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (mul_pos (by linarith) (mul_pos hγ hc2))] at hchain
    linarith
  have hcubed : (c3 * γ * c2) ^ 3 * n ^ 3 < (rn ^ 3) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hlin (by positivity) (by norm_num : 3 ≠ 0)
    linarith [show ((c3 * γ * c2) * n) ^ 3 = (c3 * γ * c2) ^ 3 * n ^ 3 by ring,
      show (rn ^ 2) ^ 3 = (rn ^ 3) ^ 2 by ring]
  have hrb : (rn ^ 3) ^ 2 ≤ (r0 ^ 3 + 2) ^ 2 * n ^ 2 := by
    have h1 : rn ^ 3 ≤ (r0 ^ 3 + 2) * n := by nlinarith [pow_nonneg hr0 3]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith [show ((r0 ^ 3 + 2) * n) ^ 2 = (r0 ^ 3 + 2) ^ 2 * n ^ 2 by ring]
  have hlt3 : (c3 * γ * c2) ^ 3 * n * n ^ 2 < (r0 ^ 3 + 2) ^ 2 * n ^ 2 := by
    have h3 := lt_of_lt_of_le hcubed hrb
    have heq : (c3 * γ * c2) ^ 3 * n ^ 3 = (c3 * γ * c2) ^ 3 * n * n ^ 2 := by ring
    linarith
  exact lt_of_mul_lt_mul_right hlt3 (sq_nonneg n)

private lemma transfer_orbit_reach {u₀ γ : ℝ} (hu0 : 1 ≤ u₀)
    (hcos1 : Real.cos (2 * Real.pi * (u₀ + 1 / 2)) = 0) (hγ : 0 < γ)
    {orb : ℕ → ℝ × ℝ}
    (hstep : ∀ k, (orb (k + 1)).1 = (orb k).1 - γ * panocCEHx (orb k).1 (orb k).2)
    (hinv : ∀ k, 1 / (u₀ + 1 / 2) < (orb k).1 ∧ (orb k).1 < 1 / u₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, (orb k₀).1 ≤ 1 / (u₀ + 1 / 2) + ε := by
  classical
  set xLo := 1 / (u₀ + 1 / 2); set xHi := 1 / u₀
  have hxLo : 0 < xLo := by dsimp [xLo]; positivity
  have hanti : ∀ k, (orb (k + 1)).1 ≤ (orb k).1 := fun k ↦ by
    rw [hstep k]; nlinarith [panocCEHx_nonneg (orb k).1 (orb k).2]
  by_contra hall; push Not at hall
  let f : ℝ → ℝ := fun t ↦ (t⁻¹) ^ 2 * Real.exp (-t⁻¹) * (Real.cos (2 * Real.pi * t⁻¹)) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc (xLo + ε) (orb 0).1) := fun t ht ↦ by
    have hi := continuousAt_inv₀ (lt_of_lt_of_le (by linarith) ht.1).ne'
    have h1 := (hi.pow 2).mul (Real.continuous_exp.continuousAt.comp hi.neg)
    have h2 :=
      (Real.continuous_cos.continuousAt.comp ((continuousAt_const (y := 2 * Real.pi)).mul hi)).pow
        2
    exact (h1.mul h2).continuousWithinAt
  obtain ⟨tStar, htStar, htMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(orb 0).1, (hall 0).le, le_rfl⟩ hf_cont
  have ht_gt : xLo < tStar := by linarith [htStar.1]
  have ht_lt : tStar < xHi := lt_of_le_of_lt htStar.2 (hinv 0).2
  have ht_pos : 0 < tStar := hxLo.trans ht_gt
  have hu_gt : u₀ < tStar⁻¹ := by
    have := inv_strictAnti₀ ht_pos ht_lt; rwa [show xHi⁻¹ = u₀ by simp [xHi]] at this
  have hu_lt : tStar⁻¹ < u₀ + 1 / 2 := by
    have := inv_strictAnti₀ hxLo ht_gt; rwa [show xLo⁻¹ = u₀ + 1 / 2 by simp [xLo]] at this
  have hcos_ne : Real.cos (2 * Real.pi * tStar⁻¹) ≠ 0 := by
    intro h0
    have hsin := abs_cos_eq_abs_sin_sub (u := tStar⁻¹) hcos1
    rw [h0, abs_zero] at hsin
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (u₀ + 1 / 2 - tStar⁻¹))
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [abs_of_pos hpos] at hsin; linarith
  have hc1 : 0 < f tStar :=
    mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr ht_pos)) (Real.exp_pos _))
      (sq_pos_of_ne_zero hcos_ne)
  have hdec : ∀ k, (orb k).1 ≤ (orb 0).1 - (k : ℝ) * (γ * f tStar) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      push_cast; rw [hstep n]
      have hn_le : (orb n).1 ≤ (orb 0).1 := by
        clear ih; induction n with
        | zero => exact le_rfl
        | succ j ihj => exact (hanti j).trans ihj
      have hf_le : f tStar ≤ panocCEHx (orb n).1 (orb n).2 :=
        (isMinOn_iff.mp htMin _ ⟨(hall n).le, hn_le⟩).trans
          (panocCEHx_lower_of_pos (hxLo.trans (hinv n).1) _)
      nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (((orb 0).1 - xLo) / (γ * f tStar))
  linarith [(div_lt_iff₀ (mul_pos hγ hc1)).mp hK, hdec K, (hinv K).1]

private lemma transfer_orbit_snap {u₀ γ : ℝ} (hu0 : 1 ≤ u₀)
    (hcos1 : Real.cos (2 * Real.pi * (u₀ + 1 / 2)) = 0)
    (hQ1 : |panocCEQ (u₀ + 1 / 2)| = panocCEQ0)
    (hγ : 0 < γ) (hγ0 : γ ≤ panocCEGamma0)
    {orb : ℕ → ℝ × ℝ}
    (hstep : ∀ k, orb (k + 1) = ((orb k).1 - γ * panocCEHx (orb k).1 (orb k).2,
      (orb k).2 - γ * panocCEHy (orb k).1 (orb k).2))
    (hinv : ∀ k, 1 / (u₀ + 1 / 2) < (orb k).1 ∧ (orb k).1 < 1 / u₀) :
    ∃ K : ℕ, (orb (K + 1)).1 - 1 / (u₀ + 1 / 2) ≤
      ‖(mkZ (orb K).1 (orb K).2 0 - γ • gradient panocCEPhi (mkZ (orb K).1 (orb K).2 0)) -
        mkZ (orb K).1 (orb K).2 0‖ := by
  classical
  set u₁ := u₀ + 1 / 2; set xLo := 1 / u₁; set xHi := 1 / u₀
  have hxLo : 0 < xLo := by dsimp [xLo, u₁]; positivity
  have hxHi : 0 < xHi := by dsimp [xHi]; positivity
  have hxLo_inv : xLo⁻¹ = u₁ := by dsimp [xLo]; rw [one_div, inv_inv]
  have hanti : ∀ k, (orb (k + 1)).1 ≤ (orb k).1 := fun k ↦ by
    rw [hstep k]; dsimp only; nlinarith [panocCEHx_nonneg (orb k).1 (orb k).2]
  have hQ_cont : ContinuousAt (fun x : ℝ ↦ |panocCEQ x⁻¹|) xLo :=
    (continuous_abs.comp continuous_panocCEQ).continuousAt.comp (continuousAt_inv₀ hxLo.ne')
  have hev_Q : ∀ᶠ x in 𝓝 xLo, panocCEQ0 / 2 < |panocCEQ x⁻¹| :=
    hQ_cont.eventually (Ioi_mem_nhds (by
      change panocCEQ0 / 2 < |panocCEQ xLo⁻¹|; rw [hxLo_inv, hQ1]; linarith [panocCEQ0_pos]))
  rcases Metric.nhds_basis_ball.eventually_iff.mp hev_Q with ⟨ε₁, hε₁, hballQ⟩
  set xMid : ℝ := 1 / (u₀ + 1 / 4)
  have hxLo_lt_Mid : xLo < xMid :=
    one_div_lt_one_div_of_lt (by positivity) (show u₀ + 1 / 4 < u₁ by dsimp [u₁]; linarith)
  set ε : ℝ := min (ε₁ / 2) ((xMid - xLo) / 2)
  have hε : 0 < ε := lt_min (half_pos hε₁) (by linarith)
  obtain ⟨k₀, hk₀⟩ := transfer_orbit_reach hu0 hcos1 hγ (fun k ↦ by rw [hstep k]) hinv hε
  by_contra hall; push Not at hall
  set c2 := Real.exp (-u₁) * (16 / xHi ^ 4)
  have hc2 : 0 < c2 := by dsimp [c2]; positivity
  set c3 := γ * ((1 / 4 : ℝ) * Real.exp (-u₁) * panocCEQ0)
  have hc3 : 0 < c3 := mul_pos hγ (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos)
  let a : ℕ → ℝ := fun n ↦ (orb (k₀ + n)).1 - xLo
  let r : ℕ → ℝ := fun n ↦ |(orb (k₀ + n)).2| + 1
  have hxk_le : ∀ n, (orb (k₀ + n)).1 ≤ xLo + ε := fun n ↦ by
    induction n with
    | zero => exact hk₀
    | succ j ih => exact (hanti (k₀ + j)).trans ih
  have ha_pos : ∀ n, 0 < a n := fun n ↦ sub_pos.mpr (hinv (k₀ + n)).1
  have ha_step : ∀ n, 1 / a n + γ * c2 ≤ 1 / a (n + 1) := fun n ↦ by
    set x := (orb (k₀ + n)).1; set y := (orb (k₀ + n)).2
    have hx_gt : xLo < x := (hinv (k₀ + n)).1
    have hx_lt : x < xHi := (hinv (k₀ + n)).2
    have hx_pos : 0 < x := hxLo.trans hx_gt
    have hx_le_mid : x ≤ xMid :=
      (hxk_le n).trans (by linarith [min_le_right (ε₁ / 2) ((xMid - xLo) / 2)])
    have hu_ge : u₀ + 1 / 4 ≤ x⁻¹ := by
      have := inv_anti₀ hx_pos hx_le_mid; rwa [show xMid⁻¹ = u₀ + 1 / 4 by simp [xMid]] at this
    have hu_lt : x⁻¹ < u₁ := by
      have := inv_strictAnti₀ hxLo hx_gt; rwa [hxLo_inv] at this
    have hsin_lb : 4 * (u₁ - x⁻¹) ≤ |Real.cos (2 * Real.pi * x⁻¹)| := by
      rw [abs_cos_eq_abs_sin_sub hcos1]
      have hjm := Real.mul_le_sin (by nlinarith [Real.pi_pos])
        (show 2 * Real.pi * (u₁ - x⁻¹) ≤ Real.pi / 2 by dsimp [u₁]; nlinarith [Real.pi_pos])
      rw [show 2 / Real.pi * (2 * Real.pi * (u₁ - x⁻¹)) = 4 * (u₁ - x⁻¹) by
        field_simp [Real.pi_ne_zero]; ring] at hjm
      exact hjm.trans (le_abs_self _)
    have hu_sub : (x - xLo) / xHi ^ 2 ≤ u₁ - x⁻¹ := by
      have hrew : u₁ - x⁻¹ = (x - xLo) / (x * xLo) := by
        rw [← hxLo_inv]; field_simp [hx_pos.ne', hxLo.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx_gt.le) (mul_pos hx_pos hxLo) (by nlinarith)
    have hHx_lb : c2 * (a n) ^ 2 ≤ panocCEHx x y := by
      have hcos_sq : 16 / xHi ^ 4 * (a n) ^ 2 ≤ (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 := by
        have hlin : 4 * ((a n) / xHi ^ 2) ≤ |Real.cos (2 * Real.pi * x⁻¹)| := by
          dsimp only [a]; linarith
        have hsq' := pow_le_pow_left₀ (by positivity) hlin 2
        rw [sq_abs] at hsq'
        exact (show 16 / xHi ^ 4 * (a n) ^ 2 = (4 * (a n / xHi ^ 2)) ^ 2 by ring).trans_le hsq'
      have hexp_ge : Real.exp (-u₁) ≤ (x⁻¹) ^ 2 * Real.exp (-x⁻¹) := by
        have hu1 : 1 ≤ (x⁻¹) ^ 2 := by nlinarith [show (1 : ℝ) ≤ x⁻¹ by linarith]
        have he : Real.exp (-u₁) ≤ Real.exp (-x⁻¹) := Real.exp_le_exp.mpr (by linarith)
        calc Real.exp (-u₁) = 1 * Real.exp (-u₁) := (one_mul _).symm
          _ ≤ (x⁻¹) ^ 2 * Real.exp (-x⁻¹) := mul_le_mul hu1 he (Real.exp_pos _).le (by positivity)
      have hmul := mul_le_mul hexp_ge hcos_sq (by positivity) (by positivity)
      have hassoc : c2 * (a n) ^ 2 = Real.exp (-u₁) * (16 / xHi ^ 4 * (a n) ^ 2) := by
        dsimp [c2]; ring
      exact hassoc.trans_le (hmul.trans (panocCEHx_lower_of_pos hx_pos y))
    have ha_diff : a (n + 1) ≤ a n - γ * c2 * (a n) ^ 2 := by
      dsimp only [a]; rw [show k₀ + (n + 1) = k₀ + n + 1 by omega, hstep]; dsimp only; nlinarith
    have ha_le : a (n + 1) ≤ a n := by
      dsimp only [a]; rw [show k₀ + (n + 1) = k₀ + n + 1 by omega]; linarith [hanti (k₀ + n)]
    exact inv_step_ge (ha_pos n) (ha_pos (n + 1)) hγ hc2 ha_le ha_diff
  have ha_inv : ∀ n : ℕ, (n : ℝ) * (γ * c2) < 1 / a n := fun n ↦ by
    induction n with
    | zero => simpa using one_div_pos.mpr (ha_pos 0)
    | succ j ih => push_cast; linarith [ha_step j]
  have hr_cube : ∀ n : ℕ, (r n) ^ 3 ≤ (r 0) ^ 3 + 2 * (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ j ih =>
      push_cast
      have hrj : 1 ≤ r j := by dsimp [r]; linarith [abs_nonneg (orb (k₀ + j)).2]
      have hstep_y : |(orb (k₀ + j + 1)).2 - (orb (k₀ + j)).2| ≤ γ / (4 * (r j) ^ 2) := by
        rw [hstep (k₀ + j)]; dsimp only
        rw [show (orb (k₀ + j)).2 - γ * panocCEHy (orb (k₀ + j)).1 (orb (k₀ + j)).2 -
            (orb (k₀ + j)).2 = -(γ * panocCEHy (orb (k₀ + j)).1 (orb (k₀ + j)).2) by ring,
          abs_neg, abs_mul, abs_of_pos hγ]
        have hr_sq : (r j) ^ 2 ≤ 2 * (1 + (orb (k₀ + j)).2 ^ 2) := by
          dsimp [r]; nlinarith [sq_nonneg (|(orb (k₀ + j)).2| - 1), sq_abs (orb (k₀ + j)).2]
        have hdiv : (1 / 8 : ℝ) / (1 + (orb (k₀ + j)).2 ^ 2) ≤ (1 / 4 : ℝ) / (r j) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hmul_div : γ * ((1 / 4 : ℝ) / (r j) ^ 2) = γ / (4 * (r j) ^ 2) := by
          field_simp [show r j ≠ 0 by linarith]
        exact (mul_le_mul_of_nonneg_left ((abs_panocCEHy_le_div _ _).trans hdiv) hγ.le).trans_eq
          hmul_div
      have hr_next : r (j + 1) ≤ r j + γ / (4 * (r j) ^ 2) := by
        dsimp only [r]
        have := abs_sub_abs_le_abs_sub (orb (k₀ + (j + 1))).2 (orb (k₀ + j)).2
        rw [show k₀ + (j + 1) = k₀ + j + 1 by omega] at this ⊢; linarith
      have hrn_nn : 0 ≤ r (j + 1) := by dsimp [r]; positivity
      have hcb := cube_step_le_two hrj hγ hγ0 rfl hr_next hrn_nn
      linarith
  have hcontra : ∀ n : ℕ, 1 ≤ n → (c3 * γ * c2) ^ 3 * (n : ℝ) < ((r 0) ^ 3 + 2) ^ 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hres_lb : c3 / (r n) ^ 2 ≤
        ‖(mkZ (orb (k₀ + n)).1 (orb (k₀ + n)).2 0 -
            γ • gradient panocCEPhi (mkZ (orb (k₀ + n)).1 (orb (k₀ + n)).2 0)) -
          mkZ (orb (k₀ + n)).1 (orb (k₀ + n)).2 0‖ := by
      set z := mkZ (orb (k₀ + n)).1 (orb (k₀ + n)).2 0
      rw [show (z - γ • gradient panocCEPhi z) - z = -(γ • gradient panocCEPhi z) by abel, norm_neg]
      have hc1 := abs_coord_le_norm (γ • gradient panocCEPhi z) 1
      have hg1 : (γ • gradient panocCEPhi z) 1 =
          γ * panocCEHy (orb (k₀ + n)).1 (orb (k₀ + n)).2 := by
        rw [PiLp.smul_apply, smul_eq_mul, gradient_panocCEPhi_eq, panocCEGrad_apply]
        change γ * (panocCEHy (z 0) (z 1) + (z 2) ^ 2 * z 1) = _
        change γ * (panocCEHy (orb (k₀ + n)).1 (orb (k₀ + n)).2 + (0 : ℝ) ^ 2 * _) = _; ring
      rw [hg1, abs_mul, abs_of_pos hγ] at hc1
      refine le_trans ?_ hc1
      have hxpos : 0 < (orb (k₀ + n)).1 := hxLo.trans (hinv (k₀ + n)).1
      have hQgt : panocCEQ0 / 2 < |panocCEQ ((orb (k₀ + n)).1)⁻¹| := hballQ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (hinv (k₀ + n)).1)]
        linarith [hxk_le n, min_le_left (ε₁ / 2) ((xMid - xLo) / 2)])
      have hexp : Real.exp (-u₁) ≤ Real.exp (-((orb (k₀ + n)).1)⁻¹) :=
        Real.exp_le_exp.mpr (by
          have := inv_strictAnti₀ hxLo (hinv (k₀ + n)).1; rw [hxLo_inv] at this; linarith)
      have hden : 1 + (orb (k₀ + n)).2 ^ 2 ≤ (r n) ^ 2 := by
        dsimp [r]; nlinarith [abs_nonneg (orb (k₀ + n)).2, sq_abs (orb (k₀ + n)).2]
      rw [panocCEHy_apply, ite_eq_right (not_le.mpr hxpos)]
      dsimp only [c3]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (orb (k₀ + n)).2 ^ 2), abs_mul,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _),
        mul_div_assoc]
      have hQpos := panocCEQ0_pos
      refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        hden).trans (div_le_div_of_nonneg_right ?_ (by positivity))) hγ.le
      have := mul_le_mul hexp hQgt.le (by positivity) (Real.exp_pos _).le; linarith
    have ha_ub : a (n + 1) < 1 / ((n : ℝ) * (γ * c2)) := by
      have h1 : a n < 1 / ((n : ℝ) * (γ * c2)) := by
        rw [lt_div_iff₀ (mul_pos hn_pos (mul_pos hγ hc2))]
        linarith [(lt_div_iff₀ (ha_pos n)).mp (ha_inv n)]
      have h2 : a (n + 1) ≤ a n := by
        dsimp only [a]; rw [show k₀ + (n + 1) = k₀ + n + 1 by omega]; linarith [hanti (k₀ + n)]
      linarith
    have hchain : c3 / (r n) ^ 2 < 1 / ((n : ℝ) * (γ * c2)) :=
      hres_lb.trans_lt ((hall (k₀ + n)).trans_le ha_ub.le)
    exact contra_cube_n_bound (by dsimp [r]; positivity)
      (by dsimp [r]; linarith [abs_nonneg (orb (k₀ + n)).2]) hn_ge1 hc2 hc3 hγ (hr_cube n) hchain
  obtain ⟨M, hM⟩ := exists_nat_gt (((r 0) ^ 3 + 2) ^ 2 / (c3 * γ * c2) ^ 3)
  have h1 := hcontra (max M 1) (le_max_right _ _)
  have h2 : ((r 0) ^ 3 + 2) ^ 2 < (c3 * γ * c2) ^ 3 * ((max M 1 : ℕ) : ℝ) := by
    have hpos3 := pow_pos (mul_pos (mul_pos hc3 hγ) hc2) 3
    have hlt := (div_lt_iff₀ hpos3).mp hM
    have hle : (M : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left M 1)
    nlinarith
  linarith

private lemma transfer_seg {u₀ γ : ℝ} (hu0 : 1 ≤ u₀)
    (hcos0 : Real.cos (2 * Real.pi * u₀) = 0)
    (hcos1 : Real.cos (2 * Real.pi * (u₀ + 1 / 2)) = 0)
    (hQ0 : |panocCEQ u₀| = panocCEQ0) (hQ1 : |panocCEQ (u₀ + 1 / 2)| = panocCEQ0)
    (hγ : 0 < γ) (hγ0 : γ ≤ panocCEGamma0)
    (hsq : 4 * γ < ((7 / 8 : ℝ) * (1 / (u₀ + 1 / 2))) ^ 2) (yStart : ℝ) :
    let xHi := 1 / u₀; let xLo := 1 / (u₀ + 1 / 2)
    ∃ (N : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (yEnd : ℝ),
      pts 0 = (mkZ xHi yStart 0, γ) ∧
      pts N = (mkZ xLo yEnd 0, γ) ∧
      PanocCEValidSeg N pts ∧
      (∀ i ≤ N, (pts i).2 = γ ∧ xLo ≤ (pts i).1 0 ∧ (pts i).1 0 ≤ xHi ∧ (pts i).1 2 = 0) ∧
      (∀ i < N, |(pts (i + 1)).1 1 - (pts i).1 1| ≤ γ) := by
  intro xHi xLo
  have hxLo : 0 < xLo := by dsimp [xLo]; positivity
  have hxHi : 0 < xHi := by dsimp [xHi]; positivity
  have hLo_lt_Hi : xLo < xHi := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hHx_Hi : ∀ y, panocCEHx xHi y = 0 := fun y ↦ by
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr hxHi), show xHi⁻¹ = u₀ by simp [xHi], hcos0]
    ring
  have hHx_Lo : ∀ y, panocCEHx xLo y = 0 := fun y ↦ by
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr hxLo),
      show xLo⁻¹ = u₀ + 1 / 2 by simp [xLo], hcos1]
    ring
  have hsq_of_ge : ∀ {x : ℝ}, xLo ≤ x → 4 * γ < ((7 / 8 : ℝ) * x) ^ 2 := fun hle ↦
    hsq.trans_le (by nlinarith)
  set z0 := mkZ xHi yStart 0
  set zBar0 := z0 - γ • gradient panocCEPhi z0
  set δ0 := min ‖zBar0 - z0‖ ((xHi - xLo) / 2)
  have hnorm0_pos : 0 < ‖zBar0 - z0‖ := by
    rw [show zBar0 - z0 = -(γ • gradient panocCEPhi z0) by dsimp [zBar0]; abel, norm_neg]
    have hc1 := abs_coord_le_norm (γ • gradient panocCEPhi z0) 1
    have hg1 : (γ • gradient panocCEPhi z0) 1 = γ * panocCEHy xHi yStart := by
      rw [PiLp.smul_apply, smul_eq_mul, gradient_panocCEPhi_eq, panocCEGrad_apply]
      change γ * (panocCEHy (z0 0) (z0 1) + (z0 2) ^ 2 * z0 1) = _
      change γ * (panocCEHy xHi yStart + (0 : ℝ) ^ 2 * yStart) = _; ring
    rw [hg1, abs_mul, abs_of_pos hγ] at hc1
    have hHy0 : 0 < |panocCEHy xHi yStart| := by
      rw [panocCEHy_apply, ite_eq_right (not_le.mpr hxHi), show xHi⁻¹ = u₀ by simp [xHi],
        abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _), hQ0,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + yStart ^ 2)]
      exact div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos) (by positivity)
    exact lt_of_lt_of_le (mul_pos hγ hHy0) hc1
  have hδ0_pos : 0 < δ0 := lt_min hnorm0_pos (by linarith)
  have hδ0_le_half : δ0 ≤ (xHi - xLo) / 2 := min_le_right _ _
  let orb : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (xHi - δ0, yStart - γ * panocCEHy xHi yStart)
    (fun _ p ↦ (p.1 - γ * panocCEHx p.1 p.2, p.2 - γ * panocCEHy p.1 p.2)) k
  have horb_inv : ∀ k, xLo < (orb k).1 ∧ (orb k).1 < xHi := fun k ↦ by
    induction k with
    | zero => exact ⟨by dsimp [orb]; linarith, by dsimp [orb]; linarith⟩
    | succ n ih =>
      refine ⟨panocCEStep_no_overshoot hγ hγ0 (hHx_Lo _) ih.1, ?_⟩
      change (orb n).1 - γ * panocCEHx (orb n).1 (orb n).2 < xHi
      nlinarith [panocCEHx_nonneg (orb n).1 (orb n).2, ih.2]
  obtain ⟨K, hK⟩ := transfer_orbit_snap hu0 hcos1 hQ1 hγ hγ0 (fun _ ↦ rfl) horb_inv
  let pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ := fun i ↦
    if i = 0 then (mkZ xHi yStart 0, γ)
    else if i ≤ K + 1 then (mkZ (orb (i - 1)).1 (orb (i - 1)).2 0, γ)
    else (mkZ xLo (orb (K + 1)).2 0, γ)
  have hpts_mid : ∀ j ≤ K, pts (j + 1) = (mkZ (orb j).1 (orb j).2 0, γ) := fun j hj ↦ by
    dsimp only [pts]; rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_left (by omega),
      Nat.add_sub_cancel]
  have hpts_end : pts (K + 2) = (mkZ xLo (orb (K + 1)).2 0, γ) := by
    dsimp only [pts]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨K + 2, pts, (orb (K + 1)).2, rfl, hpts_end, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [panocCEValidSeg_iff]; intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [show pts 0 = (mkZ xHi yStart 0, γ) from rfl, hpts_mid 0 (Nat.zero_le K)]
      have hst := panocCEValidStep_plane (x := xHi) (y := yStart) (γ := γ) (γ' := γ) (δ := δ0)
        hγ hγ0 hγ hxHi (hsq_of_ge hLo_lt_Hi.le) hδ0_pos.le (min_le_left _ _)
        (by rw [hHx_Hi, mul_zero, sub_zero]; linarith) (Or.inl rfl)
      have hx_orb0 : xHi - γ * panocCEHx xHi yStart - δ0 = (orb 0).1 := by
        change xHi - γ * panocCEHx xHi yStart - δ0 = xHi - δ0
        rw [hHx_Hi, mul_zero, sub_zero]
      have hy_orb0 : yStart - γ * panocCEHy xHi yStart = (orb 0).2 := rfl
      rw [hx_orb0, hy_orb0] at hst; exact hst
    · by_cases hik : i ≤ K
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        rw [hpts_mid j (by omega), hpts_mid (j + 1) (by omega)]
        have hst := panocCEValidStep_plane (x := (orb j).1) (y := (orb j).2) (γ := γ) (γ' := γ)
          (δ := 0) hγ hγ0 hγ (hxLo.trans (horb_inv j).1) (hsq_of_ge (horb_inv j).1.le)
          le_rfl (norm_nonneg _)
          (by rw [sub_zero]; exact hxLo.trans (panocCEStep_no_overshoot hγ hγ0 (hHx_Lo _)
            (horb_inv j).1))
          (Or.inl rfl)
        have hx_orb : (orb j).1 - γ * panocCEHx (orb j).1 (orb j).2 - 0 = (orb (j + 1)).1 := by
          rw [sub_zero]
        have hy_orb : (orb j).2 - γ * panocCEHy (orb j).1 (orb j).2 = (orb (j + 1)).2 := rfl
        rw [hx_orb, hy_orb] at hst; exact hst
      · have hiK : i = K + 1 := by omega
        subst hiK; rw [hpts_mid K le_rfl, hpts_end]
        have hst := panocCEValidStep_plane (x := (orb K).1) (y := (orb K).2) (γ := γ) (γ' := γ)
          (δ := (orb (K + 1)).1 - xLo) hγ hγ0 hγ (hxLo.trans (horb_inv K).1)
          (hsq_of_ge (horb_inv K).1.le) (sub_nonneg.mpr (horb_inv (K + 1)).1.le) hK
          (by have : (orb (K + 1)).1 = (orb K).1 - γ * panocCEHx (orb K).1 (orb K).2 := rfl
              linarith)
          (Or.inl rfl)
        have hx_eq : (orb K).1 - γ * panocCEHx (orb K).1 (orb K).2 -
            ((orb (K + 1)).1 - xLo) = xLo := by
          have : (orb (K + 1)).1 = (orb K).1 - γ * panocCEHx (orb K).1 (orb K).2 := rfl; linarith
        have hy_eq : (orb K).2 - γ * panocCEHy (orb K).1 (orb K).2 = (orb (K + 1)).2 := rfl
        rw [hx_eq, hy_eq] at hst; exact hst
  · dsimp only [pts]; split_ifs with h1 h2
    · exact ⟨rfl, hLo_lt_Hi.le, le_rfl, rfl⟩
    · exact ⟨rfl, (horb_inv (i - 1)).1.le, (horb_inv (i - 1)).2.le, rfl⟩
    · exact ⟨rfl, le_rfl, hLo_lt_Hi.le, rfl⟩
  · have hdy : ∀ x y, |y - γ * panocCEHy x y - y| ≤ γ := fun x y ↦ by
      rw [show y - γ * panocCEHy x y - y = -(γ * panocCEHy x y) by ring,
        abs_neg, abs_mul, abs_of_pos hγ]
      nlinarith [abs_panocCEHy_le_one_div_eight x y]
    by_cases hi0 : i = 0
    · subst hi0; rw [show pts 0 = (mkZ xHi yStart 0, γ) from rfl, hpts_mid 0 (Nat.zero_le K)]
      exact hdy xHi yStart
    · by_cases hik : i ≤ K
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        rw [hpts_mid j (by omega), hpts_mid (j + 1) (by omega)]
        exact hdy (orb j).1 (orb j).2
      · have hiK : i = K + 1 := by omega
        subst hiK; rw [hpts_mid K le_rfl, hpts_end]
        exact hdy (orb K).1 (orb K).2

private lemma discrete_ivt_crossing {f : ℕ → ℝ} {M : ℕ} (h0 : 0 < f 0) (hM : f M ≤ 0) :
    ∃ j < M, 0 < f j ∧ f (j + 1) ≤ 0 := by
  classical
  by_contra hall; push Not at hall
  have hpos : ∀ k ≤ M, 0 < f k := fun k ↦ by
    induction k with
    | zero => intro _; exact h0
    | succ n ih => intro hn; exact hall n (by omega) (ih (by omega))
  linarith [hpos M le_rfl]

private lemma round_seg (m : ℕ) (y₀ : ℝ) :
    ∃ (N : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (j : ℕ) (y₁ : ℝ),
      1 ≤ N ∧ j < N ∧
      pts 0 = (mkZ (panocCEXOut m) y₀ 0, panocCEGammaSeq m) ∧
      pts N = (mkZ (panocCEXOut (m + 1)) y₁ 0, panocCEGammaSeq (m + 1)) ∧
      PanocCEValidSeg N pts ∧
      (∀ i ≤ N, (pts i).2 = panocCEGammaSeq m ∨ (pts i).2 = panocCEGammaSeq (m + 1)) ∧
      panocCEXIn m ≤ (pts j).1 0 ∧ (pts j).1 0 ≤ panocCEXOut m ∧
      |(pts j).1 1| ≤ panocCEGammaSeq m ∧ (pts j).1 2 = 0 := by
  obtain ⟨NA, pA, yA, hA0, hAN, hAv, hAγ, hAR⟩ := panocCE_outward_lane_seg m y₀
  obtain ⟨pB1, yB1, hB10, hB11, hB1v, hB1γ, hyB1⟩ := panocCE_halving_step_seg m hAR
  have hγ_lt : panocCEGammaSeq (m + 1) < panocCEGammaSeq m := by
    rw [panocCEGammaSeq_succ]; linarith [panocCEGammaSeq_pos m]
  have hxIn_eq : 1 / (((m : ℝ) + 5 / 4) + 1 / 2) = panocCEXIn m := by
    rw [panocCEXIn_apply]; ring_nf
  have hxOut1_eq : 1 / (((m : ℝ) + 7 / 4) + 1 / 2) = panocCEXOut (m + 1) := by
    rw [panocCEXOut_apply]; push_cast; ring_nf
  have hsq1 : 4 * panocCEGammaSeq (m + 1) <
      ((7 / 8 : ℝ) * (1 / (((m : ℝ) + 5 / 4) + 1 / 2))) ^ 2 := by
    rw [hxIn_eq]; have := four_mul_panocCEGammaSeq_lt_sq m; have := panocCEXOut_succ_lt_panocCEXIn m
    have := panocCEXOut_pos (m + 1); nlinarith
  obtain ⟨NB, pB, yB, hB0, hBN, hBv, hBinv, hBdy⟩ := transfer_seg (u₀ := (m : ℝ) + 5 / 4)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (panocCE_sin_cos_add_five_fourths m).2.1
    (by rw [show ((m : ℝ) + 5 / 4) + 1 / 2 = (m : ℝ) + 7 / 4 by ring]
        exact (panocCE_sin_cos_add_seven_fourths m).2.1)
    (by rw [panocCEQ_add_five_fourths, abs_of_pos panocCEQ0_pos])
    (by rw [show ((m : ℝ) + 5 / 4) + 1 / 2 = (m : ℝ) + 7 / 4 by ring, panocCEQ_add_seven_fourths,
      abs_neg, abs_of_pos panocCEQ0_pos])
    (panocCEGammaSeq_pos (m + 1)) (panocCEGammaSeq_le_gamma0 (m + 1)) hsq1 yB1
  obtain ⟨NC, pC, yC, hC0, hCN, hCv, hCinv, hCdy, hyC⟩ := panocCE_return_lane_seg m yB
  have hsq2 : 4 * panocCEGammaSeq (m + 1) <
      ((7 / 8 : ℝ) * (1 / (((m : ℝ) + 7 / 4) + 1 / 2))) ^ 2 := by
    rw [hxOut1_eq]; linarith [four_mul_panocCEGammaSeq_lt_sq m]
  obtain ⟨ND, pD, yD, hD0, hDN, hDv, hDinv, _⟩ := transfer_seg (u₀ := (m : ℝ) + 7 / 4)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (panocCE_sin_cos_add_seven_fourths m).2.1
    (by rw [show ((m : ℝ) + 7 / 4) + 1 / 2 = ((m + 1 : ℕ) : ℝ) + 5 / 4 by push_cast; ring]
        exact (panocCE_sin_cos_add_five_fourths (m + 1)).2.1)
    (by rw [panocCEQ_add_seven_fourths, abs_neg, abs_of_pos panocCEQ0_pos])
    (by rw [show ((m : ℝ) + 7 / 4) + 1 / 2 = ((m + 1 : ℕ) : ℝ) + 5 / 4 by push_cast; ring,
      panocCEQ_add_five_fourths, abs_of_pos panocCEQ0_pos])
    (panocCEGammaSeq_pos (m + 1)) (panocCEGammaSeq_le_gamma0 (m + 1)) hsq2 yC
  have hB0' : pB 0 = (mkZ (panocCEXOut m) yB1 0, panocCEGammaSeq (m + 1)) := by
    rw [panocCEXOut_apply]; exact hB0
  have hBN' : pB NB = (mkZ (panocCEXIn m) yB 0, panocCEGammaSeq (m + 1)) := by
    rwa [hxIn_eq] at hBN
  have hD0' : pD 0 = (mkZ (panocCEXIn m) yC 0, panocCEGammaSeq (m + 1)) := by
    rw [panocCEXIn_apply]; exact hD0
  have hDN' : pD ND = (mkZ (panocCEXOut (m + 1)) yD 0, panocCEGammaSeq (m + 1)) := by
    rwa [hxOut1_eq] at hDN
  let pBC := panocCEConcatSeg NB pB pC
  have hBC := panocCEValidSeg_concat hBv hCv (hBN'.trans hC0.symm)
  obtain ⟨jBC, hjBC_lt, hjBC_pos, hjBC_le⟩ := discrete_ivt_crossing
    (f := fun k ↦ (pBC k).1 1) (M := NB + NC)
    (by change 0 < (panocCEConcatSeg NB pB pC 0).1 1; rw [hBC.2.1, hB0']; exact hyB1)
    (by change (panocCEConcatSeg NB pB pC (NB + NC)).1 1 ≤ 0; rw [hBC.2.2, hCN]; exact hyC)
  have hjBC_prop : panocCEXIn m ≤ (pBC jBC).1 0 ∧ (pBC jBC).1 0 ≤ panocCEXOut m ∧
      |(pBC jBC).1 1| ≤ panocCEGammaSeq m ∧ (pBC jBC).1 2 = 0 := by
    have hdy_BC : |(pBC (jBC + 1)).1 1 - (pBC jBC).1 1| ≤ panocCEGammaSeq (m + 1) := by
      simp only [pBC, panocCEConcatSeg_apply]
      by_cases hlt : jBC < NB
      · rw [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt)]; exact hBdy jBC hlt
      · by_cases heq : jBC = NB
        · subst heq
          rw [ite_eq_left le_rfl, ite_eq_right (by omega), Nat.add_sub_cancel_left, hBN', ← hC0]
          exact hCdy 0 (by omega)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            show jBC + 1 - NB = (jBC - NB) + 1 by omega]
          exact hCdy (jBC - NB) (by omega)
    have habs_y : |(pBC jBC).1 1| ≤ panocCEGammaSeq m := by
      rw [abs_of_pos hjBC_pos]; linarith [(abs_le.mp hdy_BC).1]
    simp only [pBC, panocCEConcatSeg_apply] at habs_y ⊢
    by_cases hle : jBC ≤ NB
    · rw [ite_eq_left hle] at habs_y ⊢
      have hbi := hBinv jBC hle
      exact ⟨hxIn_eq ▸ hbi.2.1, by rw [panocCEXOut_apply]; exact hbi.2.2.1, habs_y, hbi.2.2.2⟩
    · rw [ite_eq_right hle] at habs_y ⊢
      have hci := hCinv (jBC - NB) (by omega)
      exact ⟨hci.2.1.ge, hci.2.1.le.trans (panocCEXIn_lt_panocCEXOut m).le, habs_y, hci.2.2⟩
  let pAB1 := panocCEConcatSeg NA pA pB1
  have hAB1 := panocCEValidSeg_concat hAv hB1v (hAN.trans hB10.symm)
  let pBCD := panocCEConcatSeg (NB + NC) pBC pD
  have hBCD := panocCEValidSeg_concat hBC.1 hDv (hBC.2.2.trans (hCN.trans hD0'.symm))
  let pAll := panocCEConcatSeg (NA + 1) pAB1 pBCD
  have hAll := panocCEValidSeg_concat hAB1.1 hBCD.1 (hAB1.2.2.trans (hB11.trans (hB0'.symm.trans
    (hBC.2.1.symm.trans hBCD.2.1.symm))))
  refine ⟨NA + 1 + (NB + NC + ND), pAll, NA + 1 + jBC, yD, by omega, by omega,
    hAll.2.1.trans (hAB1.2.1.trans hA0), hAll.2.2.trans (hBCD.2.2.trans hDN'), hAll.1,
    fun i hi ↦ ?_, ?_⟩
  · simp only [pAll, pAB1, pBCD, pBC, panocCEConcatSeg_apply]; split_ifs with h1 h2 h3 h4
    · exact Or.inl (hAγ i h2)
    · exact hB1γ (i - NA) (by omega)
    · exact Or.inr (hBinv (i - (NA + 1)) h4).1
    · exact Or.inr (hCinv (i - (NA + 1) - NB) (by omega)).1
    · exact Or.inr (hDinv (i - (NA + 1) - (NB + NC)) (by omega)).1
  · have hat : pAll (NA + 1 + jBC) = pBC jBC := by
      simp only [pAll, pBCD, panocCEConcatSeg_apply]
      by_cases hj0 : jBC = 0
      · subst hj0; simp only [add_zero, le_refl, ↓reduceIte]
        exact hAB1.2.2.trans (hB11.trans (hB0'.symm.trans hBC.2.1.symm))
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left (by omega)]
    rw [hat]; exact hjBC_prop

/-- **Counterexample to Proposition A.1 (`prop:PANOC`, `TeX/Text/FB/PANOC.tex:69-77`)**:
There exists an unconstrained composite problem `(Q)` on `EuclideanSpace ℝ (Fin 3)` satisfying
every hypothesis of Assumption 2 (`ass:PANOC`), together with an unbounded `PANOC+` iterate
sequence (`IsPanocPlusSeq`) and a strictly monotone subsequence `φSub` along which
`z (φSub m) → 0` and `γ k → 0`, while `0` is NOT a stationary point of `ω = φ + ψ`. -/
theorem errata_prop_panoc_counterexample :
    ∃ (γ₀ Δ α β : ℝ)
      (z zBar d : ℕ → EuclideanSpace ℝ (Fin 3)) (γ τ : ℕ → ℝ) (φSub : ℕ → ℕ),
      ContDiff ℝ 1 panocCEPhi ∧
      LocallyLipschitz (gradient panocCEPhi) ∧
      IsProperPotential panocCEPsi ∧
      LowerSemicontinuous panocCEPsi ∧
      IsHighOrderProxBounded panocCEPsi 2 ∧
      (∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj panocCEPhi panocCEPsi w) ∧
      IsPanocPlusSeq panocCEPhi panocCEPsi γ₀ Δ α β z zBar d γ τ ∧
      StrictMono φSub ∧
      Tendsto (z ∘ φSub) atTop (𝓝 0) ∧
      Tendsto γ atTop (𝓝 0) ∧
      ¬ IsStationary (compositeObj panocCEPhi panocCEPsi) 0 := by
  classical
  choose roundN roundPts roundJ roundY hrN hrJ hr0 hrEnd hrValid hrγ hrXlo hrXhi hrY hrZ2
    using round_seg
  let yAt : ℕ → ℝ := fun m ↦ Nat.rec 0 (fun k y ↦ roundY k y) m
  let T : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun k t ↦ t + roundN k (yAt k)) m
  have hT_succ : ∀ m, T (m + 1) = T m + roundN m (yAt m) := fun _ ↦ rfl
  have hT_mono : StrictMono T := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hT_succ]; have := hrN m (yAt m); omega
  have hT_ge : ∀ m, m ≤ T m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ k ih => rw [hT_succ]; have := hrN k (yAt k); omega
  have hex_round : ∀ k, ∃ m, k < T (m + 1) := fun k ↦ ⟨k, by have := hT_ge (k + 1); omega⟩
  let roundOf : ℕ → ℕ := fun k ↦ Nat.find (hex_round k)
  have hR_lt : ∀ k, k < T (roundOf k + 1) := fun k ↦ Nat.find_spec (hex_round k)
  have hR_le : ∀ k, T (roundOf k) ≤ k := fun k ↦ by
    cases h : roundOf k with
    | zero => simp [T]
    | succ m =>
      have hmin := Nat.find_min (hex_round k) (show m < roundOf k by omega)
      omega
  have hR_eq : ∀ {k m : ℕ}, T m ≤ k → k < T (m + 1) → roundOf k = m := fun {k m} h1 h2 ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : T (roundOf k + 1) ≤ T m := hT_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith [hR_lt k]
    · have : T (m + 1) ≤ T (roundOf k) := hT_mono.monotone (Nat.succ_le_of_lt hgt)
      linarith [hR_le k]
  let gSeq : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun k ↦ roundPts (roundOf k) (yAt (roundOf k)) (k - T (roundOf k))
  let z : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ (gSeq k).1
  let γ : ℕ → ℝ := fun k ↦ (gSeq k).2
  let zBar : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ z k - γ k • gradient panocCEPhi (z k)
  let d : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 0 then 0 else z k - z (k - 1)
  let τ : ℕ → ℝ := fun _ ↦ 1
  let φSub : ℕ → ℕ := fun m ↦ T m + roundJ m (yAt m)
  have hgStep : ∀ k, PanocCEValidStep (z k) (γ k) (z (k + 1)) (γ (k + 1)) := fun k ↦ by
    have h1 : T (roundOf k) ≤ k := hR_le k
    have h2 : k < T (roundOf k + 1) := hR_lt k
    set m := roundOf k
    have hi : k - T m < roundN m (yAt m) := by rw [hT_succ] at h2; omega
    have hv := (panocCEValidSeg_iff.mp (hrValid m (yAt m))) (k - T m) hi
    have hcur : gSeq k = roundPts m (yAt m) (k - T m) := rfl
    have hnxt : gSeq (k + 1) = roundPts m (yAt m) (k - T m + 1) := by
      by_cases hlt : k + 1 < T (m + 1)
      · have hr1 : roundOf (k + 1) = m := hR_eq (by omega) hlt
        dsimp only [gSeq]; rw [hr1, show k + 1 - T m = k - T m + 1 by omega]
      · have heq : k + 1 = T (m + 1) := by omega
        have hr1 : roundOf (k + 1) = m + 1 :=
          hR_eq heq.ge (by rw [heq, hT_succ (m + 1)]; have := hrN (m + 1) (yAt (m + 1)); omega)
        dsimp only [gSeq]
        rw [hr1, heq, Nat.sub_self, hr0 (m + 1) (yAt (m + 1)),
          show k - T m + 1 = roundN m (yAt m) by rw [hT_succ] at heq; omega]
        exact (hrEnd m (yAt m)).symm
    change PanocCEValidStep (gSeq k).1 (gSeq k).2 (gSeq (k + 1)).1 (gSeq (k + 1)).2
    rw [hcur, hnxt]; exact hv
  have hγ0 : γ 0 = panocCEGamma0 := by
    have hT0 : T 0 = 0 := rfl
    have hr00 : roundOf 0 = 0 := hR_eq hT0.le
      (by rw [hT_succ, hT0, Nat.zero_add]; exact hrN 0 (yAt 0))
    dsimp only [γ, gSeq]; rw [hr00, hT0, Nat.sub_zero, hr0 0 (yAt 0)]
    simp only [panocCEGammaSeq_apply, pow_zero, div_one]
  have hpanoc : IsPanocPlusSeq panocCEPhi panocCEPsi panocCEGamma0 2 (1 / 4) (1 / 4)
      z zBar d γ τ := by
    rw [isPanocPlusSeq_iff]
    refine ⟨panocCEGamma0_pos,
      by rw [highOrderProxThreshold_panocCEPsi]; exact ENNReal.ofReal_lt_top,
      by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun k ↦ (panocCEValidStep_iff.mp (hgStep k)).1, hγ0.le, Or.inl hγ0, fun k ↦ ?_,
      fun k ↦ by change ‖(if k + 1 = 0 then 0 else z (k + 1) - z (k + 1 - 1))‖ ≤ _;
                 rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel];
                 exact (panocCEValidStep_iff.mp (hgStep k)).2.2.2.2.1,
      fun _ ↦ ⟨zero_lt_one, le_rfl⟩, fun k ↦ by simp [τ, d],
      fun k ↦ (panocCEValidStep_iff.mp (hgStep k)).2.2.1,
      fun k ↦ (panocCEValidStep_iff.mp (hgStep k)).2.2.2.1,
      fun k ↦ (panocCEValidStep_iff.mp (hgStep k)).2.2.2.2.2.1⟩
    rcases (panocCEValidStep_iff.mp (hgStep k)).2.2.2.2.2.2 with
      heq | ⟨hhalf, dT, τT, zBT, hdT, hτT, hproxT, hnotT⟩
    · exact Or.inl heq
    · refine Or.inr ⟨0, by rw [pow_one]; exact hhalf, dT, τT, zBT, hdT, hτT, ?_, ?_⟩
      · rwa [show 2 * γ (k + 1) = γ k by linarith]
      · rwa [show 2 * γ (k + 1) = γ k by linarith]
  have hγSeq_lim : Tendsto panocCEGammaSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using (h1.const_mul panocCEGamma0).congr fun m ↦ by
      rw [panocCEGammaSeq_apply, one_div, inv_pow, div_eq_mul_inv]
  have hφ_mono : StrictMono φSub := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [φSub]; rw [hT_succ]; have := hrJ m (yAt m); omega
  have hφ_lim : Tendsto (z ∘ φSub) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ m, ‖z (φSub m)‖ ≤ panocCEXOut m + panocCEGammaSeq m := fun m ↦ by
      have hrm : roundOf (φSub m) = m := hR_eq (by dsimp [φSub]; omega)
        (by dsimp [φSub]; rw [hT_succ]; have := hrJ m (yAt m); omega)
      have hat : z (φSub m) = (roundPts m (yAt m) (roundJ m (yAt m))).1 := by
        dsimp only [z, gSeq]; rw [hrm, show φSub m - T m = roundJ m (yAt m) by dsimp [φSub]; omega]
      rw [hat]
      have hx0 : 0 ≤ (roundPts m (yAt m) (roundJ m (yAt m))).1 0 :=
        (panocCEXIn_pos m).le.trans (hrXlo m (yAt m))
      have hx1 := hrXhi m (yAt m); have hy1 := hrY m (yAt m); have hz2 := hrZ2 m (yAt m)
      have hsq : ‖(roundPts m (yAt m) (roundJ m (yAt m))).1‖ ^ 2 ≤
          (panocCEXOut m + panocCEGammaSeq m) ^ 2 := by
        rw [norm_sq_fin3, hz2, zero_pow two_ne_zero, add_zero]
        have hysq : ((roundPts m (yAt m) (roundJ m (yAt m))).1 1) ^ 2 ≤
            (panocCEGammaSeq m) ^ 2 := by
          rw [← sq_abs ((roundPts m (yAt m) (roundJ m (yAt m))).1 1)]
          exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
        nlinarith [panocCEGammaSeq_pos m, panocCEXOut_pos m]
      nlinarith [norm_nonneg (roundPts m (yAt m) (roundJ m (yAt m))).1,
        panocCEXOut_pos m, panocCEGammaSeq_pos m]
    have hx_lim : Tendsto panocCEXOut atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ (panocCEXOut_pos m).le)
        (fun m ↦ by
          rw [panocCEXOut_apply]; exact one_div_le_one_div_of_le (by positivity) (by linarith))
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (by simpa only [add_zero] using hx_lim.add hγSeq_lim)
  have hγ_lim : Tendsto γ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hγSeq_lim) ε hε
    refine ⟨T M, fun k hk ↦ ?_⟩
    have hm_ge : M ≤ roundOf k := by
      by_contra hlt; push Not at hlt
      have : T (roundOf k + 1) ≤ T M := hT_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith [hR_lt k]
    have hγk_le : γ k ≤ panocCEGammaSeq M := by
      have h1 := hrγ (roundOf k) (yAt (roundOf k)) (k - T (roundOf k))
        (by have := hR_lt k; rw [hT_succ] at this; omega)
      have hle_m : panocCEGammaSeq (roundOf k) ≤ panocCEGammaSeq M := by
        rw [panocCEGammaSeq_apply, panocCEGammaSeq_apply]
        exact div_le_div_of_nonneg_left panocCEGamma0_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_ge)
      rcases h1 with heq | heq
      · exact heq.le.trans hle_m
      · exact heq.le.trans ((by
          rw [panocCEGammaSeq_succ]; linarith [panocCEGammaSeq_pos (roundOf k)] :
          panocCEGammaSeq (roundOf k + 1) ≤ panocCEGammaSeq (roundOf k)).trans hle_m)
    rw [Real.dist_eq, sub_zero, abs_of_pos (panocCEValidStep_iff.mp (hgStep k)).1]
    have hMe := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (panocCEGammaSeq_pos M)] at hMe
    exact hγk_le.trans_lt hMe
  exact ⟨panocCEGamma0, 2, 1 / 4, 1 / 4, z, zBar, d, γ, τ, φSub,
    contDiff_one_panocCEPhi, locallyLipschitz_gradient_panocCEPhi,
    isProperPotential_panocCEPsi, lowerSemicontinuous_panocCEPsi,
    isHighOrderProxBounded_panocCEPsi, ⟨-1, compositeObj_panocCE_ge_neg_one⟩,
    hpanoc, hφ_mono, hφ_lim, hγ_lim, not_isStationary_compositeObj_zero⟩

end RoundAndMain

end Papers.arxiv_2203_05276
