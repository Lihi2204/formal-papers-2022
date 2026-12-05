module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.Radius
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Data.EReal.Operations

/-!
# Space-Fraction Packing Density and Stirling Equivalence

This module formalizes Section 7.1 of Yihan Zhang and Shashank
Vatedka, *Multiple Packing: Lower Bounds via Infinite Constellations* (`arXiv:2211.04407`,
`multipack-ppp-journal-mod2.tex`).

## Mathematical overview

1. **Occupied-space density $\Delta(\mathcal{C})$ (`\eqref{eqn:density-unbdd-frac-space}`)**:
   - Defined canonically in `EReal` as
     $$\Delta(\mathcal{C}) = \limsup_{P \to \infty} \frac{1}{n}\ln\left(
       \frac{\mathrm{vol}\bigl(\bigcup_{x \in \mathcal{C}} \overline{B}(x, \sqrt{nN}) \cap
         \overline{B}(0, \sqrt{nP})\bigr)}{\mathrm{vol}(\overline{B}(0, \sqrt{nP}))}\right).$$
   - Locally finite intersection property (`finite_inter_closedBall_of_isMultiplePacking`) and
     unconditional upper bound $\Delta(\mathcal{C}) \le 0$ (`spaceFractionDensity_le_zero`).
2. **Exact finite-$n$ sandwich and repaired Theorem **:
   - **Exact finite-$n$ sandwich (`spaceFractionDensity_sandwich`)**: for **every**
     $(N, L - 1)$-multiple packing $\mathcal{C} \subseteq \mathbb{R}^n$ ($n \ge 1$, $N > 0$,
     $L \ge 2$), without any regularity hypothesis on $\mathcal{C}$,
     $$R_{\mathrm{ball}}(\mathcal{C}) + \frac{1}{n}\ln V_n(\sqrt{nN}) - \frac{\ln(L - 1)}{n}
       \le \Delta(\mathcal{C}) \le
       R_{\mathrm{ball}}(\mathcal{C}) + \frac{1}{n}\ln V_n(\sqrt{nN}).$$
   - **Stirling ball-volume asymptotic (`tendsto_inv_nat_mul_log_volume_closedBall`)**: for $N > 0$,
     $\lim_{n \to \infty} \frac{1}{n}\ln \mathrm{vol}(\overline{B}(0, \sqrt{nN})) =
       \frac{1}{2}\ln(2\pi\mathrm{e}N)$.
   - **Uniform additive asymptotic (`exists_tendsto_zero_spaceFractionDensity_diff`)**: there exists
     an explicit deterministic error sequence $\varepsilon_n(N, L) \to 0$ as $n \to \infty$ such
     that for **every** $(N, L - 1)$-multiple packing $\mathcal{C} \subseteq \mathbb{R}^n$ with
     finite $R_{\mathrm{ball}}(\mathcal{C}) = r \in \mathbb{R}$,
     $\left|\Delta(\mathcal{C}) - \bigl(r + \frac{1}{2}\ln(2\pi\mathrm{e}N)\bigr)\right| \le
       \varepsilon_n(N, L)$.
   - **Erratum 3 disproof (`exists_multiplePacking_ballPackingRate_ne_cubePackingRate`)**:
     on an explicit sparse corner-cluster $(1, 1)$-multiple packing in $\mathbb{R}^2$,
     `cubePackingRate` strictly exceeds `ballPackingRate`, showing that
     `\eqref{eqn:density-ub}`–`\eqref{eqn:density-lb}` require `ballPackingRate` (or a
     gauge-regular / periodic code). The companion multiplicative `~[atTop]` equivalence
     (`isEquivalent_spaceFractionDensity`) is proved in `Papers.arxiv_2211_04407.EliasBassalygo`
     after establishing the Elias–Bassalygo upper bound.

## Main declarations

- `Papers.arxiv_2211_04407.spaceFractionDensity`,
  `Papers.arxiv_2211_04407.spaceFractionDensity_le_zero`,
  `Papers.arxiv_2211_04407.finite_inter_closedBall_of_isMultiplePacking`
- `Papers.arxiv_2211_04407.spaceFractionDensity_sandwich`,
  `Papers.arxiv_2211_04407.tendsto_inv_nat_mul_log_volume_closedBall`,
  `Papers.arxiv_2211_04407.exists_tendsto_zero_spaceFractionDensity_diff`,
  `Papers.arxiv_2211_04407.exists_multiplePacking_ballPackingRate_ne_cubePackingRate`

## Source correspondence

- `\eqref{eqn:density-unbdd-frac-space}`: `spaceFractionDensity`
-  (`\eqref{eqn:density-ub}`, `\eqref{eqn:vol-relation}`,
  `\eqref{eqn:density-lb}`): `spaceFractionDensity_sandwich`,
  `tendsto_inv_nat_mul_log_volume_closedBall`, `exists_tendsto_zero_spaceFractionDensity_diff`,
  `exists_multiplePacking_ballPackingRate_ne_cubePackingRate`

## Formalization Notes

- Theorem  (lines 905–910) states
  $\Delta(\mathcal{C}) \asymp R(\mathcal{C}) + \frac{1}{2}\ln(2\pi\mathrm{e}N)$ without fixing the
  Euclidean ball gauge in $R(\mathcal{C})$ (compare `\eqref{eqn:density-ub}` line 922) and without
  excluding $R(\mathcal{C}) = -\infty$ (e.g. $\mathcal{C} = \emptyset$). On sparse corner-cluster
  $(1, 1)$-multiple packings in $\mathbb{R}^2$, `cubePackingRate` strictly exceeds
  `ballPackingRate` (`exists_multiplePacking_ballPackingRate_ne_cubePackingRate`). With
  `ballPackingRate` (which agrees with `cubePackingRate` on all periodic codes), the exact
  finite-$n$ sandwich `spaceFractionDensity_sandwich`, the uniform $+ o_n(1)$ additive asymptotic
  `exists_tendsto_zero_spaceFractionDensity_diff`, and the multiplicative `~[atTop]` equivalence
  (`isEquivalent_spaceFractionDensity` in `EliasBassalygo.lean`) hold. Documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Asymptotics Convexity Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### 1. Local Finiteness, Space-Fraction Density, and Exact Finite-$n$ Sandwich -/

section SpaceFraction

/-- Union of closed balls of radius $r$ centered at points of $\mathcal{C} \subseteq \mathbb{R}^n$:
$\bigcup_{x \in \mathcal{C}} \overline{B}(x, r)$. -/
def ballUnion {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ x ∈ C, closedBall x r

/-- The **occupied-space fraction density** $\Delta(\mathcal{C})$
(`\eqref{eqn:density-unbdd-frac-space}`):
$$\Delta(\mathcal{C}) = \limsup_{P \to \infty} \frac{1}{n}\ln\left(
  \frac{\mathrm{vol}\bigl(\bigcup_{x \in \mathcal{C}} \overline{B}(x, \sqrt{nN}) \cap
    \overline{B}(0, \sqrt{nP})\bigr)}{\mathrm{vol}(\overline{B}(0, \sqrt{nP}))}\right).$$ -/
def spaceFractionDensity (n : ℕ) (N : ℝ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  limsup (fun P : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (volume (ballUnion C (Real.sqrt (n * N)) ∩ closedBall 0 (Real.sqrt (n * P))) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * P))))) atTop

/-- Definitional unfolding of `spaceFractionDensity`. -/
theorem spaceFractionDensity_def (n : ℕ) (N : ℝ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    spaceFractionDensity n N C =
      limsup (fun P : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (volume (ballUnion C (Real.sqrt (n * N)) ∩ closedBall 0 (Real.sqrt (n * P))) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * P))))) atTop := by rfl

/-- Unconditional upper bound $\Delta(\mathcal{C}) \le 0$ for every $n \ge 1$, $N \in \mathbb{R}$,
and point set $\mathcal{C} \subseteq \mathbb{R}^n$. -/
theorem spaceFractionDensity_le_zero {n : ℕ} (hn : 0 < n) (N : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    spaceFractionDensity n N C ≤ 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [spaceFractionDensity_def]
  refine limsup_le_of_le (by isBoundedDefault) ((eventually_gt_atTop (0 : ℝ)).mono fun P hP ↦ ?_)
  have hr_pos : 0 < Real.sqrt (n * P) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hP)
  have hvol_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * P))) :=
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr_pos)).trans_le
      (measure_mono ball_subset_closedBall)
  have hvol_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * P))) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hle_one : volume (ballUnion C (Real.sqrt (n * N)) ∩ closedBall 0 (Real.sqrt (n * P))) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * P))) ≤ 1 := by
    refine (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans_eq ?_
    exact ENNReal.div_self hvol_pos.ne' hvol_top
  exact mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
    (ENNReal.log_le_zero_iff.mpr hle_one)

/-- Every $(N, L - 1)$-multiple packing ($n \ge 1$, $N > 0$) has finite intersection with every
closed ball $\overline{B}(y, R)$. -/
theorem finite_inter_closedBall_of_isMultiplePacking {n L : ℕ} (hn : 0 < n) {N : ℝ} (hN : 0 < N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsMultiplePacking n N L C)
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (C ∩ closedBall y R).Finite := by
  have hr_pos : 0 < Real.sqrt (n * N) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hN)
  have htb : TotallyBounded (closedBall y R) := (isCompact_closedBall y R).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (Real.sqrt (n * N)) hr_pos
  have hsub : C ∩ closedBall y R ⊆ ⋃ z ∈ t, (C ∩ closedBall z (Real.sqrt (n * N))) := by
    rintro x ⟨hxC, hxR⟩
    have hcov := ht_cov hxR
    rw [mem_iUnion₂] at hcov ⊢
    obtain ⟨z, hzt, hxz⟩ := hcov
    exact ⟨z, hzt, hxC, ball_subset_closedBall hxz⟩
  refine Set.Finite.subset (ht_fin.biUnion fun z _ ↦ ?_) hsub
  exact finite_of_encard_le_coe (isMultiplePacking_iff.mp hC z)

/-- Filter reparametrization helper: for $n \ge 1$, $P \mapsto \sqrt{n P}$ maps `atTop` on `ℝ`
onto `atTop` on `ℝ`. -/
private lemma map_sqrt_nat_mul_atTop {n : ℕ} (hn : 0 < n) :
    Filter.map (fun P : ℝ ↦ Real.sqrt (n * P)) atTop = atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext S
  simp only [mem_map, mem_atTop_sets, mem_preimage]
  constructor
  · rintro ⟨P₀, hP₀⟩
    refine ⟨max 0 (Real.sqrt (n * max 0 P₀)), fun r hr ↦ ?_⟩
    have hr0 : 0 ≤ r := (le_max_left _ _).trans hr
    have hr_ge : Real.sqrt (n * max 0 P₀) ≤ r := (le_max_right _ _).trans hr
    have hsq : n * max 0 P₀ ≤ r ^ 2 := by
      have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (n * max 0 P₀)]) hr_ge
      rwa [Real.sq_sqrt (mul_nonneg hn_pos.le (le_max_left 0 P₀))] at h1
    have hP_ge : P₀ ≤ r ^ 2 / n :=
      (le_max_right 0 P₀).trans ((le_div_iff₀' hn_pos).mpr hsq)
    have heq : Real.sqrt (n * (r ^ 2 / n)) = r := by
      rw [mul_div_cancel₀ _ hn_pos.ne', Real.sqrt_sq hr0]
    simpa only [heq] using hP₀ (r ^ 2 / n) hP_ge
  · rintro ⟨R₀, hR₀⟩
    refine ⟨max 0 R₀ ^ 2 / n, fun P hP ↦ hR₀ (Real.sqrt (n * P)) ?_⟩
    have hmul : max 0 R₀ ^ 2 ≤ n * P := (div_le_iff₀' hn_pos).mp hP
    exact (le_max_right 0 R₀).trans
      ((Real.sqrt_sq (le_max_left 0 R₀)).symm.trans_le (Real.sqrt_le_sqrt hmul))

/-- Scaling law for Euclidean ball volumes ($n \ge 1$, $0 < r_1, r_2$):
`volume (closedBall 0 r₁) = ENNReal.ofReal ((r₁ / r₂)^n) * volume (closedBall 0 r₂)`. -/
private lemma volume_closedBall_ratio {n : ℕ} (hn : 0 < n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁) =
      ENNReal.ofReal ((r₁ / r₂) ^ n) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  rw [← mul_assoc, ← ENNReal.ofReal_pow hr₂.le,
    ← ENNReal.ofReal_mul (pow_nonneg (div_pos hr₁ hr₂).le n),
    ← mul_pow, div_mul_cancel₀ _ hr₂.ne', ENNReal.ofReal_pow hr₁.le]

/-- **Exact finite-$n$ density sandwich (,
`\eqref{eqn:density-ub}` & `\eqref{eqn:density-lb}`):**
For **every** dimension $n \ge 1$, noise $N > 0$, list size $L \ge 2$, and $(N, L - 1)$-multiple
packing $\mathcal{C} \subseteq \mathbb{R}^n$, without any regularity hypothesis on $\mathcal{C}$,
$$R_{\mathrm{ball}}(\mathcal{C}) + \frac{1}{n}\ln V_n(\sqrt{nN}) - \frac{\ln(L - 1)}{n}
  \le \Delta(\mathcal{C}) \le
  R_{\mathrm{ball}}(\mathcal{C}) + \frac{1}{n}\ln V_n(\sqrt{nN}).$$ -/
theorem spaceFractionDensity_sandwich {n L : ℕ} (hn : 0 < n) (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsMultiplePacking n N L C) :
    let vN : ℝ := (n : ℝ)⁻¹ *
      Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n * N)))).toReal
    ballPackingRate n C + (vN : EReal) - (((Real.log (L - 1 : ℝ) / n : ℝ)) : EReal) ≤
        spaceFractionDensity n N C ∧
      spaceFractionDensity n N C ≤ ballPackingRate n C + (vN : EReal) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL1_pos : (0 : ℝ) < (L - 1 : ℝ) := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let ρ : ℝ := Real.sqrt (n * N)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hn_pos hN)
  let VN : ℝ≥0∞ := volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
  have hVN_pos : 0 < VN :=
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr hρ_pos)).trans_le
      (measure_mono ball_subset_closedBall)
  have hVN_top : VN ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hVN_real_pos : 0 < VN.toReal := ENNReal.toReal_pos hVN_pos.ne' hVN_top
  intro vN
  let fΔ : ℝ → EReal := fun r ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (volume (ballUnion C ρ ∩ closedBall 0 r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
  let fR : ℝ → EReal := fun r ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (((C ∩ closedBall 0 r).encard : ℝ≥0∞) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
  have hΔ_eq : spaceFractionDensity n N C = limsup fΔ atTop := by
    rw [spaceFractionDensity_def]
    conv_rhs => rw [← map_sqrt_nat_mul_atTop hn, ← Filter.limsup_comp]
    rfl
  have hR_eq : ballPackingRate n C = limsup fR atTop :=
    ballPackingRate_eq_limsup_closedBall n C
  have hmap_add : Filter.map (fun r : ℝ ↦ r + ρ) atTop = atTop := by
    ext S
    simp only [mem_map, mem_atTop_sets, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a + ρ, fun y hy ↦ by simpa using ha (y - ρ) (by linarith)⟩,
      fun ⟨b, hb⟩ ↦ ⟨b - ρ, fun x hx ↦ hb (x + ρ) (by linarith)⟩⟩
  have hmap_sub : Filter.map (fun r : ℝ ↦ r - ρ) atTop = atTop := by
    ext S
    simp only [mem_map, mem_atTop_sets, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a - ρ, fun y hy ↦ by simpa using ha (y + ρ) (by linarith)⟩,
      fun ⟨b, hb⟩ ↦ ⟨b + ρ, fun x hx ↦ hb (x - ρ) (by linarith)⟩⟩
  have hub_pt : ∀ r : ℝ, 0 < r →
      fΔ r ≤ fR (r + ρ) + ((vN + Real.log ((r + ρ) / r) : ℝ) : EReal) := by
    intro r hr
    have hrρ_pos : 0 < r + ρ := add_pos hr hρ_pos
    have hsub_u : ballUnion C ρ ∩ closedBall 0 r ⊆
        ⋃ x ∈ C ∩ closedBall 0 (r + ρ), closedBall x ρ := by
      rintro y ⟨hyU, hyr⟩
      rw [ballUnion, mem_iUnion₂] at hyU
      rw [mem_iUnion₂]
      obtain ⟨x, hxC, hyx⟩ := hyU
      refine ⟨x, ⟨hxC, ?_⟩, hyx⟩
      rw [mem_closedBall_zero_iff] at hyr ⊢
      rw [mem_closedBall, dist_eq_norm] at hyx
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        simpa [norm_sub_rev] using norm_le_insert' x y
      linarith
    have hfin : (C ∩ closedBall 0 (r + ρ)).Finite :=
      finite_inter_closedBall_of_isMultiplePacking hn hN hC 0 (r + ρ)
    let T := hfin.toFinset
    have hvol_le : volume (ballUnion C ρ ∩ closedBall 0 r) ≤ (T.card : ℝ≥0∞) * VN := by
      calc volume (ballUnion C ρ ∩ closedBall 0 r)
        _ ≤ volume (⋃ x ∈ T, closedBall x ρ) := by
            refine measure_mono (hsub_u.trans fun y hy ↦ ?_)
            rw [mem_iUnion₂] at hy ⊢
            obtain ⟨x, hx, hyx⟩ := hy
            exact ⟨x, hfin.mem_toFinset.mpr hx, hyx⟩
        _ ≤ ∑ x ∈ T, volume (closedBall x ρ) := measure_biUnion_finset_le T _
        _ = ∑ _ ∈ T, VN := Finset.sum_congr rfl fun x _ ↦ by
            dsimp only [VN]
            rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
        _ = (T.card : ℝ≥0∞) * VN := by simp
    have hencard : ((C ∩ closedBall 0 (r + ρ)).encard : ℝ≥0∞) = (T.card : ℝ≥0∞) := by
      rw [hfin.encard_eq_coe_toFinset_card]
      simp [T]
    have hvol_r : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ρ)) =
        ENNReal.ofReal (((r + ρ) / r) ^ n) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
      volume_closedBall_ratio hn hrρ_pos hr
    have hVr_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr)).trans_le
        (measure_mono ball_subset_closedBall)
    have hVr_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have hVrρ_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ρ)) :=
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr hrρ_pos)).trans_le
        (measure_mono ball_subset_closedBall)
    have hVrρ_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ρ)) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    by_cases hT0 : T.card = 0
    · have hvol0 : volume (ballUnion C ρ ∩ closedBall 0 r) = 0 :=
        le_antisymm (hvol_le.trans_eq (by simp [hT0])) bot_le
      simp only [fΔ, hvol0, ENNReal.zero_div, ENNReal.log_zero]
      rw [EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.mpr hn_pos)]
      exact bot_le
    · have hT_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      have hdiv_le : volume (ballUnion C ρ ∩ closedBall 0 r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≤
          (((C ∩ closedBall 0 (r + ρ)).encard : ℝ≥0∞) /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ρ))) *
            (VN * ENNReal.ofReal (((r + ρ) / r) ^ n)) := by
        rw [hencard, hvol_r]
        refine (ENNReal.div_le_div_right hvol_le _).trans_eq ?_
        rw [← ENNReal.ofReal_toReal hVr_top, ← ENNReal.ofReal_toReal hVN_top]
        have hVr_r : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal :=
          ENNReal.toReal_pos hVr_pos.ne' hVr_top
        have hT_eq : (T.card : ℝ≥0∞) = ENNReal.ofReal (T.card : ℝ) := by simp
        rw [hT_eq, ← ENNReal.ofReal_mul hT_pos.le,
          ← ENNReal.ofReal_div_of_pos hVr_r,
          ← ENNReal.ofReal_mul (pow_nonneg (div_pos hrρ_pos hr).le n),
          ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos (div_pos hrρ_pos hr) n) hVr_r),
          ← ENNReal.ofReal_mul hVN_real_pos.le,
          ← ENNReal.ofReal_mul (div_nonneg hT_pos.le
            (mul_pos (pow_pos (div_pos hrρ_pos hr) n) hVr_r).le)]
        congr 1
        field_simp [hVr_r.ne', (pow_pos (div_pos hrρ_pos hr) n).ne']
      have hlog_le := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hdiv_le)
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
      refine hlog_le.trans_eq ?_
      have hq1_pos : 0 < ((C ∩ closedBall 0 (r + ρ)).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ρ)) := by
        rw [hencard]
        exact ENNReal.div_pos (by exact_mod_cast hT0) hVrρ_top
      have hq1_top : ((C ∩ closedBall 0 (r + ρ)).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ρ)) ≠ ⊤ := by
        rw [hencard]
        exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hVrρ_pos.ne'
      have hq2_pos : 0 < VN * ENNReal.ofReal (((r + ρ) / r) ^ n) :=
        ENNReal.mul_pos hVN_pos.ne' (ENNReal.ofReal_pos.mpr (pow_pos (div_pos hrρ_pos hr) n)).ne'
      have hq2_top : VN * ENNReal.ofReal (((r + ρ) / r) ^ n) ≠ ⊤ :=
        ENNReal.mul_ne_top hVN_top ENNReal.ofReal_ne_top
      have hprod_pos := ENNReal.mul_pos hq1_pos.ne' hq2_pos.ne'
      have hprod_top := ENNReal.mul_ne_top hq1_top hq2_top
      rw [ENNReal.log_pos_real hprod_pos.ne' hprod_top]
      dsimp only [fR]
      rw [ENNReal.log_pos_real hq1_pos.ne' hq1_top]
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hq1_pos.ne' hq1_top).ne'
        (ENNReal.toReal_pos hq2_pos.ne' hq2_top).ne', ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (div_pos hrρ_pos hr).le n),
        Real.log_mul hVN_real_pos.ne' (pow_pos (div_pos hrρ_pos hr) n).ne',
        Real.log_pow]
      dsimp only [vN, VN, ρ]
      field_simp [hn_pos.ne']
  have hlb_pt : ∀ r : ℝ, ρ < r →
      fR (r - ρ) + ((vN - Real.log (L - 1 : ℝ) / n + Real.log ((r - ρ) / r) : ℝ) : EReal) ≤
        fΔ r := by
    intro r hr
    have hr_pos : 0 < r := hρ_pos.trans hr
    have hrρ_pos : 0 < r - ρ := sub_pos.mpr hr
    have hfin : (C ∩ closedBall 0 (r - ρ)).Finite :=
      finite_inter_closedBall_of_isMultiplePacking hn hN hC 0 (r - ρ)
    let T := hfin.toFinset
    have hencard : ((C ∩ closedBall 0 (r - ρ)).encard : ℝ≥0∞) = (T.card : ℝ≥0∞) := by
      rw [hfin.encard_eq_coe_toFinset_card]
      simp [T]
    by_cases hT0 : T.card = 0
    · dsimp only [fR]
      rw [hencard, hT0]
      simp only [CharP.cast_eq_zero, ENNReal.zero_div, ENNReal.log_zero]
      rw [EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.mpr hn_pos), EReal.bot_add]
      exact bot_le
    · have hT_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      let U := ballUnion C ρ ∩ closedBall 0 r
      have hsub_U : ∀ x ∈ T, closedBall x ρ ⊆ U := fun x hx y hy ↦ by
        obtain ⟨hxC, hxr⟩ := hfin.mem_toFinset.mp hx
        refine ⟨mem_iUnion₂.mpr ⟨x, hxC, hy⟩, ?_⟩
        rw [mem_closedBall_zero_iff] at hxr ⊢
        rw [mem_closedBall, dist_eq_norm] at hy
        have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
        linarith
      let UT : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ T, closedBall x ρ
      have hUT_meas : MeasurableSet UT :=
        Finset.measurableSet_biUnion T fun x _ ↦ isClosed_closedBall.measurableSet
      have hUT_sub : UT ⊆ U := iUnion₂_subset hsub_U
      have hmult_le : (T.card : ℝ≥0∞) * VN ≤ ((L - 1 : ℕ) : ℝ≥0∞) * volume UT := by
        have hsum_ind : ∀ y : EuclideanSpace ℝ (Fin n),
            (∑ x ∈ T, (closedBall x ρ).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y) ≤
              UT.indicator (fun _ ↦ ((L - 1 : ℕ) : ℝ≥0∞)) y := fun y ↦ by
          by_cases hyUT : y ∈ UT
          · rw [indicator_of_mem hyUT]
            let Ty : Finset (EuclideanSpace ℝ (Fin n)) := T.filter fun x ↦ y ∈ closedBall x ρ
            have hsum_eq : (∑ x ∈ T, (closedBall x ρ).indicator
                (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y) = (Ty.card : ℝ≥0∞) := by
              have h1 : ∀ x ∈ T, (closedBall x ρ).indicator
                  (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y =
                    if y ∈ closedBall x ρ then 1 else 0 :=
                fun x _ ↦ by simp only [Set.indicator_apply, Pi.one_apply]
              rw [Finset.sum_congr rfl h1, Finset.sum_boole]
            rw [hsum_eq]
            have hTy_sub : (Ty : Set (EuclideanSpace ℝ (Fin n))) ⊆ C ∩ closedBall y ρ := by
              intro x hx
              obtain ⟨hxT, hyx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
              exact ⟨(hfin.mem_toFinset.mp hxT).1,
                by simpa [mem_closedBall, dist_comm] using hyx⟩
            have hcard_le : (Ty.card : ℕ∞) ≤ (L - 1 : ℕ) := by
              calc (Ty.card : ℕ∞)
                _ = (Ty : Set (EuclideanSpace ℝ (Fin n))).encard := by simp
                _ ≤ (C ∩ closedBall y ρ).encard := encard_le_encard hTy_sub
                _ ≤ (L - 1 : ℕ) := isMultiplePacking_iff.mp hC y
            exact_mod_cast hcard_le
          · rw [indicator_of_notMem hyUT]
            refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem ?_ _)
            intro hyx
            exact hyUT (mem_iUnion₂.mpr ⟨x, hx, hyx⟩)
        have hlint := lintegral_mono (μ := volume) hsum_ind
        have hlhs_int : (∫⁻ y, ∑ x ∈ T, (closedBall x ρ).indicator
            (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y) = (T.card : ℝ≥0∞) * VN := by
          rw [lintegral_finsetSum (f := fun x y ↦ (closedBall x ρ).indicator
            (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y) T fun x _ ↦
            measurable_const.indicator isClosed_closedBall.measurableSet]
          have h1 : ∀ x ∈ T, (∫⁻ y, (closedBall x ρ).indicator
              (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y) = VN := fun x _ ↦ by
            dsimp only [VN]
            rw [lintegral_indicator_one isClosed_closedBall.measurableSet,
              EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hrhs_int : (∫⁻ y, UT.indicator (fun _ ↦ ((L - 1 : ℕ) : ℝ≥0∞)) y) =
            ((L - 1 : ℕ) : ℝ≥0∞) * volume UT := by
          rw [lintegral_indicator hUT_meas, setLIntegral_const]
        exact hlhs_int.symm.trans_le (hlint.trans_eq hrhs_int)
      have hvol_ge : (T.card : ℝ≥0∞) * VN ≤ ((L - 1 : ℕ) : ℝ≥0∞) * volume U :=
        hmult_le.trans (mul_le_mul_of_nonneg_left (measure_mono hUT_sub) (bot_le))
      have hVr_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
        (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr_pos)).trans_le
          (measure_mono ball_subset_closedBall)
      have hVr_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
        (isCompact_closedBall _ _).measure_lt_top.ne
      have hVrρ_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r - ρ)) :=
        (isOpen_ball.measure_pos volume (nonempty_ball.mpr hrρ_pos)).trans_le
          (measure_mono ball_subset_closedBall)
      have hVrρ_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r - ρ)) ≠ ⊤ :=
        (isCompact_closedBall _ _).measure_lt_top.ne
      have hvol_r : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r - ρ)) =
          ENNReal.ofReal (((r - ρ) / r) ^ n) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
        volume_closedBall_ratio hn hrρ_pos hr_pos
      have hU_top : volume U ≠ ⊤ :=
        ne_top_of_le_ne_top hVr_top (measure_mono inter_subset_right)
      have hU_pos : 0 < volume U := by
        by_contra h0
        have hU0 : volume U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        rw [hU0, mul_zero] at hvol_ge
        exact (ENNReal.mul_pos (Nat.cast_ne_zero.mpr hT0) hVN_pos.ne').not_ge hvol_ge
      have hL1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hdiv_ge : (((C ∩ closedBall 0 (r - ρ)).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r - ρ))) *
          (VN * ENNReal.ofReal (((r - ρ) / r) ^ n) / ((L - 1 : ℕ) : ℝ≥0∞)) ≤
          volume U / volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
        rw [hencard, hvol_r]
        have hVr_r : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal :=
          ENNReal.toReal_pos hVr_pos.ne' hVr_top
        have hvol_ge_real : (T.card : ℝ) * VN.toReal ≤ ((L : ℝ) - 1) * (volume U).toReal := by
          have h := ENNReal.toReal_mono
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hU_top) hvol_ge
          rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
            ENNReal.toReal_natCast, hL1_cast] at h
        rw [← ENNReal.ofReal_toReal hVr_top, ← ENNReal.ofReal_toReal hVN_top,
          ← ENNReal.ofReal_toReal hU_top]
        have hT_eq : (T.card : ℝ≥0∞) = ENNReal.ofReal (T.card : ℝ) := by simp
        have hL1_eq : ((L - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((L : ℝ) - 1) := by
          rw [← hL1_cast, ENNReal.ofReal_natCast]
        rw [hT_eq, hL1_eq,
          ← ENNReal.ofReal_mul (pow_nonneg (div_pos hrρ_pos hr_pos).le n),
          ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos (div_pos hrρ_pos hr_pos) n) hVr_r),
          ← ENNReal.ofReal_mul hVN_real_pos.le,
          ← ENNReal.ofReal_div_of_pos hL1_pos,
          ← ENNReal.ofReal_mul (div_nonneg hT_pos.le
            (mul_pos (pow_pos (div_pos hrρ_pos hr_pos) n) hVr_r).le),
          ← ENNReal.ofReal_div_of_pos hVr_r]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_pos : 0 < ((r - ρ) / r) ^ n := pow_pos (div_pos hrρ_pos hr_pos) n
        calc (T.card : ℝ) / (((r - ρ) / r) ^ n *
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal) *
              (VN.toReal * ((r - ρ) / r) ^ n / ((L : ℝ) - 1))
          _ = ((T.card : ℝ) * VN.toReal) /
              (((L : ℝ) - 1) * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal) := by
              field_simp [hVr_r.ne', hpow_pos.ne', hL1_pos.ne']
          _ ≤ (((L : ℝ) - 1) * (volume U).toReal) /
              (((L : ℝ) - 1) * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal) :=
              div_le_div_of_nonneg_right hvol_ge_real (mul_pos hL1_pos hVr_r).le
          _ = (volume U).toReal /
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
              field_simp [hL1_pos.ne', hVr_r.ne']
      have hlog_ge := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hdiv_ge)
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
      refine Eq.trans_le ?_ hlog_ge
      have hq1_pos : 0 < ((C ∩ closedBall 0 (r - ρ)).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r - ρ)) := by
        rw [hencard]
        exact ENNReal.div_pos (by exact_mod_cast hT0) hVrρ_top
      have hq1_top : ((C ∩ closedBall 0 (r - ρ)).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r - ρ)) ≠ ⊤ := by
        rw [hencard]
        exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hVrρ_pos.ne'
      have hL1_ne0 : ((L - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show L - 1 ≠ 0 by omega)
      have hq2_pos : 0 < VN * ENNReal.ofReal (((r - ρ) / r) ^ n) / ((L - 1 : ℕ) : ℝ≥0∞) :=
        ENNReal.div_pos (ENNReal.mul_pos hVN_pos.ne'
          (ENNReal.ofReal_pos.mpr (pow_pos (div_pos hrρ_pos hr_pos) n)).ne').ne'
          (ENNReal.natCast_ne_top _)
      have hq2_top : VN * ENNReal.ofReal (((r - ρ) / r) ^ n) / ((L - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.mul_ne_top hVN_top ENNReal.ofReal_ne_top) hL1_ne0
      have hprod_pos := ENNReal.mul_pos hq1_pos.ne' hq2_pos.ne'
      have hprod_top := ENNReal.mul_ne_top hq1_top hq2_top
      dsimp only [fR]
      rw [ENNReal.log_pos_real hprod_pos.ne' hprod_top, ENNReal.log_pos_real hq1_pos.ne' hq1_top]
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hq1_pos.ne' hq1_top).ne'
        (ENNReal.toReal_pos hq2_pos.ne' hq2_top).ne']
      have hq2_toreal : (VN * ENNReal.ofReal (((r - ρ) / r) ^ n) /
          ((L - 1 : ℕ) : ℝ≥0∞)).toReal = VN.toReal * ((r - ρ) / r) ^ n / ((L : ℝ) - 1) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (div_pos hrρ_pos hr_pos).le n),
          ENNReal.toReal_natCast, hL1_cast]
      rw [hq2_toreal,
        Real.log_div (mul_pos hVN_real_pos (pow_pos (div_pos hrρ_pos hr_pos) n)).ne' hL1_pos.ne',
        Real.log_mul hVN_real_pos.ne' (pow_pos (div_pos hrρ_pos hr_pos) n).ne',
        Real.log_pow]
      dsimp only [vN, VN, ρ]
      field_simp [hn_pos.ne']
      ring
  have htend_add : Tendsto (fun r : ℝ ↦ Real.log ((r + ρ) / r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 + ρ / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Function.comp_def, Real.log_one] at hlog
    refine hlog.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    dsimp only
    rw [add_div, div_self hr.ne']
  have htend_sub : Tendsto (fun r : ℝ ↦ Real.log ((r - ρ) / r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - ρ / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Function.comp_def, Real.log_one] at hlog
    refine hlog.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    dsimp only
    rw [sub_div, div_self hr.ne']
  have hlimsup_add_const : ∀ (g : ℝ → EReal) (c : ℝ),
      limsup (fun r : ℝ ↦ g r + (c : EReal)) atTop = limsup g atTop + (c : EReal) := by
    intro g c
    let hiso : EReal ≃o EReal :=
      { toFun := fun x ↦ x + (c : EReal)
        invFun := fun x ↦ x - (c : EReal)
        left_inv := fun _ ↦ EReal.add_sub_cancel_right
        right_inv := fun x ↦ by
          change (x - (c : EReal)) + (c : EReal) = x
          rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
            neg_add_cancel, EReal.coe_zero, add_zero]
        map_rel_iff' := fun {a b} ↦
          ⟨fun h ↦ by
            have hsub := EReal.sub_le_sub (by simpa using h) (le_rfl : (c : EReal) ≤ c)
            rwa [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hsub,
          fun h ↦ add_le_add h le_rfl⟩ }
    exact (hiso.limsup_apply (u := g) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)
      (by isBoundedDefault) (by isBoundedDefault)).symm
  rw [hΔ_eq, hR_eq]
  constructor
  · have hall_eps : ∀ ε : ℝ, 0 < ε →
        limsup fR atTop + ((vN - Real.log (L - 1 : ℝ) / n - ε : ℝ) : EReal) ≤
          limsup fΔ atTop := fun ε hε ↦ by
      have hev_log : ∀ᶠ r : ℝ in atTop, -ε < Real.log ((r - ρ) / r) :=
        (tendsto_order.mp htend_sub).1 (-ε) (by linarith)
      have hev : ∀ᶠ r : ℝ in atTop,
          (fR ∘ fun s ↦ s - ρ) r +
            ((vN - Real.log (L - 1 : ℝ) / n - ε : ℝ) : EReal) ≤ fΔ r := by
        filter_upwards [eventually_gt_atTop ρ, hev_log] with r hr hlog
        refine (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)).trans (hlb_pt r hr)
        linarith
      have hls := limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)
      rwa [hlimsup_add_const, Filter.limsup_comp, hmap_sub] at hls
    cases hR : limsup fR atTop with
    | bot =>
      rw [EReal.bot_add]
      change (⊥ : EReal) - _ ≤ _
      rw [sub_eq_add_neg, EReal.bot_add]
      exact bot_le
    | top =>
      have h1 := hall_eps 1 zero_lt_one
      rw [hR, EReal.top_add_coe] at h1
      exact le_top.trans h1
    | coe r₀ =>
      have hreal : (r₀ : EReal) + (vN : EReal) - (((Real.log (L - 1 : ℝ) / n : ℝ)) : EReal) =
          ((r₀ + vN - Real.log (L - 1 : ℝ) / n : ℝ) : EReal) := by norm_cast
      rw [hreal]
      refine le_of_forall_lt fun w hw ↦ ?_
      cases w with
      | bot =>
        have hstep := hall_eps 1 zero_lt_one
        rw [hR, ← EReal.coe_add] at hstep
        exact (EReal.bot_lt_coe _).trans_le hstep
      | top => exact (not_top_lt hw).elim
      | coe wr =>
        have hlt_r : wr < r₀ + vN - Real.log (L - 1 : ℝ) / n := EReal.coe_lt_coe_iff.mp hw
        let ε := (r₀ + vN - Real.log (L - 1 : ℝ) / n - wr) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hstep := hall_eps ε hε
        rw [hR, ← EReal.coe_add] at hstep
        exact (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith)).trans_le hstep
  · have hall_eps : ∀ ε : ℝ, 0 < ε →
        limsup fΔ atTop ≤ limsup fR atTop + ((vN + ε : ℝ) : EReal) := fun ε hε ↦ by
      have hev_log : ∀ᶠ r : ℝ in atTop, Real.log ((r + ρ) / r) < ε :=
        (tendsto_order.mp htend_add).2 ε hε
      have hev : ∀ᶠ r : ℝ in atTop,
          fΔ r ≤ (fR ∘ fun s ↦ s + ρ) r + ((vN + ε : ℝ) : EReal) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hev_log] with r hr hlog
        refine (hub_pt r hr).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_))
        linarith
      have hls := limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)
      rwa [hlimsup_add_const, Filter.limsup_comp, hmap_add] at hls
    cases hR : limsup fR atTop with
    | bot =>
      have h1 := hall_eps 1 zero_lt_one
      rw [hR, EReal.bot_add] at h1
      rw [EReal.bot_add]
      exact h1
    | top =>
      rw [EReal.top_add_coe]
      exact le_top
    | coe r₀ =>
      rw [← EReal.coe_add]
      refine le_of_forall_gt fun w hw ↦ ?_
      cases w with
      | bot => exact (not_lt_bot hw).elim
      | top =>
        have h1 := hall_eps 1 zero_lt_one
        rw [hR, ← EReal.coe_add] at h1
        exact h1.trans_lt (EReal.coe_lt_top _)
      | coe wr =>
        have hgt_r : r₀ + vN < wr := EReal.coe_lt_coe_iff.mp hw
        let ε := (wr - (r₀ + vN)) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hstep := hall_eps ε hε
        rw [hR, ← EReal.coe_add] at hstep
        exact hstep.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))

/-! ### 2. Stirling Ball-Volume Asymptotic and Repaired Density Equivalence -/

/-- **Stirling asymptotic for the normalized logarithmic volume of Euclidean balls:**
for every $N > 0$,
$$\lim_{n \to \infty} \frac{1}{n + 1}
  \ln \mathrm{vol}\bigl(\overline{B}_{\mathbb{R}^{n+1}}(0, \sqrt{(n + 1)N})\bigr)
  = \frac{1}{2}\ln(2\pi\mathrm{e}N).$$ -/
theorem tendsto_inv_nat_mul_log_volume_closedBall {N : ℝ} (hN : 0 < N) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ *
      Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
        (Real.sqrt ((n + 1 : ℝ) * N)))).toReal)
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N))) := by
  -- Use TauCeti.abs_log_norm_Gamma_sub_stirling_le on positive real s = (n + 1)/2 + 1!
  have hstirling_gamma : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ *
      (Real.log (Real.Gamma (((n + 1 : ℝ)) / 2 + 1)) -
        (((n + 1 : ℝ) / 2) * Real.log (((n + 1 : ℝ)) / 2) - ((n + 1 : ℝ)) / 2)))
      atTop (𝓝 0) := by
    -- Split into log(Gamma(s)) - ((s - 1/2) log s - s + log(2π)/2) → 0 and
    -- (s - 1/2) log s - s - ((s-1) log (s-1) - (s-1)) - (1/2) log s → 0 divided by n + 1!
    have hrem : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ *
        (Real.log (Real.Gamma (((n + 1 : ℝ)) / 2 + 1)) -
          ((((n + 1 : ℝ)) / 2 + 1 / 2) * Real.log (((n + 1 : ℝ)) / 2 + 1) -
            (((n + 1 : ℝ)) / 2 + 1) + Real.log (2 * Real.pi) / 2))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (show Tendsto (fun n : ℕ ↦ 2 / ((n + 1 : ℝ) * (((n + 1 : ℝ)) / 2 + 1)))
          atTop (𝓝 0) from ?_)
      · let x : ℝ := ((n + 1 : ℝ)) / 2 + 1
        have hx_pos : 0 < x := by dsimp [x]; positivity
        let s : ℂ := (x : ℂ)
        have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
          rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
          linarith [Real.pi_pos]
        have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        have hb := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
          (by positivity) (by linarith [Real.pi_pos]) hs_arg hs0
        have hre : s.re = x := Complex.ofReal_re x
        have him : s.im = 0 := Complex.ofReal_im x
        have hsnorm : ‖s‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have hgnorm : ‖Complex.Gamma s‖ = Real.Gamma x := by
          rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.Gamma_pos_of_pos hx_pos)]
        have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
        rw [hre, him, zero_mul, sub_zero, hsnorm, hgnorm, hcos, sub_zero, one_pow, one_mul] at hb
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        dsimp only [x] at hb ⊢
        have hstep : |Real.log (Real.Gamma (((n + 1 : ℝ)) / 2 + 1)) -
              ((((n + 1 : ℝ)) / 2 + 1 / 2) * Real.log (((n + 1 : ℝ)) / 2 + 1) -
                (((n + 1 : ℝ)) / 2 + 1) + Real.log (2 * Real.pi) / 2)| ≤
            2 / (((n + 1 : ℝ)) / 2 + 1) := by
          convert hb using 2
          ring_nf
        calc ((n + 1 : ℝ))⁻¹ * |Real.log (Real.Gamma (((n + 1 : ℝ)) / 2 + 1)) -
              ((((n + 1 : ℝ)) / 2 + 1 / 2) * Real.log (((n + 1 : ℝ)) / 2 + 1) -
                (((n + 1 : ℝ)) / 2 + 1) + Real.log (2 * Real.pi) / 2)|
          _ ≤ ((n + 1 : ℝ))⁻¹ * (2 / (((n + 1 : ℝ)) / 2 + 1)) :=
              mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (by positivity))
          _ = 2 / ((n + 1 : ℝ) * (((n + 1 : ℝ)) / 2 + 1)) := by field_simp
      · have hbot : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (((n + 1 : ℝ)) / 2 + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
            (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
              zero_lt_two).atTop_add tendsto_const_nhds)
        exact tendsto_const_nhds.div_atTop hbot
    -- Now show (((n+1)/2 + 1/2) log((n+1)/2 + 1) - ((n+1)/2 + 1) + log(2π)/2
    --          - ((n+1)/2 log((n+1)/2) - (n+1)/2)) / (n + 1) → 0!
    have hshift : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ *
        ((((n + 1 : ℝ)) / 2 + 1 / 2) * Real.log (((n + 1 : ℝ)) / 2 + 1) -
          (((n + 1 : ℝ)) / 2 + 1) + Real.log (2 * Real.pi) / 2 -
          (((n + 1 : ℝ) / 2) * Real.log (((n + 1 : ℝ)) / 2) - ((n + 1 : ℝ)) / 2)))
        atTop (𝓝 0) := by
      -- Let u_n = (n + 1) / 2 ≥ 1/2. Notice:
      -- (u + 1/2) log(u + 1) - (u + 1) + c - (u log u - u)
      -- = u log(1 + 1/u) + (1/2) log(u + 1) - 1 + c!
      -- Divided by 2 u = n + 1:
      -- = (u log(1 + 1/u) - 1 + c) / (2 u) + (1/4) * (log(u + 1) / (u + 1)) * ((u + 1) / u) → 0!
      have hu_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) / 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
      have hu1_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) / 2 + 1) atTop atTop :=
        hu_top.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ ↦
          (((n + 1 : ℝ)) / 2 * Real.log (1 + 1 / (((n + 1 : ℝ)) / 2)) - 1 +
            Real.log (2 * Real.pi) / 2) / (n + 1 : ℝ)) atTop (𝓝 0) := by
        have hmlog : Tendsto (fun n : ℕ ↦
            ((n + 1 : ℝ)) / 2 * Real.log (1 + 1 / (((n + 1 : ℝ)) / 2))) atTop (𝓝 1) :=
          (Real.tendsto_mul_log_one_add_div_atTop 1).comp hu_top
        have hnum : Tendsto (fun n : ℕ ↦
            ((n + 1 : ℝ)) / 2 * Real.log (1 + 1 / (((n + 1 : ℝ)) / 2)) - 1 +
              Real.log (2 * Real.pi) / 2)
            atTop (𝓝 (1 - 1 + Real.log (2 * Real.pi) / 2)) :=
          (hmlog.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
            (tendsto_const_nhds (x := Real.log (2 * Real.pi) / 2))
        exact hnum.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ ↦
          (2⁻¹ : ℝ) * Real.log (((n + 1 : ℝ)) / 2 + 1) / (n + 1 : ℝ)) atTop (𝓝 0) := by
        have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hcomp : Tendsto (fun n : ℕ ↦
            Real.log (((n + 1 : ℝ)) / 2 + 1) / (((n + 1 : ℝ)) / 2 + 1)) atTop (𝓝 0) :=
          hlog_div.comp hu1_top
        have hrat : Tendsto (fun n : ℕ ↦
            (2⁻¹ : ℝ) * ((((n + 1 : ℝ)) / 2 + 1) / (n + 1 : ℝ))) atTop (𝓝 (2⁻¹ * (2⁻¹ + 0))) := by
          refine tendsto_const_nhds.mul ?_
          have hrew : (fun n : ℕ ↦ (((n + 1 : ℝ)) / 2 + 1) / (n + 1 : ℝ)) =
              fun n : ℕ ↦ (2⁻¹ : ℝ) + 1 / (n + 1 : ℝ) := by
            ext n
            have hn0 : (0 : ℝ) < n + 1 := by positivity
            field_simp [hn0.ne']
          rw [hrew]
          exact tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hmul := hcomp.mul hrat
        rw [zero_mul] at hmul
        refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
        dsimp only
        have hu1_pos : (0 : ℝ) < ((n + 1 : ℝ)) / 2 + 1 := by positivity
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        field_simp [hu1_pos.ne', hn_pos.ne']
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      let u : ℝ := ((n + 1 : ℝ)) / 2
      have hu_pos : 0 < u := by dsimp [u]; positivity
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hlog_split : Real.log (u + 1) = Real.log u + Real.log (1 + 1 / u) := by
        rw [← Real.log_mul hu_pos.ne' (by positivity)]
        congr 1
        field_simp [hu_pos.ne']
      change (u * Real.log (1 + 1 / u) - 1 + Real.log (2 * Real.pi) / 2) / (n + 1 : ℝ) +
          2⁻¹ * Real.log (u + 1) / (n + 1 : ℝ) =
        ((n + 1 : ℝ))⁻¹ * ((u + 1 / 2) * Real.log (u + 1) - (u + 1) +
          Real.log (2 * Real.pi) / 2 - (u * Real.log u - u))
      have hkey : (u + 1 / 2) * Real.log (u + 1) - (u + 1) +
          Real.log (2 * Real.pi) / 2 - (u * Real.log u - u) =
          (u * Real.log (1 + 1 / u) - 1 + Real.log (2 * Real.pi) / 2) +
            2⁻¹ * Real.log (u + 1) := by
        conv_lhs => rw [show u + 1 / 2 = u + 2⁻¹ by norm_num, add_mul, hlog_split]
        conv_rhs => rw [hlog_split]
        ring
      rw [hkey]
      field_simp [hn_pos.ne']
    simpa only [add_zero] using (hrem.add hshift).congr' (Eventually.of_forall fun n ↦ by ring)
  -- Express n⁻¹ log vol(B(0, √(nN))) via Stirling's remainder:
  have htarget := (tendsto_const_nhds (x := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N))).sub
    hstirling_gamma
  rw [sub_zero] at htarget
  refine htarget.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  let d : ℝ := n + 1
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hr_pos : 0 < Real.sqrt (d * N) := Real.sqrt_pos.mpr (mul_pos hd_pos hN)
  have hgam_pos : 0 < Real.Gamma (d / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  have hd_cast : ((n + 1 : ℕ) : ℝ) = d := by dsimp [d]; push_cast; rfl
  rw [hd_cast, ← ENNReal.ofReal_pow hr_pos.le,
    ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le (n + 1)),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr_pos.le (n + 1))
      (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) (n + 1)) hgam_pos.le)),
    Real.log_mul (pow_pos hr_pos (n + 1)).ne'
      (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1)) hgam_pos).ne',
    Real.log_div (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1)).ne' hgam_pos.ne',
    Real.log_pow, Real.log_pow,
    Real.log_sqrt (mul_pos hd_pos hN).le, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul hd_pos.ne' hN.ne',
    Real.log_mul (mul_pos (mul_pos zero_lt_two Real.pi_pos) (Real.exp_pos 1)).ne' hN.ne',
    Real.log_mul (mul_pos zero_lt_two Real.pi_pos).ne' (Real.exp_pos 1).ne',
    Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_exp,
    Real.log_div hd_pos.ne' two_ne_zero]
  simp only [hd_cast]
  dsimp only [d]
  field_simp [hd_pos.ne']
  ring

/-- **Uniform $+ o_n(1)$ additive asymptotic:**
For every $N > 0$ and $L \ge 2$, there exists a deterministic error sequence
$\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\lim_{n \to \infty} \varepsilon_n = 0$ such that
for **every** $n \in \mathbb{N}$ and **every** $(N, L - 1)$-multiple packing
$\mathcal{C} \subseteq \mathbb{R}^{n+1}$ with finite ball rate
$R_{\mathrm{ball}}(\mathcal{C}) = (r : \mathrm{EReal})$, $\Delta(\mathcal{C})$ is also a finite
real $(\delta : \mathrm{EReal})$ satisfying
$$\left|\delta - \left(r + \frac{1}{2}\ln(2\pi\mathrm{e}N)\right)\right| \le \varepsilon_n.$$ -/
theorem exists_tendsto_zero_spaceFractionDensity_diff {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) (r : ℝ),
        IsMultiplePacking (n + 1) N L C →
        ballPackingRate (n + 1) C = (r : EReal) →
          ∃ δ : ℝ, spaceFractionDensity (n + 1) N C = (δ : EReal) ∧
            |δ - (r + 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N))| ≤ ε n := by
  let vseq : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ))⁻¹ *
    Real.log (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (Real.sqrt ((n + 1 : ℝ) * N)))).toReal
  let c₀ : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * N)
  let ε : ℕ → ℝ := fun n ↦ |vseq n - c₀| + |Real.log (L - 1 : ℝ)| / (n + 1 : ℝ)
  have htend_ε : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ |vseq n - c₀|) atTop (𝓝 0) := by
      simpa [vseq, c₀, sub_self] using
        ((tendsto_inv_nat_mul_log_volume_closedBall hN).sub_const c₀).abs
    have h2 : Tendsto (fun n : ℕ ↦ |Real.log (L - 1 : ℝ)| / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε] using h1.add h2
  refine ⟨ε, htend_ε, fun n C r hC hr ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := spaceFractionDensity_sandwich (Nat.succ_pos n) hL hN hC
  rw [hr] at hlb hub
  have hlb_coe : ((r + vseq n - Real.log (L - 1 : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) ≤
      spaceFractionDensity (n + 1) N C := by
    rw [EReal.coe_sub, EReal.coe_add]
    simpa [vseq] using hlb
  have hub_coe : spaceFractionDensity (n + 1) N C ≤ ((r + vseq n : ℝ) : EReal) := by
    rw [EReal.coe_add]
    simpa [vseq] using hub
  cases hΔ : spaceFractionDensity (n + 1) N C with
  | bot =>
    rw [hΔ] at hlb_coe
    exact False.elim ((EReal.bot_lt_coe _).not_ge hlb_coe)
  | top =>
    rw [hΔ] at hub_coe
    exact False.elim ((EReal.coe_lt_top _).not_ge hub_coe)
  | coe δ =>
    rw [hΔ] at hlb_coe hub_coe
    have h1 : r + vseq n - Real.log (L - 1 : ℝ) / (n + 1 : ℝ) ≤ δ :=
      EReal.coe_le_coe_iff.mp hlb_coe
    have h2 : δ ≤ r + vseq n := EReal.coe_le_coe_iff.mp hub_coe
    refine ⟨δ, rfl, ?_⟩
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log (L - 1 : ℝ) / (n + 1 : ℝ) := by
      refine div_nonneg (Real.log_nonneg ?_) hn1_pos.le
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    have habs_log : |Real.log (L - 1 : ℝ)| / (n + 1 : ℝ) = Real.log (L - 1 : ℝ) / (n + 1 : ℝ) := by
      rw [abs_of_nonneg (Real.log_nonneg (by
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith))]
    dsimp only [ε]
    rw [habs_log, abs_le]
    have hv_abs := abs_le.mp (le_rfl : |vseq n - c₀| ≤ |vseq n - c₀|)
    change -(|vseq n - c₀| + Real.log (L - 1 : ℝ) / (n + 1 : ℝ)) ≤ δ - (r + c₀) ∧
      δ - (r + c₀) ≤ |vseq n - c₀| + Real.log (L - 1 : ℝ) / (n + 1 : ℝ)
    exact ⟨by linarith, by linarith⟩

/-- **Erratum 3 Disproof — Gauge dependence of `packingRate` on sparse multiple packings:**
In $\mathbb{R}^2$ ($N = 1$, $L = 2$), placing $M_k \times M_k$ grids of spacing $4 > 2\sqrt{2}$
inside corner boxes $[0.96 R_k, R_k]^2$ along the super-exponential shells $R_k = 100^{2^{k+1}}$
($M_k = R_k / 100$) produces an explicit $(1, 1)$-multiple packing $\mathcal{C}$ in $\mathbb{R}^2$
whose Euclidean-ball rate satisfies `ballPackingRate 2 C < cubePackingRate 2 C`. -/
theorem exists_multiplePacking_ballPackingRate_ne_cubePackingRate :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      IsMultiplePacking 2 1 2 C ∧
        ballPackingRate 2 C < cubePackingRate 2 C := by
  let Rseq : ℕ → ℕ := fun k ↦ 100 ^ (2 ^ (k + 1))
  let Mseq : ℕ → ℕ := fun k ↦ 100 ^ (2 ^ (k + 1) - 1)
  have hRM : ∀ k : ℕ, Rseq k = 100 * Mseq k := fun k ↦ by
    dsimp only [Rseq, Mseq]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 zero_lt_two
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  let pt : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k i j ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
      ![(Rseq k : ℝ) - 4 * (i : ℝ), (Rseq k : ℝ) - 4 * (j : ℝ)]
  let cluster : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    ((Finset.range (Mseq k) ×ˢ Finset.range (Mseq k)).image fun p ↦ pt k p.1 p.2)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k : ℕ, (cluster k : Set (EuclideanSpace ℝ (Fin 2)))
  have hpt_inj : ∀ k : ℕ, InjOn (fun p : ℕ × ℕ ↦ pt k p.1 p.2)
      ((Finset.range (Mseq k) ×ˢ Finset.range (Mseq k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro k ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [pt, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hi : (i₁ : ℝ) = (i₂ : ℝ) := by linarith
    have hj : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
    exact Prod.ext (Nat.cast_injective hi) (Nat.cast_injective hj)
  have hcard_cluster : ∀ k : ℕ, (cluster k).card = Mseq k ^ 2 := fun k ↦ by
    dsimp only [cluster]
    rw [Finset.card_image_of_injOn (hpt_inj k), Finset.card_product, Finset.card_range, sq]
  have hcoord_bounds : ∀ k i j : ℕ, i < Mseq k → j < Mseq k →
      (96 / 100 : ℝ) * (Rseq k : ℝ) ≤ pt k i j 0 ∧ pt k i j 0 ≤ (Rseq k : ℝ) ∧
      (96 / 100 : ℝ) * (Rseq k : ℝ) ≤ pt k i j 1 ∧ pt k i j 1 ≤ (Rseq k : ℝ) := by
    intro k i j hi hj
    have hi_le : (i : ℝ) ≤ Mseq k := Nat.cast_le.mpr hi.le
    have hj_le : (j : ℝ) ≤ Mseq k := Nat.cast_le.mpr hj.le
    have hR_eq : (Rseq k : ℝ) = 100 * (Mseq k : ℝ) := by exact_mod_cast hRM k
    simp only [pt, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith,
      by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hnorm_lb : ∀ k : ℕ, ∀ x ∈ cluster k, (13 / 10 : ℝ) * (Rseq k : ℝ) ≤ ‖x‖ := by
    intro k x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨h0l, _, h1l, _⟩ :=
      hcoord_bounds k i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    have hR_nn : (0 : ℝ) ≤ Rseq k := Nat.cast_nonneg _
    have hsq : ((13 / 10 : ℝ) * (Rseq k : ℝ)) ^ 2 ≤ ‖pt k i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
  have hR_mono : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → 100 * Rseq k₁ ≤ Rseq k₂ := by
    intro k₁ k₂ hlt
    dsimp only [Rseq]
    have hexp : 2 ^ (k₁ + 1) + 1 ≤ 2 ^ (k₂ + 1) := by
      have hle : k₁ + 1 + 1 ≤ k₂ + 1 := by omega
      calc 2 ^ (k₁ + 1) + 1
        _ ≤ 2 ^ (k₁ + 1) + 2 ^ (k₁ + 1) :=
            Nat.add_le_add_left (Nat.one_le_pow _ _ zero_lt_two) _
        _ = 2 ^ (k₁ + 1 + 1) := by ring
        _ ≤ 2 ^ (k₂ + 1) := Nat.pow_le_pow_right zero_lt_two hle
    calc 100 * 100 ^ 2 ^ (k₁ + 1)
      _ = 100 ^ (2 ^ (k₁ + 1) + 1) := by ring
      _ ≤ 100 ^ 2 ^ (k₂ + 1) := Nat.pow_le_pow_right (by norm_num) hexp
  have hdist_sq_ge : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (16 : ℝ) ≤ ‖x - y‖ ^ 2 := by
    intro x hx y hy hne
    rw [mem_iUnion] at hx hy
    obtain ⟨k₁, hxk₁⟩ := hx
    obtain ⟨k₂, hyk₂⟩ := hy
    obtain ⟨⟨i₁, j₁⟩, hij₁, rfl⟩ := Finset.mem_image.mp hxk₁
    obtain ⟨⟨i₂, j₂⟩, hij₂, rfl⟩ := Finset.mem_image.mp hyk₂
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp hij₁
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp hij₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · obtain ⟨_, h0u, _, _⟩ :=
        hcoord_bounds k₁ i₁ j₁ (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hj₁)
      obtain ⟨h0l, _, _, _⟩ :=
        hcoord_bounds k₂ i₂ j₂ (Finset.mem_range.mp hi₂) (Finset.mem_range.mp hj₂)
      have hgap : (100 : ℝ) * (Rseq k₁ : ℝ) ≤ (Rseq k₂ : ℝ) := by exact_mod_cast hR_mono hlt
      have hR1_pos : (100 : ℝ) ≤ Rseq k₁ := by
        dsimp only [Rseq]
        have : 100 ^ 1 ≤ 100 ^ 2 ^ (k₁ + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ zero_lt_two)
        exact_mod_cast this
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (pt k₁ i₁ j₁ 1 - pt k₂ i₂ j₂ 1)]
    · have hp_ne : (i₁, j₁) ≠ (i₂, j₂) := fun hp ↦ by
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        exact hne rfl
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [pt, PiLp.sub_apply, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      by_cases hi_eq : i₁ = i₂
      · subst hi_eq
        have hj_ne : j₁ ≠ j₂ := fun hj_eq ↦ hp_ne (Prod.ext rfl hj_eq)
        have hdiff : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
          rcases lt_or_gt_of_ne hj_ne with h | h
          · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]
            have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
            linarith
          · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
            have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
            linarith
        have hsq_j : (16 : ℝ) ≤ ((Rseq k₁ : ℝ) - 4 * (j₁ : ℝ) -
            ((Rseq k₁ : ℝ) - 4 * (j₂ : ℝ))) ^ 2 := by
          have hrew : (Rseq k₁ : ℝ) - 4 * (j₁ : ℝ) - ((Rseq k₁ : ℝ) - 4 * (j₂ : ℝ)) =
              -4 * ((j₁ : ℝ) - (j₂ : ℝ)) := by ring
          rw [hrew, mul_pow, ← sq_abs]
          norm_num
          nlinarith
        linarith [sq_nonneg ((Rseq k₁ : ℝ) - 4 * (i₁ : ℝ) - ((Rseq k₁ : ℝ) - 4 * (i₁ : ℝ)))]
      · have hdiff : (1 : ℝ) ≤ |(i₁ : ℝ) - (i₂ : ℝ)| := by
          rcases lt_or_gt_of_ne hi_eq with h | h
          · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]
            have : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
            linarith
          · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
            have : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
            linarith
        have hsq_i : (16 : ℝ) ≤ ((Rseq k₁ : ℝ) - 4 * (i₁ : ℝ) -
            ((Rseq k₁ : ℝ) - 4 * (i₂ : ℝ))) ^ 2 := by
          have hrew : (Rseq k₁ : ℝ) - 4 * (i₁ : ℝ) - ((Rseq k₁ : ℝ) - 4 * (i₂ : ℝ)) =
              -4 * ((i₁ : ℝ) - (i₂ : ℝ)) := by ring
          rw [hrew, mul_pow, ← sq_abs]
          norm_num
          nlinarith
        nlinarith [sq_nonneg ((Rseq k₁ : ℝ) - 4 * (j₁ : ℝ) - ((Rseq k₁ : ℝ) - 4 * (j₂ : ℝ)))]
    · obtain ⟨h0l, _, _, _⟩ :=
        hcoord_bounds k₁ i₁ j₁ (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hj₁)
      obtain ⟨_, h0u, _, _⟩ :=
        hcoord_bounds k₂ i₂ j₂ (Finset.mem_range.mp hi₂) (Finset.mem_range.mp hj₂)
      have hgap : (100 : ℝ) * (Rseq k₂ : ℝ) ≤ (Rseq k₁ : ℝ) := by exact_mod_cast hR_mono hgt
      have hR2_pos : (100 : ℝ) ≤ Rseq k₂ := by
        dsimp only [Rseq]
        have : 100 ^ 1 ≤ 100 ^ 2 ^ (k₂ + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ zero_lt_two)
        exact_mod_cast this
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (pt k₁ i₁ j₁ 1 - pt k₂ i₂ j₂ 1)]
  have hpack : IsMultiplePacking 2 1 2 C := by
    rw [isMultiplePacking_iff_iInter_closedBall_empty (by norm_num)]
    intro x hinj hxC
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_iInter] at hy
    have h0 : ‖x 0 - y‖ ≤ Real.sqrt (2 * 1) := by
      have hy0 : ‖y - x 0‖ ≤ Real.sqrt (2 * 1) := by
        simpa [mem_closedBall, dist_eq_norm] using hy 0
      rwa [norm_sub_rev] at hy0
    have h1 : ‖y - x 1‖ ≤ Real.sqrt (2 * 1) := by
      simpa [mem_closedBall, dist_eq_norm] using hy 1
    have htri : ‖x 0 - x 1‖ ≤ 2 * Real.sqrt (2 * 1) := by
      calc ‖x 0 - x 1‖
        _ = ‖(x 0 - y) + (y - x 1)‖ := by abel_nf
        _ ≤ ‖x 0 - y‖ + ‖y - x 1‖ := norm_add_le _ _
        _ ≤ 2 * Real.sqrt (2 * 1) := by linarith
    have hsq_le : ‖x 0 - x 1‖ ^ 2 ≤ 8 := by
      have h := sq_le_sq' (by linarith [norm_nonneg (x 0 - x 1)]) htri
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
      linarith
    have hne : x 0 ≠ x 1 := fun heq ↦ by
      have h01 := hinj heq
      omega
    have hsq_ge := hdist_sq_ge (x 0) (hxC 0) (x 1) (hxC 1) hne
    linarith
  -- Upper bound on ballPackingRate 2 C:
  have hprefix_sum : ∀ K : ℕ,
      100 * (∑ j ∈ Finset.range (K + 1), Mseq j ^ 2) ≤ 101 * Mseq K ^ 2 := by
    intro K
    induction K with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hstep : 101 * Mseq k ^ 2 ≤ Mseq (k + 1) ^ 2 := by
        have h1 : 100 * Rseq k ≤ Rseq (k + 1) := hR_mono (Nat.lt_succ_self k)
        rw [hRM k, hRM (k + 1)] at h1
        have hM : 100 * Mseq k ≤ Mseq (k + 1) := by omega
        nlinarith
      omega
  have hball_ub : ballPackingRate 2 C ≤ ((2⁻¹ * Real.log (101 / 5000000) : ℝ) : EReal) := by
    rw [ballPackingRate_eq_limsup_closedBall]
    refine limsup_le_of_le (by isBoundedDefault) ((eventually_gt_atTop (1 : ℝ)).mono fun r hr ↦ ?_)
    by_cases hempty : C ∩ closedBall 0 r = ∅
    · rw [hempty, encard_empty]
      simp only [ENat.toENNReal_zero, ENNReal.zero_div, ENNReal.log_zero]
      rw [EReal.mul_bot_of_pos (by norm_num)]
      exact bot_le
    · obtain ⟨x₀, hx₀C, hx₀r⟩ := nonempty_iff_ne_empty.mpr hempty
      rw [mem_iUnion] at hx₀C
      obtain ⟨k₀, hxk₀⟩ := hx₀C
      have hk₀_le : (13 / 10 : ℝ) * (Rseq k₀ : ℝ) ≤ r :=
        (hnorm_lb k₀ x₀ hxk₀).trans (mem_closedBall_zero_iff.mp hx₀r)
      have hex_gt : ∃ m : ℕ, r < (13 / 10 : ℝ) * (Rseq m : ℝ) := by
        obtain ⟨m, hm⟩ := exists_nat_gt r
        refine ⟨m, hm.trans_le ?_⟩
        have hpow : m ≤ Rseq m := by
          dsimp only [Rseq]
          calc m ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self).le.trans
                (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ m))
            _ ≤ 100 ^ 2 ^ (m + 1) :=
                (Nat.lt_pow_self (by norm_num : 1 < 100)).le
        have hcast : (m : ℝ) ≤ Rseq m := Nat.cast_le.mpr hpow
        linarith
      classical
      let m₀ := Nat.find hex_gt
      have hm₀_gt : r < (13 / 10 : ℝ) * (Rseq m₀ : ℝ) := Nat.find_spec hex_gt
      have hm₀_pos : 0 < m₀ := by
        by_contra hm0
        have hm0' : m₀ = 0 := Nat.eq_zero_of_not_pos hm0
        have hk0_ge : Rseq 0 ≤ Rseq k₀ :=
          Nat.pow_le_pow_right (by norm_num)
            (Nat.pow_le_pow_right zero_lt_two (by omega))
        have hcast : (Rseq 0 : ℝ) ≤ Rseq k₀ := Nat.cast_le.mpr hk0_ge
        rw [hm0'] at hm₀_gt
        have hmul0 : (13 / 10 : ℝ) * (Rseq 0 : ℝ) ≤ (13 / 10 : ℝ) * (Rseq k₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hcast (by norm_num)
        exact (hk₀_le.trans' hmul0).not_gt hm₀_gt
      let K := m₀ - 1
      have hKm₀ : K + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
      have hK_le : (13 / 10 : ℝ) * (Rseq K : ℝ) ≤ r := by
        by_contra hlt
        rw [not_le] at hlt
        have hmin := Nat.find_min hex_gt (show K < m₀ by omega)
        exact hmin hlt
      let Ufin : Finset (EuclideanSpace ℝ (Fin 2)) :=
        (Finset.range (K + 1)).biUnion cluster
      have hsub_Ufin : C ∩ closedBall 0 r ⊆ (Ufin : Set (EuclideanSpace ℝ (Fin 2))) := by
        rintro x ⟨hxC, hxr⟩
        rw [mem_iUnion] at hxC
        obtain ⟨j, hxj⟩ := hxC
        have hj_le : (13 / 10 : ℝ) * (Rseq j : ℝ) ≤ r :=
          (hnorm_lb j x hxj).trans (mem_closedBall_zero_iff.mp hxr)
        have hj_lt : j < K + 1 := by
          by_contra hge
          rw [not_lt, hKm₀] at hge
          have hR_le : Rseq m₀ ≤ Rseq j :=
            Nat.pow_le_pow_right (by norm_num)
              (Nat.pow_le_pow_right zero_lt_two (Nat.add_le_add_right hge 1))
          have hcast : (Rseq m₀ : ℝ) ≤ Rseq j := Nat.cast_le.mpr hR_le
          linarith
        rw [Finset.coe_biUnion, mem_iUnion₂]
        exact ⟨j, Finset.mem_range.mpr hj_lt, hxj⟩
      have hcard_Ufin : 100 * Ufin.card ≤ 101 * Mseq K ^ 2 := by
        calc 100 * Ufin.card
          _ ≤ 100 * ∑ j ∈ Finset.range (K + 1), (cluster j).card :=
              Nat.mul_le_mul_left 100 Finset.card_biUnion_le
          _ = 100 * ∑ j ∈ Finset.range (K + 1), Mseq j ^ 2 := by simp_rw [hcard_cluster]
          _ ≤ 101 * Mseq K ^ 2 := hprefix_sum K
      have hcard_real : (Ufin.card : ℝ) ≤ (101 / 100 : ℝ) * (Mseq K : ℝ) ^ 2 := by
        have hcast : (100 : ℝ) * (Ufin.card : ℝ) ≤ 101 * (Mseq K : ℝ) ^ 2 := by
          exact_mod_cast hcard_Ufin
        linarith
      have hencard_le : ((C ∩ closedBall 0 r).encard : ℝ≥0∞) ≤
          ENNReal.ofReal ((101 / 100 : ℝ) * (Mseq K : ℝ) ^ 2) := by
        have h1 : (C ∩ closedBall 0 r).encard ≤ (Ufin.card : ℕ∞) := by
          simpa using encard_le_encard hsub_Ufin
        have h2 : ((C ∩ closedBall 0 r).encard : ℝ≥0∞) ≤ (Ufin.card : ℝ≥0∞) :=
          ENat.toENNReal_mono h1
        refine h2.trans ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard_real
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hvol_ball : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
          ENNReal.ofReal (Real.pi * r ^ 2) := by
        have h := InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ (Fin 2))
          (k := 1) (by simp) 0 r
        simp only [finrank_euclideanSpace_fin, pow_one, Nat.factorial_one, Nat.cast_one,
          div_one, ← ENNReal.ofReal_pow hr_pos.le,
          ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le 2)] at h
        rw [h]
        congr 1
        ring
      have hvol_ge : ENNReal.ofReal (5 * (Rseq K : ℝ) ^ 2) ≤
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
        rw [hvol_ball]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hsq_r : ((13 / 10 : ℝ) * (Rseq K : ℝ)) ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [(show (0 : ℝ) ≤ Rseq K from Nat.cast_nonneg _)]) hK_le
        nlinarith [sq_nonneg (Rseq K : ℝ)]
      have hR_eq : (Rseq K : ℝ) = 100 * (Mseq K : ℝ) := by exact_mod_cast hRM K
      have hM_pos : (0 : ℝ) < Mseq K := by
        dsimp only [Mseq]
        positivity
      have hratio_le : ((C ∩ closedBall 0 r).encard : ℝ≥0∞) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ≤
          ENNReal.ofReal (101 / 5000000) := by
        calc ((C ∩ closedBall 0 r).encard : ℝ≥0∞) /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
          _ ≤ ENNReal.ofReal ((101 / 100 : ℝ) * (Mseq K : ℝ) ^ 2) /
              ENNReal.ofReal (5 * (Rseq K : ℝ) ^ 2) :=
              ENNReal.div_le_div hencard_le hvol_ge
          _ = ENNReal.ofReal (((101 / 100 : ℝ) * (Mseq K : ℝ) ^ 2) / (5 * (Rseq K : ℝ) ^ 2)) :=
              (ENNReal.ofReal_div_of_pos (by rw [hR_eq]; positivity)).symm
          _ = ENNReal.ofReal (101 / 5000000) := by
              congr 1
              rw [hR_eq]
              field_simp [hM_pos.ne']
              norm_num
      have hlog_le := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hratio_le)
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))
      refine hlog_le.trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (by norm_num)]
      norm_cast
  -- Lower bound on cubePackingRate 2 C along K_k = Rseq k:
  have hcube_lb : ((2⁻¹ * Real.log (1 / 40000) : ℝ) : EReal) ≤ cubePackingRate 2 C := by
    rw [cubePackingRate_eq_limsup_scaledCube]
    by_contra hlt
    rw [not_le] at hlt
    have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
    obtain ⟨k, hk_gt⟩ := exists_nat_gt K₀
    have hRk_ge : K₀ ≤ (Rseq k : ℝ) := by
      have hpow : k ≤ Rseq k := by
        dsimp only [Rseq]
        exact (Nat.lt_two_pow_self).le.trans
          ((Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k)).trans
            (Nat.lt_pow_self (by norm_num : 1 < 100)).le)
      exact hk_gt.le.trans (Nat.cast_le.mpr hpow)
    have hspec := hK₀ (Rseq k : ℝ) hRk_ge
    have hsub_cube : (cluster k : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        C ∩ scaledCube 2 (Rseq k : ℝ) := by
      intro x hx
      refine ⟨mem_iUnion.mpr ⟨k, hx⟩, ?_⟩
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      obtain ⟨h0l, h0u, h1l, h1u⟩ :=
        hcoord_bounds k i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      have hR_nn : (0 : ℝ) ≤ Rseq k := Nat.cast_nonneg _
      rw [mem_scaledCube]
      intro idx
      fin_cases idx
      · change (96 / 100 : ℝ) * (Rseq k : ℝ) ≤ pt k i j 0 at h0l
        change pt k i j 0 ≤ (Rseq k : ℝ) at h0u
        change pt k i j 0 ∈ Icc (-(Rseq k : ℝ)) (Rseq k : ℝ)
        exact ⟨by linarith, h0u⟩
      · change (96 / 100 : ℝ) * (Rseq k : ℝ) ≤ pt k i j 1 at h1l
        change pt k i j 1 ≤ (Rseq k : ℝ) at h1u
        change pt k i j 1 ∈ Icc (-(Rseq k : ℝ)) (Rseq k : ℝ)
        exact ⟨by linarith, h1u⟩
    have hencard_ge : ENNReal.ofReal ((Mseq k : ℝ) ^ 2) ≤
        ((C ∩ scaledCube 2 (Rseq k : ℝ)).encard : ℝ≥0∞) := by
      have h1 : ((cluster k).card : ℕ∞) ≤ (C ∩ scaledCube 2 (Rseq k : ℝ)).encard := by
        simpa using encard_le_encard hsub_cube
      rw [hcard_cluster k] at h1
      have h2 := ENat.toENNReal_mono h1
      refine Eq.trans_le ?_ h2
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      push_cast
      rfl
    have hR_pos : (0 : ℝ) < Rseq k := by dsimp [Rseq]; positivity
    have hM_pos : (0 : ℝ) < Mseq k := by dsimp [Mseq]; positivity
    have hR_eq : (Rseq k : ℝ) = 100 * (Mseq k : ℝ) := by exact_mod_cast hRM k
    have hvol_cube : volume (scaledCube 2 (Rseq k : ℝ)) =
        ENNReal.ofReal (4 * (Rseq k : ℝ) ^ 2) := by
      rw [volume_scaledCube hR_pos.le]
      congr 1
      ring
    have hratio_ge : ENNReal.ofReal (1 / 40000) ≤
        ((C ∩ scaledCube 2 (Rseq k : ℝ)).encard : ℝ≥0∞) /
          volume (scaledCube 2 (Rseq k : ℝ)) := by
      rw [hvol_cube]
      calc ENNReal.ofReal (1 / 40000)
        _ = ENNReal.ofReal (((Mseq k : ℝ) ^ 2) / (4 * (Rseq k : ℝ) ^ 2)) := by
            congr 1
            rw [hR_eq]
            field_simp [hM_pos.ne']
            norm_num
        _ = ENNReal.ofReal ((Mseq k : ℝ) ^ 2) / ENNReal.ofReal (4 * (Rseq k : ℝ) ^ 2) :=
            ENNReal.ofReal_div_of_pos (by positivity)
        _ ≤ ((C ∩ scaledCube 2 (Rseq k : ℝ)).encard : ℝ≥0∞) /
            ENNReal.ofReal (4 * (Rseq k : ℝ) ^ 2) :=
            ENNReal.div_le_div_right hencard_ge _
    have hlog_ge : ((2⁻¹ * Real.log (1 / 40000) : ℝ) : EReal) ≤
        ((((2 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (((C ∩ scaledCube 2 (Rseq k : ℝ)).encard : ℝ≥0∞) /
            volume (scaledCube 2 (Rseq k : ℝ))) := by
      have hmono := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hratio_ge)
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹))
      refine Eq.trans_le ?_ hmono
      rw [ENNReal.log_ofReal_of_pos (by norm_num)]
      norm_cast
    exact hspec.not_ge hlog_ge
  have hstrict : ((2⁻¹ * Real.log (101 / 5000000) : ℝ) : EReal) <
      ((2⁻¹ * Real.log (1 / 40000) : ℝ) : EReal) := by
    refine EReal.coe_lt_coe_iff.mpr ?_
    have hlt_log : Real.log (101 / 5000000 : ℝ) < Real.log (1 / 40000 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨C, hpack, (hball_ub.trans_lt hstrict).trans_le hcube_lb⟩

end SpaceFraction

end Papers.arxiv_2211_04407
