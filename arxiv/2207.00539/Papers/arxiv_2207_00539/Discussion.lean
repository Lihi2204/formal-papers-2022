module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.BiasedSquare
public import Papers.arxiv_2207_00539.Asymptotics
import Papers.arxiv_2207_00539.GeneratingFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# Section 3 Biased Mean Minimum, Convergence Radius, and Decay Constant Minimum

Formalizes the biased-walk analytic results of Section 3 (`arXiv:2207.00539v1`, lines 1793–1800)
of Klotz and Sullivan under standard Lean axioms:

* Unique global minimum `C_* ∈ (1.629, 1.630)` of the biased expected trapping length on `(0, ∞)`
  (`biasedDouble_expected_length_min`).
* Linear asymptotic growth `E[L](C) / (2 * C) → 1` (`C → ∞`,
  `biasedDouble_expected_length_tendsto_atTop`) and divergence as `C → 0⁺`
  (`biasedDouble_expected_length_tendsto_zero`).
* Dominant real quartic pole `biasedDecayPole C ∈ (1, 7 / 5)` (`C > 0`), reducing to
  `(cos (π / 7))⁻¹` at `C = 1` (`biasedDecayPole_spec`, `biasedDecayPole_one`).
* Exact power-series radii of convergence `Summable (fun ℓ ↦ p_ℓ(C) * r ^ ℓ) ↔ r <
  biasedDecayPole C` for `r ≥ 0` on `L_∞`, `L*_∞`, and `\underline{L}*_∞`
  (`biasedDoubleProbL_radius`, `biasedOneSidedProbL_radius`, `biasedUnderProbL_radius`).
* Global minimum `C_{**} ∈ (1.74, 1.765)` of the exponential decay constant `(biasedDecayPole C)⁻¹`
  (`biasedDouble_decay_min`) and strict separation `C_* < C_{**}`
  (`biased_decay_min_gt_mean_min`).

## Source correspondence

Corresponds to Section 3 and Figure `fig:bias` (`arXiv:2207.00539v1`, lines 1793–1800).

## Formalization Notes

None in Section 3 (the prose phrase "with respect to the trapping length" at line 1793 refers to
the weighting factor `C`, as confirmed by Figure `fig:bias`). Also includes
`biasedUnderTwist_ogf_printed_ne`, refuting the Section 2.4.2 boxed proof display (`main.tex`
line 1600) which omits `C * x ^ 2 * y / (C + 1)`.
-/

public section

namespace Papers.arxiv_2207_00539

open Filter Finset Polynomial Set Topology
open scoped BigOperators

/-! ### 1. Biased Expected Length: Global Minimum and Limits (`C → ∞`, `C → 0⁺`) -/

private noncomputable def biasedMeanLen (C : ℝ) : ℝ :=
  2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
    (3 * C * (C + 1) * (2 * C ^ 2 + C + 1))

private def meanDerivNum (C : ℝ) : ℝ :=
  12 * C ^ 8 + 36 * C ^ 7 + 47 * C ^ 6 - 16 * C ^ 5 - 146 * C ^ 4 -
    212 * C ^ 3 - 133 * C ^ 2 - 48 * C - 12

private lemma biasedMeanLen_den_pos {C : ℝ} (hC : 0 < C) :
    0 < 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) := by positivity

private lemma biasedMeanLen_deriv {C : ℝ} (hC : 0 < C) :
    HasDerivAt biasedMeanLen
      (6 * meanDerivNum C / (3 * C * (C + 1) * (2 * C ^ 2 + C + 1)) ^ 2) C := by
  have hd_num : HasDerivAt
      (fun t : ℝ ↦ 2 * (6 * t ^ 5 + 41 * t ^ 4 + 56 * t ^ 3 + 51 * t ^ 2 + 38 * t + 12))
      (2 * (30 * C ^ 4 + 164 * C ^ 3 + 168 * C ^ 2 + 102 * C + 38)) C := by
    let f1 := ((hasDerivAt_pow 5 C).const_mul 6).add ((hasDerivAt_pow 4 C).const_mul 41)
    let f2 := f1.add ((hasDerivAt_pow 3 C).const_mul 56)
    let f3 := f2.add ((hasDerivAt_pow 2 C).const_mul 51)
    let f4 := (f3.add ((hasDerivAt_id C).const_mul 38)).add_const 12
    refine (f4.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv ?_
    · simp only [Pi.add_apply, id_eq]
    · simp only [Nat.cast_ofNat]; ring
  have hd_den : HasDerivAt
      (fun t : ℝ ↦ 3 * t * (t + 1) * (2 * t ^ 2 + t + 1))
      (3 * ((C + 1) * (2 * C ^ 2 + C + 1) + C * (2 * C ^ 2 + C + 1) +
        C * (C + 1) * (4 * C + 1))) C := by
    let g1 := ((hasDerivAt_id C).const_mul 3).mul ((hasDerivAt_id C).add_const 1)
    let g2 := (((hasDerivAt_pow 2 C).const_mul 2).add (hasDerivAt_id C)).add_const 1
    refine (g1.mul g2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.add_apply, id_eq]
    · simp only [Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat, id_eq]; ring
  have hden0 : 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) ≠ 0 := (biasedMeanLen_den_pos hC).ne'
  refine (hd_num.div hd_den hden0).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ rfl)
    |>.congr_deriv ?_
  dsimp only [meanDerivNum]; ring

private lemma meanDerivNum_sign :
    ∃ C_star : ℝ, 1629 / 1000 < C_star ∧ C_star < 1630 / 1000 ∧
      meanDerivNum C_star = 0 ∧
      (∀ C : ℝ, 0 < C → C < C_star → meanDerivNum C < 0) ∧
      (∀ C : ℝ, C_star < C → 0 < meanDerivNum C) := by
  let g : ℝ → ℝ := fun C ↦
    12 * C ^ 3 + 36 * C ^ 2 + 47 * C - 16 - 146 * C⁻¹ - 212 * (C ^ 2)⁻¹ -
      133 * (C ^ 3)⁻¹ - 48 * (C ^ 4)⁻¹ - 12 * (C ^ 5)⁻¹
  have hg_eq : ∀ {C : ℝ}, 0 < C → meanDerivNum C = C ^ 5 * g C := by
    intro C hC; dsimp only [meanDerivNum, g]; field_simp [hC.ne']
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    intro a ha b hb hab
    have hp : ∀ (k : ℕ) (hk : k ≠ 0), a ^ k < b ^ k := fun k hk ↦ pow_lt_pow_left₀ hab ha.le hk
    have hi : ∀ (k : ℕ) (hk : k ≠ 0), (b ^ k)⁻¹ < (a ^ k)⁻¹ := fun k hk ↦
      inv_strictAnti₀ (pow_pos ha k) (hp k hk)
    have h1 := hp 3 (by omega); have h2 := hp 2 (by omega); have h3 := hp 1 (by omega)
    have j1 := hi 1 (by omega); have j2 := hi 2 (by omega); have j3 := hi 3 (by omega)
    have j4 := hi 4 (by omega); have j5 := hi 5 (by omega)
    dsimp only [g]; simp only [pow_one] at h3 j1; linarith
  have hg_cont : ContinuousOn g (Icc (1629 / 1000) (1630 / 1000)) := by
    have hne : ∀ x ∈ Icc (1629 / 1000 : ℝ) (1630 / 1000), x ≠ 0 :=
      fun x hx ↦ by linarith [hx.1]
    have h2 : ∀ x ∈ Icc (1629 / 1000 : ℝ) (1630 / 1000), x ^ 2 ≠ 0 :=
      fun x hx ↦ pow_ne_zero 2 (hne x hx)
    have h3 : ∀ x ∈ Icc (1629 / 1000 : ℝ) (1630 / 1000), x ^ 3 ≠ 0 :=
      fun x hx ↦ pow_ne_zero 3 (hne x hx)
    have h4 : ∀ x ∈ Icc (1629 / 1000 : ℝ) (1630 / 1000), x ^ 4 ≠ 0 :=
      fun x hx ↦ pow_ne_zero 4 (hne x hx)
    have h5 : ∀ x ∈ Icc (1629 / 1000 : ℝ) (1630 / 1000), x ^ 5 ≠ 0 :=
      fun x hx ↦ pow_ne_zero 5 (hne x hx)
    fun_prop (disch := first | exact hne | exact h2 | exact h3 | exact h4 | exact h5)
  have hga : g (1629 / 1000) < 0 := by
    have hlt : meanDerivNum (1629 / 1000) < 0 := by dsimp only [meanDerivNum]; norm_num
    rw [hg_eq (by norm_num)] at hlt
    exact (mul_neg_iff.mp hlt).resolve_right (fun h ↦ by
      linarith [h.1, pow_pos (by norm_num : (0 : ℝ) < 1629 / 1000) 5]) |>.2
  have hgb : 0 < g (1630 / 1000) := by
    have hgt : 0 < meanDerivNum (1630 / 1000) := by dsimp only [meanDerivNum]; norm_num
    rw [hg_eq (by norm_num)] at hgt
    exact (mul_pos_iff.mp hgt).resolve_right (fun h ↦ by
      linarith [h.1, pow_pos (by norm_num : (0 : ℝ) < 1630 / 1000) 5]) |>.2
  obtain ⟨C_star, hmem, hg0⟩ :=
    intermediate_value_Icc (by norm_num : (1629 / 1000 : ℝ) ≤ 1630 / 1000)
      hg_cont ⟨hga.le, hgb.le⟩
  have hlo : 1629 / 1000 < C_star := lt_of_le_of_ne hmem.1 fun h ↦ by rw [← h] at hg0; linarith
  have hhi : C_star < 1630 / 1000 := lt_of_le_of_ne hmem.2 fun h ↦ by rw [h] at hg0; linarith
  have hC0 : 0 < C_star := by linarith
  refine ⟨C_star, hlo, hhi, by rw [hg_eq hC0, hg0, mul_zero], fun C hC hlt ↦ ?_, fun C hgt ↦ ?_⟩
  · have hglt : g C < g C_star := hg_mono hC hC0 hlt
    rw [hg_eq hC]; exact mul_neg_of_pos_of_neg (pow_pos hC 5) (by linarith)
  · have hCpos : 0 < C := hC0.trans hgt
    have hggt : g C_star < g C := hg_mono hC0 hCpos hgt
    rw [hg_eq hCpos]; exact mul_pos (pow_pos hCpos 5) (by linarith)

/-- Unique global minimum `C_* ∈ (1.629, 1.630)` of the biased expected trapping length on
`L_∞` (`C > 0`, `main.tex` line 1793 and Figure `fig:bias`). -/
theorem biasedDouble_expected_length_min :
    ∃! C_star : ℝ, 1629 / 1000 < C_star ∧ C_star < 1630 / 1000 ∧
      (∀ C : ℝ, 0 < C → C ≠ C_star →
        (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C_star ℓ) <
          (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ)) := by
  obtain ⟨C_star, hlo, hhi, _, hneg, hpos⟩ := meanDerivNum_sign
  have hC0 : 0 < C_star := by linarith
  have hcont_pos : ∀ {S : Set ℝ}, (∀ x ∈ S, 0 < x) → ContinuousOn biasedMeanLen S := by
    intro S hS
    unfold biasedMeanLen
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      (biasedMeanLen_den_pos (hS x hx)).ne'
  have hAnti : StrictAntiOn biasedMeanLen (Ioc 0 C_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 C_star) (hcont_pos fun _ hx ↦ hx.1) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(biasedMeanLen_deriv hx.1).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (hneg x hx.1 hx.2))
      (sq_pos_of_pos (biasedMeanLen_den_pos hx.1))
  have hMono : StrictMonoOn biasedMeanLen (Ici C_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici C_star)
      (hcont_pos fun _ hx ↦ hC0.trans_le hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hC0.trans hx
    rw [(biasedMeanLen_deriv hx0).deriv]
    exact div_pos (mul_pos (by norm_num) (hpos x hx))
      (sq_pos_of_pos (biasedMeanLen_den_pos hx0))
  have hmin : ∀ C : ℝ, 0 < C → C ≠ C_star → biasedMeanLen C_star < biasedMeanLen C := by
    intro C hC hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hAnti ⟨hC, hlt.le⟩ ⟨hC0, le_rfl⟩ hlt
    · exact hMono le_rfl hgt.le hgt
  refine ⟨C_star, ⟨hlo, hhi, fun C hC hne ↦ ?_⟩, fun C₂ ⟨_, _, hmin₂⟩ ↦ ?_⟩
  · rw [biasedDouble_expected_length hC0, biasedDouble_expected_length hC]
    exact hmin C hC hne
  · by_contra hne
    have h1 := hmin C₂ (by linarith) hne
    have h2 := hmin₂ C_star hC0 (Ne.symm hne)
    rw [biasedDouble_expected_length hC0, biasedDouble_expected_length (by linarith)] at h2
    dsimp only [biasedMeanLen] at h1
    linarith

/-- Linear asymptotic growth `E[L](C) / (2 * C) → 1` and `E[L](C) → +∞` as `C → +∞`
(`main.tex` line 1793). -/
theorem biasedDouble_expected_length_tendsto_atTop :
    Tendsto (fun C : ℝ ↦ (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ) / (2 * C)) atTop (𝓝 1) ∧
      Tendsto (fun C : ℝ ↦ ∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ) atTop atTop := by
  have hratio : Tendsto (fun C : ℝ ↦ (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ) / (2 * C))
      atTop (𝓝 1) := by
    have hzero : Tendsto (fun C : ℝ ↦ (30 : ℝ) / C) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [Metric.tendsto_nhds] at hzero ⊢
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ), hzero ε hε] with C hC1 hCε
    have hC0 : 0 < C := by linarith
    rw [biasedDouble_expected_length hC0]
    have hden_pos : 0 < 6 * C ^ 5 + 9 * C ^ 4 + 6 * C ^ 3 + 3 * C ^ 2 := by positivity
    have heq : 2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
        (3 * C * (C + 1) * (2 * C ^ 2 + C + 1)) / (2 * C) - 1 =
        (32 * C ^ 4 + 50 * C ^ 3 + 48 * C ^ 2 + 38 * C + 12) /
          (6 * C ^ 5 + 9 * C ^ 4 + 6 * C ^ 3 + 3 * C ^ 2) := by
      have hden1 : 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) ≠ 0 := (biasedMeanLen_den_pos hC0).ne'
      field_simp [hden1, hden_pos.ne', hC0.ne']; ring
    have hle1 : C ^ 1 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by omega)
    have hle2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by omega)
    have hle3 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by omega)
    have h1 : (1 : ℝ) ≤ C ^ 4 := one_le_pow₀ hC1
    have hnum_le : 32 * C ^ 4 + 50 * C ^ 3 + 48 * C ^ 2 + 38 * C + 12 ≤ 180 * C ^ 4 := by
      rw [pow_one] at hle1; linarith
    have hden_ge : 6 * C ^ 5 ≤ 6 * C ^ 5 + 9 * C ^ 4 + 6 * C ^ 3 + 3 * C ^ 2 := by
      have : 0 ≤ 9 * C ^ 4 + 6 * C ^ 3 + 3 * C ^ 2 := by positivity
      linarith
    have hbd : (32 * C ^ 4 + 50 * C ^ 3 + 48 * C ^ 2 + 38 * C + 12) /
        (6 * C ^ 5 + 9 * C ^ 4 + 6 * C ^ 3 + 3 * C ^ 2) ≤ 30 / C := by
      calc (32 * C ^ 4 + 50 * C ^ 3 + 48 * C ^ 2 + 38 * C + 12) /
            (6 * C ^ 5 + 9 * C ^ 4 + 6 * C ^ 3 + 3 * C ^ 2)
          ≤ (180 * C ^ 4) / (6 * C ^ 5) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 30 / C := by field_simp [hC0.ne']; ring
    have hnn : 0 ≤ 32 * C ^ 4 + 50 * C ^ 3 + 48 * C ^ 2 + 38 * C + 12 := by positivity
    rw [Real.dist_eq, heq, abs_of_nonneg (div_nonneg hnn hden_pos.le)]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hC0)] at hCε
    linarith
  refine ⟨hratio, ?_⟩
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (2 * b))] with C hC
  have hC1 : 1 ≤ C := le_trans (le_max_left _ _) hC
  have hC2b : 2 * b ≤ C := le_trans (le_max_right _ _) hC
  have hC0 : 0 < C := by linarith
  rw [biasedDouble_expected_length hC0]
  have hden_le : 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) ≤ 24 * C ^ 4 := by
    have h1 : C + 1 ≤ 2 * C := by linarith
    have h2 : 2 * C ^ 2 + C + 1 ≤ 4 * C ^ 2 := by nlinarith
    nlinarith
  have hnum_ge :
      12 * C ^ 5 ≤ 2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) := by
    have : 0 ≤ 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12 := by positivity
    linarith
  have hge : C / 2 ≤ 2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
      (3 * C * (C + 1) * (2 * C ^ 2 + C + 1)) := by
    calc C / 2 = (12 * C ^ 5) / (24 * C ^ 4) := by field_simp [hC0.ne']; ring
      _ ≤ _ := div_le_div₀ (by positivity) hnum_ge (biasedMeanLen_den_pos hC0) hden_le
  linarith

/-- Divergence `E[L](C) → +∞` as `C → 0⁺` (`main.tex` line 1793). -/
theorem biasedDouble_expected_length_tendsto_zero :
    Tendsto (fun C : ℝ ↦ ∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop b)] with C hC hCb
  rw [biasedDouble_expected_length hC.1]
  have hden_le : 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) ≤ 24 * C := by
    have h1 : C + 1 ≤ 2 := by linarith [hC.2]
    have h2 : 2 * C ^ 2 + C + 1 ≤ 4 := by nlinarith [hC.1, hC.2]
    nlinarith [hC.1]
  have hnum_ge :
      24 ≤ 2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) := by
    have : 0 ≤ 6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C := by
      positivity [hC.1.le]
    linarith
  have hge : C⁻¹ ≤ 2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
      (3 * C * (C + 1) * (2 * C ^ 2 + C + 1)) := by
    calc C⁻¹ = 24 / (24 * C) := by field_simp [hC.1.ne']
      _ ≤ _ := div_le_div₀ (by positivity) hnum_ge (biasedMeanLen_den_pos hC.1) hden_le
  linarith

/-! ### 2. Biased Quartic Decay Pole and Exact Convergence Radius -/

private lemma biasedUnderTwistOGF_strictMonoOn {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (fun x : ℝ ↦ biasedUnderTwistOGF C x 1) (Ico 0 2) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  simp only [biasedUnderTwistOGF_def, one_pow, mul_one]
  have ht1 : C * x₁ ^ 2 / (C + 1) < C * x₂ ^ 2 / (C + 1) :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hx₁.1 (by omega)) hC) (by positivity)
  have ht2 : x₁ ^ 3 / (2 * (1 + C) * (1 + C ^ 2)) < x₂ ^ 3 / (2 * (1 + C) * (1 + C ^ 2)) :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hx₁.1 (by omega)) (by positivity)
  have ht3 : x₁ ^ 4 / (2 * (1 + C) ^ 2 * (2 - x₁)) <
      x₂ ^ 4 / (2 * (1 + C) ^ 2 * (2 - x₂)) := by
    have h2x1 : 0 < 2 - x₁ := by linarith [hx₂.2]
    have h2x2 : 0 < 2 - x₂ := by linarith [hx₂.2]
    have hx2_pos : 0 < x₂ := lt_of_le_of_lt hx₁.1 hlt
    calc x₁ ^ 4 / (2 * (1 + C) ^ 2 * (2 - x₁))
        < x₂ ^ 4 / (2 * (1 + C) ^ 2 * (2 - x₁)) :=
          div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hx₁.1 (by omega))
            (mul_pos (by positivity) h2x1)
      _ < x₂ ^ 4 / (2 * (1 + C) ^ 2 * (2 - x₂)) :=
          div_lt_div_of_pos_left (pow_pos hx2_pos 4) (mul_pos (by positivity) h2x2)
            (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  linarith

private lemma one_sub_biasedUnderTwistOGF_eq {C x : ℝ} (hC : 0 < C) (hx : x ≠ 2) :
    1 - biasedUnderTwistOGF C x 1 =
      biasedSquareQuartic C x / (2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2)) := by
  rw [biasedUnderTwistOGF_def, biasedSquareQuartic_def]
  simp only [one_pow, mul_one]
  have h1 : C + 1 ≠ 0 := by linarith
  have h2 : 1 + C ≠ 0 := by linarith
  have h3 : 1 + C ^ 2 ≠ 0 := by positivity
  have h4 : 2 - x ≠ 0 := fun h ↦ hx (by linarith)
  have h5 : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  field_simp [h1, h2, h3, h4, h5]; ring

private lemma biasedSquareQuartic_at_one (C : ℝ) :
    biasedSquareQuartic C 1 = -C * (2 * C ^ 2 + C + 1) := by
  rw [biasedSquareQuartic_def]; ring

private lemma biasedSquareQuartic_at_seven_fifths (C : ℝ) :
    biasedSquareQuartic C (7 / 5) =
      (144 / 125) * C ^ 2 * (C - 1 / 48) ^ 2 + (37931 / 10000) * C ^ 2 +
        (999 / 625) * C + 536 / 125 := by
  rw [biasedSquareQuartic_def]; ring

private lemma abs_biasedUnderTwistOGF_at_one_lt_of_abs {C z : ℝ} (hC : 0 < C) (hz : |z| < 2) :
    |biasedUnderTwistOGF C z 1| ≤ biasedUnderTwistOGF C |z| 1 := by
  have h2 : 0 < 2 - z := by linarith [(abs_lt.mp hz).2]
  have h2' : 0 < 2 - |z| := by linarith [(abs_lt.mp hz).2]
  have hden : 2 - |z| ≤ |2 - z| := by rw [abs_of_pos h2]; linarith [le_abs_self z]
  rw [biasedUnderTwistOGF_def, biasedUnderTwistOGF_def]
  simp only [one_pow, mul_one]
  have htri : |C * z ^ 2 / (C + 1) + z ^ 3 / (2 * (1 + C) * (1 + C ^ 2)) +
        z ^ 4 / (2 * (1 + C) ^ 2 * (2 - z))| ≤
      |C * z ^ 2 / (C + 1)| + |z ^ 3 / (2 * (1 + C) * (1 + C ^ 2))| +
        |z ^ 4 / (2 * (1 + C) ^ 2 * (2 - z))| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ht1 : |C * z ^ 2 / (C + 1)| ≤ C * |z| ^ 2 / (C + 1) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < C + 1), abs_mul, abs_of_pos hC, abs_pow]
  have ht2 :
      |z ^ 3 / (2 * (1 + C) * (1 + C ^ 2))| ≤ |z| ^ 3 / (2 * (1 + C) * (1 + C ^ 2)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + C) * (1 + C ^ 2)), abs_pow]
  have ht3 :
      |z ^ 4 / (2 * (1 + C) ^ 2 * (2 - z))| ≤ |z| ^ 4 / (2 * (1 + C) ^ 2 * (2 - |z|)) := by
    rw [abs_div, abs_pow, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + C) ^ 2)]
    exact div_le_div₀ (by positivity) le_rfl (by positivity)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  linarith

private lemma biasedDecayPole_exists {C : ℝ} (hC : 0 < C) :
    ∃ r : ℝ, 1 < r ∧ r < 7 / 5 ∧ biasedSquareQuartic C r = 0 := by
  have hcont : ContinuousOn (fun x ↦ biasedSquareQuartic C x) (Icc 1 (7 / 5)) := by
    simp only [biasedSquareQuartic_def]; fun_prop
  have ha : biasedSquareQuartic C 1 < 0 := by
    rw [biasedSquareQuartic_at_one]; nlinarith [sq_nonneg C]
  have hb : 0 < biasedSquareQuartic C (7 / 5) := by
    rw [biasedSquareQuartic_at_seven_fifths]; positivity
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 7 / 5)
    hcont ⟨ha.le, hb.le⟩
  exact ⟨r, lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_eq; linarith,
    lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_eq; linarith, hr_eq⟩

/-- Dominant positive real root `biasedDecayPole C ∈ (1, 7 / 5)` of `biasedSquareQuartic C`,
whose reciprocal is the exponential decay constant of `biasedDoubleProbL C` (`C > 0`). -/
noncomputable def biasedDecayPole (C : ℝ) : ℝ :=
  if hC : 0 < C then Classical.choose (biasedDecayPole_exists hC) else 0

private lemma biasedSquareQuartic_neg_iff {C x : ℝ} (hC : 0 < C) (hx : x < 2) :
    biasedSquareQuartic C x < 0 ↔ biasedUnderTwistOGF C x 1 < 1 := by
  have h1 := one_sub_biasedUnderTwistOGF_eq (x := x) hC hx.ne
  have hden : 2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  rw [← sub_pos (a := 1) (b := biasedUnderTwistOGF C x 1), h1, div_pos_iff]
  constructor
  · intro h; exact Or.inr ⟨h, hden⟩
  · rintro (⟨_, _⟩ | ⟨h1', _⟩)
    · linarith
    · exact h1'

/-- Complete specification of `biasedDecayPole C` (`C > 0`): bounds `1 < r < 7 / 5`, root
characterization `biasedSquareQuartic C r = 0` (`biasedUnderTwistOGF C r 1 = 1`), uniqueness on
`[0, 2)`, and strict minimality in modulus among all real roots of `biasedSquareQuartic C`. -/
theorem biasedDecayPole_spec {C : ℝ} (hC : 0 < C) :
    let r := biasedDecayPole C
    1 < r ∧ r < 7 / 5 ∧ biasedSquareQuartic C r = 0 ∧ biasedUnderTwistOGF C r 1 = 1 ∧
      (∀ x : ℝ, 0 ≤ x → x < 2 → (biasedSquareQuartic C x = 0 ↔ x = r)) ∧
      (∀ z : ℝ, biasedSquareQuartic C z = 0 → z ≠ r → r < |z|) := by
  have hr_spec := Classical.choose_spec (biasedDecayPole_exists hC)
  set r := biasedDecayPole C
  have hr_def : r = Classical.choose (biasedDecayPole_exists hC) := by
    dsimp only [r, biasedDecayPole]; simp only [hC, ↓reduceDIte]
  rw [← hr_def] at hr_spec
  obtain ⟨hr1, hr75, hrq⟩ := hr_spec
  have hT1 : biasedUnderTwistOGF C r 1 = 1 := by
    have h1 := one_sub_biasedUnderTwistOGF_eq (x := r) hC (by linarith)
    rw [hrq, zero_div] at h1; linarith
  have huniq : ∀ x : ℝ, 0 ≤ x → x < 2 → (biasedSquareQuartic C x = 0 ↔ x = r) := by
    intro x hx0 hx2
    constructor
    · intro hxq
      have hxT : biasedUnderTwistOGF C x 1 = 1 := by
        have h1 := one_sub_biasedUnderTwistOGF_eq (x := x) hC hx2.ne
        rw [hxq, zero_div] at h1; linarith
      rcases lt_trichotomy x r with hlt | heq | hgt
      · exfalso
        have := biasedUnderTwistOGF_strictMonoOn hC ⟨hx0, hx2⟩ ⟨by linarith, by linarith⟩ hlt
        linarith
      · exact heq
      · exfalso
        have := biasedUnderTwistOGF_strictMonoOn hC ⟨by linarith, by linarith⟩ ⟨hx0, hx2⟩ hgt
        linarith
    · rintro rfl; exact hrq
  refine ⟨hr1, hr75, hrq, hT1, huniq, fun z hzq hne ↦ ?_⟩
  rcases lt_or_ge r |z| with hlt | hle
  · exact hlt
  · exfalso
    have hz2 : |z| < 2 := hle.trans_lt (by linarith)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hTlt : biasedUnderTwistOGF C |z| 1 < 1 :=
        (biasedUnderTwistOGF_strictMonoOn hC ⟨abs_nonneg z, hz2⟩
          ⟨by linarith, by linarith⟩ hlt).trans_eq hT1
      have hTabs := (abs_biasedUnderTwistOGF_at_one_lt_of_abs hC hz2).trans_lt hTlt
      have h1 := one_sub_biasedUnderTwistOGF_eq (x := z) hC (abs_lt.mp hz2).2.ne
      rw [hzq, zero_div] at h1
      linarith [(abs_lt.mp hTabs).2]
    · have hz_neg : z = -r := (abs_eq (by linarith)).mp heq |>.resolve_left hne
      subst hz_neg
      have hT_neg : biasedUnderTwistOGF C (-r) 1 < biasedUnderTwistOGF C r 1 := by
        rw [biasedUnderTwistOGF_def, biasedUnderTwistOGF_def]
        simp only [one_pow, mul_one]
        have h1 : C * (-r) ^ 2 / (C + 1) = C * r ^ 2 / (C + 1) := by ring
        have h2 : (-r) ^ 3 / (2 * (1 + C) * (1 + C ^ 2)) <
            r ^ 3 / (2 * (1 + C) * (1 + C ^ 2)) := by
          refine div_lt_div_of_pos_right ?_ (by positivity)
          have : 0 < r ^ 3 := pow_pos (by linarith) 3
          nlinarith
        have h3 : (-r) ^ 4 / (2 * (1 + C) ^ 2 * (2 - -r)) <
            r ^ 4 / (2 * (1 + C) ^ 2 * (2 - r)) := by
          rw [show (-r) ^ 4 = r ^ 4 by ring]
          refine div_lt_div_of_pos_left (pow_pos (by linarith) 4)
            (mul_pos (by positivity) (by linarith)) ?_
          have : 0 < 2 * (1 + C) ^ 2 := by positivity
          nlinarith
        linarith
      have hT_lt : biasedUnderTwistOGF C (-r) 1 < 1 := hT_neg.trans_eq hT1
      have h1 := one_sub_biasedUnderTwistOGF_eq (x := -r) hC (by linarith)
      rw [hzq, zero_div] at h1
      linarith

private lemma biasedSquareQuartic_sign_lt {C x : ℝ} (hC : 0 < C) (hx0 : 0 ≤ x)
    (hx : x < biasedDecayPole C) : biasedSquareQuartic C x < 0 := by
  obtain ⟨_, hr75, _, hT1, _, _⟩ := biasedDecayPole_spec hC
  have hlt : biasedUnderTwistOGF C x 1 < 1 :=
    (biasedUnderTwistOGF_strictMonoOn hC ⟨hx0, by linarith⟩
      ⟨by linarith, by linarith⟩ hx).trans_eq hT1
  have h1 := one_sub_biasedUnderTwistOGF_eq (x := x) hC (by linarith)
  have hden : 2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  nlinarith [div_mul_cancel₀ (biasedSquareQuartic C x) hden.ne]

private lemma biasedSquareQuartic_sign_gt {C x : ℝ} (hC : 0 < C)
    (hx : biasedDecayPole C < x) (hx2 : x < 2) : 0 < biasedSquareQuartic C x := by
  obtain ⟨hr1, _, _, hT1, _, _⟩ := biasedDecayPole_spec hC
  have hgt : 1 < biasedUnderTwistOGF C x 1 :=
    hT1.symm.trans_lt (biasedUnderTwistOGF_strictMonoOn hC
      ⟨by linarith, by linarith⟩ ⟨by linarith, hx2⟩ hx)
  have h1 := one_sub_biasedUnderTwistOGF_eq (x := x) hC hx2.ne
  have hden : 2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  nlinarith [div_mul_cancel₀ (biasedSquareQuartic C x) hden.ne]

/-- At `C = 1`, `biasedDecayPole 1` coincides with `(cos (π / 7))⁻¹` (`main.tex` line 1793). -/
theorem biasedDecayPole_one : biasedDecayPole 1 = (Real.cos (Real.pi / 7))⁻¹ := by
  obtain ⟨hx_eq, hx_lo, hx_hi, _⟩ := inv_cos_pi_div_seven_min_root
  have hq : biasedSquareQuartic 1 ((Real.cos (Real.pi / 7))⁻¹) = 0 := by
    rw [biasedSquareQuartic_def]
    linear_combination -4 * hx_eq
  exact ((biasedDecayPole_spec one_pos).2.2.2.2.1 _ (by linarith) (by linarith)).mp hq |>.symm

private lemma tsum_width_one_eq (pLW : ℕ → ℕ → ℝ) (pL : ℕ → ℝ)
    (hsum : ∀ ℓ, pL ℓ = ∑ w ∈ Finset.range (ℓ + 1), pLW ℓ w)
    (hzero : ∀ ℓ w, ℓ < w → pLW ℓ w = 0) (ℓ : ℕ) :
    ∑' w, pLW ℓ w * (1 : ℝ) ^ w = pL ℓ := by
  rw [hsum ℓ]
  refine (tsum_eq_sum fun w hw' ↦ ?_).trans (Finset.sum_congr rfl fun w _ ↦ by simp)
  rw [hzero ℓ w (Nat.lt_of_not_le (by simp only [Finset.mem_range, not_lt] at hw'; omega)),
    zero_mul]

private lemma biased_ogf_box_of_lt {C x : ℝ} (hC : 0 < C) (hx0 : 0 ≤ x)
    (hx : x < biasedDecayPole C) :
    |x * 1| < 2 ∧ |x ^ 2 * 1| < 2 ∧ biasedUnderTwistOGF C |x| |1| < 1 := by
  obtain ⟨_, hr75, _, hT1, _, _⟩ := biasedDecayPole_spec hC
  have hx2 : x ^ 2 < 2 := by nlinarith
  refine ⟨by rw [mul_one, abs_of_nonneg hx0]; linarith,
    by rw [mul_one, abs_of_nonneg (sq_nonneg x)]; exact hx2, ?_⟩
  rw [abs_of_nonneg hx0, abs_one]
  exact (biasedUnderTwistOGF_strictMonoOn hC ⟨hx0, by linarith⟩
    ⟨by linarith, by linarith⟩ hx).trans_eq hT1

private lemma biasedUnder_ogf_div_eq {C x : ℝ} (hC : 0 < C) (hx0 : 0 ≤ x)
    (hxr : x < biasedDecayPole C) :
    biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1) =
      C * x ^ 3 * (2 - x) * (2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2) /
        ((2 - x ^ 2) * (-biasedSquareQuartic C x)) := by
  obtain ⟨_, hr75, _, _, _, _⟩ := biasedDecayPole_spec hC
  have h1 : C + 1 ≠ 0 := by linarith
  have h2 : 1 + C ≠ 0 := by linarith
  have h3 : C ^ 2 + 1 ≠ 0 := by positivity
  have h4 : 1 + C ^ 2 ≠ 0 := by positivity
  have h5 : 2 - x ≠ 0 := by linarith
  have h6 : x - 2 ≠ 0 := by linarith
  have h7 : 2 - x ^ 2 ≠ 0 := by nlinarith
  have h8 : biasedSquareQuartic C x ≠ 0 := (biasedSquareQuartic_sign_lt hC hx0 hxr).ne
  rw [one_sub_biasedUnderTwistOGF_eq (x := x) hC (by linarith), biasedUnderHookOGF_def]
  simp only [one_pow, mul_one]
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8]; ring

private lemma biasedUnder_ogf_div_lower {C x : ℝ} (hC : 0 < C)
    (hx : x ∈ Ioo 1 (biasedDecayPole C)) :
    (3 * C / 5) * (-biasedSquareQuartic C x)⁻¹ ≤
      biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1) := by
  obtain ⟨_, hr75, _, _, _, _⟩ := biasedDecayPole_spec hC
  have hx0 : 0 ≤ x := by linarith [hx.1]
  rw [biasedUnder_ogf_div_eq hC hx0 hx.2]
  have hsq_neg : biasedSquareQuartic C x < 0 := biasedSquareQuartic_sign_lt hC hx0 hx.2
  have hx3_ge : 1 ≤ x ^ 3 := one_le_pow₀ hx.1.le
  have h2x_ge : 3 / 5 ≤ 2 - x := by linarith [hx.2]
  have h2x2_pos : 0 < 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2x2_le : 2 - x ^ 2 ≤ 1 := by nlinarith [hx.1]
  have hfac_ge : 1 ≤ 2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2 := by nlinarith [hx.1]
  have hnum_ge : 3 * C / 5 ≤
      C * x ^ 3 * (2 - x) * (2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2) := by
    calc 3 * C / 5 = C * 1 * (3 / 5) * 1 := by ring
      _ ≤ C * x ^ 3 * (2 - x) * (2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx3_ge hC.le)
          h2x_ge (by positivity) (by positivity)) hfac_ge (by positivity) (by positivity)
  have hden_pos : 0 < (2 - x ^ 2) * (-biasedSquareQuartic C x) :=
    mul_pos h2x2_pos (neg_pos.mpr hsq_neg)
  have hden_ub : (2 - x ^ 2) * (-biasedSquareQuartic C x) ≤ -biasedSquareQuartic C x := by
    nlinarith [neg_pos.mpr hsq_neg]
  calc (3 * C / 5) * (-biasedSquareQuartic C x)⁻¹
      = (3 * C / 5) / (-biasedSquareQuartic C x) := by rw [← div_eq_mul_inv]
    _ ≤ (C * x ^ 3 * (2 - x) * (2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2)) /
          ((2 - x ^ 2) * (-biasedSquareQuartic C x)) :=
        div_le_div₀ (by positivity) hnum_ge hden_pos hden_ub

private lemma not_summable_of_inv_quartic_lower {C c r : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hr : biasedDecayPole C ≤ r) {p : ℕ → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ)
    (hbound : ∀ x ∈ Ioo 1 (biasedDecayPole C),
      Summable (fun ℓ ↦ p ℓ * x ^ ℓ) ∧
        c * (-biasedSquareQuartic C x)⁻¹ ≤ ∑' ℓ, p ℓ * x ^ ℓ) :
    ¬ Summable (fun ℓ ↦ p ℓ * r ^ ℓ) := by
  obtain ⟨hr1, _, hrq, _, _, _⟩ := biasedDecayPole_spec hC
  set rStar := biasedDecayPole C
  intro hs
  have hs_star : Summable (fun ℓ ↦ p ℓ * rStar ^ ℓ) :=
    hs.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (hp ℓ) (by positivity))
      fun ℓ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr ℓ) (hp ℓ)
  set S := ∑' ℓ, p ℓ * rStar ^ ℓ
  have hlow : ∀ x ∈ Ioo 1 rStar, c * (-biasedSquareQuartic C x)⁻¹ ≤ S := by
    intro x hx
    obtain ⟨hsx, hval⟩ := hbound x hx
    exact hval.trans (hsx.tsum_le_tsum (fun ℓ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le ℓ) (hp ℓ)) hs_star)
  have hcont : ContinuousAt (fun x ↦ -biasedSquareQuartic C x) rStar := by
    simp only [biasedSquareQuartic_def]; fun_prop
  have htend0 : Tendsto (fun x ↦ -biasedSquareQuartic C x) (nhdsWithin rStar (Iio rStar))
      (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : -biasedSquareQuartic C rStar = 0 := by rw [hrq, neg_zero]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hr1] with x hx
      exact neg_pos.mpr (biasedSquareQuartic_sign_lt hC (by linarith [hx.1]) hx.2)
  have hinv := (tendsto_inv_nhdsGT_zero.comp htend0).const_mul_atTop hc
  have hmem_nhds : ∀ᶠ x in nhdsWithin rStar (Iio rStar), x ∈ Ioo 1 rStar :=
    Ioo_mem_nhdsLT hr1
  have hgtS : ∃ x ∈ Ioo 1 rStar, S + 1 ≤ c * (-biasedSquareQuartic C x)⁻¹ :=
    (hmem_nhds.and (hinv.eventually (eventually_ge_atTop (S + 1)))).exists
  obtain ⟨x, hx, hS1⟩ := hgtS
  linarith [hlow x hx]

/-- Exact power-series radius of convergence of the trapping-length distribution on `L_∞`:
for `C > 0` and `r ≥ 0`, `∑' ℓ, p_ℓ(C) * r ^ ℓ` converges iff `r < biasedDecayPole C`. -/
theorem biasedDoubleProbL_radius {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    Summable (fun ℓ ↦ biasedDoubleProbL C ℓ * r ^ ℓ) ↔ r < biasedDecayPole C := by
  obtain ⟨hr1, hr75, hrq, hT1, _, _⟩ := biasedDecayPole_spec hC
  set rStar := biasedDecayPole C
  have hw : ∀ ℓ : ℕ, ∑' w, biasedDoubleProbLW C ℓ w * (1 : ℝ) ^ w = biasedDoubleProbL C ℓ := by
    intro ℓ
    rw [biasedDoubleProbL_eq_sum_LW]
    refine (tsum_eq_sum fun w hw' ↦ ?_).trans (Finset.sum_congr rfl fun w _ ↦ by simp)
    rw [biasedDoubleProbLW_eq_zero_of_lt (Nat.lt_of_not_le (by
      simp only [Finset.mem_range, not_lt] at hw'; omega)), zero_mul]
  have hsum_lt : ∀ x : ℝ, 0 ≤ x → x < rStar →
      Summable (fun ℓ ↦ biasedDoubleProbL C ℓ * x ^ ℓ) ∧
      ∑' ℓ, biasedDoubleProbL C ℓ * x ^ ℓ =
        C * x ^ 5 * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) *
          (C * x ^ 3 - 2 * C * x ^ 2 + 2 * C * x - 4 * C + x ^ 3 + 2 * x ^ 2 - 2 * x - 4) /
          (-3 * (C + 1) * (x ^ 2 - 2) ^ 2 * biasedSquareQuartic C x) := by
    intro x hx0 hxr
    have hx2 : x ^ 2 < 2 := by nlinarith
    have hxy : |x * 1| < 2 := by rw [mul_one, abs_of_nonneg hx0]; linarith
    have hx2y : |x ^ 2 * 1| < 2 := by rw [mul_one, abs_of_nonneg (sq_nonneg x)]; exact hx2
    have ht : biasedUnderTwistOGF C |x| |1| < 1 := by
      rw [abs_of_nonneg hx0, abs_one]
      exact (biasedUnderTwistOGF_strictMonoOn hC ⟨hx0, by linarith⟩
        ⟨by linarith, by linarith⟩ hxr).trans_eq hT1
    have hbiv := biasedDouble_bivariate_ogf hC hxy hx2y ht
    have hsum : Summable fun ℓ ↦ biasedDoubleProbL C ℓ * x ^ ℓ :=
      hbiv.1.summable.congr fun ℓ ↦ by rw [hw ℓ]
    refine ⟨hsum, ?_⟩
    have htsum_eq : ∑' ℓ, biasedDoubleProbL C ℓ * x ^ ℓ =
        ∑' ℓ, (∑' w, biasedDoubleProbLW C ℓ w * (1 : ℝ) ^ w) * x ^ ℓ :=
      tsum_congr fun ℓ ↦ by rw [hw ℓ]
    rw [htsum_eq, hbiv.2]
    exact biasedDouble_length_rational hC (by simpa using hxy) (by simpa using hx2y)
      (biasedSquareQuartic_sign_lt hC hx0 hxr).ne
  constructor
  · intro hs
    by_contra hge
    rw [not_lt] at hge
    have hs_star : Summable (fun ℓ ↦ biasedDoubleProbL C ℓ * rStar ^ ℓ) :=
      hs.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (biasedDoubleProbL_nonneg hC ℓ) (by positivity))
        fun ℓ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hge ℓ)
          (biasedDoubleProbL_nonneg hC ℓ)
    set S := ∑' ℓ, biasedDoubleProbL C ℓ * rStar ^ ℓ
    have hlow : ∀ x ∈ Ioo 1 rStar,
        C / (25 * (C + 1)) * (-biasedSquareQuartic C x)⁻¹ ≤ S := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      obtain ⟨hsx, hval⟩ := hsum_lt x hx0 hx.2
      have hle_S : ∑' ℓ, biasedDoubleProbL C ℓ * x ^ ℓ ≤ S :=
        hsx.tsum_le_tsum (fun ℓ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx0 hx.2.le ℓ) (biasedDoubleProbL_nonneg hC ℓ)) hs_star
      rw [hval] at hle_S
      have hsq_neg : biasedSquareQuartic C x < 0 := biasedSquareQuartic_sign_lt hC hx0 hx.2
      have hx2_lt : x ^ 2 ≤ 49 / 25 := by nlinarith [hx.1, hx.2]
      have hx2_ge : 1 ≤ x ^ 2 := by nlinarith [hx.1]
      have hx5_ge : 1 ≤ x ^ 5 := one_le_pow₀ hx.1.le
      have hfac1 : 1 ≤ 2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2 := by nlinarith
      have hfac2 : 3 / 25 ≤ C * (2 - x) * (x ^ 2 + 2) + (x + 2) * (2 - x ^ 2) := by
        have : 0 ≤ C * (2 - x) * (x ^ 2 + 2) :=
          mul_nonneg (mul_nonneg hC.le (by linarith [hx.2])) (by positivity)
        nlinarith [hx.1]
      have hnum_eq : C * x ^ 5 * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) *
            (C * x ^ 3 - 2 * C * x ^ 2 + 2 * C * x - 4 * C + x ^ 3 + 2 * x ^ 2 - 2 * x - 4) =
          C * x ^ 5 * (2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2) *
            (C * (2 - x) * (x ^ 2 + 2) + (x + 2) * (2 - x ^ 2)) := by ring
      have hnum_ge : 3 * C / 25 ≤ C * x ^ 5 * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) *
          (C * x ^ 3 - 2 * C * x ^ 2 + 2 * C * x - 4 * C + x ^ 3 + 2 * x ^ 2 - 2 * x - 4) := by
        rw [hnum_eq]
        calc 3 * C / 25 = C * 1 * 1 * (3 / 25) := by ring
          _ ≤ C * x ^ 5 * (2 * C ^ 2 + C * (2 - x ^ 2) + x ^ 2) *
              (C * (2 - x) * (x ^ 2 + 2) + (x + 2) * (2 - x ^ 2)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx5_ge hC.le)
              hfac1 (by positivity) (by positivity)) hfac2 (by positivity) (by positivity)
      have hden_le : 0 < (x ^ 2 - 2) ^ 2 ∧ (x ^ 2 - 2) ^ 2 ≤ 1 := by
        constructor
        · exact sq_pos_of_ne_zero (by linarith)
        · have : -1 ≤ x ^ 2 - 2 := by linarith
          have : x ^ 2 - 2 ≤ -1 / 25 := by linarith
          nlinarith
      have hden_eq : -3 * (C + 1) * (x ^ 2 - 2) ^ 2 * biasedSquareQuartic C x =
          3 * (C + 1) * (x ^ 2 - 2) ^ 2 * (-biasedSquareQuartic C x) := by ring
      have hden_pos : 0 < 3 * (C + 1) * (x ^ 2 - 2) ^ 2 * (-biasedSquareQuartic C x) :=
        mul_pos (mul_pos (by positivity) hden_le.1) (neg_pos.mpr hsq_neg)
      have hden_ub : 3 * (C + 1) * (x ^ 2 - 2) ^ 2 * (-biasedSquareQuartic C x) ≤
          3 * (C + 1) * (-biasedSquareQuartic C x) := by
        nlinarith [hden_le.2, neg_pos.mpr hsq_neg]
      have hfrac : C / (25 * (C + 1)) * (-biasedSquareQuartic C x)⁻¹ ≤
          (3 * C / 25) / (3 * (C + 1) * (-biasedSquareQuartic C x)) := by
        have heq : C / (25 * (C + 1)) * (-biasedSquareQuartic C x)⁻¹ =
            (3 * C / 25) / (3 * (C + 1) * (-biasedSquareQuartic C x)) := by
          field_simp [hsq_neg.ne]
        exact heq.le
      calc C / (25 * (C + 1)) * (-biasedSquareQuartic C x)⁻¹
          ≤ (3 * C / 25) / (3 * (C + 1) * (-biasedSquareQuartic C x)) := hfrac
        _ ≤ (C * x ^ 5 * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) *
              (C * x ^ 3 - 2 * C * x ^ 2 + 2 * C * x - 4 * C +
                x ^ 3 + 2 * x ^ 2 - 2 * x - 4)) /
              (3 * (C + 1) * (x ^ 2 - 2) ^ 2 * (-biasedSquareQuartic C x)) :=
            div_le_div₀ (le_trans (by positivity [hC.le]) hnum_ge) hnum_ge hden_pos hden_ub
        _ ≤ S := by rw [← hden_eq]; exact hle_S
    have hcont : ContinuousAt (fun x ↦ -biasedSquareQuartic C x) rStar := by
      simp only [biasedSquareQuartic_def]; fun_prop
    have htend0 : Tendsto (fun x ↦ -biasedSquareQuartic C x) (nhdsWithin rStar (Iio rStar))
        (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : -biasedSquareQuartic C rStar = 0 := by rw [hrq, neg_zero]
        simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hr1] with x hx
        exact neg_pos.mpr (biasedSquareQuartic_sign_lt hC (by linarith [hx.1]) hx.2)
    have hinv := (tendsto_inv_nhdsGT_zero.comp htend0).const_mul_atTop
      (by positivity : 0 < C / (25 * (C + 1)))
    have hmem_nhds : ∀ᶠ x in nhdsWithin rStar (Iio rStar), x ∈ Ioo 1 rStar :=
      Ioo_mem_nhdsLT hr1
    have hgtS : ∃ x ∈ Ioo 1 rStar,
        S + 1 ≤ C / (25 * (C + 1)) * (-biasedSquareQuartic C x)⁻¹ :=
      (hmem_nhds.and (hinv.eventually (eventually_ge_atTop (S + 1)))).exists
    obtain ⟨x, hx, hS1⟩ := hgtS
    linarith [hlow x hx]
  · intro hlt; exact (hsum_lt r hr hlt).1

/-- Exact power-series radius of convergence of the trapping-length distribution on
`\underline{L}*_∞`: for `C > 0` and `r ≥ 0`, `∑' ℓ, \underline{p}*_ℓ(C) * r ^ ℓ` converges iff
`r < biasedDecayPole C` (`main.tex` line 1793). -/
theorem biasedUnderProbL_radius {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    Summable (fun ℓ ↦ biasedUnderProbL C ℓ * r ^ ℓ) ↔ r < biasedDecayPole C := by
  have hw := tsum_width_one_eq (biasedUnderProbLW C) (biasedUnderProbL C)
    (biasedUnderProbL_eq_sum_LW C) (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h)
  have hsum_lt : ∀ x : ℝ, 0 ≤ x → x < biasedDecayPole C →
      Summable (fun ℓ ↦ biasedUnderProbL C ℓ * x ^ ℓ) ∧
      ∑' ℓ, biasedUnderProbL C ℓ * x ^ ℓ =
        biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1) := by
    intro x hx0 hxr
    obtain ⟨hxy, hx2y, ht⟩ := biased_ogf_box_of_lt hC hx0 hxr
    have hbiv := biasedUnder_bivariate_ogf hC hxy hx2y ht
    refine ⟨hbiv.1.summable.congr fun ℓ ↦ by rw [hw ℓ], ?_⟩
    rw [← tsum_congr fun ℓ ↦ congrArg (· * x ^ ℓ) (hw ℓ), hbiv.2]
  constructor
  · intro hs
    by_contra hge
    rw [not_lt] at hge
    refine not_summable_of_inv_quartic_lower hC (by positivity : 0 < 3 * C / 5) hge
      (biasedUnderProbL_nonneg hC) (fun x hx ↦ ?_) hs
    obtain ⟨hsx, hval⟩ := hsum_lt x (by linarith [hx.1]) hx.2
    exact ⟨hsx, hval ▸ biasedUnder_ogf_div_lower hC hx⟩
  · intro hlt; exact (hsum_lt r hr hlt).1

/-- Exact power-series radius of convergence of the trapping-length distribution on `L*_∞`:
for `C > 0` and `r ≥ 0`, `∑' ℓ, p*_ℓ(C) * r ^ ℓ` converges iff `r < biasedDecayPole C`
(`main.tex` line 1793). -/
theorem biasedOneSidedProbL_radius {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    Summable (fun ℓ ↦ biasedOneSidedProbL C ℓ * r ^ ℓ) ↔ r < biasedDecayPole C := by
  have hw := tsum_width_one_eq (biasedOneSidedProbLW C) (biasedOneSidedProbL C)
    (biasedOneSidedProbL_eq_sum_LW C) (fun _ _ h ↦ biasedOneSidedProbLW_eq_zero_of_lt h)
  have hsum_lt : ∀ x : ℝ, 0 ≤ x → x < biasedDecayPole C →
      Summable (fun ℓ ↦ biasedOneSidedProbL C ℓ * x ^ ℓ) ∧
      ∑' ℓ, biasedOneSidedProbL C ℓ * x ^ ℓ =
        (x ^ 2 / 2 + 1 / (1 + C) * (x ^ 3 / (4 - 2 * x))) *
          (biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1)) +
          C / (1 + C) * (x ^ 3 / (4 - 2 * x ^ 2)) := by
    intro x hx0 hxr
    obtain ⟨hxy, hx2y, ht⟩ := biased_ogf_box_of_lt hC hx0 hxr
    have hbiv := biasedOneSided_bivariate_ogf hC hxy hx2y ht
    refine ⟨hbiv.1.summable.congr fun ℓ ↦ by rw [hw ℓ], ?_⟩
    rw [← tsum_congr fun ℓ ↦ congrArg (· * x ^ ℓ) (hw ℓ), hbiv.2]
    simp only [one_pow, mul_one]
  constructor
  · intro hs
    by_contra hge
    rw [not_lt] at hge
    refine not_summable_of_inv_quartic_lower hC (by positivity : 0 < 3 * C / 10) hge
      (biasedOneSidedProbL_nonneg hC) (fun x hx ↦ ?_) hs
    obtain ⟨_, hr75, _, _, _, _⟩ := biasedDecayPole_spec hC
    have hx0 : 0 ≤ x := by linarith [hx.1]
    obtain ⟨hsx, hval⟩ := hsum_lt x hx0 hx.2
    refine ⟨hsx, ?_⟩
    rw [hval]
    have hsq_neg : biasedSquareQuartic C x < 0 := biasedSquareQuartic_sign_lt hC hx0 hx.2
    have hneg_pos : 0 < -biasedSquareQuartic C x := neg_pos.mpr hsq_neg
    have hx2_ge : 1 ≤ x ^ 2 := by nlinarith [hx.1]
    have h42x : 0 < 4 - 2 * x := by linarith [hx.2]
    have h42x2 : 0 < 4 - 2 * x ^ 2 := by nlinarith [hx.1, hx.2]
    have hterm : 0 ≤ 1 / (1 + C) * (x ^ 3 / (4 - 2 * x)) := by positivity
    calc (3 * C / 10) * (-biasedSquareQuartic C x)⁻¹
        = (1 / 2) * ((3 * C / 5) * (-biasedSquareQuartic C x)⁻¹) := by ring
      _ ≤ (x ^ 2 / 2 + 1 / (1 + C) * (x ^ 3 / (4 - 2 * x))) *
            (biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1)) :=
          mul_le_mul (by linarith) (biasedUnder_ogf_div_lower hC hx)
            (by positivity) (by positivity)
      _ ≤ (x ^ 2 / 2 + 1 / (1 + C) * (x ^ 3 / (4 - 2 * x))) *
            (biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1)) +
            C / (1 + C) * (x ^ 3 / (4 - 2 * x ^ 2)) :=
          le_add_of_nonneg_right (by positivity)
  · intro hlt; exact (hsum_lt r hr hlt).1

/-! ### 3. Minimum of Exponential Decay Constant (`C_{**} ≈ 1.75`) and Strict Separation -/

private lemma biasedDecayPole_continuousOn : ContinuousOn biasedDecayPole (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro C₀ hC₀ ε hε
  obtain ⟨hr1, hr75, _, _, _⟩ := biasedDecayPole_spec hC₀
  set r₀ := biasedDecayPole C₀
  set δ := min (ε / 2) (min ((r₀ - 1) / 2) ((7 / 5 - r₀) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos (by linarith)) (half_pos (by linarith)))
  have hδ1 : 1 < r₀ - δ := by
    have := min_le_right (ε / 2) (min ((r₀ - 1) / 2) ((7 / 5 - r₀) / 2))
    have := min_le_left ((r₀ - 1) / 2) ((7 / 5 - r₀) / 2)
    linarith
  have hδ2 : r₀ + δ < 7 / 5 := by
    have := min_le_right (ε / 2) (min ((r₀ - 1) / 2) ((7 / 5 - r₀) / 2))
    have := min_le_right ((r₀ - 1) / 2) ((7 / 5 - r₀) / 2)
    linarith
  have hneg0 : biasedSquareQuartic C₀ (r₀ - δ) < 0 :=
    biasedSquareQuartic_sign_lt hC₀ (by linarith) (by linarith)
  have hpos0 : 0 < biasedSquareQuartic C₀ (r₀ + δ) :=
    biasedSquareQuartic_sign_gt hC₀ (by linarith) (by linarith)
  have hcontL : ContinuousAt (fun C ↦ biasedSquareQuartic C (r₀ - δ)) C₀ := by
    simp only [biasedSquareQuartic_def]; fun_prop
  have hcontR : ContinuousAt (fun C ↦ biasedSquareQuartic C (r₀ + δ)) C₀ := by
    simp only [biasedSquareQuartic_def]; fun_prop
  obtain ⟨η₁, hη₁, hB₁⟩ := Metric.continuousAt_iff.mp hcontL
    ((-biasedSquareQuartic C₀ (r₀ - δ)) / 2) (half_pos (neg_pos.mpr hneg0))
  obtain ⟨η₂, hη₂, hB₂⟩ := Metric.continuousAt_iff.mp hcontR
    ((biasedSquareQuartic C₀ (r₀ + δ)) / 2) (half_pos hpos0)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun C hC hdist ↦ ?_⟩
  have hC0 : 0 < C := hC
  have hnegC : biasedSquareQuartic C (r₀ - δ) < 0 := by
    have h := hB₁ (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hposC : 0 < biasedSquareQuartic C (r₀ + δ) := by
    have h := hB₂ (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  obtain ⟨_, _, _, hT1C, _, _⟩ := biasedDecayPole_spec hC0
  have hTlt : biasedUnderTwistOGF C (r₀ - δ) 1 < biasedUnderTwistOGF C (biasedDecayPole C) 1 := by
    rw [hT1C]; exact (biasedSquareQuartic_neg_iff hC0 (by linarith)).mp hnegC
  have hTgt : biasedUnderTwistOGF C (biasedDecayPole C) 1 < biasedUnderTwistOGF C (r₀ + δ) 1 := by
    rw [hT1C]
    have h1 := one_sub_biasedUnderTwistOGF_eq (x := r₀ + δ) hC0 (by linarith : r₀ + δ ≠ 2)
    have hden : 2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (r₀ + δ - 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    nlinarith [div_mul_cancel₀ (biasedSquareQuartic C (r₀ + δ)) hden.ne]
  have hrC_lo : r₀ - δ < biasedDecayPole C := by
    by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hTlt; exact lt_irrefl _ hTlt
    · have hcontra : biasedUnderTwistOGF C (biasedDecayPole C) 1 <
          biasedUnderTwistOGF C (r₀ - δ) 1 :=
        biasedUnderTwistOGF_strictMonoOn hC0
          ⟨by linarith [(biasedDecayPole_spec hC0).1],
            by linarith [(biasedDecayPole_spec hC0).2.1]⟩
          ⟨by linarith, by linarith⟩ hlt
      linarith
  have hrC_hi : biasedDecayPole C < r₀ + δ := by
    by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hTgt; exact lt_irrefl _ hTgt
    · have hcontra : biasedUnderTwistOGF C (r₀ + δ) 1 <
          biasedUnderTwistOGF C (biasedDecayPole C) 1 :=
        biasedUnderTwistOGF_strictMonoOn hC0 ⟨by linarith, by linarith⟩
          ⟨by linarith [(biasedDecayPole_spec hC0).1],
            by linarith [(biasedDecayPole_spec hC0).2.1]⟩ hlt
      linarith
  rw [Real.dist_eq, abs_lt]
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

private lemma decayPole_lt_x0_of_le {C : ℝ} (hC : 0 < C) (hCle : C ≤ 174 / 100) :
    biasedDecayPole C < 1129515 / 1000000 := by
  let x₀ : ℝ := 1129515 / 1000000
  let t : ℝ := (174 / 100) / C - 1
  have ht0 : 0 ≤ t := by dsimp [t]; rw [sub_nonneg, le_div_iff₀ hC]; linarith
  have ht1 : 1 + t ≠ 0 := by linarith
  have hC_eq : C = (174 / 100) / (1 + t) := by dsimp [t]; field_simp [hC.ne']; ring
  have hpoly : (1 + t) ^ 4 * biasedSquareQuartic C x₀ =
      (4564439262389327 / 4000000000000000 : ℝ) * t ^ 4 +
      (364264309633582516056553 / 80000000000000000000000 : ℝ) * t ^ 3 +
      (31695988641830246006362839 / 4000000000000000000000000 : ℝ) * t ^ 2 +
      (55290030830484628049341 / 500000000000000000000000 : ℝ) * t +
      (635461058640511924019 / 4000000000000000000000000 : ℝ) := by
    rw [hC_eq, biasedSquareQuartic_def]; dsimp only [x₀]; field_simp [ht1]; ring
  have hpos : 0 < biasedSquareQuartic C x₀ := by
    have h4 : 0 < (1 + t) ^ 4 := by positivity
    have hprod : 0 < (1 + t) ^ 4 * biasedSquareQuartic C x₀ := by rw [hpoly]; positivity
    exact (mul_pos_iff_of_pos_left h4).mp hprod
  dsimp only [x₀] at hpos
  by_contra hle; rw [not_lt] at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hpos; linarith [(biasedDecayPole_spec hC).2.2.1]
  · linarith [biasedSquareQuartic_sign_lt hC (by norm_num) hlt]

private lemma decayPole_lt_x0_of_ge {C : ℝ} (hCge : 1765 / 1000 ≤ C) :
    biasedDecayPole C < 1129515 / 1000000 := by
  have hC : 0 < C := by linarith
  let x₀ : ℝ := 1129515 / 1000000
  let t : ℝ := C - 1765 / 1000
  have ht0 : 0 ≤ t := sub_nonneg.mpr hCge
  have hC_eq : C = 1765 / 1000 + t := by dsimp [t]; ring
  have hpoly : biasedSquareQuartic C x₀ =
      (1920666901210673 / 4000000000000000 : ℝ) * t ^ 4 +
      (425834761187901219 / 200000000000000000 : ℝ) * t ^ 3 +
      (4265414237157655862701 / 1600000000000000000000 : ℝ) * t ^ 2 +
      (10583272380010834013513 / 160000000000000000000000 : ℝ) * t +
      (11481914447222073740659 / 64000000000000000000000000 : ℝ) := by
    rw [hC_eq, biasedSquareQuartic_def]; dsimp only [x₀]; ring
  have hpos : 0 < biasedSquareQuartic C x₀ := by rw [hpoly]; positivity
  dsimp only [x₀] at hpos
  by_contra hle; rw [not_lt] at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hpos; linarith [(biasedDecayPole_spec hC).2.2.1]
  · linarith [biasedSquareQuartic_sign_lt hC (by norm_num) hlt]

/-- Existence of a global minimizer `C_{**} ∈ (1.74, 1.765)` of the biased exponential decay
constant `(biasedDecayPole C)⁻¹` on `(0, ∞)` (`main.tex` line 1793). -/
theorem biasedDouble_decay_min :
    ∃ C_decay : ℝ, 174 / 100 < C_decay ∧ C_decay < 1765 / 1000 ∧
      (∀ C : ℝ, 0 < C → (biasedDecayPole C_decay)⁻¹ ≤ (biasedDecayPole C)⁻¹) := by
  let x₀ : ℝ := 1129515 / 1000000
  have hcont_inv :
      ContinuousOn (fun C ↦ (biasedDecayPole C)⁻¹) (Icc (174 / 100) (1765 / 1000)) :=
    (biasedDecayPole_continuousOn.mono fun C hx ↦
      show (0 : ℝ) < C by linarith [hx.1]).inv₀ fun C hx ↦
        ((biasedDecayPole_spec (show (0 : ℝ) < C by linarith [hx.1])).1.trans_le'
          (by norm_num)).ne'
  obtain ⟨C_decay, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (174 / 100 : ℝ) ≤ 1765 / 1000)) hcont_inv
  have hx0_neg : biasedSquareQuartic (7 / 4) x₀ < 0 := by
    rw [biasedSquareQuartic_def]; dsimp only [x₀]; norm_num
  have h74 : x₀ < biasedDecayPole (7 / 4) := by
    by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hx0_neg; linarith [(biasedDecayPole_spec (C := 7 / 4) (by norm_num)).2.2.1]
    · linarith [biasedSquareQuartic_sign_gt (by norm_num) hlt (by dsimp [x₀]; norm_num)]
  have hmin74 : (biasedDecayPole C_decay)⁻¹ ≤ (biasedDecayPole (7 / 4))⁻¹ :=
    hmin ⟨by norm_num, by norm_num⟩
  have h74_inv : (biasedDecayPole (7 / 4))⁻¹ < x₀⁻¹ :=
    inv_strictAnti₀ (by dsimp [x₀]; norm_num) h74
  have hCdec_lt : (biasedDecayPole C_decay)⁻¹ < x₀⁻¹ := hmin74.trans_lt h74_inv
  have hlo : 174 / 100 < C_decay := by
    refine lt_of_le_of_ne hmem.1 fun h ↦ ?_
    have hlt := decayPole_lt_x0_of_le (C := 174 / 100) (by norm_num) le_rfl
    have hinv : x₀⁻¹ < (biasedDecayPole (174 / 100))⁻¹ :=
      inv_strictAnti₀ (by linarith [(biasedDecayPole_spec (C := 174 / 100) (by norm_num)).1]) hlt
    rw [← h] at hCdec_lt; linarith
  have hhi : C_decay < 1765 / 1000 := by
    refine lt_of_le_of_ne hmem.2 fun h ↦ ?_
    have hlt := decayPole_lt_x0_of_ge (C := 1765 / 1000) le_rfl
    have hinv : x₀⁻¹ < (biasedDecayPole (1765 / 1000))⁻¹ :=
      inv_strictAnti₀ (by linarith [(biasedDecayPole_spec (C := 1765 / 1000) (by norm_num)).1]) hlt
    rw [h] at hCdec_lt; linarith
  refine ⟨C_decay, hlo, hhi, fun C hC ↦ ?_⟩
  rcases le_or_gt C (174 / 100) with hle | hgt
  · have hlt := decayPole_lt_x0_of_le hC hle
    have hinv : x₀⁻¹ < (biasedDecayPole C)⁻¹ :=
      inv_strictAnti₀ (by linarith [(biasedDecayPole_spec hC).1]) hlt
    linarith
  · rcases le_or_gt (1765 / 1000) C with hge | hlt
    · have hlt' := decayPole_lt_x0_of_ge hge
      have hinv : x₀⁻¹ < (biasedDecayPole C)⁻¹ :=
        inv_strictAnti₀ (by linarith [(biasedDecayPole_spec hC).1]) hlt'
      linarith
    · exact hmin ⟨hgt.le, hlt.le⟩

/-- Strict separation `C_* < C_{**}`: the global minimizer of the exponential decay constant
(`C_{**} ∈ (1.74, 1.765)`) lies strictly above the unique global minimizer of the mean trapping
length (`C_* ∈ (1.629, 1.630)`, `main.tex` line 1793). -/
theorem biased_decay_min_gt_mean_min :
    ∃ C_star C_decay : ℝ,
      1629 / 1000 < C_star ∧ C_star < 1630 / 1000 ∧
      174 / 100 < C_decay ∧ C_decay < 1765 / 1000 ∧
      C_star < C_decay ∧
      (∀ C : ℝ, 0 < C → C ≠ C_star →
        (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C_star ℓ) <
          (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ)) ∧
      (∀ C : ℝ, 0 < C → (biasedDecayPole C_decay)⁻¹ ≤ (biasedDecayPole C)⁻¹) := by
  obtain ⟨C_star, ⟨h1, h2, hmean⟩, _⟩ := biasedDouble_expected_length_min
  obtain ⟨C_decay, h3, h4, hdec⟩ := biasedDouble_decay_min
  exact ⟨C_star, C_decay, h1, h2, h3, h4, by linarith, hmean, hdec⟩

/-- Erratum counterexample (`main.tex` line 1600): the boxed proof display for
`\underline{T}^*(x, y)` omits `C * x ^ 2 * y / (C + 1)` and differs from `biasedUnderTwist_ogf`
at `(x, y) = (1, 1)` for every `C > 0`. -/
theorem biasedUnderTwist_ogf_printed_ne {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedUnderTwistProb C ℓ w * (1 : ℝ) ^ w) * (1 : ℝ) ^ ℓ ≠
      (1 : ℝ) ^ 3 * (1 : ℝ) ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) +
        (1 : ℝ) ^ 4 * (1 : ℝ) ^ 3 / (2 * (1 + C) ^ 2 * (2 - (1 : ℝ) * 1)) := by
  rw [biasedUnderTwist_ogf hC (by norm_num : |(1 : ℝ) * 1| < 2)]
  intro hEq
  have hzero : C * (1 : ℝ) ^ 2 * 1 / (C + 1) = 0 := by linarith
  have hpos : 0 < C * (1 : ℝ) ^ 2 * 1 / (C + 1) := by positivity
  linarith

end Papers.arxiv_2207_00539
