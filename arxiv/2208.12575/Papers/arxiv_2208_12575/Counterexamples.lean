module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Mujahid Abbas, Sergei
   Silvestrov, "Perov type T-contractive Mappings on Cone b-Metric Spaces with Generalized
   c-Distance", arXiv:2208.12575 (v1), https://arxiv.org/abs/2208.12575. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.ConeBMetric
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.GeneralizedCDistance
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.SequentialMaps
public import Papers.arxiv_2208_12575.ContractionDefs

/-!
# Genuine-Carrier Counterexamples to Unrepaired Fixed-Point Statements

This module constructs and verifies genuine-carrier counterexamples under standard Lean axioms
demonstrating that the unrepaired statements and over-general unit-interval examples in Nazir,
Abbas, and Silvestrov (`arXiv:2208.12575v1`) fail on solid Banach cones, cone $b$-metric spaces,
generalized $c$-distances, and contractive mappings satisfying all standing hypotheses of the paper:

1. **Discontinuous generalized $c$-distance on $[0, 1]$ for Perov $THR_1$ and $HR_1$
   contractions** (`exists_counterexample_theorem2_1`, `exists_counterexample_corollary2_33`):
   over $(E, P) = (\mathbb{R}, [0, \infty))$ and $X = [0, 1]$ with $b = 1$, $d(x, y) = |x - y|$,
   and $q(x, y) = 0$ if $x = y = 0$, $q(0, y) = 1$ if $y \ne 0$, and $q(x, y) = |x - y|$ if
   $x \ne 0$, the map $f(0) = 1/2$, $f(x) = x/4$ ($x \ne 0$) is a Perov $THR_1$-contraction
   (and $HR_1$-contraction) with $T = \mathrm{id}$ and $A = \frac{1}{2} I$, yet $f$ has no fixed
   point.
2. **Missing $T$-factor on the right-hand side on $[0, \infty)$**
   (`exists_counterexample_corollary2_5`): over $(E, P) = (\mathbb{R}, [0, \infty))$ and
   $X = [0, \infty)$ with $q(x, y) = d(x, y) = |x - y|$, the maps $T(x) = x / 10$ (injective,
   continuous, sequentially convergent) and $f(x) = 2x + 1$ satisfy
   $q(T(f x_1), T(f x_2)) \le \frac{1}{5} q(x_1, x_2)$, yet $f$ has no fixed point.
3. **Raw $THR_2$ and $HR_2$ contractions without $r(A_3) < 1$ on $\mathrm{Bool}$**
   (`exists_counterexample_theorem2_6_continuous_q`,
   `exists_counterexample_corollary2_7_continuous_q`): over $(E, P) = (\mathbb{R}, [0, \infty))$
   and $X = \mathrm{Bool}$ with discrete cone metric $q = d$ (which is jointly cone-sequentially
   continuous), $A_1 = A_2 = 0$, and $A_3 = 2 I$, the operator $I - A_3 = -I$ is invertible in
   $\mathcal{B}(\mathbb{R})$ with $r((I - A_3)^{-1}(A_1 + A_2)) = 0 < 1$ and $f = \mathrm{not}$
   satisfies the raw $THR_2$ / $HR_2$ condition, yet $f$ has no fixed point.
4. **Spectral-radius guarded $THR_2$ and $HR_2$ contractions with discontinuous $q$ on $[0, 1]$**
   (`exists_counterexample_theorem2_6_spectral_radius_lt_one`,
   `exists_counterexample_corollary2_7_spectral_radius_lt_one`): over the same space $(X, d, q)$
   as in (1), $A_1 = \frac{1}{2} I$, $A_2 = 0$, and $A_3 = \frac{1}{4} I$ satisfy
   $r(A_3) = 1/4 < 1$ and $r((I - A_3)^{-1}(A_1 + A_2)) = 2/3 < 1$, and $f(0) = 1/4$,
   $f(x) = x/4$ ($x \ne 0$) is a Perov $THR_2$-contraction (and $HR_2$-contraction), yet $f$ has
   no fixed point.
5. **Remark 2.9 implication non-equivalence** (`remark1_9_a3_not_equiv_increasing`): $A = -I$
   on $(\mathbb{R}, [0, \infty))$ vacuously satisfies the norm-$< 1$ positivity implication while
   failing monotonicity and cone preservation.
6. **General-metric counterexamples to Examples 2.2 and 2.5** (`exists_counterexample_example1_2`,
   `exists_counterexample_example1_5`): explicit metrics $\phi$ on $[0, 1]$ showing that $([0, 1],
   d)$ in Example 2.2 need not be complete, and that even for a complete $([0, 1], d)$ the map
   $q(x, y) = (a y^p, \eta a y^p)$ in Example 2.5 can fail both $(q_3)$ and $(q_4)$.

## Main declarations

- `Papers.arxiv_2208_12575.exists_counterexample_theorem2_1`
- `Papers.arxiv_2208_12575.exists_counterexample_corollary2_33`
- `Papers.arxiv_2208_12575.exists_counterexample_corollary2_5`
- `Papers.arxiv_2208_12575.exists_counterexample_theorem2_6_continuous_q`
- `Papers.arxiv_2208_12575.exists_counterexample_corollary2_7_continuous_q`
- `Papers.arxiv_2208_12575.exists_counterexample_theorem2_6_spectral_radius_lt_one`
- `Papers.arxiv_2208_12575.exists_counterexample_corollary2_7_spectral_radius_lt_one`
- `Papers.arxiv_2208_12575.remark1_9_a3_not_equiv_increasing`
- `Papers.arxiv_2208_12575.exists_counterexample_example1_2`
- `Papers.arxiv_2208_12575.exists_counterexample_example1_5`

## Source correspondence

- `main.tex` (`arXiv:2208.12575v1`):
  - Section 2 (Example 2.2 `\label{ex1.2}`, Example 2.5 `\label{ex1.5}`, Remark 2.9 `\label{1.9}`):
    `exists_counterexample_example1_2`, `exists_counterexample_example1_5`,
    `remark1_9_a3_not_equiv_increasing`.
  - Section 3 (Theorem 3.1 `\label{2.1}`, Corollary 3.3 `\label{2.33}`, Corollary 3.5
    `\label{c2.5}`,
    Theorem 3.6 `\label{t2.6}`, Corollary 3.7 `\label{c2.7}`):
    `exists_counterexample_theorem2_1`, `exists_counterexample_corollary2_33`,
    `exists_counterexample_corollary2_5`, `exists_counterexample_theorem2_6_continuous_q`,
    `exists_counterexample_corollary2_7_continuous_q`,
    `exists_counterexample_theorem2_6_spectral_radius_lt_one`,
    `exists_counterexample_corollary2_7_spectral_radius_lt_one`.
-/

@[expose] public section

open Filter Metric Set PaperLib
open scoped Topology

namespace Papers.arxiv_2208_12575

/-! ### Shared Real-Cone and Operator Helpers -/

section SharedHelpers

private lemma solid_Ici : (interior (Set.Ici (0 : ℝ))).Nonempty :=
  ⟨1, ConeMetric.interior_Ici_zero ▸ Set.mem_Ioi.mpr zero_lt_one⟩

private lemma coneLe_Ici_iff {x y : ℝ} :
    ConeMetric.coneLe (Set.Ici (0 : ℝ)) x y ↔ x ≤ y := by
  rw [ConeMetric.coneLe_iff, Set.mem_Ici, sub_nonneg]

private noncomputable def scalarCLM (c : ℝ) : ℝ →L[ℝ] ℝ :=
  c • ContinuousLinearMap.id ℝ ℝ

@[simp]
private lemma scalarCLM_apply (c x : ℝ) : scalarCLM c x = c * x := rfl

private lemma scalarCLM_mapsTo {c : ℝ} (hc : 0 ≤ c) :
    ∀ x ∈ Set.Ici (0 : ℝ), scalarCLM c x ∈ Set.Ici (0 : ℝ) := by
  intro x hx
  rw [Set.mem_Ici] at hx ⊢
  exact mul_nonneg hc hx

private lemma gelfandRadius_scalarCLM_lt_one {c : ℝ} (hc : |c| < 1) :
    gelfandRadius (scalarCLM c) < 1 := by
  have hnorm : ‖scalarCLM c‖ ≤ |c| := by
    rw [scalarCLM, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le
  exact (gelfandRadius_le_norm (scalarCLM c)).trans_lt (hnorm.trans_lt hc)

private lemma one_sub_scalarCLM_mul_inv {c : ℝ} (hc : c ≠ 1) :
    (1 - scalarCLM c) * scalarCLM (1 - c)⁻¹ = 1 := by
  have hne : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  refine ContinuousLinearMap.ext fun x ↦ ?_
  calc
    ((1 - scalarCLM c) * scalarCLM (1 - c)⁻¹) x
        = (1 - c) * (1 - c)⁻¹ * x := by simp [scalarCLM]; ring
    _ = x := by rw [mul_inv_cancel₀ hne, one_mul]

private lemma inv_mul_one_sub_scalarCLM {c : ℝ} (hc : c ≠ 1) :
    scalarCLM (1 - c)⁻¹ * (1 - scalarCLM c) = 1 := by
  have hne : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  refine ContinuousLinearMap.ext fun x ↦ ?_
  calc
    (scalarCLM (1 - c)⁻¹ * (1 - scalarCLM c)) x
        = (1 - c)⁻¹ * (1 - c) * x := by simp [scalarCLM]; ring
    _ = x := by rw [inv_mul_cancel₀ hne, one_mul]

private lemma isUnit_one_sub_scalarCLM {c : ℝ} (hc : c ≠ 1) :
    IsUnit (1 - scalarCLM c) :=
  ⟨⟨1 - scalarCLM c, scalarCLM (1 - c)⁻¹,
    one_sub_scalarCLM_mul_inv hc, inv_mul_one_sub_scalarCLM hc⟩, rfl⟩

private lemma ringInverse_one_sub_scalarCLM {c : ℝ} (hc : c ≠ 1) :
    Ring.inverse (1 - scalarCLM c) = scalarCLM (1 - c)⁻¹ :=
  Ring.inverse_unit
    ⟨1 - scalarCLM c, scalarCLM (1 - c)⁻¹,
      one_sub_scalarCLM_mul_inv hc, inv_mul_one_sub_scalarCLM hc⟩

end SharedHelpers

/-! ### Counterexample 1: Discontinuous Generalized $c$-Distance on $[0, 1]$ -/

section UnitIntervalJumpModel

private abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

private noncomputable def unitIccDist (x y : UnitIcc) : ℝ :=
  |(x : ℝ) - y|

private lemma unitIccDist_eq_dist : unitIccDist = (dist : UnitIcc → UnitIcc → ℝ) := by
  ext x y
  rw [unitIccDist, Subtype.dist_eq, Real.dist_eq]

private lemma unitIccDist_isConeBMetric :
    ConeMetric.IsConeBMetric (Set.Ici (0 : ℝ)) 1 unitIccDist := by
  rw [unitIccDist_eq_dist]
  exact ConeMetric.isConeMetric_dist.isConeBMetric

private lemma unitIccDist_isComplete :
    ConeMetric.IsComplete (Set.Ici (0 : ℝ)) unitIccDist := by
  rw [unitIccDist_eq_dist]
  exact ConeMetric.isComplete_dist_iff.mpr isClosed_Icc.completeSpace_coe

private noncomputable def unitIccJumpQ (x y : UnitIcc) : ℝ :=
  if (x : ℝ) = 0 then (if (y : ℝ) = 0 then 0 else 1) else |(x : ℝ) - y|

private lemma unitIccJumpQ_nonneg (x y : UnitIcc) : 0 ≤ unitIccJumpQ x y := by
  unfold unitIccJumpQ
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact abs_nonneg _

private lemma unitIccJumpQ_triangle (x y z : UnitIcc) :
    unitIccJumpQ x z ≤ 1 * (unitIccJumpQ x y + unitIccJumpQ y z) := by
  rw [one_mul]
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hz0 : 0 ≤ (z : ℝ) := z.2.1
  have hz1 : (z : ℝ) ≤ 1 := z.2.2
  unfold unitIccJumpQ
  by_cases hx : (x : ℝ) = 0 <;> by_cases hy : (y : ℝ) = 0 <;> by_cases hz : (z : ℝ) = 0
  · simp [hx, hy, hz]
  · simp [hx, hy, hz]
  · simp only [hx, ↓reduceIte, hy, hz]
    positivity
  · simp [hx, hy, hz, abs_nonneg]
  · simp [hx, hy, hz]
  · simp only [hx, ↓reduceIte, hy, hz]
    have hxz : |(x : ℝ) - z| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith [abs_nonneg ((x : ℝ) - 0)]
  · simp only [hx, ↓reduceIte, hy, hz]
    exact abs_sub_le (x : ℝ) (y : ℝ) 0
  · simp only [hx, ↓reduceIte, hy]
    exact abs_sub_le (x : ℝ) (y : ℝ) (z : ℝ)

private lemma unitIccJumpQ_lim_le (u : UnitIcc) (v : ℕ → UnitIcc) (v₀ : UnitIcc)
    (e : ℝ) (he : e ∈ Set.Ici (0 : ℝ))
    (hv : ConeMetric.ConvergesTo (Set.Ici (0 : ℝ)) unitIccDist v v₀)
    (huv : ∀ n : ℕ, ConeMetric.coneLe (Set.Ici (0 : ℝ)) (unitIccJumpQ u (v n)) e) :
    ConeMetric.coneLe (Set.Ici (0 : ℝ)) (unitIccJumpQ u v₀) ((1 : ℝ) • e) := by
  rw [unitIccDist_eq_dist, ConeMetric.convergesTo_dist_iff] at hv
  rw [coneLe_Ici_iff, one_smul]
  have he0 : 0 ≤ e := Set.mem_Ici.mp he
  have huv' : ∀ n : ℕ, unitIccJumpQ u (v n) ≤ e := fun n ↦ coneLe_Ici_iff.mp (huv n)
  by_cases hu : (u : ℝ) = 0
  · by_cases hv₀ : (v₀ : ℝ) = 0
    · simpa [unitIccJumpQ, hu, hv₀] using he0
    · have hv_coe : Tendsto (fun n : ℕ ↦ (v n : ℝ)) atTop (𝓝 (v₀ : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp hv
      have hev : ∀ᶠ n : ℕ in atTop, (v n : ℝ) ≠ 0 :=
        hv_coe.eventually_ne hv₀
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have h1 : (1 : ℝ) ≤ e := by
        simpa [unitIccJumpQ, hu, hN N le_rfl] using huv' N
      simpa [unitIccJumpQ, hu, hv₀] using h1
  · have htend : Tendsto (fun n : ℕ ↦ |(u : ℝ) - (v n : ℝ)|) atTop (𝓝 |(u : ℝ) - (v₀ : ℝ)|) :=
      (continuous_const.sub continuous_subtype_val).abs.continuousAt.tendsto.comp hv
    have hle : ∀ n : ℕ, |(u : ℝ) - (v n : ℝ)| ≤ e := fun n ↦ by
      simpa [unitIccJumpQ, hu] using huv' n
    simpa [unitIccJumpQ, hu] using le_of_tendsto htend (Eventually.of_forall hle)

private lemma unitIccJumpQ_ball_control (eStar : ℝ) (heStar : eStar ∈ interior (Set.Ici (0 : ℝ))) :
    ∃ e ∈ interior (Set.Ici (0 : ℝ)), ∀ x y z : UnitIcc,
      ConeMetric.coneLl (Set.Ici (0 : ℝ)) (unitIccJumpQ z x) e →
      ConeMetric.coneLl (Set.Ici (0 : ℝ)) (unitIccJumpQ z y) e →
      ConeMetric.coneLl (Set.Ici (0 : ℝ)) (unitIccDist x y) eStar := by
  rw [ConeMetric.interior_Ici_zero, Set.mem_Ioi] at heStar
  refine ⟨min (eStar / 2) 1,
    ConeMetric.interior_Ici_zero ▸ Set.mem_Ioi.mpr (lt_min (half_pos heStar) zero_lt_one), ?_⟩
  intro x y z hzx hzy
  rw [ConeMetric.coneLl_Ici_iff] at hzx hzy ⊢
  have hzx1 : unitIccJumpQ z x < 1 := hzx.trans_le (min_le_right _ _)
  have hzy1 : unitIccJumpQ z y < 1 := hzy.trans_le (min_le_right _ _)
  by_cases hz : (z : ℝ) = 0
  · have hx0 : (x : ℝ) = 0 := by
      by_contra hx
      simp [unitIccJumpQ, hz, hx] at hzx1
    have hy0 : (y : ℝ) = 0 := by
      by_contra hy
      simp [unitIccJumpQ, hz, hy] at hzy1
    simp [unitIccDist, hx0, hy0, heStar]
  · have hzx' : |(z : ℝ) - x| < eStar / 2 := by
      simpa [unitIccJumpQ, hz] using hzx.trans_le (min_le_left _ _)
    have hzy' : |(z : ℝ) - y| < eStar / 2 := by
      simpa [unitIccJumpQ, hz] using hzy.trans_le (min_le_left _ _)
    have htri : |(x : ℝ) - y| ≤ |(z : ℝ) - x| + |(z : ℝ) - y| := by
      rw [abs_sub_comm (z : ℝ) (x : ℝ)]
      exact abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)
    change |(x : ℝ) - y| < eStar
    linarith

private lemma unitIccJumpQ_isGeneralizedCDistance :
    ConeMetric.IsGeneralizedCDistance (Set.Ici (0 : ℝ)) 1 unitIccDist unitIccJumpQ :=
  ⟨fun x y ↦ coneLe_Ici_iff.mpr (unitIccJumpQ_nonneg x y),
   fun x y z ↦ coneLe_Ici_iff.mpr (unitIccJumpQ_triangle x y z),
   unitIccJumpQ_lim_le,
   unitIccJumpQ_ball_control⟩

private noncomputable def unitIccJumpMap1 (x : UnitIcc) : UnitIcc :=
  if (x : ℝ) = 0 then ⟨1 / 2, by norm_num⟩
  else ⟨(x : ℝ) / 4, by have := x.2.1; have := x.2.2; constructor <;> linarith⟩

private lemma unitIccJumpMap1_no_fixedPt : ∀ x : UnitIcc, unitIccJumpMap1 x ≠ x := by
  intro x hfx
  have hval : (unitIccJumpMap1 x : ℝ) = (x : ℝ) := congrArg Subtype.val hfx
  unfold unitIccJumpMap1 at hval
  split_ifs at hval with hx
  · linarith
  · exact hx (by linarith)

private lemma unitIccJumpMap1_isPerovHR1 :
    IsPerovHR1Contraction (Set.Ici (0 : ℝ)) 1 unitIccJumpQ unitIccJumpMap1 := by
  refine ⟨scalarCLM (1 / 2), ?_, scalarCLM_mapsTo (by norm_num), ?_⟩
  · rw [scalarCLM, smul_smul, one_mul]
    exact gelfandRadius_scalarCLM_lt_one (by norm_num)
  · intro x₁ x₂
    simp only [id_eq, coneLe_Ici_iff, scalarCLM_apply]
    by_cases hx₁ : (x₁ : ℝ) = 0 <;> by_cases hx₂ : (x₂ : ℝ) = 0
    · left
      simp [unitIccJumpMap1, hx₁, hx₂, unitIccJumpQ]
    · left
      have hx₂_pos : 0 < (x₂ : ℝ) := lt_of_le_of_ne x₂.2.1 (Ne.symm hx₂)
      have hx₂_le : (x₂ : ℝ) ≤ 1 := x₂.2.2
      have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simp only [unitIccJumpMap1, hx₁, ↓reduceIte, hx₂, unitIccJumpQ, h12]
      rw [abs_le]
      constructor <;> linarith
    · right; right
      have hx₁_pos : 0 < (x₁ : ℝ) := lt_of_le_of_ne x₁.2.1 (Ne.symm hx₁)
      have hx₁_le : (x₁ : ℝ) ≤ 1 := x₁.2.2
      have h14 : (x₁ : ℝ) / 4 ≠ 0 := by positivity
      have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simp only [unitIccJumpMap1, hx₁, ↓reduceIte, hx₂, unitIccJumpQ, h14, h12]
      rw [abs_le]
      constructor <;> linarith
    · left
      have hx₁_pos : 0 < (x₁ : ℝ) := lt_of_le_of_ne x₁.2.1 (Ne.symm hx₁)
      have h14 : (x₁ : ℝ) / 4 ≠ 0 := by positivity
      simp only [unitIccJumpMap1, hx₁, ↓reduceIte, hx₂, unitIccJumpQ, h14]
      rw [show (x₁ : ℝ) / 4 - (x₂ : ℝ) / 4 = (1 / 4 : ℝ) * ((x₁ : ℝ) - (x₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [abs_nonneg ((x₁ : ℝ) - (x₂ : ℝ))]

/-- Genuine-carrier counterexample showing that a Perov $THR_1$-contraction on a complete cone
$b$-metric space over a solid Banach cone with a generalized $c$-distance and an injective,
cone-sequentially continuous, cone-sequentially convergent map $T$ need not have a fixed point
when $q$ is not assumed jointly cone-sequentially continuous. -/
theorem exists_counterexample_theorem2_1 :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (b : ℝ) (d q : X → X → E) (T f : X → X),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeBMetric P b d ∧ ConeMetric.IsComplete P d ∧
        ConeMetric.IsGeneralizedCDistance P b d q ∧
        Function.Injective T ∧ ConeMetric.IsConeSeqContinuous P d T ∧
        ConeMetric.IsConeSequentiallyConvergent P d T ∧
        IsPerovTHR1Contraction P b q T f ∧
        ∀ x : X, f x ≠ x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), UnitIcc,
    ⟨⟨0, le_rfl, zero_le_one⟩⟩, 1, unitIccDist, unitIccJumpQ, id, unitIccJumpMap1,
    ConeMetric.isCone_Ici, solid_Ici, unitIccDist_isConeBMetric, unitIccDist_isComplete,
    unitIccJumpQ_isGeneralizedCDistance, Function.injective_id,
    ConeMetric.isConeSeqContinuous_id _ _, ConeMetric.isConeSequentiallyConvergent_id _ _,
    unitIccJumpMap1_isPerovHR1, unitIccJumpMap1_no_fixedPt⟩

/-- Genuine-carrier counterexample showing that a Perov $HR_1$-contraction ($T = \mathrm{id}$) on
a complete cone $b$-metric space over a solid Banach cone with a generalized $c$-distance need not
have a fixed point when $q$ is not assumed jointly cone-sequentially continuous. -/
theorem exists_counterexample_corollary2_33 :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (b : ℝ) (d q : X → X → E) (f : X → X),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeBMetric P b d ∧ ConeMetric.IsComplete P d ∧
        ConeMetric.IsGeneralizedCDistance P b d q ∧
        IsPerovHR1Contraction P b q f ∧
        ∀ x : X, f x ≠ x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), UnitIcc,
    ⟨⟨0, le_rfl, zero_le_one⟩⟩, 1, unitIccDist, unitIccJumpQ, unitIccJumpMap1,
    ConeMetric.isCone_Ici, solid_Ici, unitIccDist_isConeBMetric, unitIccDist_isComplete,
    unitIccJumpQ_isGeneralizedCDistance, unitIccJumpMap1_isPerovHR1, unitIccJumpMap1_no_fixedPt⟩

end UnitIntervalJumpModel

/-! ### Counterexample 2: Missing $T$-Factor on the Right-Hand Side -/

section MissingTFactorModel

private abbrev NonnegReal : Type := Set.Ici (0 : ℝ)

private noncomputable def nonnegRealDist (x y : NonnegReal) : ℝ :=
  |(x : ℝ) - y|

private lemma nonnegRealDist_eq_dist :
    nonnegRealDist = (dist : NonnegReal → NonnegReal → ℝ) := by
  ext x y
  rw [nonnegRealDist, Subtype.dist_eq, Real.dist_eq]

private lemma nonnegRealDist_isConeMetric :
    ConeMetric.IsConeMetric (Set.Ici (0 : ℝ)) nonnegRealDist := by
  rw [nonnegRealDist_eq_dist]
  exact ConeMetric.isConeMetric_dist

private lemma nonnegRealDist_isComplete :
    ConeMetric.IsComplete (Set.Ici (0 : ℝ)) nonnegRealDist := by
  rw [nonnegRealDist_eq_dist]
  exact ConeMetric.isComplete_dist_iff.mpr isClosed_Ici.completeSpace_coe

private lemma nonnegRealDist_isGeneralizedCDistance :
    ConeMetric.IsGeneralizedCDistance (Set.Ici (0 : ℝ)) 1 nonnegRealDist nonnegRealDist := by
  refine ⟨fun x y ↦ coneLe_Ici_iff.mpr (abs_nonneg _), fun x y z ↦ ?_, ?_, ?_⟩
  · rw [coneLe_Ici_iff, one_smul]
    exact abs_sub_le (x : ℝ) (y : ℝ) (z : ℝ)
  · intro u v v₀ e he hv huv
    rw [nonnegRealDist_eq_dist, ConeMetric.convergesTo_dist_iff] at hv
    rw [coneLe_Ici_iff, one_smul]
    have htend : Tendsto (fun n : ℕ ↦ |(u : ℝ) - (v n : ℝ)|) atTop (𝓝 |(u : ℝ) - (v₀ : ℝ)|) :=
      (continuous_const.sub continuous_subtype_val).abs.continuousAt.tendsto.comp hv
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦ coneLe_Ici_iff.mp (huv n))
  · intro eStar heStar
    rw [ConeMetric.interior_Ici_zero, Set.mem_Ioi] at heStar
    refine ⟨eStar / 2, ConeMetric.interior_Ici_zero ▸ Set.mem_Ioi.mpr (half_pos heStar),
      fun x y z hzx hzy ↦ ?_⟩
    rw [ConeMetric.coneLl_Ici_iff] at hzx hzy ⊢
    change |(x : ℝ) - y| < eStar
    have hzx' : |(z : ℝ) - x| < eStar / 2 := hzx
    have hzy' : |(z : ℝ) - y| < eStar / 2 := hzy
    rw [abs_sub_comm (z : ℝ) (x : ℝ)] at hzx'
    exact (abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)).trans_lt (by linarith)

private noncomputable def nonnegRealT (x : NonnegReal) : NonnegReal :=
  ⟨(x : ℝ) / 10, Set.mem_Ici.mpr (by have hx : 0 ≤ (x : ℝ) := x.2; linarith)⟩

private lemma nonnegRealT_injective : Function.Injective nonnegRealT := by
  intro x y hxy
  ext
  have hval : (x : ℝ) / 10 = (y : ℝ) / 10 := congrArg Subtype.val hxy
  linarith

private lemma nonnegRealT_seqContinuous :
    ConeMetric.IsConeSeqContinuous (Set.Ici (0 : ℝ)) nonnegRealDist nonnegRealT := by
  rw [nonnegRealDist_eq_dist, ConeMetric.isConeSeqContinuous_dist_iff]
  exact Continuous.subtype_mk (continuous_subtype_val.div_const 10) _

private lemma nonnegRealT_seqConvergent :
    ConeMetric.IsConeSequentiallyConvergent (Set.Ici (0 : ℝ)) nonnegRealDist nonnegRealT := by
  rw [nonnegRealDist_eq_dist, ConeMetric.isConeSequentiallyConvergent_dist_iff]
  intro y ⟨z, hz⟩
  have hz0 : 0 ≤ (z : ℝ) := z.2
  refine ⟨⟨10 * (z : ℝ), Set.mem_Ici.mpr (by linarith)⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have hval : Tendsto (fun n : ℕ ↦ (y n : ℝ) / 10) atTop (𝓝 (z : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz
  have heq : (fun n : ℕ ↦ (y n : ℝ)) = fun n : ℕ ↦ 10 * ((y n : ℝ) / 10) := by
    ext n
    ring
  rw [heq]
  exact hval.const_mul 10

private noncomputable def nonnegRealF (x : NonnegReal) : NonnegReal :=
  ⟨2 * (x : ℝ) + 1, Set.mem_Ici.mpr (by have hx : 0 ≤ (x : ℝ) := x.2; linarith)⟩

private lemma nonnegRealF_no_fixedPt : ∀ x : NonnegReal, nonnegRealF x ≠ x := by
  intro x hfx
  have hx : 0 ≤ (x : ℝ) := x.2
  have hval : 2 * (x : ℝ) + 1 = (x : ℝ) := congrArg Subtype.val hfx
  linarith

/-- Genuine-carrier counterexample showing that replacing $q(T x_1, T x_2)$ by $q(x_1, x_2)$ on
the right-hand side of a Perov $T$-contraction inequality on a complete cone metric space with a
continuous generalized $c$-distance and an injective, cone-sequentially continuous,
cone-sequentially convergent map $T$ yields a fixed-point-free self-map. -/
theorem exists_counterexample_corollary2_5 :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (d q : X → X → E) (T f : X → X)
      (A : E →L[ℝ] E),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeMetric P d ∧ ConeMetric.IsConeBMetric P 1 d ∧
        ConeMetric.IsComplete P d ∧ ConeMetric.IsGeneralizedCDistance P 1 d q ∧
        Function.Injective T ∧ ConeMetric.IsConeSeqContinuous P d T ∧
        ConeMetric.IsConeSequentiallyConvergent P d T ∧
        gelfandRadius ((1 : ℝ) • A) < 1 ∧ (∀ x ∈ P, A x ∈ P) ∧
        (∀ x₁ x₂ : X, ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q x₁ x₂))) ∧
        ∀ x : X, f x ≠ x := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), NonnegReal,
    ⟨⟨0, le_rfl⟩⟩, nonnegRealDist, nonnegRealDist, nonnegRealT, nonnegRealF, scalarCLM (1 / 5),
    ConeMetric.isCone_Ici, solid_Ici, nonnegRealDist_isConeMetric,
    nonnegRealDist_isConeMetric.isConeBMetric, nonnegRealDist_isComplete,
    nonnegRealDist_isGeneralizedCDistance, nonnegRealT_injective, nonnegRealT_seqContinuous,
    nonnegRealT_seqConvergent, ?_, scalarCLM_mapsTo (by norm_num), ?_, nonnegRealF_no_fixedPt⟩
  · rw [one_smul]
    exact gelfandRadius_scalarCLM_lt_one (by norm_num)
  · intro x₁ x₂
    rw [coneLe_Ici_iff, scalarCLM_apply]
    change |(2 * (x₁ : ℝ) + 1) / 10 - (2 * (x₂ : ℝ) + 1) / 10| ≤ (1 / 5 : ℝ) * |(x₁ : ℝ) - x₂|
    rw [show (2 * (x₁ : ℝ) + 1) / 10 - (2 * (x₂ : ℝ) + 1) / 10 =
        (1 / 5 : ℝ) * ((x₁ : ℝ) - x₂) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]

end MissingTFactorModel

/-! ### Counterexample 3: Raw $THR_2$ and $HR_2$ Contractions on $\mathrm{Bool}$ -/

section DiscreteBoolRawTHR2Model

private def boolDist (x y : Bool) : ℝ :=
  if x = y then 0 else 1

private lemma boolDist_isConeBMetric :
    ConeMetric.IsConeBMetric (Set.Ici (0 : ℝ)) 1 boolDist := by
  refine ⟨le_rfl, fun x y ↦ coneLe_Ici_iff.mpr ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · cases x <;> cases y <;> simp [boolDist]
  · cases x <;> cases y <;> simp [boolDist]
  · cases x <;> cases y <;> simp [boolDist]
  · rw [coneLe_Ici_iff, one_smul]
    cases x <;> cases y <;> cases z <;> simp [boolDist]

private lemma boolDist_eventually_eq_of_convergesTo {u : ℕ → Bool} {x : Bool}
    (hu : ConeMetric.ConvergesTo (Set.Ici (0 : ℝ)) boolDist u x) :
    ∀ᶠ n : ℕ in atTop, u n = x := by
  have hc : ConeMetric.coneLl (Set.Ici (0 : ℝ)) 0 (1 / 2) :=
    ConeMetric.coneLl_Ici_iff.mpr (by norm_num)
  obtain ⟨N, hN⟩ := ConeMetric.convergesTo_iff_ge.mp hu (1 / 2) hc
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hlt : boolDist (u n) x < 1 / 2 := ConeMetric.coneLl_Ici_iff.mp (hN n hn)
  by_contra hne
  simp [boolDist, hne] at hlt
  linarith

private lemma boolDist_isComplete :
    ConeMetric.IsComplete (Set.Ici (0 : ℝ)) boolDist := by
  intro u hu
  have hc : ConeMetric.coneLl (Set.Ici (0 : ℝ)) 0 (1 / 2) :=
    ConeMetric.coneLl_Ici_iff.mpr (by norm_num)
  obtain ⟨N, hN⟩ := hu (1 / 2) hc
  refine ⟨u N, ConeMetric.convergesTo_iff_ge.mpr fun c hc' ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hc'_pos : 0 < c := ConeMetric.coneLl_Ici_iff.mp hc'
  have hlt : boolDist (u n) (u N) < 1 / 2 := ConeMetric.coneLl_Ici_iff.mp (hN n hn N le_rfl)
  have heq : u n = u N := by
    by_contra hne
    simp [boolDist, hne] at hlt
    linarith
  rw [ConeMetric.coneLl_Ici_iff, heq]
  simp [boolDist, hc'_pos]

private lemma boolDist_isGeneralizedCDistance :
    ConeMetric.IsGeneralizedCDistance (Set.Ici (0 : ℝ)) 1 boolDist boolDist := by
  refine ⟨boolDist_isConeBMetric.coneLe_zero, boolDist_isConeBMetric.triangle, ?_, ?_⟩
  · intro u v v₀ _ _ hv huv
    obtain ⟨N, hN⟩ := eventually_atTop.mp (boolDist_eventually_eq_of_convergesTo hv)
    have heq : v N = v₀ := hN N le_rfl
    rw [coneLe_Ici_iff, one_smul, ← heq]
    exact coneLe_Ici_iff.mp (huv N)
  · intro eStar heStar
    rw [ConeMetric.interior_Ici_zero, Set.mem_Ioi] at heStar
    refine ⟨1 / 2, ConeMetric.interior_Ici_zero ▸ Set.mem_Ioi.mpr (by norm_num),
      fun x y z hzx hzy ↦ ?_⟩
    rw [ConeMetric.coneLl_Ici_iff] at hzx hzy ⊢
    have hzx' : z = x := by
      by_contra hne
      simp [boolDist, hne] at hzx
      linarith
    have hzy' : z = y := by
      by_contra hne
      simp [boolDist, hne] at hzy
      linarith
    subst hzx' hzy'
    simp [boolDist, heStar]

private lemma boolDist_seqContinuous :
    ∀ u v : ℕ → Bool, ∀ x y : Bool,
      ConeMetric.ConvergesTo (Set.Ici (0 : ℝ)) boolDist u x →
      ConeMetric.ConvergesTo (Set.Ici (0 : ℝ)) boolDist v y →
      Tendsto (fun n ↦ boolDist (u n) (v n)) atTop (𝓝 (boolDist x y)) := by
  intro u v x y hu hv
  have hev : ∀ᶠ n : ℕ in atTop, boolDist (u n) (v n) = boolDist x y := by
    filter_upwards [boolDist_eventually_eq_of_convergesTo hu,
      boolDist_eventually_eq_of_convergesTo hv] with n hun hvn
    rw [hun, hvn]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma boolNot_isPerovTHR2Raw :
    IsPerovTHR2ContractionRaw (Set.Ici (0 : ℝ)) 1 boolDist id Bool.not := by
  refine ⟨0, 0, scalarCLM 2, fun _ _ ↦ Set.mem_Ici.mpr le_rfl,
    fun _ _ ↦ Set.mem_Ici.mpr le_rfl, scalarCLM_mapsTo zero_le_two,
    isUnit_one_sub_scalarCLM (by norm_num), ?_, ?_⟩
  · have hzero : (1 : ℝ) • (Ring.inverse (1 - scalarCLM 2) * (0 + 0)) = 0 := by simp
    rw [hzero]
    exact ((gelfandRadius_le_norm (0 : ℝ →L[ℝ] ℝ)).trans_eq norm_zero).trans_lt zero_lt_one
  · intro x₁ x₂
    simp only [id_eq, zero_apply, zero_add, coneLe_Ici_iff, scalarCLM_apply]
    cases x₁ <;> cases x₂ <;> simp [boolDist]

private lemma boolNot_no_fixedPt : ∀ x : Bool, Bool.not x ≠ x := by
  intro x
  cases x <;> decide

/-- Genuine-carrier counterexample showing that the raw Perov $THR_2$-contraction condition
requiring only invertibility of $I - A_3$ rather than $r(A_3) < 1$ fails to guarantee a fixed
point even on a finite discrete complete cone metric space with a jointly cone-sequentially
continuous generalized $c$-distance. -/
theorem exists_counterexample_theorem2_6_continuous_q :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (b : ℝ) (d q : X → X → E) (T f : X → X),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeBMetric P b d ∧ ConeMetric.IsComplete P d ∧
        ConeMetric.IsGeneralizedCDistance P b d q ∧
        (∀ u v : ℕ → X, ∀ x y : X,
          ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
          Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y))) ∧
        Function.Injective T ∧ ConeMetric.IsConeSeqContinuous P d T ∧
        ConeMetric.IsConeSequentiallyConvergent P d T ∧
        IsPerovTHR2ContractionRaw P b q T f ∧
        ∀ x : X, f x ≠ x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), Bool, ⟨false⟩, 1,
    boolDist, boolDist, id, Bool.not, ConeMetric.isCone_Ici, solid_Ici, boolDist_isConeBMetric,
    boolDist_isComplete, boolDist_isGeneralizedCDistance, boolDist_seqContinuous,
    Function.injective_id, ConeMetric.isConeSeqContinuous_id _ _,
    ConeMetric.isConeSequentiallyConvergent_id _ _, boolNot_isPerovTHR2Raw, boolNot_no_fixedPt⟩

/-- Genuine-carrier counterexample showing that the $T = \mathrm{id}$ specialization of the raw
Perov $THR_2$-contraction condition requiring only invertibility of $I - A_3$ rather than
$r(A_3) < 1$ fails to guarantee a fixed point even when $q$ is jointly cone-sequentially
continuous. -/
theorem exists_counterexample_corollary2_7_continuous_q :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (b : ℝ) (d q : X → X → E) (f : X → X),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeBMetric P b d ∧ ConeMetric.IsComplete P d ∧
        ConeMetric.IsGeneralizedCDistance P b d q ∧
        (∀ u v : ℕ → X, ∀ x y : X,
          ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
          Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y))) ∧
        IsPerovTHR2ContractionRaw P b q id f ∧
        ∀ x : X, f x ≠ x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), Bool, ⟨false⟩, 1,
    boolDist, boolDist, Bool.not, ConeMetric.isCone_Ici, solid_Ici, boolDist_isConeBMetric,
    boolDist_isComplete, boolDist_isGeneralizedCDistance, boolDist_seqContinuous,
    boolNot_isPerovTHR2Raw, boolNot_no_fixedPt⟩

end DiscreteBoolRawTHR2Model

/-! ### Counterexample 4: Spectral-Radius Guarded $THR_2$ and $HR_2$ on $[0, 1]$ -/

section UnitIntervalTHR2Model

private noncomputable def unitIccJumpMap2 (x : UnitIcc) : UnitIcc :=
  if (x : ℝ) = 0 then ⟨1 / 4, by norm_num⟩
  else ⟨(x : ℝ) / 4, by have := x.2.1; have := x.2.2; constructor <;> linarith⟩

private lemma unitIccJumpMap2_no_fixedPt : ∀ x : UnitIcc, unitIccJumpMap2 x ≠ x := by
  intro x hfx
  have hval : (unitIccJumpMap2 x : ℝ) = (x : ℝ) := congrArg Subtype.val hfx
  unfold unitIccJumpMap2 at hval
  split_ifs at hval with hx
  · linarith
  · exact hx (by linarith)

private lemma unitIccJumpMap2_isPerovHR2 :
    IsPerovHR2Contraction (Set.Ici (0 : ℝ)) 1 unitIccJumpQ unitIccJumpMap2 := by
  refine ⟨scalarCLM (1 / 2), 0, scalarCLM (1 / 4), scalarCLM_mapsTo (by norm_num),
    fun _ _ ↦ Set.mem_Ici.mpr le_rfl, scalarCLM_mapsTo (by norm_num),
    gelfandRadius_scalarCLM_lt_one (by norm_num), ?_, ?_⟩
  · have hprod : (1 : ℝ) • (Ring.inverse (1 - scalarCLM (1 / 4)) * (scalarCLM (1 / 2) + 0)) =
        scalarCLM (2 / 3) := by
      rw [ringInverse_one_sub_scalarCLM (by norm_num)]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [scalarCLM]
      ring
    rw [hprod]
    exact gelfandRadius_scalarCLM_lt_one (by norm_num)
  · intro x₁ x₂
    simp only [id_eq, zero_apply, add_zero, coneLe_Ici_iff, scalarCLM_apply]
    by_cases hx₁ : (x₁ : ℝ) = 0 <;> by_cases hx₂ : (x₂ : ℝ) = 0
    · simp [unitIccJumpMap2, hx₁, hx₂, unitIccJumpQ]
    · have hx₂_pos : 0 < (x₂ : ℝ) := lt_of_le_of_ne x₂.2.1 (Ne.symm hx₂)
      have hx₂_le : (x₂ : ℝ) ≤ 1 := x₂.2.2
      have h14 : (1 / 4 : ℝ) ≠ 0 := by norm_num
      simp only [unitIccJumpMap2, hx₁, ↓reduceIte, hx₂, unitIccJumpQ, h14]
      have habs : |(1 / 4 : ℝ) - (x₂ : ℝ) / 4| ≤ 1 / 4 := by
        rw [abs_le]
        constructor <;> linarith
      linarith [abs_nonneg ((x₂ : ℝ) - (x₂ : ℝ) / 4)]
    · have hx₁_pos : 0 < (x₁ : ℝ) := lt_of_le_of_ne x₁.2.1 (Ne.symm hx₁)
      have hx₁_le : (x₁ : ℝ) ≤ 1 := x₁.2.2
      have h14 : (x₁ : ℝ) / 4 ≠ 0 := by positivity
      have h14' : (1 / 4 : ℝ) ≠ 0 := by norm_num
      simp only [unitIccJumpMap2, hx₁, ↓reduceIte, hx₂, unitIccJumpQ, h14, h14', sub_zero]
      have habs : |(x₁ : ℝ) / 4 - 1 / 4| ≤ 1 / 4 := by
        rw [abs_le]
        constructor <;> linarith
      linarith [abs_nonneg (x₁ : ℝ)]
    · have hx₁_pos : 0 < (x₁ : ℝ) := lt_of_le_of_ne x₁.2.1 (Ne.symm hx₁)
      have h14 : (x₁ : ℝ) / 4 ≠ 0 := by positivity
      simp only [unitIccJumpMap2, hx₁, ↓reduceIte, hx₂, unitIccJumpQ, h14]
      rw [show (x₁ : ℝ) / 4 - (x₂ : ℝ) / 4 = (1 / 4 : ℝ) * ((x₁ : ℝ) - (x₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [abs_nonneg ((x₁ : ℝ) - (x₂ : ℝ)), abs_nonneg ((x₂ : ℝ) - (x₂ : ℝ) / 4)]

/-- Genuine-carrier counterexample showing that even with the spectral-radius guard $r(A_3) < 1$,
a Perov $THR_2$-contraction on a complete cone $b$-metric space with a generalized $c$-distance
and an injective, cone-sequentially continuous, cone-sequentially convergent map $T$ need not have
a fixed point when $q$ is not assumed jointly cone-sequentially continuous. -/
theorem exists_counterexample_theorem2_6_spectral_radius_lt_one :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (b : ℝ) (d q : X → X → E) (T f : X → X),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeBMetric P b d ∧ ConeMetric.IsComplete P d ∧
        ConeMetric.IsGeneralizedCDistance P b d q ∧
        Function.Injective T ∧ ConeMetric.IsConeSeqContinuous P d T ∧
        ConeMetric.IsConeSequentiallyConvergent P d T ∧
        IsPerovTHR2Contraction P b q T f ∧
        ∀ x : X, f x ≠ x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), UnitIcc,
    ⟨⟨0, le_rfl, zero_le_one⟩⟩, 1, unitIccDist, unitIccJumpQ, id, unitIccJumpMap2,
    ConeMetric.isCone_Ici, solid_Ici, unitIccDist_isConeBMetric, unitIccDist_isComplete,
    unitIccJumpQ_isGeneralizedCDistance, Function.injective_id,
    ConeMetric.isConeSeqContinuous_id _ _, ConeMetric.isConeSequentiallyConvergent_id _ _,
    unitIccJumpMap2_isPerovHR2, unitIccJumpMap2_no_fixedPt⟩

/-- Genuine-carrier counterexample showing that even with the spectral-radius guard $r(A_3) < 1$,
a Perov $HR_2$-contraction ($T = \mathrm{id}$) on a complete cone $b$-metric space with a
generalized $c$-distance need not have a fixed point when $q$ is not assumed jointly
cone-sequentially continuous. -/
theorem exists_counterexample_corollary2_7_spectral_radius_lt_one :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (P : Set E) (X : Type) (_ : Nonempty X) (b : ℝ) (d q : X → X → E) (f : X → X),
      ConeMetric.IsCone P ∧ (interior P).Nonempty ∧
        ConeMetric.IsConeBMetric P b d ∧ ConeMetric.IsComplete P d ∧
        ConeMetric.IsGeneralizedCDistance P b d q ∧
        IsPerovHR2Contraction P b q f ∧
        ∀ x : X, f x ≠ x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), UnitIcc,
    ⟨⟨0, le_rfl, zero_le_one⟩⟩, 1, unitIccDist, unitIccJumpQ, unitIccJumpMap2,
    ConeMetric.isCone_Ici, solid_Ici, unitIccDist_isConeBMetric, unitIccDist_isComplete,
    unitIccJumpQ_isGeneralizedCDistance, unitIccJumpMap2_isPerovHR2, unitIccJumpMap2_no_fixedPt⟩

end UnitIntervalTHR2Model

/-! ### Operator-Norm Implication vs. Positivity Equivalence -/

section Remark19Witness

/-- On $(E, P) = (\mathbb{R}, [0, \infty))$, the operator $A = -I$ has $\|A\| = 1$, so the
implication $\|A\| < 1 \wedge A(P) \subseteq P \implies \mathrm{IsUnit}(I - A) \wedge
(I - A)^{-1}(P) \subseteq P$ holds vacuously while $A$ is neither increasing nor positive. -/
theorem remark1_9_a3_not_equiv_increasing :
    ∃ A : ℝ →L[ℝ] ℝ,
      (‖A‖ < 1 → (∀ x ∈ Set.Ici (0 : ℝ), A x ∈ Set.Ici (0 : ℝ)) →
        IsUnit (1 - A) ∧ ∀ u ∈ Set.Ici (0 : ℝ), Ring.inverse (1 - A) u ∈ Set.Ici (0 : ℝ)) ∧
      ¬ (∀ x y : ℝ, ConeMetric.coneLe (Set.Ici (0 : ℝ)) x y →
          ConeMetric.coneLe (Set.Ici (0 : ℝ)) (A x) (A y)) ∧
      ¬ (∀ x ∈ Set.Ici (0 : ℝ), A x ∈ Set.Ici (0 : ℝ)) := by
  refine ⟨scalarCLM (-1), fun hnorm _ ↦ ?_, fun hinc ↦ ?_, fun hpos ↦ ?_⟩
  · have hnorm_eq : ‖scalarCLM (-1)‖ = 1 := by
      simp [scalarCLM]
    linarith
  · have hle := hinc 0 1 (coneLe_Ici_iff.mpr zero_le_one)
    rw [coneLe_Ici_iff, scalarCLM_apply, scalarCLM_apply] at hle
    linarith
  · have hmem := hpos 1 (Set.mem_Ici.mpr zero_le_one)
    rw [Set.mem_Ici, scalarCLM_apply] at hmem
    linarith

end Remark19Witness

/-! ### Counterexamples 5 and 6: Over-General Unit-Interval Metrics in Examples 2.2 and 2.5 -/

section Example12And15Witnesses

private lemma dirVec_mem_posCone {α : ℝ} (hα : 0 ≤ α) :
    WithLp.toLp ⊤ ![1, α] ∈ ConeMetric.posConePiLpTwo := by
  rw [ConeMetric.mem_posConePiLpTwo_iff]
  intro i
  fin_cases i
  · exact zero_le_one
  · exact hα

private lemma dirVec_ne_zero (α : ℝ) :
    WithLp.toLp ⊤ ![1, α] ≠ (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := by
  intro h
  have h0 := congr_arg (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ z 0) h
  norm_num at h0

private noncomputable def holeFrac (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 2)

private lemma holeFrac_pos (n : ℕ) : 0 < holeFrac n := by
  unfold holeFrac
  positivity

private lemma holeFrac_le_one (n : ℕ) : holeFrac n ≤ 1 := by
  unfold holeFrac
  rw [div_le_one (by positivity)]
  linarith

private lemma holeFrac_mem_Icc (n : ℕ) : holeFrac n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(holeFrac_pos n).le, holeFrac_le_one n⟩

private lemma holeFrac_injective : Function.Injective holeFrac := by
  intro m n hmn
  unfold holeFrac at hmn
  rw [one_div, one_div, inv_inj] at hmn
  exact Nat.cast_injective (add_right_cancel hmn)

private noncomputable def holeShift (x : UnitIcc) : ℝ := by
  classical
  exact if (x : ℝ) = 0 then 1 / 2
    else if h : ∃ n : ℕ, (x : ℝ) = holeFrac n then holeFrac (Classical.choose h + 1)
    else (x : ℝ)

private lemma holeShift_pos (x : UnitIcc) : 0 < holeShift x := by
  unfold holeShift
  split_ifs with hx0 hx
  · norm_num
  · exact holeFrac_pos _
  · exact lt_of_le_of_ne x.2.1 (Ne.symm hx0)

private lemma holeShift_holeFrac (n : ℕ) :
    holeShift ⟨holeFrac n, holeFrac_mem_Icc n⟩ = holeFrac (n + 1) := by
  unfold holeShift
  split_ifs with h0 hx
  · exact absurd h0 (holeFrac_pos n).ne'
  · congr 1
    exact congrArg (· + 1) (holeFrac_injective (Classical.choose_spec hx).symm)
  · exact absurd ⟨n, rfl⟩ hx

private lemma holeShift_eq_zero {x : UnitIcc} (hx0 : (x : ℝ) = 0) :
    holeShift x = holeFrac 0 := by
  unfold holeShift
  split_ifs
  norm_num [holeFrac]

private lemma holeShift_eq_frac {x : UnitIcc} (hx0 : (x : ℝ) ≠ 0)
    (hx : ∃ n : ℕ, (x : ℝ) = holeFrac n) :
    holeShift x = holeFrac (Classical.choose hx + 1) := by
  unfold holeShift
  split_ifs <;> first | contradiction | rfl

private lemma holeShift_eq_self {x : UnitIcc} (hx0 : (x : ℝ) ≠ 0)
    (hx : ¬ ∃ n : ℕ, (x : ℝ) = holeFrac n) :
    holeShift x = (x : ℝ) := by
  unfold holeShift
  split_ifs <;> first | contradiction | rfl

private lemma holeShift_injective : Function.Injective holeShift := by
  intro x y hxy
  by_cases hx0 : (x : ℝ) = 0
  · have hx_val : holeShift x = holeFrac 0 := holeShift_eq_zero hx0
    by_cases hy0 : (y : ℝ) = 0
    · exact Subtype.ext (hx0.trans hy0.symm)
    · by_cases hy : ∃ k : ℕ, (y : ℝ) = holeFrac k
      · have hy_val : holeShift y = holeFrac (Classical.choose hy + 1) :=
          holeShift_eq_frac hy0 hy
        rw [hx_val, hy_val] at hxy
        have hinj := holeFrac_injective hxy
        omega
      · have hy_val : holeShift y = (y : ℝ) := holeShift_eq_self hy0 hy
        rw [hx_val, hy_val] at hxy
        exact absurd ⟨0, hxy.symm⟩ hy
  · by_cases hx : ∃ n : ℕ, (x : ℝ) = holeFrac n
    · have hx_val : holeShift x = holeFrac (Classical.choose hx + 1) :=
        holeShift_eq_frac hx0 hx
      by_cases hy0 : (y : ℝ) = 0
      · have hy_val : holeShift y = holeFrac 0 := holeShift_eq_zero hy0
        rw [hx_val, hy_val] at hxy
        have hinj := holeFrac_injective hxy
        omega
      · by_cases hy : ∃ k : ℕ, (y : ℝ) = holeFrac k
        · have hy_val : holeShift y = holeFrac (Classical.choose hy + 1) :=
            holeShift_eq_frac hy0 hy
          rw [hx_val, hy_val] at hxy
          have hm : Classical.choose hx = Classical.choose hy := by
            have := holeFrac_injective hxy
            omega
          exact Subtype.ext
            ((Classical.choose_spec hx).trans (hm ▸ (Classical.choose_spec hy).symm))
        · have hy_val : holeShift y = (y : ℝ) := holeShift_eq_self hy0 hy
          rw [hx_val, hy_val] at hxy
          exact absurd ⟨Classical.choose hx + 1, hxy.symm⟩ hy
    · have hx_val : holeShift x = (x : ℝ) := holeShift_eq_self hx0 hx
      by_cases hy0 : (y : ℝ) = 0
      · have hy_val : holeShift y = holeFrac 0 := holeShift_eq_zero hy0
        rw [hx_val, hy_val] at hxy
        exact absurd ⟨0, hxy⟩ hx
      · by_cases hy : ∃ k : ℕ, (y : ℝ) = holeFrac k
        · have hy_val : holeShift y = holeFrac (Classical.choose hy + 1) :=
            holeShift_eq_frac hy0 hy
          rw [hx_val, hy_val] at hxy
          exact absurd ⟨Classical.choose hy + 1, hxy⟩ hx
        · have hy_val : holeShift y = (y : ℝ) := holeShift_eq_self hy0 hy
          rw [hx_val, hy_val] at hxy
          exact Subtype.ext hxy

/-- Genuine-carrier counterexample to the completeness claim of Example 2.2 (`\label{ex1.2}`) for
arbitrary metrics $\phi$ on $[0, 1]$: for every $\alpha \ge 1$, $p \ge 1$, and $b \ge 2^{p - 1}$,
there exists a metric $\phi : [0, 1] \times [0, 1] \to [0, \infty)$ such that
$d(x, y) = (\phi(x, y)^p, \alpha \phi(x, y)^p)$ is a cone $b$-metric over
`ConeMetric.posConePiLpTwo` that is not complete. -/
theorem exists_counterexample_example1_2 {α p b : ℝ} (hα : 1 ≤ α) (hp : 1 ≤ p)
    (hb : (2 : ℝ) ^ (p - 1) ≤ b) :
    ∃ φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ,
      (∀ x y : Set.Icc (0 : ℝ) 1, 0 ≤ φ x y) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, φ x y = 0 ↔ x = y) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, φ x y = φ y x) ∧
      (∀ x y z : Set.Icc (0 : ℝ) 1, φ x z ≤ φ x y + φ y z) ∧
      let d : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
        fun x y ↦ WithLp.toLp ⊤ ![φ x y ^ p, α * φ x y ^ p]
      ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo b d ∧
      ¬ ConeMetric.IsComplete ConeMetric.posConePiLpTwo d := by
  let φ : UnitIcc → UnitIcc → ℝ := fun x y ↦ |holeShift x - holeShift y|
  let d : UnitIcc → UnitIcc → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun x y ↦ WithLp.toLp ⊤ ![φ x y ^ p, α * φ x y ^ p]
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hφ_nonneg : ∀ x y : UnitIcc, 0 ≤ φ x y := fun x y ↦ abs_nonneg _
  have hφ_zero : ∀ x y : UnitIcc, φ x y = 0 ↔ x = y := fun x y ↦ by
    simp only [φ, abs_eq_zero, sub_eq_zero]
    exact holeShift_injective.eq_iff
  have hφ_symm : ∀ x y : UnitIcc, φ x y = φ y x := fun x y ↦ abs_sub_comm _ _
  have hφ_tri : ∀ x y z : UnitIcc, φ x z ≤ φ x y + φ y z :=
    fun x y z ↦ abs_sub_le _ _ _
  have hd_eq : d = ConeMetric.rpowConeDist (WithLp.toLp ⊤ ![1, α]) φ p := by
    ext x y i
    fin_cases i <;> simp [d, mul_comm]
  have hd_bmetric : ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo b d := by
    rw [hd_eq]
    exact (ConeMetric.isConeBMetric_rpowConeDist ConeMetric.isCone_posConePiLpTwo
      (dirVec_mem_posCone hα0) (dirVec_ne_zero α) hp hφ_nonneg hφ_zero hφ_symm hφ_tri).mono_const
      ConeMetric.isCone_posConePiLpTwo hb
  refine ⟨φ, hφ_nonneg, hφ_zero, hφ_symm, hφ_tri, hd_bmetric, fun hcomp ↦ ?_⟩
  let u : ℕ → UnitIcc := fun n ↦ ⟨holeFrac n, holeFrac_mem_Icc n⟩
  have htend_zero : Tendsto (fun n : ℕ ↦ holeShift (u n)) atTop (𝓝 0) := by
    have hshift : (fun n : ℕ ↦ holeShift (u n)) = fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3) := by
      ext n
      rw [holeShift_holeFrac, holeFrac]
      push_cast
      ring
    rw [hshift]
    simpa only [one_div, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
  have hcauchy : ConeMetric.IsCauchySeq ConeMetric.posConePiLpTwo d u := by
    intro c hc
    rw [ConeMetric.coneLl_posConePiLpTwo_iff] at hc
    let m : ℝ := min (c 0) (c 1 / α)
    have hm_pos : 0 < m := lt_min (hc 0) (div_pos (hc 1) (zero_lt_one.trans_le hα))
    let ε : ℝ := m ^ (1 / p)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hm_pos _
    have hε_pow : ε ^ p = m := by
      dsimp only [ε]
      rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_zero (ε / 2) (half_pos hε_pos)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hm1_lt : holeShift (u m₁) < ε / 2 := by
      have hdist := hN m₁ hm₁
      rw [Real.dist_eq, sub_zero, abs_of_pos (holeShift_pos (u m₁))] at hdist
      exact hdist
    have hm2_lt : holeShift (u m₂) < ε / 2 := by
      have hdist := hN m₂ hm₂
      rw [Real.dist_eq, sub_zero, abs_of_pos (holeShift_pos (u m₂))] at hdist
      exact hdist
    have hφ_lt : φ (u m₁) (u m₂) < ε := by
      dsimp only [φ]
      rw [abs_lt]
      constructor <;> linarith [holeShift_pos (u m₁), holeShift_pos (u m₂)]
    have hrpow_lt : φ (u m₁) (u m₂) ^ p < m := by
      by_cases h0 : φ (u m₁) (u m₂) = 0
      · rw [h0, Real.zero_rpow hp_pos.ne']
        exact hm_pos
      · have hpos : 0 < φ (u m₁) (u m₂) := lt_of_le_of_ne (hφ_nonneg _ _) (Ne.symm h0)
        exact (Real.rpow_lt_rpow hpos.le hφ_lt hp_pos).trans_eq hε_pow
    rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa [d] using hrpow_lt.trans_le (min_le_left _ _)
    · have hdiv : φ (u m₁) (u m₂) ^ p < c 1 / α := hrpow_lt.trans_le (min_le_right _ _)
      simpa [d] using (lt_div_iff₀' (zero_lt_one.trans_le hα)).mp hdiv
  obtain ⟨z, hz⟩ := hcomp u hcauchy
  have htend_z : Tendsto (fun n : ℕ ↦ holeShift (u n)) atTop (𝓝 (holeShift z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![ε ^ p, α * ε ^ p + 1]
    have hc : ConeMetric.coneLl ConeMetric.posConePiLpTwo 0 c := by
      rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
      exact ⟨Real.rpow_pos_of_pos hε p,
        add_pos_of_nonneg_of_pos (mul_nonneg hα0 (Real.rpow_nonneg hε.le p)) zero_lt_one⟩
    obtain ⟨N, hN⟩ := hz c hc
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hll0 := ConeMetric.coneLl_posConePiLpTwo_iff.mp (hN n (by omega)) 0
    dsimp only [d, c] at hll0
    simp only [Matrix.cons_val_zero] at hll0
    rw [Real.dist_eq]
    by_contra! hge
    exact absurd (Real.rpow_le_rpow hε.le hge hp_pos.le) (not_le.mpr hll0)
  have hzero : holeShift z = 0 := tendsto_nhds_unique htend_z htend_zero
  exact absurd hzero (holeShift_pos z).ne'

private noncomputable def swapEnds (x : UnitIcc) : UnitIcc :=
  if (x : ℝ) = 0 then ⟨1, zero_le_one, le_rfl⟩
  else if (x : ℝ) = 1 then ⟨0, le_rfl, zero_le_one⟩
  else x

private lemma swapEnds_involutive : Function.Involutive swapEnds := by
  intro x
  ext
  unfold swapEnds
  by_cases hx0 : (x : ℝ) = 0
  · simp [hx0]
  · by_cases hx1 : (x : ℝ) = 1
    · simp [hx1]
    · simp [hx0, hx1]

private lemma swapEnds_zero :
    swapEnds ⟨0, le_rfl, zero_le_one⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
  simp [swapEnds]

private lemma swapEnds_one :
    swapEnds ⟨1, zero_le_one, le_rfl⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
  simp [swapEnds]

private lemma swapEnds_eq_self {x : UnitIcc} (hx0 : (x : ℝ) ≠ 0) (hx1 : (x : ℝ) ≠ 1) :
    swapEnds x = x := by
  unfold swapEnds
  split_ifs <;> first | contradiction | rfl

/-- Genuine-carrier counterexample to Example 2.5 (`\label{ex1.5}`) for arbitrary metrics $\phi$
from Example 2.2 (`\label{ex1.2}`): for every $\alpha \ge 1$, $a > 0$, $\eta \ge 1$, $p > 1$, and
$b \ge 2^{p - 1}$, there exists a metric $\phi$ on $[0, 1]$ such that
$d(x, y) = (\phi(x, y)^p, \alpha \phi(x, y)^p)$ is a complete cone $b$-metric over
`ConeMetric.posConePiLpTwo`, yet `unitIntervalCDist a η p` violates both $(q_3)$ and $(q_4)$ and
hence fails to be a generalized $c$-distance on $([0, 1], d)$. -/
theorem exists_counterexample_example1_5 {α a η p b : ℝ} (hα : 1 ≤ α) (ha : 0 < a) (hη : 1 ≤ η)
    (hp : 1 < p) (hb : (2 : ℝ) ^ (p - 1) ≤ b) :
    ∃ φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ,
      (∀ x y : Set.Icc (0 : ℝ) 1, 0 ≤ φ x y) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, φ x y = 0 ↔ x = y) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, φ x y = φ y x) ∧
      (∀ x y z : Set.Icc (0 : ℝ) 1, φ x z ≤ φ x y + φ y z) ∧
      let d : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
        fun x y ↦ WithLp.toLp ⊤ ![φ x y ^ p, α * φ x y ^ p]
      ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo b d ∧
      ConeMetric.IsComplete ConeMetric.posConePiLpTwo d ∧
      ¬ (∀ (u : Set.Icc (0 : ℝ) 1) (v : ℕ → Set.Icc (0 : ℝ) 1) (v₀ : Set.Icc (0 : ℝ) 1)
          (e : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
          e ∈ ConeMetric.posConePiLpTwo →
          ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo d v v₀ →
          (∀ n : ℕ, 1 ≤ n → ConeMetric.coneLe ConeMetric.posConePiLpTwo
            (unitIntervalCDist a η p u (v n)) e) →
          ConeMetric.coneLe ConeMetric.posConePiLpTwo
            (unitIntervalCDist a η p u v₀) (b • e)) ∧
      ¬ (∀ eStar ∈ interior ConeMetric.posConePiLpTwo,
          ∃ e ∈ interior ConeMetric.posConePiLpTwo, ∀ x y z : Set.Icc (0 : ℝ) 1,
            ConeMetric.coneLl ConeMetric.posConePiLpTwo (unitIntervalCDist a η p z x) e →
            ConeMetric.coneLl ConeMetric.posConePiLpTwo (unitIntervalCDist a η p z y) e →
            ConeMetric.coneLl ConeMetric.posConePiLpTwo (d x y) eStar) ∧
      ¬ ConeMetric.IsGeneralizedCDistance ConeMetric.posConePiLpTwo b d
        (unitIntervalCDist a η p) := by
  let φ : UnitIcc → UnitIcc → ℝ := fun x y ↦ |(swapEnds x : ℝ) - (swapEnds y : ℝ)|
  let d : UnitIcc → UnitIcc → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun x y ↦ WithLp.toLp ⊤ ![φ x y ^ p, α * φ x y ^ p]
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hp1 : 1 ≤ p := hp.le
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hφ_nonneg : ∀ x y : UnitIcc, 0 ≤ φ x y := fun x y ↦ abs_nonneg _
  have hφ_zero : ∀ x y : UnitIcc, φ x y = 0 ↔ x = y := fun x y ↦ by
    simp only [φ, abs_eq_zero, sub_eq_zero, Subtype.coe_inj]
    exact swapEnds_involutive.injective.eq_iff
  have hφ_symm : ∀ x y : UnitIcc, φ x y = φ y x := fun x y ↦ abs_sub_comm _ _
  have hφ_tri : ∀ x y z : UnitIcc, φ x z ≤ φ x y + φ y z :=
    fun x y z ↦ abs_sub_le _ _ _
  have hd_pull : ∀ x y : UnitIcc, d x y = unitIntervalRpowDist α p (swapEnds x) (swapEnds y) :=
    fun x y ↦ rfl
  have hd_eq : d = ConeMetric.rpowConeDist (WithLp.toLp ⊤ ![1, α]) φ p := by
    ext x y i
    fin_cases i <;> simp [d, mul_comm]
  have hd_bmetric : ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo b d := by
    rw [hd_eq]
    exact (ConeMetric.isConeBMetric_rpowConeDist ConeMetric.isCone_posConePiLpTwo
      (dirVec_mem_posCone hα0) (dirVec_ne_zero α) hp1 hφ_nonneg hφ_zero hφ_symm hφ_tri).mono_const
      ConeMetric.isCone_posConePiLpTwo hb
  have hd_complete : ConeMetric.IsComplete ConeMetric.posConePiLpTwo d := by
    intro u hu
    have hu' : ConeMetric.IsCauchySeq ConeMetric.posConePiLpTwo
        (unitIntervalRpowDist α p) (fun n ↦ swapEnds (u n)) := by
      intro c hc
      obtain ⟨N, hN⟩ := hu c hc
      exact ⟨N, fun m hm n hn ↦ by simpa only [← hd_pull] using hN m hm n hn⟩
    obtain ⟨w, hw⟩ := unitIntervalRpowDist_isComplete hα0 hp1 _ hu'
    refine ⟨swapEnds w, fun c hc ↦ ?_⟩
    obtain ⟨N, hN⟩ := hw c hc
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa only [hd_pull, swapEnds_involutive w] using hN n hn
  have hnot_q3 :
      ¬ (∀ (u : UnitIcc) (v : ℕ → UnitIcc) (v₀ : UnitIcc) (e : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
          e ∈ ConeMetric.posConePiLpTwo →
          ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo d v v₀ →
          (∀ n : ℕ, 1 ≤ n → ConeMetric.coneLe ConeMetric.posConePiLpTwo
            (unitIntervalCDist a η p u (v n)) e) →
          ConeMetric.coneLe ConeMetric.posConePiLpTwo
            (unitIntervalCDist a η p u v₀) (b • e)) := by
    intro hq3
    obtain ⟨K, hK⟩ := exists_nat_gt b
    have hK2 : (1 : ℝ) ≤ (K : ℝ) + 2 := by linarith
    have hK_pow : b < ((K : ℝ) + 2) ^ p :=
      hK.trans_le ((by linarith : (K : ℝ) < (K : ℝ) + 2).le.trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le hK2 hp1))
    let u0 : UnitIcc := ⟨0, le_rfl, zero_le_one⟩
    let v1 : UnitIcc := ⟨1, zero_le_one, le_rfl⟩
    let v : ℕ → UnitIcc := fun n ↦
      ⟨1 / ((n : ℝ) + (K : ℝ) + 2), by positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩
    let c0 : ℝ := ((K : ℝ) + 2) ^ p
    have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos (by positivity) p
    let e : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![a / c0, η * a / c0]
    have he_mem : e ∈ ConeMetric.posConePiLpTwo := by
      rw [ConeMetric.mem_posConePiLpTwo_iff, Fin.forall_fin_two]
      exact ⟨div_nonneg ha.le hc0_pos.le, div_nonneg (mul_nonneg hη_pos.le ha.le) hc0_pos.le⟩
    have hv_conv : ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo d v v1 := by
      intro c hc
      rw [ConeMetric.coneLl_posConePiLpTwo_iff] at hc
      let m : ℝ := min (c 0) (c 1 / α)
      have hm_pos : 0 < m := lt_min (hc 0) (div_pos (hc 1) (zero_lt_one.trans_le hα))
      let ε : ℝ := m ^ (1 / p)
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hm_pos _
      have hε_pow : ε ^ p = m := by
        dsimp only [ε]
        rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have htend_v : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (K : ℝ) + 2)) atTop (𝓝 0) := by
        have hcast : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (K : ℝ) + 2)) =
            fun n : ℕ ↦ (((n + (K + 2) : ℕ) : ℝ))⁻¹ := by
          ext n
          push_cast
          rw [one_div, add_assoc]
        rw [hcast]
        exact tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (K + 2))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_v ε hε_pos
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hvn0 : (v n : ℝ) ≠ 0 := by dsimp [v]; positivity
      have hvn1 : (v n : ℝ) ≠ 1 := by
        dsimp [v]
        apply ne_of_lt
        rw [div_lt_one (by positivity)]
        linarith
      have hsw_n : swapEnds (v n) = v n := swapEnds_eq_self hvn0 hvn1
      have hφ_lt : φ (v n) v1 < ε := by
        have hdist := hN n (by omega)
        have hv_pos : 0 < (v n : ℝ) := by dsimp [v]; positivity
        rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at hdist
        have hφ_eq : φ (v n) v1 = (v n : ℝ) := by
          dsimp only [φ]
          rw [hsw_n, swapEnds_one]
          simpa only [Subtype.coe_mk, sub_zero] using abs_of_pos hv_pos
        rw [hφ_eq]
        exact hdist
      have hrpow_lt : φ (v n) v1 ^ p < m :=
        (Real.rpow_lt_rpow (hφ_nonneg _ _) hφ_lt hp_pos).trans_eq hε_pow
      rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simpa [d] using hrpow_lt.trans_le (min_le_left _ _)
      · have hdiv : φ (v n) v1 ^ p < c 1 / α := hrpow_lt.trans_le (min_le_right _ _)
        simpa [d] using (lt_div_iff₀' (zero_lt_one.trans_le hα)).mp hdiv
    have hbound : ∀ n : ℕ, 1 ≤ n →
        ConeMetric.coneLe ConeMetric.posConePiLpTwo (unitIntervalCDist a η p u0 (v n)) e := by
      intro n _
      have hvn_le : (v n : ℝ) ≤ 1 / ((K : ℝ) + 2) := by
        dsimp [v]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hrpow_le : (v n : ℝ) ^ p ≤ 1 / c0 := by
        calc (v n : ℝ) ^ p
            ≤ (1 / ((K : ℝ) + 2)) ^ p := Real.rpow_le_rpow (v n).2.1 hvn_le hp_pos.le
          _ = 1 / c0 := by rw [one_div, Real.inv_rpow (by positivity), one_div]
      rw [ConeMetric.coneLe_posConePiLpTwo_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · calc unitIntervalCDist a η p u0 (v n) 0
            = a * (v n : ℝ) ^ p := rfl
          _ ≤ a * (1 / c0) := mul_le_mul_of_nonneg_left hrpow_le ha.le
          _ = e 0 := by simp [e, div_eq_mul_inv]
      · calc unitIntervalCDist a η p u0 (v n) 1
            = η * a * (v n : ℝ) ^ p := rfl
          _ ≤ (η * a) * (1 / c0) :=
              mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hη_pos.le ha.le)
          _ = e 1 := by simp [e, div_eq_mul_inv]
    have h0 := ConeMetric.coneLe_posConePiLpTwo_iff.mp
      (hq3 u0 v v1 e he_mem hv_conv hbound) 0
    simp only [unitIntervalCDist_apply_zero, v1, Real.one_rpow, mul_one,
      PiLp.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero] at h0
    have hmul : 1 ≤ b / c0 := by
      have hle : a * 1 ≤ a * (b / c0) := by
        calc a * 1 = a := mul_one a
          _ ≤ b * (a / c0) := h0
          _ = a * (b / c0) := by ring
      exact le_of_mul_le_mul_left hle ha
    have hc0_le : c0 ≤ b := (one_le_div hc0_pos).mp hmul
    exact absurd hK_pow (not_lt.mpr hc0_le)
  have hnot_q4 :
      ¬ (∀ eStar ∈ interior ConeMetric.posConePiLpTwo,
          ∃ e ∈ interior ConeMetric.posConePiLpTwo, ∀ x y z : UnitIcc,
            ConeMetric.coneLl ConeMetric.posConePiLpTwo (unitIntervalCDist a η p z x) e →
            ConeMetric.coneLl ConeMetric.posConePiLpTwo (unitIntervalCDist a η p z y) e →
            ConeMetric.coneLl ConeMetric.posConePiLpTwo (d x y) eStar) := by
    intro hq4
    let eStar : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp ⊤ ![1 / (2 : ℝ) ^ p, 1 / (2 : ℝ) ^ p]
    have heStar : eStar ∈ interior ConeMetric.posConePiLpTwo := by
      rw [ConeMetric.mem_interior_posConePiLpTwo_iff, Fin.forall_fin_two]
      have h2p : 0 < 1 / (2 : ℝ) ^ p := div_pos zero_lt_one (Real.rpow_pos_of_pos zero_lt_two p)
      exact ⟨h2p, h2p⟩
    obtain ⟨e, he, he_ctrl⟩ := hq4 eStar heStar
    rw [ConeMetric.mem_interior_posConePiLpTwo_iff] at he
    let m : ℝ := min (e 0 / a) (e 1 / (η * a))
    have hm_pos : 0 < m := lt_min (div_pos (he 0) ha) (div_pos (he 1) (mul_pos hη_pos ha))
    let r : ℝ := min (1 / 2) (m / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hm_pos)
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hr_lt_m : r < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
    have hr_le_one : r ≤ 1 := hr_half.trans (by norm_num)
    let x0 : UnitIcc := ⟨0, le_rfl, zero_le_one⟩
    let yr : UnitIcc := ⟨r, hr_pos.le, hr_le_one⟩
    have hzx : ConeMetric.coneLl ConeMetric.posConePiLpTwo (unitIntervalCDist a η p x0 x0) e := by
      rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
      simp only [unitIntervalCDist_apply_zero, unitIntervalCDist_apply_one, x0,
        Real.zero_rpow hp_pos.ne', mul_zero]
      exact ⟨he 0, he 1⟩
    have hzy : ConeMetric.coneLl ConeMetric.posConePiLpTwo (unitIntervalCDist a η p x0 yr) e := by
      have hrp_le : r ^ p ≤ r := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one hp1
      have hrp_lt : r ^ p < m := hrp_le.trans_lt hr_lt_m
      rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · have h0 : r ^ p < e 0 / a := hrp_lt.trans_le (min_le_left _ _)
        simpa [yr] using (lt_div_iff₀' ha).mp h0
      · have h1 : r ^ p < e 1 / (η * a) := hrp_lt.trans_le (min_le_right _ _)
        simpa [yr, mul_assoc] using (lt_div_iff₀' (mul_pos hη_pos ha)).mp h1
    have hd_lt := ConeMetric.coneLl_posConePiLpTwo_iff.mp (he_ctrl x0 yr x0 hzx hzy) 0
    have hyr0 : (yr : ℝ) ≠ 0 := hr_pos.ne'
    have hyr1 : (yr : ℝ) ≠ 1 := by dsimp [yr]; linarith
    have hsw_yr : swapEnds yr = yr := swapEnds_eq_self hyr0 hyr1
    have hφ_ge : 1 / 2 ≤ φ x0 yr := by
      dsimp only [φ]
      rw [swapEnds_zero, hsw_yr]
      have hge : (1 : ℝ) / 2 ≤ 1 - r := by linarith
      exact hge.trans (le_abs_self _)
    have hd_ge : (1 : ℝ) / (2 : ℝ) ^ p ≤ d x0 yr 0 := by
      have hpow : ((1 : ℝ) / 2) ^ p ≤ φ x0 yr ^ p :=
        Real.rpow_le_rpow (by norm_num) hφ_ge hp_pos.le
      rw [one_div, Real.inv_rpow zero_le_two, ← one_div] at hpow
      simpa [d] using hpow
    simp only [eStar, Matrix.cons_val_zero] at hd_lt
    linarith
  exact ⟨φ, hφ_nonneg, hφ_zero, hφ_symm, hφ_tri, hd_bmetric, hd_complete, hnot_q3, hnot_q4,
    fun hq ↦ hnot_q3 fun u v v₀ e he hv huv ↦ hq.lim_le_of_ge_one he hv huv⟩

end Example12And15Witnesses

end Papers.arxiv_2208_12575
