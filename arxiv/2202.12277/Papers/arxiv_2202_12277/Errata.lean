module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

/-!
# Confirmed Source Discrepancies and Lean Counterexamples for arXiv:2202.12277

Self-contained, `sorry`-free, Lean 4 counterexamples under standard Lean axioms refuting all six
confirmed source
errata in Julien Grand-Clément and Christian Kroer,
*Solving optimization problems with Blackwell approachability* (`arXiv:2202.12277`,
`arXiv:2202.12277`).

## Main declarations

- `Papers.«arxiv-2202.12277».thm21_sqrt2_bound_counterexample`: counterexample to the missing
  $\sqrt{2}$ factor
  in the polar-distance bound and average-regret bound of CBA.
- `Papers.«arxiv-2202.12277».thm23_sqrt2_bound_counterexample`: counterexample to the missing
  $\sqrt{2}$ factor
  in the aggregate-payoff norm bound and weighted average-regret bound of CBA+.
- `Papers.«arxiv-2202.12277».alg1_unprojected_init_counterexample`: counterexample to the
  unprojected
  first-step initialization falling outside the lifted cone and producing an infeasible decision.
- `Papers.«arxiv-2202.12277».prop34_proof_identity_counterexample`: counterexamples to the flawed
  $\ell_\infty$-ball projection residual identity and the implicit $\kappa = 1$ identification for
  $p = \infty$ in the proof of Proposition 4.4 (`\label{prop:proj-ball-1-C-polar}`).
- `Papers.«arxiv-2202.12277».prop35_confidence_region_counterexample`: counterexample showing that
  an
  ellipsoidal simplex confidence region need not equal $\bm{x}_0 + \varepsilon_x \tilde{B}$ when
  $\sum_i (\bm{x}_0)_i \neq 1$.
- `Papers.«arxiv-2202.12277».appB3_dro_loss_bound_counterexample`: counterexample to the
  center-independent
  logistic-loss bound in the distributionally robust logistic regression step-size derivation.

## Source correspondence

Anchored to `arXiv:2202.12277`:

- `\label{th:cba-linear-averaging-both}` (`text/conic-blackwell-algorithm.tex`, lines 86–95,
  128–132, 161–162): `Papers.«arxiv-2202.12277».thm21_sqrt2_bound_counterexample`.
- `\label{th:cbap-linear-averaging-only-policy}` (`text/conic-blackwell-algorithm.tex`,
  lines 169–173, 204–226): `Papers.«arxiv-2202.12277».thm23_sqrt2_bound_counterexample`.
- `\label{alg:CBAp}` (`text/conic-blackwell-algorithm.tex`, lines 30, 38):
  `Papers.«arxiv-2202.12277».alg1_unprojected_init_counterexample`.
- `\label{prop:proj-ball-1-C-polar}` (`text/efficient-implementation.tex`, lines 42–44;
  `text/appendices.tex`, lines 260, 273, 276–277, 282–285):
  `Papers.«arxiv-2202.12277».prop34_proof_identity_counterexample`.
- `\label{prop:proj-confidence-regions}` (`text/efficient-implementation.tex`, lines 55–58;
  `text/appendices.tex`, lines 300–302):
  `Papers.«arxiv-2202.12277».prop35_confidence_region_counterexample`.
- `\label{app:simu-dro-step-size}` (`text/appendices.tex`, lines 394–397):
  `Papers.«arxiv-2202.12277».appB3_dro_loss_bound_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12277

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma norm_finOne_const (c : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma inner_finOne_const (a b : ℝ) :
    inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ a)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) = a * b := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_finTwo_ones :
    ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  norm_num

private lemma sSup_norm_closedBall_finOne :
    sSup (norm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 1 := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hx₁ : x₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne_const]
    norm_num
  have hnorm₁ : ‖x₁‖ = 1 := by simp [x₁, norm_finOne_const]
  have hne : (norm '' X).Nonempty := ⟨‖x₁‖, x₁, hx₁, rfl⟩
  have hbdd : BddAbove (norm '' X) := ⟨1, by
    rintro _ ⟨x, hx, rfl⟩
    simpa [X, Metric.mem_closedBall, dist_zero_right] using hx⟩
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨x₁, hx₁, hnorm₁⟩)
  rintro _ ⟨x, hx, rfl⟩
  simpa [X, Metric.mem_closedBall, dist_zero_right] using hx

private lemma secondOrderCone_finOne_eq_cone :
    (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1)) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) =
      {z | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        z = α • WithLp.toLp 2 ((1 : ℝ), x)} := by
  ext z
  rw [SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ((norm_nonneg z.snd).trans hz) with h0 | hpos
    · have hsnd : z.snd = 0 := norm_le_zero_iff.mp (hz.trans_eq h0.symm)
      refine ⟨0, le_rfl, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      exact prodLp_ext (by simp [h0]) (by simp [hsnd])
    · refine ⟨z.fst, hpos.le, z.fst⁻¹ • z.snd, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_one₀ hpos]
        exact hz
      · exact prodLp_ext (by simp) (by simp [smul_inv_smul₀ hpos.ne'])
  · rintro ⟨α, hα, x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simp only [WithLp.smul_snd, WithLp.toLp_snd, WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul,
      mul_one, norm_smul, Real.norm_of_nonneg hα]
    exact mul_le_of_le_one_right hα hx

private lemma sInf_inner_finOne_unit_closedBall :
    sInf ((fun x ↦ inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) x) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = -1 := by
  let f₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let xNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  have hxNeg : xNeg ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne_const]
    norm_num
  have hval : inner ℝ f₁ xNeg = -1 := by
    simp only [f₁, xNeg, inner_finOne_const]
    norm_num
  have hne : ((fun x ↦ inner ℝ f₁ x) '' Metric.closedBall 0 1).Nonempty :=
    ⟨inner ℝ f₁ xNeg, xNeg, hxNeg, rfl⟩
  have hbdd : BddBelow ((fun x ↦ inner ℝ f₁ x) '' Metric.closedBall 0 1) := ⟨-1, by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hf₁ : ‖f₁‖ = 1 := by simp [f₁, norm_finOne_const]
    have hcs := abs_real_inner_le_norm f₁ x
    rw [hf₁, one_mul] at hcs
    linarith [(abs_le.mp (hcs.trans hx)).1]⟩
  refine le_antisymm (csInf_le hbdd ⟨xNeg, hxNeg, hval⟩) (le_csInf hne ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hf₁ : ‖f₁‖ = 1 := by simp [f₁, norm_finOne_const]
  have hcs := abs_real_inner_le_norm f₁ x
  rw [hf₁, one_mul] at hcs
  linarith [(abs_le.mp (hcs.trans hx)).1]

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Counterexample on the closed unit ball `X = closedBall 0 1 ⊆ ℝ¹` showing that the first-step
aggregate payoff vector `u₁ = (1, -f₁)` in the Conic Blackwell Algorithm lies at distance `√2 > 1`
from the polar cone `C.polar` and incurs average regret `2 > √2`, refuting both the
unscaled `L √(∑ ω_t^2)` polar-distance bound and the `√2 κ L √(∑ ω_t^2) / ∑ ω_t` average-regret
bound when the first coordinate `⟨f_t, x_t⟩ / κ` is omitted from `‖v_t‖_2`. -/
theorem thm21_sqrt2_bound_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let C : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let f₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let u₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 (1, -f₁)
    Convex ℝ X ∧ IsCompact X ∧ x₁ ∈ X ∧ sSup (norm '' X) = 1 ∧ ‖f₁‖ ≤ 1 ∧
      (C : Set _) = {z | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X, z = α • WithLp.toLp 2 ((1 : ℝ), x)} ∧
      u₁ = (1 : ℝ) • WithLp.toLp 2 (inner ℝ f₁ x₁ / 1, -f₁) ∧
      u₁ ∈ C ∧ Real.sqrt 2 ≤ Metric.infDist u₁ (C.polar : Set _) ∧
      ¬ (Metric.infDist u₁ (C.polar : Set _) ≤ 1 * Real.sqrt 1) ∧
      ¬ ((1 * inner ℝ f₁ x₁ - sInf ((fun x ↦ inner ℝ f₁ x) '' X)) / 1 ≤
        Real.sqrt 2 * 1 * 1 * (Real.sqrt 1 / 1)) := by
  intro X C x₁ f₁ u₁
  have hx₁ : x₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne_const]
    norm_num
  have hf₁ : ‖f₁‖ ≤ 1 := by simp [f₁, norm_finOne_const]
  have hinner : inner ℝ f₁ x₁ = 1 := by
    dsimp [f₁, x₁]
    rw [inner_finOne_const]
    norm_num
  have hu₁_eq : u₁ = (1 : ℝ) • WithLp.toLp 2 (inner ℝ f₁ x₁ / 1, -f₁) := by
    rw [hinner, div_one, one_smul]
  have hu₁_mem : u₁ ∈ C := by
    rw [ProperCone.mem_secondOrderCone_iff]
    simp [u₁, norm_neg, f₁, norm_finOne_const]
  have hnorm_u₁ : ‖u₁‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [u₁, f₁, norm_finOne_const]
    norm_num
  have hdist_ge : Real.sqrt 2 ≤ Metric.infDist u₁ (C.polar : Set _) := by
    refine (Metric.le_infDist ⟨0, C.polar.zero_mem⟩).mpr fun z hz ↦ ?_
    have hinner_nonpos : inner ℝ u₁ z ≤ 0 := ProperCone.mem_polar_iff.mp hz u₁ hu₁_mem
    have hsq : 2 ≤ dist u₁ z ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real]
      nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    exact (sq_le_sq₀ (Real.sqrt_nonneg 2) dist_nonneg).mp (by
      simpa [Real.sq_sqrt zero_le_two] using hsq)
  have hnot_infDist : ¬ (Metric.infDist u₁ (C.polar : Set _) ≤ 1 * Real.sqrt 1) := by
    have hlt : 1 * Real.sqrt 1 < Real.sqrt 2 := by simpa using sqrt_two_gt_one
    linarith
  have hnot_regret : ¬ ((1 * inner ℝ f₁ x₁ - sInf ((fun x ↦ inner ℝ f₁ x) '' X)) / 1 ≤
      Real.sqrt 2 * 1 * 1 * (Real.sqrt 1 / 1)) := by
    rw [hinner, sInf_inner_finOne_unit_closedBall]
    norm_num
  exact ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, hx₁, sSup_norm_closedBall_finOne,
    hf₁, secondOrderCone_finOne_eq_cone, hu₁_eq, hu₁_mem, hdist_ge, hnot_infDist, hnot_regret⟩

/-- Counterexample on the closed unit ball `X = closedBall 0 1 ⊆ ℝ¹` showing that the projected
first-step aggregate vector `u₁ = C.proj (1, -f₁) = (1, -f₁)` in CBA+ has Euclidean norm
`‖u₁‖ = √2 > 1` and average regret `2 > √2`, refuting both the `L √(∑ ω_t^2)` norm bound and
the `√2 κ L (θ_T / ω_T) √(∑ ω_t^2) / ∑ θ_t` weighted average-regret bound. -/
theorem thm23_sqrt2_bound_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let C : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let f₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let u₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) := C.proj (WithLp.toLp 2 (1, -f₁))
    Convex ℝ X ∧ IsCompact X ∧ x₁ ∈ X ∧ sSup (norm '' X) = 1 ∧ ‖f₁‖ ≤ 1 ∧
      (C : Set _) = {z | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X, z = α • WithLp.toLp 2 ((1 : ℝ), x)} ∧
      WithLp.toLp 2 ((1 : ℝ), -f₁) = (1 : ℝ) • WithLp.toLp 2 (inner ℝ f₁ x₁ / 1, -f₁) ∧
      u₁ = WithLp.toLp 2 (1, -f₁) ∧ u₁ ∈ C ∧ ‖u₁‖ = Real.sqrt 2 ∧
      ¬ (‖u₁‖ ≤ 1 * Real.sqrt 1) ∧
      ¬ ((1 * inner ℝ f₁ x₁ - sInf ((fun x ↦ inner ℝ f₁ x) '' X)) / 1 ≤
        Real.sqrt 2 * 1 * 1 * (1 / 1) * (Real.sqrt 1 / 1)) := by
  intro X C x₁ f₁ u₁
  have hx₁ : x₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne_const]
    norm_num
  have hf₁ : ‖f₁‖ ≤ 1 := by simp [f₁, norm_finOne_const]
  have hmem_raw : WithLp.toLp 2 ((1 : ℝ), -f₁) ∈ C := by
    rw [ProperCone.mem_secondOrderCone_iff]
    simp [norm_neg, f₁, norm_finOne_const]
  have hu₁_eq : u₁ = WithLp.toLp 2 (1, -f₁) := ProperCone.proj_of_mem hmem_raw
  have hu₁_mem : u₁ ∈ C := hu₁_eq ▸ hmem_raw
  have hnorm_u₁ : ‖u₁‖ = Real.sqrt 2 := by
    rw [hu₁_eq, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [f₁, norm_finOne_const]
    norm_num
  have hnot_norm : ¬ (‖u₁‖ ≤ 1 * Real.sqrt 1) := by
    rw [hnorm_u₁]
    have hlt : 1 * Real.sqrt 1 < Real.sqrt 2 := by simpa using sqrt_two_gt_one
    linarith
  have hinner : inner ℝ f₁ x₁ = 1 := by
    dsimp [f₁, x₁]
    rw [inner_finOne_const]
    norm_num
  have hv₁_eq :
      WithLp.toLp 2 ((1 : ℝ), -f₁) = (1 : ℝ) • WithLp.toLp 2 (inner ℝ f₁ x₁ / 1, -f₁) := by
    rw [hinner, div_one, one_smul]
  have hnot_regret : ¬ ((1 * inner ℝ f₁ x₁ - sInf ((fun x ↦ inner ℝ f₁ x) '' X)) / 1 ≤
      Real.sqrt 2 * 1 * 1 * (1 / 1) * (Real.sqrt 1 / 1)) := by
    rw [hinner, sInf_inner_finOne_unit_closedBall]
    norm_num
  exact ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, hx₁, sSup_norm_closedBall_finOne,
    hf₁, secondOrderCone_finOne_eq_cone, hv₁_eq, hu₁_eq, hu₁_mem, hnorm_u₁, hnot_norm,
    hnot_regret⟩

/-- Counterexample on `X = closedBall 0 1 ⊆ ℝ¹` showing that the unprojected first-step
initialization `u₁ = ω₁ (⟨f₁, x₁⟩ / κ, -f₁)` with `x₁ = -1 / 2`, `f₁ = 1`, `ω₁ = 1`, `κ = 1`
leaves the lifted cone `C` and maps under `chp(u₁) = (κ / u₁.fst) • u₁.snd` to `2 • f₁ ∉ X`,
refuting the invariant `u₁ ∈ C` and `chp(u₁) ∈ X`. -/
theorem alg1_unprojected_init_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let C : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -(1 / 2))
    let f₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let u₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (inner ℝ f₁ x₁ / 1, -f₁)
    Convex ℝ X ∧ IsCompact X ∧ x₁ ∈ X ∧ sSup (norm '' X) = 1 ∧
      (C : Set _) = {z | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X, z = α • WithLp.toLp 2 ((1 : ℝ), x)} ∧
      u₁.fst ≠ 0 ∧ u₁ ∉ C ∧ (1 / u₁.fst) • u₁.snd ∉ X := by
  intro X C x₁ f₁ u₁
  have hx₁ : x₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne_const]
    norm_num
  have hinner : inner ℝ f₁ x₁ = -(1 / 2 : ℝ) := by
    simp [f₁, x₁, inner_finOne_const]
  have hu₁_fst : u₁.fst = -(1 / 2 : ℝ) := by
    simp [u₁, hinner]
  have hne0 : u₁.fst ≠ 0 := by rw [hu₁_fst]; norm_num
  have hnot_mem_C : u₁ ∉ C := by
    rw [ProperCone.mem_secondOrderCone_iff, hu₁_fst]
    simp [u₁, norm_neg, f₁, norm_finOne_const]
    norm_num
  have hnot_mem_X : (1 / u₁.fst) • u₁.snd ∉ X := by
    rw [Metric.mem_closedBall, dist_zero_right, hu₁_fst]
    simp only [u₁, WithLp.toLp_snd, norm_smul, norm_neg, f₁, norm_finOne_const]
    norm_num
  exact ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, hx₁, sSup_norm_closedBall_finOne,
    secondOrderCone_finOne_eq_cone, hne0, hnot_mem_C, hnot_mem_X⟩

/-- Counterexamples to two claims in the `ℓ₁`- and `ℓ∞`-ball projection proof: (1) for `û = -5`
and `ỹ = -1 ≤ 0`, the box-clipped residual `min (-ỹ) (max ỹ û) - û = 4` disagrees with both the
claimed identity `max (û + ỹ) 0 = 0` and its square; (2) on `ℝ²`, `x = !₂[1, 1]` satisfies
`∀ i, |x i| ≤ 1` (`‖x‖_∞ ≤ 1`) yet `‖x‖ = √2 > 1`, refuting `κ = 1` for the unit `ℓ∞`-ball. -/
theorem prop34_proof_identity_counterexample :
    let uHat : ℝ := -5
    let yTilde : ℝ := -1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    yTilde ≤ 0 ∧
      min (-yTilde) (max yTilde uHat) - uHat ≠ max (uHat + yTilde) 0 ∧
      (min (-yTilde) (max yTilde uHat) - uHat) ^ 2 ≠ (max (uHat + yTilde) 0) ^ 2 ∧
      (∀ i : Fin 2, |x i| ≤ 1) ∧ ‖x‖ = Real.sqrt 2 ∧ 1 < ‖x‖ := by
  intro uHat yTilde x
  have hle : yTilde ≤ 0 := by norm_num [yTilde]
  have hne : min (-yTilde) (max yTilde uHat) - uHat ≠ max (uHat + yTilde) 0 := by
    norm_num [uHat, yTilde]
  have hsq_ne :
      (min (-yTilde) (max yTilde uHat) - uHat) ^ 2 ≠ (max (uHat + yTilde) 0) ^ 2 := by
    norm_num [uHat, yTilde]
  have hinf : ∀ i : Fin 2, |x i| ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [x]
  have hnorm : ‖x‖ = Real.sqrt 2 := norm_finTwo_ones
  have hgt : 1 < ‖x‖ := hnorm ▸ sqrt_two_gt_one
  exact ⟨hle, hne, hsq_ne, hinf, hnorm, hgt⟩

/-- Counterexample in `ℝ²` showing that even when `{x | ∑ i, x i = 1} ∩ closedBall x₀ ε_x` is a
nonempty subset of `Optimization.stdSimplex (Fin 2)` (here for `x₀ = !₂[1, 1]` and
`ε_x = 1 / √2`), omitting the affine-hyperplane condition `∑ i, x₀ i = 1` breaks the
reparameterization `{x ∈ Optimization.stdSimplex (Fin 2) | ‖x - x₀‖ ≤ ε_x} =
{x₀ + ε_x • z | ∑ i, z i = 0 ∧ ‖z‖ ≤ 1}` because `x₀` belongs to the right-hand side (`z = 0`)
but not to the standard simplex. -/
theorem prop35_confidence_region_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ε_x : ℝ := 1 / Real.sqrt 2
    0 < ε_x ∧
      ({x : EuclideanSpace ℝ (Fin 2) | ∑ i, x i = 1} ∩ Metric.closedBall x₀ ε_x).Nonempty ∧
      {x : EuclideanSpace ℝ (Fin 2) | ∑ i, x i = 1} ∩ Metric.closedBall x₀ ε_x ⊆
        Optimization.stdSimplex (Fin 2) ∧
      {x ∈ Optimization.stdSimplex (Fin 2) | ‖x - x₀‖ ≤ ε_x} ≠
        {y | ∃ z : EuclideanSpace ℝ (Fin 2),
          (∑ i, z i = 0) ∧ ‖z‖ ≤ 1 ∧ y = x₀ + ε_x • z} := by
  intro x₀ ε_x
  have hε : 0 < ε_x := by positivity
  have hmid : (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | ∑ i, x i = 1} ∩ Metric.closedBall x₀ ε_x := by
    refine ⟨?_, ?_⟩
    · rw [Set.mem_ofPred_eq, Fin.sum_univ_two]
      norm_num
    · rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      norm_num [x₀, ε_x, one_div]
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | ∑ i, x i = 1} ∩ Metric.closedBall x₀ ε_x ⊆
      Optimization.stdSimplex (Fin 2) := by
    rintro x ⟨hxsum, hxball⟩
    rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hxsum
    rw [Metric.mem_closedBall, dist_eq_norm] at hxball
    have hsq : ‖x - x₀‖ ^ 2 ≤ ε_x ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxball 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, x₀, ε_x, div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
    have hx0 : x 0 = 1 / 2 := by nlinarith [sq_nonneg (2 * x 0 - 1)]
    have hx1 : x 1 = 1 / 2 := by linarith
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_two]; exact hxsum⟩
    fin_cases i <;> simp [hx0, hx1]
  have hne : {x ∈ Optimization.stdSimplex (Fin 2) | ‖x - x₀‖ ≤ ε_x} ≠
      {y | ∃ z : EuclideanSpace ℝ (Fin 2),
        (∑ i, z i = 0) ∧ ‖z‖ ≤ 1 ∧ y = x₀ + ε_x • z} := by
    intro heq
    have hx₀_rhs : x₀ ∈ {y | ∃ z : EuclideanSpace ℝ (Fin 2),
        (∑ i, z i = 0) ∧ ‖z‖ ≤ 1 ∧ y = x₀ + ε_x • z} :=
      ⟨0, by simp, by simp, by simp⟩
    rw [← heq] at hx₀_rhs
    have hx₀_sum := hx₀_rhs.1.2
    rw [Fin.sum_univ_two] at hx₀_sum
    norm_num [x₀] at hx₀_sum
  exact ⟨hε, ⟨_, hmid⟩, hsub, hne⟩

/-- Counterexample showing that for distributionally robust logistic regression with nonzero
ball center `x₀ = (1)` and radius `ε_x = 0`, feature vector `a = (10)`, label `b = -1`, and
feasible iterate `x = x₀`, the logistic loss magnitude `|log (1 + exp (-(b * ⟨a, x⟩)))| =
log (1 + exp 10)` strictly exceeds `log (1 + exp (|b| * ε_x * ‖a‖)) = log 2`. -/
theorem appB3_dro_loss_bound_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let ε_x : ℝ := 0
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 10)
    let b : ℝ := -1
    let x : EuclideanSpace ℝ (Fin 1) := x₀
    0 ≤ ε_x ∧ ‖x - x₀‖ ≤ ε_x ∧ (b = -1 ∨ b = 1) ∧
      ¬ (|Real.log (1 + Real.exp (-(b * inner ℝ a x)))| ≤
        Real.log (1 + Real.exp (|b| * ε_x * ‖a‖))) := by
  intro x₀ ε_x a b x
  have hdist : ‖x - x₀‖ ≤ ε_x := by simp [x, ε_x]
  have hb : b = -1 ∨ b = 1 := Or.inl rfl
  have hnot : ¬ (|Real.log (1 + Real.exp (-(b * inner ℝ a x)))| ≤
      Real.log (1 + Real.exp (|b| * ε_x * ‖a‖))) := by
    have hinner : inner ℝ a x = 10 := by
      simp [a, x, x₀, inner_finOne_const]
    have harg : -(b * inner ℝ a x) = 10 := by rw [hinner]; norm_num [b]
    have hrhs_arg : |b| * ε_x * ‖a‖ = 0 := by simp [ε_x]
    rw [harg, hrhs_arg]
    have hpos : 0 ≤ Real.log (1 + Real.exp 10) :=
      Real.log_nonneg (by linarith [Real.exp_pos 10])
    rw [abs_of_nonneg hpos]
    have hlt : Real.log (1 + Real.exp 0) < Real.log (1 + Real.exp 10) :=
      Real.log_lt_log (by positivity)
        (by linarith [Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 10)])
    linarith
  exact ⟨le_rfl, hdist, hb, hnot⟩

end Papers.arxiv_2202_12277
