module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Zhigljavsky, Jack Noonan, "Covering
   of high-dimensional sets", arXiv:2211.02312, https://arxiv.org/abs/2211.02312. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02312.OptimalCovering
public import Papers.arxiv_2211_02312.QuantizationAndWeakCovering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Asymptotics of Random Uniform Covering

This module formalizes the random uniform covering asymptotics in the "Covering of high dimensional
sets" section of Anatoly Zhigljavsky and Jack Noonan's article *Covering of high-dimensional sets*
(`arXiv:2211.02312`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_02312.unitBallVolume`,
  `Papers.arxiv_2211_02312.unitBallVolume_eq`,
  `Papers.arxiv_2211_02312.unitBallVolume_pos`:
  the Euclidean unit ball volume $V_d = \pi^{d/2} / \Gamma(d/2 + 1)$ and its strict positivity.
* `Papers.arxiv_2211_02312.randomCoveringMeasure`,
  `Papers.arxiv_2211_02312.isProbabilityMeasure_randomCoveringMeasure`,
  `Papers.arxiv_2211_02312.scaledRandomCoveringCdf`:
  the joint product probability measure of an independent uniform target point $U$ and $n$ i.i.d.
  uniform design points $X_n$ on $\mathbf{X} \subseteq \mathbb{R}^d$, together with the scaled
  covering cumulative distribution function $F_{n,d}(t)$.
* `Papers.arxiv_2211_02312.scaledRandomCoveringCdf_eq_one_sub_integral`,
  `Papers.arxiv_2211_02312.tendsto_scaledRandomCoveringCdf_atTop`,
  `Papers.arxiv_2211_02312.tendsto_scaledRandomCoveringCdf_of_volume_eq_one`:
  the exact finite-$n$ integral representation of $F_{n,d}(t)$, the general asymptotic convergence
  theorem $F_{n,d}(t) \to 1 - \exp(-t^d / \mathrm{vol}(\mathbf{X}))$ as $n \to \infty$ for
  compact convex sets $\mathbf{X}$ of positive volume, and its specialization when
  $\mathrm{vol}(\mathbf{X}) = 1$.
* `Papers.arxiv_2211_02312.unitCube`,
  `Papers.arxiv_2211_02312.volume_unitCube`,
  `Papers.arxiv_2211_02312.tendsto_scaledRandomCoveringCdf_unitCube`:
  compactness, convexity, unit volume, and the asymptotic covering limit on $[0, 1]^d$.
* `Papers.arxiv_2211_02312.tendsto_scaledRandomCoveringCdf_symmInterval_one_at_one`,
  `Papers.arxiv_2211_02312.randomCovering_asymptotic_unitVolume_false_on_symmInterval`:
  exact asymptotic limit $1 - \exp(-1/2)$ on $[-1, 1] \subset \mathbb{R}^1$ at $t = 1$ and
  refutation of the unnormalized limit formula $1 - \exp(-t^d)$.

## Source correspondence

`covering_encyclop.tex`, compiled lines 278–291 ("Covering of high
dimensional sets"):
* Lines 283–288: `unitBallVolume`, `unitBallVolume_eq`,
  `randomCoveringMeasure`, `scaledRandomCoveringCdf`,
  `scaledRandomCoveringCdf_eq_one_sub_integral`, and the repaired asymptotic theorem
  `tendsto_scaledRandomCoveringCdf_atTop` (together with its unit-volume specialization
  `tendsto_scaledRandomCoveringCdf_of_volume_eq_one`).
* Line 290 (unit cube $\mathbf{X} = [0, 1]^d$): `unitCube`, `isCompact_unitCube`,
  `convex_unitCube`, `volume_unitCube`, `volume_real_unitCube`,
  `tendsto_scaledRandomCoveringCdf_unitCube`.

## Formalization Notes

* Compiled lines 282–288 (`covering_encyclop.tex`,
  `arXiv:2211.02312`) state `\eqref{eq:Zador1}` as $F_{n,d}(t) \to 1 - \exp(-t^d)$ as $n \to \infty$
  under only the standing assumptions that $\mathbf{X} \subset \mathbb{R}^d$ is compact and convex
  with $0 < \mathrm{vol}(\mathbf{X}) < \infty$, omitting either the unit-volume assumption
  $\mathrm{vol}(\mathbf{X}) = 1$ or the $1 / \mathrm{vol}(\mathbf{X})$ normalization inside the
  exponent. On $\mathbf{X} = [-1, 1] \subset \mathbb{R}^1$ (which is compact, convex, and has
  $\mathrm{vol}(\mathbf{X}) = 2 > 0$) at $t = 1$, $F_{n,1}(1)$ converges to $1 - \exp(-1/2)$
  (`tendsto_scaledRandomCoveringCdf_symmInterval_one_at_one`), which differs from $1 - \exp(-1^1)$
  (`randomCovering_asymptotic_unitVolume_false_on_symmInterval`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2211_02312

/-! ### Unit ball volume and product probability space -/

section UnitBallAndMeasure

/-- Volume $V_d = \mathrm{vol}(\mathcal{B}(0, 1))$ of the unit Euclidean ball in $\mathbb{R}^d$.
-/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional unfolding of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rfl

/-- Explicit Gamma-function formula $V_d = \pi^{d/2} / \Gamma(d/2 + 1)$ for the $d$-dimensional
Euclidean unit ball volume. -/
theorem unitBallVolume_eq (d : ℕ) :
    unitBallVolume d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [unitBallVolume_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]

/-- The $d$-dimensional Euclidean unit ball volume is strictly positive for all $d$. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def, Measure.real]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
    measure_ball_lt_top.ne

/-- Volume of a closed Euclidean ball of radius $r \ge 0$ in $\mathbb{R}^d$. -/
theorem volume_real_closedBall_euclideanSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ d * unitBallVolume d := by
  simpa [finrank_euclideanSpace_fin, unitBallVolume_def] using
    Measure.addHaar_real_closedBall volume x hr

/-- In dimension $1$, the unit ball volume equals $2$. -/
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have h1 := volume_real_closedBall_euclideanSpace (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one
  have h2 := TauCeti.volume_real_closedBall_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) 0 zero_le_one
  linarith

/-- Joint probability measure of an independent uniform target point $U$ and $n$ i.i.d. uniform
design points $X_n = (X^{(1)}, \dots, X^{(n)})$ on $X \subseteq \mathbb{R}^d$. -/
noncomputable def randomCoveringMeasure (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
  (uniformDomainMeasure X).prod (Measure.pi fun _ : Fin n ↦ uniformDomainMeasure X)

/-- Definitional unfolding of `randomCoveringMeasure`. -/
theorem randomCoveringMeasure_def (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    randomCoveringMeasure d n X =
      (uniformDomainMeasure X).prod (Measure.pi fun _ : Fin n ↦ uniformDomainMeasure X) := by
  rfl

/-- When $X$ has nonzero finite volume, `randomCoveringMeasure d n X` is a probability measure. -/
theorem isProbabilityMeasure_randomCoveringMeasure {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) :
    IsProbabilityMeasure (randomCoveringMeasure d n X) := by
  have : IsProbabilityMeasure (uniformDomainMeasure X) :=
    isProbabilityMeasure_uniformDomainMeasure hX0 hX_top
  rw [randomCoveringMeasure_def]
  infer_instance

/-- When $X$ is compact of positive volume, `randomCoveringMeasure d n X` is a probability measure.
-/
theorem isProbabilityMeasure_randomCoveringMeasure_of_isCompact {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_pos : 0 < volume X) :
    IsProbabilityMeasure (randomCoveringMeasure d n X) :=
  isProbabilityMeasure_randomCoveringMeasure hX_pos.ne' hX_comp.measure_lt_top.ne

/-- Scaled cumulative distribution function
$F_{n,d}(t) = \Pr(n^{1/d} V_d^{1/d} \rho(U, X_n) \le t)$ for a random i.i.d. uniform $n$-point
design $X_n$ and independent uniform point $U$ on $X$. -/
noncomputable def scaledRandomCoveringCdf (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : ℝ :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  (randomCoveringMeasure d n X).real
    {p | (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) *
      designPointDist p.1 (Finset.univ.image p.2) ≤ t}

/-- Function-level unfolding of `scaledRandomCoveringCdf`. -/
theorem scaledRandomCoveringCdf_def (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    scaledRandomCoveringCdf d n X = fun t ↦
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
      (randomCoveringMeasure d n X).real
        {p | (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) *
          designPointDist p.1 (Finset.univ.image p.2) ≤ t} := by
  rfl

/-- Pointwise evaluation of `scaledRandomCoveringCdf`. -/
@[simp, grind =]
theorem scaledRandomCoveringCdf_apply (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    scaledRandomCoveringCdf d n X t =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
      (randomCoveringMeasure d n X).real
        {p | (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) *
          designPointDist p.1 (Finset.univ.image p.2) ≤ t} := by
  rfl

/-- `scaledRandomCoveringCdf d n X` is everywhere nonnegative. -/
theorem scaledRandomCoveringCdf_nonneg (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    0 ≤ scaledRandomCoveringCdf d n X t :=
  measureReal_nonneg

/-- On a domain of nonzero finite volume, `scaledRandomCoveringCdf d n X t ≤ 1`. -/
theorem scaledRandomCoveringCdf_le_one {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) (t : ℝ) :
    scaledRandomCoveringCdf d n X t ≤ 1 := by
  have : IsProbabilityMeasure (randomCoveringMeasure d n X) :=
    isProbabilityMeasure_randomCoveringMeasure hX0 hX_top
  exact measureReal_le_one

/-- On a domain of nonzero finite volume, `scaledRandomCoveringCdf d n X` is monotone
nondecreasing. -/
theorem monotone_scaledRandomCoveringCdf {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX0 : volume X ≠ 0) (hX_top : volume X ≠ ⊤) :
    Monotone (scaledRandomCoveringCdf d n X) := by
  have : IsProbabilityMeasure (randomCoveringMeasure d n X) :=
    isProbabilityMeasure_randomCoveringMeasure hX0 hX_top
  intro t₁ t₂ ht
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  simp only [scaledRandomCoveringCdf_apply]
  exact measureReal_mono (fun _ hp ↦ le_trans hp ht) (measure_ne_top _ _)

/-- For negative arguments $t < 0$, `scaledRandomCoveringCdf d n X t = 0`. -/
theorem scaledRandomCoveringCdf_of_neg (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : t < 0) :
    scaledRandomCoveringCdf d n X t = 0 := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  have hemp :
      {p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) *
          designPointDist p.1 (Finset.univ.image p.2) ≤ t} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) *
        designPointDist p.1 (Finset.univ.image p.2) :=
      mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (Real.rpow_nonneg (unitBallVolume_pos d).le _))
        (designPointDist_nonneg _ _)
    exact ht.trans_le hnn
  rw [scaledRandomCoveringCdf_apply]
  dsimp only
  rw [hemp, measureReal_empty]

end UnitBallAndMeasure

/-! ### Exact finite-`n` integral identity and asymptotic limit -/

section Asymptotics

private lemma measurable_uniformBallVolume {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) (hX_pos : 0 < volume X) (r : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - volume.real (Metric.closedBall x r ∩ X) / volume.real X) := by
  let μ := uniformDomainMeasure X
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformDomainMeasure_of_isCompact hX_comp hX_pos
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hT_closed : IsClosed {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist q.1 q.2 ≤ r} :=
    isClosed_le (continuous_fst.dist continuous_snd) continuous_const
  have h_meas_enn : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ μ (Metric.closedBall x r) := by
    have hpre : ∀ x : EuclideanSpace ℝ (Fin d),
        Prod.mk x ⁻¹' {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          dist q.1 q.2 ≤ r} = Metric.closedBall x r := by
      intro x
      ext y
      simp [Metric.mem_closedBall, dist_comm]
    simpa only [hpre] using measurable_measure_prodMk_left (ν := μ) hT_closed.measurableSet
  have h_meas_real :
      Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        volume.real (Metric.closedBall x r ∩ X) / volume.real X := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
          volume.real (Metric.closedBall x r ∩ X) / volume.real X) =
        fun x ↦ μ.real (Metric.closedBall x r) := by
      ext x
      exact (uniformDomainMeasure_real_apply hX_meas (Metric.closedBall x r)).symm
    rw [heq]
    exact ENNReal.measurable_toReal.comp h_meas_enn
  exact measurable_const.sub h_meas_real

private lemma integrand_mem_Icc {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) (hX_pos : 0 < volume X) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - volume.real (Metric.closedBall x r ∩ X) / volume.real X ∈ Set.Icc 0 1 := by
  let μ := uniformDomainMeasure X
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformDomainMeasure_of_isCompact hX_comp hX_pos
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  rw [← uniformDomainMeasure_real_apply hX_meas (Metric.closedBall x r)]
  exact ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self 1 measureReal_nonneg⟩

/-- Exact finite-$n$ integral identity for `scaledRandomCoveringCdf`: for $n > 0$,
$t \in \mathbb{R}$, and compact $X$ of positive volume, letting $r = t / (n^{1/d} V_d^{1/d})$,
$$F_{n,d}(t) = 1 - \int (1 - \mathrm{vol}(\mathcal{B}(x, r) \cap X) / \mathrm{vol}(X))^n
  \,dP_{\mathrm{un}}(x).$$ -/
theorem scaledRandomCoveringCdf_eq_one_sub_integral {d n : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_pos : 0 < volume X)
    (t : ℝ) :
    let r : ℝ := t / ((n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d))
    scaledRandomCoveringCdf d n X t =
      1 - ∫ x, (1 - volume.real (Metric.closedBall x r ∩ X) / volume.real X) ^ n
        ∂(uniformDomainMeasure X) := by
  intro r
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := uniformDomainMeasure X
  let ν : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformDomainMeasure hX_pos.ne' hX_top
  have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure (randomCoveringMeasure d n X) :=
    isProbabilityMeasure_randomCoveringMeasure hX_pos.ne' hX_top
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hc_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hv_pos _)
  let S : Set (E × (Fin n → E)) :=
    {p | designPointDist p.1 (Finset.univ.image p.2) ≤ r}
  have hEvent : {p : E × (Fin n → E) |
      (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) *
        designPointDist p.1 (Finset.univ.image p.2) ≤ t} = S := by
    ext p
    simp only [S, Set.mem_ofPred_eq, r]
    exact (le_div_iff₀' hc_pos).symm
  have hS_eq : S = ⋃ i : Fin n, {p : E × (Fin n → E) | dist p.1 (p.2 i) ≤ r} := by
    ext p
    have hne : (Finset.univ.image p.2).Nonempty := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      exact Finset.univ_nonempty.image p.2
    simp only [S, Set.mem_ofPred_eq, designPointDist_le_iff hne, Set.mem_iUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hdist⟩
      exact ⟨i, hdist⟩
    · rintro ⟨i, hdist⟩
      exact ⟨p.2 i, ⟨i, rfl⟩, hdist⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun i ↦ ?_
    exact (isClosed_le (continuous_fst.dist ((continuous_apply i).comp continuous_snd))
      continuous_const).measurableSet
  have hpre : ∀ x : E, Prod.mk x ⁻¹' Sᶜ =
      Set.univ.pi fun _ : Fin n ↦ (Metric.closedBall x r)ᶜ := by
    intro x
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, hS_eq, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_exists, Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_closedBall, dist_comm]
  let f : E → ℝ := fun x ↦ (1 - volume.real (Metric.closedBall x r ∩ X) / volume.real X) ^ n
  have hf_nonneg : ∀ x : E, 0 ≤ f x := fun x ↦
    pow_nonneg (integrand_mem_Icc hX_comp hX_pos r x).1 n
  have hf_meas : Measurable f := (measurable_uniformBallVolume hX_comp hX_pos r).pow_const n
  have h_prod_compl : (randomCoveringMeasure d n X) Sᶜ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    rw [randomCoveringMeasure_def, Measure.prod_apply hS_meas.compl]
    refine lintegral_congr fun x ↦ ?_
    change ν (Prod.mk x ⁻¹' Sᶜ) = ENNReal.ofReal (f x)
    rw [hpre x, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
    have hball_compl : μ (Metric.closedBall x r)ᶜ =
        ENNReal.ofReal (1 - volume.real (Metric.closedBall x r ∩ X) / volume.real X) := by
      rw [prob_compl_eq_one_sub measurableSet_closedBall,
        ← ofReal_measureReal (measure_ne_top μ _),
        uniformDomainMeasure_real_apply hX_meas, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (div_nonneg measureReal_nonneg measureReal_nonneg)]
    rw [hball_compl, ← ENNReal.ofReal_pow (integrand_mem_Icc hX_comp hX_pos r x).1]
  have hcompl_real : (randomCoveringMeasure d n X).real Sᶜ = ∫ x, f x ∂μ := by
    rw [Measure.real, h_prod_compl, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hf_nonneg) hf_meas.aestronglyMeasurable]
  rw [scaledRandomCoveringCdf_apply]
  dsimp only
  rw [hEvent]
  have hsub := probReal_compl_eq_one_sub (μ := randomCoveringMeasure d n X) hS_meas
  linarith

/-- General asymptotic limit for random uniform covering of a compact convex domain $X$ of positive
volume in $\mathbb{R}^d$ ($d \ge 1$): as $n \to \infty$,
$$F_{n,d}(t) \to 1 - \exp(-t^d / \mathrm{vol}(X))$$
for all $t \ge 0$. -/
theorem tendsto_scaledRandomCoveringCdf_atTop {d : ℕ} [NeZero d]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hX_pos : 0 < volume X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ scaledRandomCoveringCdf d n X t) atTop
      (nhds (1 - Real.exp (-t ^ d / volume.real X))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := uniformDomainMeasure X
  have hX_meas : MeasurableSet X := hX_comp.isClosed.measurableSet
  have hX_top : volume X ≠ ⊤ := hX_comp.measure_lt_top.ne
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformDomainMeasure hX_pos.ne' hX_top
  have hvolX_pos : 0 < volume.real X := ENNReal.toReal_pos hX_pos.ne' hX_top
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hv_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  let r : ℕ → ℝ := fun n ↦ t / ((n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d))
  let F : ℕ → E → ℝ := fun n x ↦
    (1 - volume.real (Metric.closedBall x (r n) ∩ X) / volume.real X) ^ n
  have hr_tendsto : Tendsto r atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / d)) atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr hd_pos)).comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d)) atTop atTop :=
      hpow.atTop_mul_const (Real.rpow_pos_of_pos hv_pos _)
    exact tendsto_const_nhds.div_atTop hden
  have hae_int : ∀ᵐ x ∂μ, x ∈ interior X := by
    have hae_X : ∀ᵐ x ∂μ, x ∈ X := ae_mem_uniformDomainMeasure hX_meas
    have hfr_null : μ (frontier X) = 0 := by
      rw [uniformDomainMeasure_apply hX_meas (frontier X)]
      have hvol_fr : volume (frontier X ∩ X) = 0 :=
        measure_mono_null Set.inter_subset_left (hX_conv.addHaar_frontier volume)
      rw [hvol_fr, mul_zero]
    have hae_not_fr : ∀ᵐ x ∂μ, x ∉ frontier X := ae_iff.mpr (by simpa using hfr_null)
    filter_upwards [hae_X, hae_not_fr] with x hxX hx_nfr
    by_contra hx_nint
    apply hx_nfr
    refine ⟨subset_closure hxX, hx_nint⟩
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop
      (nhds (Real.exp (-t ^ d / volume.real X))) := by
    filter_upwards [hae_int] with x hx_int
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    have hr_lt : ∀ᶠ n in atTop, r n < ε := hr_tendsto.eventually (gt_mem_nhds hε)
    have hev_eq : ∀ᶠ n in atTop,
        F n x = (1 + (-(t ^ d / volume.real X)) / (n : ℝ)) ^ n := by
      filter_upwards [hr_lt, eventually_ge_atTop 1] with n hrn hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hden_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / d) * (unitBallVolume d) ^ ((1 : ℝ) / d) :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hv_pos _)
      have hr_nn : 0 ≤ r n := div_nonneg ht hden_pos.le
      have hcb_sub : Metric.closedBall x (r n) ⊆ X :=
        (Metric.closedBall_subset_ball hrn).trans (hball_sub.trans interior_subset)
      have hpow_n : ((n : ℝ) ^ ((1 : ℝ) / d)) ^ d = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      have hpow_v : ((unitBallVolume d) ^ ((1 : ℝ) / d)) ^ d = unitBallVolume d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      have hvol_ball : volume.real (Metric.closedBall x (r n)) = t ^ d / (n : ℝ) := by
        rw [volume_real_closedBall_euclideanSpace x hr_nn]
        dsimp only [r]
        rw [div_pow, mul_pow, hpow_n, hpow_v]
        field_simp [hv_pos.ne', hn_pos.ne']
      simp only [F]
      rw [Set.inter_eq_left.mpr hcb_sub, hvol_ball]
      ring_nf
    have hlim_exp := Real.tendsto_one_add_div_pow_exp (-(t ^ d / volume.real X))
    simpa only [neg_div] using hlim_exp.congr' (hev_eq.mono fun _ h ↦ h.symm)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    ((measurable_uniformBallVolume hX_comp hX_pos (r n)).pow_const n).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ (1 : ℝ) := by
    intro n
    refine Eventually.of_forall fun x ↦ ?_
    have hmem := integrand_mem_Icc hX_comp hX_pos (r n) x
    have hpow_nn : 0 ≤ F n x := pow_nonneg hmem.1 n
    have hpow_le : F n x ≤ 1 := pow_le_one₀ hmem.1 hmem.2
    rw [Real.norm_of_nonneg hpow_nn]
    exact hpow_le
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x, F n x ∂μ) atTop
      (nhds (∫ _x : E, Real.exp (-t ^ d / volume.real X) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas (integrable_const 1)
      hF_bound hF_lim
  have hconst_int : ∫ _x : E, Real.exp (-t ^ d / volume.real X) ∂μ =
      Real.exp (-t ^ d / volume.real X) := by
    simp [integral_const]
  rw [hconst_int] at hint_lim
  have hsub_lim : Tendsto (fun n : ℕ ↦ 1 - ∫ x, F n x ∂μ) atTop
      (nhds (1 - Real.exp (-t ^ d / volume.real X))) :=
    tendsto_const_nhds.sub hint_lim
  refine hsub_lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scaledRandomCoveringCdf_eq_one_sub_integral hn hX_comp hX_pos t).symm

/-- Specialization of the random covering asymptotic limit to unit-volume compact convex sets: when
$\mathrm{vol}(X) = 1$, $F_{n,d}(t) \to 1 - \exp(-t^d)$ as $n \to \infty$ for all $t \ge 0$. -/
theorem tendsto_scaledRandomCoveringCdf_of_volume_eq_one {d : ℕ} [NeZero d]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hX_vol : volume.real X = 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ scaledRandomCoveringCdf d n X t) atTop
      (nhds (1 - Real.exp (-t ^ d))) := by
  have hX_pos : 0 < volume X := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    have h0 : volume.real X = 0 := by simp [Measure.real, hle]
    linarith
  simpa [hX_vol] using tendsto_scaledRandomCoveringCdf_atTop hX_comp hX_conv hX_pos ht

end Asymptotics

/-! ### Unit cube `[0, 1]^d` and Erratum #2 on `[-1, 1]` -/

section UnitCubeAndErratum

private lemma isCompact_euclideanBox (d : ℕ) (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc a b
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} =
      WithLp.toLp 2 '' S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, S, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [himg]
  exact hS_comp.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

private lemma convex_euclideanBox (d : ℕ) (a b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum i
  exact convex_Icc a b (hx i) (hy i) hc₁ hc₂ hsum

private lemma volume_euclideanBox (d : ℕ) (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) ^ d := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc a b}
  have hB_meas : MeasurableSet B := (isCompact_euclideanBox d a b).isClosed.measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hB_meas.nullMeasurableSet]
  have hpre : WithLp.toLp 2 ⁻¹' B = Set.univ.pi fun _ : Fin d ↦ Set.Icc a b := by
    ext y
    simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [hpre, MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_fin, Real.volume_Icc]

/-- The $d$-dimensional unit cube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1} := by
  rfl

/-- Coordinatewise membership characterization of `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc 0 1 := by
  rfl

/-- The unit cube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_euclideanBox d 0 1

/-- The unit cube $[0, 1]^d$ is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) :=
  convex_euclideanBox d 0 1

/-- The unit cube $[0, 1]^d$ has Lebesgue volume `1`. -/
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_def, volume_euclideanBox d 0 1]
  simp

/-- The unit cube $[0, 1]^d$ has positive Lebesgue volume. -/
theorem volume_pos_unitCube (d : ℕ) : 0 < volume (unitCube d) := by
  rw [volume_unitCube]
  exact zero_lt_one

/-- The unit cube $[0, 1]^d$ has real Lebesgue volume `1`. -/
theorem volume_real_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by
  rw [Measure.real, volume_unitCube, ENNReal.toReal_one]

/-- Random uniform covering asymptotic limit on $[0, 1]^d$: for $d \ge 1$ and $t \ge 0$,
$F_{n,d}(t) \to 1 - \exp(-t^d)$ as $n \to \infty$. -/
theorem tendsto_scaledRandomCoveringCdf_unitCube {d : ℕ} [NeZero d] {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ scaledRandomCoveringCdf d n (unitCube d) t) atTop
      (nhds (1 - Real.exp (-t ^ d))) :=
  tendsto_scaledRandomCoveringCdf_of_volume_eq_one (isCompact_unitCube d) (convex_unitCube d)
    (volume_real_unitCube d) ht

private lemma isCompact_symmInterval_one :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} :=
  isCompact_euclideanBox 1 (-1) 1

private lemma convex_symmInterval_one :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} :=
  convex_euclideanBox 1 (-1) 1

private lemma volume_symmInterval_one :
    volume {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} = ENNReal.ofReal 2 := by
  rw [volume_euclideanBox 1 (-1) 1]
  norm_num

private lemma volume_real_symmInterval_one :
    volume.real {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} = 2 := by
  rw [Measure.real, volume_symmInterval_one, ENNReal.toReal_ofReal (by norm_num)]

/-- Exact asymptotic limit of `scaledRandomCoveringCdf` on $[-1, 1] \subset \mathbb{R}^1$ at
$t = 1$: it converges to $1 - \exp(-1/2)$. -/
theorem tendsto_scaledRandomCoveringCdf_symmInterval_one_at_one :
    Tendsto
      (fun n : ℕ ↦ scaledRandomCoveringCdf 1 n
        {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} 1)
      atTop (nhds (1 - Real.exp (-(1 / 2 : ℝ)))) := by
  have hX_pos : 0 < volume {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} := by
    rw [volume_symmInterval_one]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h := tendsto_scaledRandomCoveringCdf_atTop isCompact_symmInterval_one
    convex_symmInterval_one hX_pos (t := 1) zero_le_one
  rw [volume_real_symmInterval_one] at h
  simpa [neg_div] using h

/-- Erratum #2 counterexample: on the compact convex set $[-1, 1] \subset \mathbb{R}^1$ of volume
$2 > 0$ at $t = 1$, `scaledRandomCoveringCdf` does not converge to $1 - \exp(-1^1)$. -/
theorem randomCovering_asymptotic_unitVolume_false_on_symmInterval :
    ¬ Tendsto
      (fun n : ℕ ↦ scaledRandomCoveringCdf 1 n
        {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1} 1)
      atTop (nhds (1 - Real.exp (-(1 : ℝ) ^ 1))) := by
  intro hfalse
  have heq : 1 - Real.exp (-(1 / 2 : ℝ)) = 1 - Real.exp (-(1 : ℝ) ^ 1) :=
    tendsto_nhds_unique tendsto_scaledRandomCoveringCdf_symmInterval_one_at_one hfalse
  have hexp : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(1 : ℝ) ^ 1) := by linarith
  have harg : -(1 / 2 : ℝ) = -(1 : ℝ) ^ 1 := Real.exp_injective hexp
  norm_num at harg

/-- Non-vacuity witness for Erratum #2: there exists a compact convex set $X$ of positive finite
volume in $\mathbb{R}^1$ and $t \ge 0$ for which $F_{n,1}(t)$ fails to converge to
$1 - \exp(-t^1)$. -/
theorem exists_counterexample_randomCovering_unitVolume_limit :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (t : ℝ),
      IsCompact X ∧ Convex ℝ X ∧ 0 < volume X ∧ 0 ≤ t ∧
      ¬ Tendsto (fun n : ℕ ↦ scaledRandomCoveringCdf 1 n X t) atTop
        (nhds (1 - Real.exp (-t ^ 1))) := by
  refine ⟨{x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1) 1}, 1,
    isCompact_symmInterval_one, convex_symmInterval_one, ?_, zero_le_one,
    randomCovering_asymptotic_unitVolume_false_on_symmInterval⟩
  rw [volume_symmInterval_one]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

end UnitCubeAndErratum

end Papers.arxiv_2211_02312

end
