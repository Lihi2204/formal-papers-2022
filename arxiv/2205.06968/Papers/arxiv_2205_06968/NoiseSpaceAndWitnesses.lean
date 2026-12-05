module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06968.ConvergenceAnalysis
public import Papers.arxiv_2205_06968.RegretAnalysis
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Lossy-Bandit Product Space and Intended-Domain Non-Vacuity Witnesses

Canonical `Measure.infinitePi` probability space constructor (`LossyCoordSpace`,
`LossyBanditSampleSpace`, `lossyBanditMeasure`, `canonicalLamSeq`, `canonicalISeq`,
`isLossyBanditNoise_canonical`) inhabiting `IsLossyBanditNoise` for any positive dimensions, loss
probabilities in `(0, 1]`, and feasible initial profile, together with an explicit 2-player,
2-dimensional asymmetric Fog-Computing Cournot concave game jointly satisfying all standing
assumptions of Theorems 1–4 and Corollary 1 of `arXiv:2205.06968v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_06968

open Filter MeasureTheory GameTheory Optimization
open ProbabilityTheory (HasLaw iIndepFun)
open TauCeti.Probability (uniformSphereMeasure uniformBallMeasure ae_mem_ball_uniformBallMeasure
  memLp_id_uniformBallMeasure integral_id_uniformBallMeasure)
open scoped Topology InnerProductSpace ENNReal Asymptotics

/-! ### 1. Canonical `Measure.infinitePi` Probability Space for `IsLossyBanditNoise` -/

section CanonicalProbabilitySpace

/-- Coordinate type family over `NoiseIndex N` for constructing a canonical lossy-bandit sample
space: `.inl () ↦ Unit` for the deterministic-initial-profile coordinate, `.inr (.inl (i, _)) ↦
UnitSphere d i` for perturbation directions, and `.inr (.inr (i, _)) ↦ Bool` for feedback receipt
indicators. -/
@[expose] def LossyCoordSpace {N : ℕ} (d : Fin N → ℕ) (idx : NoiseIndex N) : Type :=
  Sum.rec (fun _ ↦ Unit) (fun s ↦ Sum.rec (fun p ↦ UnitSphere d p.1) (fun _ ↦ Bool) s) idx

/-- Canonical measurable space instance on each factor of `LossyCoordSpace d`. -/
instance instMeasurableSpaceLossyCoordSpace {N : ℕ} (d : Fin N → ℕ) (idx : NoiseIndex N) :
    MeasurableSpace (LossyCoordSpace d idx) :=
  Sum.rec (motive := fun j ↦ MeasurableSpace (LossyCoordSpace d j))
    (fun _ ↦ (inferInstance : MeasurableSpace Unit))
    (fun s ↦ Sum.rec (motive := fun s ↦ MeasurableSpace (LossyCoordSpace d (.inr s)))
      (fun p ↦ (inferInstance : MeasurableSpace (UnitSphere d p.1)))
      (fun _ ↦ (inferInstance : MeasurableSpace Bool)) s) idx

/-- Canonical product sample space `∀ idx : NoiseIndex N, LossyCoordSpace d idx`. -/
abbrev LossyBanditSampleSpace {N : ℕ} (d : Fin N → ℕ) : Type :=
  ∀ idx : NoiseIndex N, LossyCoordSpace d idx

/-- Bernoulli(`q`) probability measure on `Bool` assigning mass `q` to `true` and `1 - q` to
`false`. -/
noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + (1 - ENNReal.ofReal q) • Measure.dirac false

theorem bernoulliBoolMeasure_def (q : ℝ) :
    bernoulliBoolMeasure q =
      ENNReal.ofReal q • Measure.dirac true + (1 - ENNReal.ofReal q) • Measure.dirac false := by
  rfl

private lemma isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := ⟨by
  rw [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hq1)]⟩

/-- Coordinate probability measure family on `LossyCoordSpace d`. -/
noncomputable def lossyBanditCoordMeasure {N : ℕ} (d : Fin N → ℕ) (p : Fin N → ℝ)
    (idx : NoiseIndex N) : Measure (LossyCoordSpace d idx) :=
  Sum.rec (motive := fun j ↦ Measure (LossyCoordSpace d j))
    (fun _ ↦ Measure.dirac ())
    (fun s ↦ Sum.rec (motive := fun s ↦
        @Measure (LossyCoordSpace d (.inr s)) (instMeasurableSpaceLossyCoordSpace d (.inr s)))
      (fun q ↦ uniformSphereMeasure (ActionSpace d q.1))
      (fun q ↦ bernoulliBoolMeasure (p q.1)) s) idx

theorem lossyBanditCoordMeasure_def {N : ℕ} (d : Fin N → ℕ) (p : Fin N → ℝ) :
    lossyBanditCoordMeasure d p =
      Sum.rec (motive := fun j ↦ Measure (LossyCoordSpace d j))
        (fun _ ↦ Measure.dirac ())
        (fun s ↦ Sum.rec (motive := fun s ↦
            @Measure (LossyCoordSpace d (.inr s)) (instMeasurableSpaceLossyCoordSpace d (.inr s)))
          (fun q ↦ uniformSphereMeasure (ActionSpace d q.1))
          (fun q ↦ bernoulliBoolMeasure (p q.1)) s) := by
  rfl

private lemma isProbabilityMeasure_lossyBanditCoordMeasure {N : ℕ} {d : Fin N → ℕ}
    {p : Fin N → ℝ} (hd : ∀ i, 0 < d i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (idx : NoiseIndex N) : IsProbabilityMeasure (lossyBanditCoordMeasure d p idx) := by
  rcases idx with ⟨⟩ | (⟨i, n⟩ | ⟨i, n⟩)
  · change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  · change IsProbabilityMeasure (uniformSphereMeasure (ActionSpace d i))
    let : Nonempty (Fin (d i)) := ⟨⟨0, hd i⟩⟩
    infer_instance
  · exact isProbabilityMeasure_bernoulliBoolMeasure (hp0 i) (hp1 i)

/-- Canonical product probability measure `Measure.infinitePi (lossyBanditCoordMeasure d p)` on
`LossyBanditSampleSpace d`. -/
noncomputable def lossyBanditMeasure {N : ℕ} (d : Fin N → ℕ) (p : Fin N → ℝ) :
    Measure (LossyBanditSampleSpace d) :=
  Measure.infinitePi (lossyBanditCoordMeasure d p)

theorem lossyBanditMeasure_def {N : ℕ} (d : Fin N → ℕ) (p : Fin N → ℝ) :
    lossyBanditMeasure d p = Measure.infinitePi (lossyBanditCoordMeasure d p) := by rfl

/-- `lossyBanditMeasure d p` is a probability measure whenever `0 < d i` and `0 ≤ p i ≤ 1`. -/
theorem isProbabilityMeasure_lossyBanditMeasure {N : ℕ} {d : Fin N → ℕ} {p : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbabilityMeasure (lossyBanditMeasure d p) := by
  let : ∀ idx, IsProbabilityMeasure (lossyBanditCoordMeasure d p idx) :=
    isProbabilityMeasure_lossyBanditCoordMeasure hd hp0 hp1
  rw [lossyBanditMeasure_def]; infer_instance

/-- Canonical stage-`k` unit-sphere perturbation sequence extracted from
`LossyBanditSampleSpace`. -/
def canonicalLamSeq {N : ℕ} {d : Fin N → ℕ} (i : Fin N) (k : ℕ)
    (ω : LossyBanditSampleSpace d) : UnitSphere d i :=
  ω (Sum.inr (Sum.inl (i, k - 1)))

theorem canonicalLamSeq_def {N : ℕ} {d : Fin N → ℕ} :
    canonicalLamSeq (d := d) = fun i k ω ↦ ω (Sum.inr (Sum.inl (i, k - 1))) := by rfl

@[simp, grind =] theorem canonicalLamSeq_apply {N : ℕ} {d : Fin N → ℕ} (i : Fin N) (k : ℕ)
    (ω : LossyBanditSampleSpace d) :
    canonicalLamSeq i k ω = ω (Sum.inr (Sum.inl (i, k - 1))) := by rfl

/-- Canonical stage-`k` Bernoulli feedback receipt indicator extracted from
`LossyBanditSampleSpace`. -/
def canonicalISeq {N : ℕ} {d : Fin N → ℕ} (i : Fin N) (k : ℕ)
    (ω : LossyBanditSampleSpace d) : ℝ :=
  cond (α := ℝ) (ω (Sum.inr (Sum.inr (i, k - 1)))) 1 0

theorem canonicalISeq_def {N : ℕ} {d : Fin N → ℕ} :
    canonicalISeq (d := d) =
      fun i k ω ↦ cond (α := ℝ) (ω (Sum.inr (Sum.inr (i, k - 1)))) 1 0 := by rfl

@[simp, grind =] theorem canonicalISeq_apply {N : ℕ} {d : Fin N → ℕ} (i : Fin N) (k : ℕ)
    (ω : LossyBanditSampleSpace d) :
    canonicalISeq i k ω = cond (α := ℝ) (ω (Sum.inr (Sum.inr (i, k - 1)))) 1 0 := by rfl

/-- The canonical product construction inhabits `IsLossyBanditNoise` for every game action set
family `A` with positive dimensions, loss probabilities `p i ∈ (0, 1]`, and feasible initial
profile `a₀ ∈ piLpStrategySet A`. -/
theorem isLossyBanditNoise_canonical {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d} {p : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) {a₀ : ProfileSpace d}
    (ha₀ : a₀ ∈ piLpStrategySet A) :
    IsLossyBanditNoise (lossyBanditMeasure d p) A p (fun _ ↦ a₀) canonicalLamSeq
      canonicalISeq := by
  let : ∀ idx, IsProbabilityMeasure (lossyBanditCoordMeasure d p idx) :=
    isProbabilityMeasure_lossyBanditCoordMeasure hd (fun i ↦ (hp0 i).le) hp1
  let : IsProbabilityMeasure (lossyBanditMeasure d p) :=
    isProbabilityMeasure_lossyBanditMeasure hd (fun i ↦ (hp0 i).le) hp1
  have hmap_lam (i : Fin N) (k : ℕ) :
      (lossyBanditMeasure d p).map (canonicalLamSeq i k) =
        uniformSphereMeasure (ActionSpace d i) := by
    change (Measure.infinitePi (lossyBanditCoordMeasure d p)).map
      (fun ω : LossyBanditSampleSpace d ↦ ω (Sum.inr (Sum.inl (i, k - 1)))) = _
    rw [Measure.infinitePi_map_eval]; rfl
  have hint_I (i : Fin N) :
      ∫ b : Bool, cond (α := ℝ) b 1 0 ∂bernoulliBoolMeasure (p i) = p i := by
    rw [bernoulliBoolMeasure_def, integral_add_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    · simp [ENNReal.toReal_ofReal (hp0 i).le]
    · exact (integrable_dirac (by norm_num)).smul_measure
        (by simp [ENNReal.ofReal_ne_top])
    · exact (integrable_dirac (by norm_num)).smul_measure (ENNReal.sub_ne_top (by norm_num))
  have h01 : ∀ b : Bool, cond (α := ℝ) b 1 0 = 0 ∨ cond (α := ℝ) b 1 0 = 1 := by
    rintro (_ | _) <;> simp
  refine ⟨hp0, measurable_const, fun _ ↦ ha₀,
    fun i k _ ↦ measurable_pi_apply (Sum.inr (Sum.inl (i, k - 1))),
    fun i k _ ↦ ⟨(measurable_pi_apply _).aemeasurable, hmap_lam i k⟩,
    fun i k _ ↦ by
      rw [canonicalISeq_def]
      exact (measurable_from_top : Measurable (fun b : Bool ↦ cond (α := ℝ) b 1 0)).comp
        (measurable_pi_apply (Sum.inr (Sum.inr (i, k - 1)))),
    fun i k _ ω ↦ h01 (ω (Sum.inr (Sum.inr (i, k - 1)))),
    fun i k _ ↦ ?_, ?_⟩
  · let evalB : LossyBanditSampleSpace d → Bool := fun ω ↦ ω (Sum.inr (Sum.inr (i, k - 1)))
    have hevalB : Measurable evalB := measurable_pi_apply (Sum.inr (Sum.inr (i, k - 1)))
    have hmap : (lossyBanditMeasure d p).map evalB = bernoulliBoolMeasure (p i) := by
      change (Measure.infinitePi (lossyBanditCoordMeasure d p)).map
        (fun ω : LossyBanditSampleSpace d ↦ ω (Sum.inr (Sum.inr (i, k - 1)))) = _
      rw [Measure.infinitePi_map_eval]; rfl
    have hswap : ∫ ω, canonicalISeq i k ω ∂lossyBanditMeasure d p =
        ∫ b : Bool, cond (α := ℝ) b 1 0 ∂bernoulliBoolMeasure (p i) := by
      rw [← hmap, integral_map hevalB.aemeasurable (measurable_from_top :
        Measurable (fun b : Bool ↦ cond (α := ℝ) b 1 0)).aestronglyMeasurable]
      rfl
    exact hswap.trans (hint_I i)
  · let φ1 : Unit → LossyCoordSpace d (.inl ()) → NoiseValue d (.inl ()) := fun _ _ ↦ a₀
    let φ2 : (q : Fin N × ℕ) → LossyCoordSpace d (.inr (.inl q)) →
        NoiseValue d (.inr (.inl q)) := fun _ u ↦ u
    let φ3 : (q : Fin N × ℕ) → LossyCoordSpace d (.inr (.inr q)) →
        NoiseValue d (.inr (.inr q)) := fun _ (b : Bool) ↦ (cond (α := ℝ) b 1 0 : ℝ)
    let φ : ∀ idx : NoiseIndex N, LossyCoordSpace d idx → NoiseValue d idx :=
      Sum.rec (motive := fun idx ↦ LossyCoordSpace d idx → NoiseValue d idx)
        (fun () ↦ φ1 ()) (fun s ↦ Sum.rec (motive := fun s ↦
          LossyCoordSpace d (.inr s) → NoiseValue d (.inr s)) φ2 φ3 s)
    have hφ : ∀ idx, Measurable (φ idx) := by
      rintro (⟨⟩ | (⟨i, n⟩ | ⟨i, n⟩))
      · exact measurable_const
      · exact measurable_id
      · exact measurable_from_top
    have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (lossyBanditCoordMeasure d p)).comp φ hφ
    refine hind.congr ?_
    rintro (⟨⟩ | (⟨i, n⟩ | ⟨i, n⟩)) <;> refine .of_forall fun _ ↦ by rfl

end CanonicalProbabilitySpace

/-! ### 2. Quadratic Concavity and Gradient Calculus Helpers -/

section QuadraticHelpers

private lemma concaveOn_const_add_inner_sub_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (C : ℝ) (v : E) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ S (fun y : E ↦ C + ⟪v, y⟫_ℝ - c * ‖y‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hnorm_id :
      a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - ‖a • x + (1 - a) • y‖ ^ 2 =
        a * (1 - a) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    ring
  have hlin_id : ⟪v, a • x + (1 - a) • y⟫_ℝ = a * ⟪v, x⟫_ℝ + (1 - a) * ⟪v, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hdiff :
      (C + ⟪v, a • x + (1 - a) • y⟫_ℝ - c * ‖a • x + (1 - a) • y‖ ^ 2) -
        (a • (C + ⟪v, x⟫_ℝ - c * ‖x‖ ^ 2) + (1 - a) • (C + ⟪v, y⟫_ℝ - c * ‖y‖ ^ 2)) =
        c * (a * (1 - a) * ‖x - y‖ ^ 2) := by
    dsimp only [smul_eq_mul]; rw [hlin_id]
    have hns : ‖a • x + (1 - a) • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2 := by linarith
    rw [hns]; ring
  have hnn : 0 ≤ c * (a * (1 - a) * ‖x - y‖ ^ 2) := by positivity
  linarith

private lemma hasGradientAt_const_add_inner_sub_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C c : ℝ) (v y : E) :
    HasGradientAt (fun z : E ↦ C + ⟪v, z⟫_ℝ - c * ‖z‖ ^ 2) (v - (2 * c) • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : E ↦ C + ⟪v, z⟫_ℝ) (innerSL ℝ v) y :=
    ((innerSL ℝ v).hasFDerivAt).const_add C
  have h2 : HasFDerivAt (fun z : E ↦ c * ‖z‖ ^ 2) (c • (2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c
  convert h1.sub h2 using 1
  ext w
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
    real_inner_smul_left]
  ring

private lemma summable_const_mul_succ_rpow (c s : ℝ) (hs : s < -1) :
    Summable (fun n : ℕ ↦ c * ((n + 1 : ℕ) : ℝ) ^ s) :=
  ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ s) 1).mpr
    (Real.summable_nat_rpow.mpr hs)).mul_left c

end QuadraticHelpers

/-! ### 3. Two-Player Two-Dimensional Fog-Computing Cournot Non-Vacuity Witness -/

section FogCournotWitness

/-- Action dimensions `(2, 2)` for the two-player Fog-Computing Cournot game witness. -/
abbrev fogDim : Fin 2 → ℕ := fun _ ↦ 2

/-- Compact convex action sets `A_0 = closedBall 0 2`, `A_1 = closedBall 0 3` in `ℝ^2`. -/
noncomputable def fogActionSets : ActionSets fogDim :=
  fun i ↦ if i = 0 then Metric.closedBall 0 2 else Metric.closedBall 0 3

/-- Safety-ball centers `(0, 0)` for the Fog-Computing Cournot witness. -/
noncomputable def fogCenter : ∀ i, ActionSpace fogDim i := fun _ ↦ 0

/-- Asymmetric safety-ball radii `(1, 2)` for the Fog-Computing Cournot witness. -/
noncomputable def fogRadius : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2

/-- Pseudogradient Lipschitz constants `(4, 4)` for the Fog-Computing Cournot witness. -/
noncomputable def fogLipschitz : Fin 2 → ℝ := fun _ ↦ 4

/-- Asymmetric lossy bandit feedback probabilities `(1 / 2, 2 / 3)` strictly inside `(0, 1)`. -/
noncomputable def fogProb : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else (2 / 3 : ℝ)

/-- Unit demand vector `(1, 1) ∈ ℝ^2` across the two app user markets. -/
noncomputable def fogDemandVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Opponent index in the two-player Fog-Computing Cournot witness. -/
def fogOpponent (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- Fog-Computing Cournot concave utility
`u_i(a_i, a_{-i}) = ⟪1, a_i⟫ - (3 / 2) ‖a_i‖^2 - ⟪a_{-i}, a_i⟫`. -/
noncomputable def fogUtility : UtilityFn fogDim :=
  fun i x ↦ ⟪fogDemandVec, x i⟫_ℝ - (3 / 2 : ℝ) * ‖x i‖ ^ 2 - ⟪x (fogOpponent i), x i⟫_ℝ

/-- Non-equilibrium feasible initial action profile `((1, 1), (0, 0))` in `piLpStrategySet
fogActionSets`. -/
noncomputable def fogInitProfile : ProfileSpace fogDim :=
  WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (1 : ℝ) else 0))

theorem fogDim_def : fogDim = fun _ ↦ 2 := by rfl
theorem fogDim_apply (i : Fin 2) : fogDim i = 2 := by rfl

theorem fogCenter_def : fogCenter = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem fogCenter_apply (i : Fin 2) : fogCenter i = 0 := by rfl

theorem fogRadius_def : fogRadius = fun i ↦ if i = 0 then 1 else 2 := by rfl
@[simp, grind =] theorem fogRadius_apply (i : Fin 2) :
    fogRadius i = if i = 0 then 1 else 2 := by rfl

theorem fogProb_def : fogProb = fun i ↦ if i = 0 then (1 / 2 : ℝ) else (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem fogProb_apply (i : Fin 2) :
    fogProb i = if i = 0 then (1 / 2 : ℝ) else (2 / 3 : ℝ) := by rfl

theorem fogOpponent_def : fogOpponent = fun i ↦ if i = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem fogOpponent_apply (i : Fin 2) :
    fogOpponent i = if i = 0 then 1 else 0 := by rfl
private lemma fogOpponent_zero : fogOpponent 0 = 1 := rfl
private lemma fogOpponent_one : fogOpponent 1 = 0 := rfl

theorem fogUtility_def :
    fogUtility = fun i x ↦
      ⟪fogDemandVec, x i⟫_ℝ - (3 / 2 : ℝ) * ‖x i‖ ^ 2 - ⟪x (fogOpponent i), x i⟫_ℝ := by rfl

@[simp, grind =] theorem fogUtility_apply (i : Fin 2) (x : ∀ j, ActionSpace fogDim j) :
    fogUtility i x =
      ⟪fogDemandVec, x i⟫_ℝ - (3 / 2 : ℝ) * ‖x i‖ ^ 2 - ⟪x (fogOpponent i), x i⟫_ℝ := by rfl

private lemma fogOpponent_ne (i : Fin 2) : fogOpponent i ≠ i := by fin_cases i <;> decide

private lemma fogUtility_update_eq (i : Fin 2) (x : ∀ j, ActionSpace fogDim j)
    (y : ActionSpace fogDim i) :
    fogUtility i (Function.update x i y) =
      0 + ⟪fogDemandVec - x (fogOpponent i), y⟫_ℝ - (3 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [fogUtility_apply, Function.update_self, Function.update_of_ne (fogOpponent_ne i),
    inner_sub_left, zero_add]
  ring

/-- `fogInitProfile` belongs to `piLpStrategySet fogActionSets`. -/
theorem fogInitProfile_mem : fogInitProfile ∈ piLpStrategySet fogActionSets := by
  rw [mem_piLpStrategySet_iff]; intro i
  have ha0 : fogActionSets 0 = Metric.closedBall 0 2 := rfl
  have ha1 : fogActionSets 1 = Metric.closedBall 0 3 := rfl
  have hp0 : fogInitProfile 0 = WithLp.toLp 2 (fun _ ↦ 1) := by ext j; simp [fogInitProfile]
  have hp1 : fogInitProfile 1 = 0 := by ext j; simp [fogInitProfile]
  fin_cases i
  · dsimp only [Fin.isValue]
    change fogInitProfile 0 ∈ fogActionSets 0
    rw [ha0, hp0, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two]
  · dsimp only [Fin.isValue]
    change fogInitProfile 1 ∈ fogActionSets 1
    rw [ha1, hp1, Metric.mem_closedBall, dist_zero_right, norm_zero]; norm_num

/-- Exact partial gradient formula for the Fog-Computing Cournot game witness. -/
theorem partialGrad_fogUtility (i : Fin 2) (a : ProfileSpace fogDim) :
    partialGrad fogUtility i a = fogDemandVec - (3 : ℝ) • a i - a (fogOpponent i) := by
  rw [partialGrad_apply]
  have hfun : (fun y ↦ fogUtility i (Function.update (WithLp.ofLp a) i y)) =
      fun y ↦ 0 + ⟪fogDemandVec - a (fogOpponent i), y⟫_ℝ - (3 / 2 : ℝ) * ‖y‖ ^ 2 :=
    funext fun y ↦ fogUtility_update_eq i (WithLp.ofLp a) y
  rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (3 / 2 : ℝ)
    (fogDemandVec - a (fogOpponent i)) (a i)).gradient]
  rw [show (2 * (3 / 2 : ℝ)) = 3 by norm_num]
  abel

/-- The Fog-Computing Cournot game satisfies every standing regularity hypothesis of
`IsConcaveLipschitzGame`. -/
theorem isConcaveLipschitzGame_fogGame :
    IsConcaveLipschitzGame fogActionSets fogCenter fogRadius fogLipschitz fogUtility := by
  refine ⟨fun _ ↦ by dsimp [fogDim]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num [fogRadius],
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ ↦ ?_,
    fun _ ↦ by norm_num [fogLipschitz], ?_⟩
  · fin_cases i <;> simp only [fogActionSets, fogCenter, fogRadius] <;>
      exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  · fin_cases i <;> simp only [fogActionSets] <;> exact isCompact_closedBall 0 _
  · fin_cases i <;> simp only [fogActionSets] <;> exact convex_closedBall 0 _
  · refine Continuous.continuousOn ?_
    simp only [fogUtility_def]
    exact ((continuous_const.inner (continuous_apply i)).sub (continuous_const.mul
      ((continuous_apply i).norm.pow 2))).sub ((continuous_apply (fogOpponent i)).inner
        (continuous_apply i))
  · have hconv : Convex ℝ (fogActionSets i) := by
      fin_cases i <;> simp only [fogActionSets] <;> exact convex_closedBall 0 _
    rw [show (fun y ↦ fogUtility i (Function.update x i y)) =
      fun y ↦ 0 + ⟪fogDemandVec - x (fogOpponent i), y⟫_ℝ - (3 / 2 : ℝ) * ‖y‖ ^ 2 from
      funext (fogUtility_update_eq i x)]
    exact concaveOn_const_add_inner_sub_mul_norm_sq hconv 0 _ (by norm_num)
  · rw [show (fun y ↦ fogUtility i (Function.update x i y)) =
      fun y ↦ 0 + ⟪fogDemandVec - x (fogOpponent i), y⟫_ℝ - (3 / 2 : ℝ) * ‖y‖ ^ 2 from
      funext (fogUtility_update_eq i x)]
    exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (3 / 2 : ℝ) _ _).differentiableAt
  · intro i a a' _ _
    rw [partialGrad_fogUtility, partialGrad_fogUtility, fogLipschitz]
    have hrew : (fogDemandVec - (3 : ℝ) • a i - a (fogOpponent i)) -
        (fogDemandVec - (3 : ℝ) • a' i - a' (fogOpponent i)) =
        (3 : ℝ) • (a' i - a i) + (a' (fogOpponent i) - a (fogOpponent i)) := by
      rw [smul_sub]; abel
    rw [hrew]
    have htri := norm_add_le ((3 : ℝ) • (a' i - a i)) (a' (fogOpponent i) - a (fogOpponent i))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    have h1 : ‖a' i - a i‖ ≤ ‖a - a'‖ := by
      rw [norm_sub_rev (a' i) (a i)]; exact PiLp.norm_apply_le (a - a') i
    have h2 : ‖a' (fogOpponent i) - a (fogOpponent i)‖ ≤ ‖a - a'‖ := by
      rw [norm_sub_rev (a' (fogOpponent i)) (a (fogOpponent i))]
      exact PiLp.norm_apply_le (a - a') (fogOpponent i)
    linarith

/-- The Fog-Computing Cournot game is `2`-strongly monotone (`IsStronglyMonotoneGame`). -/
theorem isStronglyMonotoneGame_fogGame : IsStronglyMonotoneGame fogActionSets 2 fogUtility := by
  rw [isStronglyMonotoneGame_iff_inner_le]
  intro a _ a' _
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, pseudoGrad_apply]
  rw [partialGrad_fogUtility, partialGrad_fogUtility, partialGrad_fogUtility,
    partialGrad_fogUtility, fogOpponent_zero, fogOpponent_one]
  set dx0 := a 0 - a' 0
  set dx1 := a 1 - a' 1
  have h1 : (fogDemandVec - (3 : ℝ) • a 0 - a 1) - (fogDemandVec - (3 : ℝ) • a' 0 - a' 1) =
      (-3 : ℝ) • dx0 - dx1 := by dsimp only [dx0, dx1]; module
  have h2 : (fogDemandVec - (3 : ℝ) • a 1 - a 0) - (fogDemandVec - (3 : ℝ) • a' 1 - a' 0) =
      (-3 : ℝ) • dx1 - dx0 := by dsimp only [dx0, dx1]; module
  change ⟪(fogDemandVec - (3 : ℝ) • a 0 - a 1) - (fogDemandVec - (3 : ℝ) • a' 0 - a' 1),
      dx0⟫_ℝ +
    ⟪(fogDemandVec - (3 : ℝ) • a 1 - a 0) - (fogDemandVec - (3 : ℝ) • a' 1 - a' 0),
      dx1⟫_ℝ ≤ -2 * (‖dx0‖ ^ 2 + ‖dx1‖ ^ 2)
  simp only [h1, h2, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm dx1 dx0]
  have hsq : 0 ≤ ‖dx0 + dx1‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, real_inner_comm dx1 dx0] at hsq
  linarith

/-- The Fog-Computing Cournot game is strictly monotone (`IsStrictlyMonotoneGame`). -/
theorem isStrictlyMonotoneGame_fogGame : IsStrictlyMonotoneGame fogActionSets fogUtility :=
  isStronglyMonotoneGame_fogGame.isStrictlyMonotoneGame zero_lt_two

/-- The canonical `Measure.infinitePi` noise model inhabits `IsLossyBanditNoise` on the
Fog-Computing Cournot game. -/
theorem isLossyBanditNoise_fogGame :
    IsLossyBanditNoise (lossyBanditMeasure fogDim fogProb) fogActionSets fogProb
      (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq :=
  isLossyBanditNoise_canonical (fun _ ↦ by dsimp [fogDim]; norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [fogProb])
    (fun i ↦ by fin_cases i <;> norm_num [fogProb]) fogInitProfile_mem

/-- The schedule `γ_k = 1 / k`, `δ_k = (1 / 2) k ^ (-1 / 3)` satisfies `IsConvergentStepSchedule`
for the asymmetric Fog-Computing radii `fogRadius`. -/
theorem isConvergentStepSchedule_fogGame :
    IsConvergentStepSchedule fogRadius (fun k : ℕ ↦ (1 : ℝ) / k)
      (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
  refine ⟨fun hk ↦ by positivity, fun hk ↦ by positivity, ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    have : 1 ≤ x := hx
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (Nat.cast_le.mpr hxy) (by norm_num)) (by norm_num)
  · fin_cases i <;> simp [fogRadius] <;> norm_num
  · simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
  · intro hsum
    have h0 : Summable (fun k : ℕ ↦ (1 : ℝ) / k) := (summable_nat_add_iff 1).mp <| by
      simpa only [Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_one_div_natCast h0
  · refine (summable_const_mul_succ_rpow (1 / 2 : ℝ) (-(4 / 3 : ℝ)) (by norm_num)).congr
      fun n ↦ ?_
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [one_div ((n + 1 : ℕ) : ℝ), ← Real.rpow_neg_one ((n + 1 : ℕ) : ℝ), mul_left_comm,
      ← Real.rpow_add hn]
    congr 2; norm_num
  · refine (summable_const_mul_succ_rpow (4 : ℝ) (-(4 / 3 : ℝ)) (by norm_num)).congr
      fun n ↦ ?_
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hn.le]; norm_num
    have h2 : ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 =
        (1 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hn.le]; norm_num
    rw [h1, h2, eq_div_iff (by positivity)]
    have hadd : ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hn]; congr 1; norm_num
    calc (4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) *
          ((1 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))
        = (4 * (1 / 4 : ℝ)) *
          (((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
      _ = ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by rw [hadd]; norm_num

/-- Joint intended-domain non-vacuity witness firing Theorem 1 and Corollary 1 (`b = 3/4`,
`c = 1/4`, `δ₁ = 1/2`) on the 2-player 2D Fog-Computing Cournot game. -/
theorem fogGame_witness_theorem1_and_corollary1 :
    let γ_seq : Fin 2 → ℕ → LossyBanditSampleSpace fogDim → ℝ :=
      fun i k _ ↦ 1 / ((k : ℝ) ^ (3 / 4 : ℝ) * fogProb i)
    let δ_seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ))
    let ℙ := lossyBanditMeasure fogDim fogProb
    let traj := ogdLbTrajectory fogActionSets fogCenter fogRadius fogUtility γ_seq δ_seq
      (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq
    (∀ i, pseudoRegret fogActionSets fogUtility ℙ traj i 1 ≤
        (actionDiam fogActionSets i) ^ 2 / 2 * (1 : ℝ) ^ (3 / 4 : ℝ) +
          actionDiam fogActionSets i * fogLipschitz i * pivotLipFactor fogActionSets fogRadius *
            (1 / 2 : ℝ) / (1 - 1 / 4 : ℝ) * (1 : ℝ) ^ (1 - 1 / 4 : ℝ) +
          (utilityBound fogActionSets fogUtility i) ^ 2 /
            (2 * (fogProb i) ^ 2 * (1 / 2 : ℝ) ^ 2 * (1 - 3 / 4 + 2 * (1 / 4) : ℝ)) *
            (1 : ℝ) ^ (1 - 3 / 4 + 2 * (1 / 4) : ℝ) +
          actionDiam fogActionSets i * fogLipschitz i * pivotLipFactor fogActionSets fogRadius *
            (1 / 2 : ℝ) +
          (utilityBound fogActionSets fogUtility i) ^ 2 /
            (2 * (fogProb i) ^ 2 * (1 / 2 : ℝ) ^ 2)) ∧
      (∀ i, (fun K : ℕ ↦ max 0 (∫ ω, cumRegret fogActionSets fogUtility
          (fun k ↦ traj k ω) i K ∂ℙ)) =O[atTop] (fun K : ℕ ↦ (K : ℝ) ^ (3 / 4 : ℝ))) := by
  intro γ_seq δ_seq ℙ traj
  have hδ1 : ∀ j : Fin 2, (1 / 2 : ℝ) < fogRadius j := fun j ↦ by
    fin_cases j <;> simp [fogRadius] <;> norm_num
  refine ⟨fun i ↦ ?_, fun i ↦ corollary1_expected_cumRegret_posPart_three_quarters
    (γ_seq := γ_seq) (δ_seq := δ_seq) isConcaveLipschitzGame_fogGame
    isLossyBanditNoise_fogGame (by norm_num) hδ1 (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) i⟩
  simpa only [Nat.cast_one] using
    corollary1_pseudoRegret_bound (γ_seq := γ_seq) (δ_seq := δ_seq) (b := 3 / 4) (c := 1 / 4)
      (δ₁ := 1 / 2) isConcaveLipschitzGame_fogGame isLossyBanditNoise_fogGame
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ1
      (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) i 1

/-- Joint intended-domain non-vacuity witness firing Theorems 2, 3 (`β = 2 ≠ 1/6`), and 4
(`q = 1`) on the 2-player 2D Fog-Computing Cournot game. -/
theorem fogGame_witness_theorem2_theorem3_theorem4 :
    let ℙ := lossyBanditMeasure fogDim fogProb
    let γ_known : Fin 2 → ℕ → LossyBanditSampleSpace fogDim → ℝ :=
      fun i k _ ↦ 1 / ((k : ℝ) * fogProb i)
    let δ_t23 : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))
    let γ_emp : Fin 2 → ℕ → LossyBanditSampleSpace fogDim → ℝ :=
      empiricalStepSize canonicalISeq 1
    let δ_t4 : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ))
    (∃! aStar : ProfileSpace fogDim, IsNashEquilibriumOn fogActionSets fogUtility aStar.ofLp ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbApplied fogActionSets fogCenter fogRadius fogUtility
        γ_known δ_t23 (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq k ω)
        atTop (𝓝 aStar)) ∧
      (fun k : ℕ ↦ ∫ ω, ‖ogdLbApplied fogActionSets fogCenter fogRadius fogUtility
        γ_known δ_t23 (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq k ω - aStar‖ ^ 2
        ∂ℙ) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * min (2 : ℝ) (1 / 6))) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbApplied fogActionSets fogCenter fogRadius fogUtility
        γ_emp δ_t4 (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq k ω)
        atTop (𝓝 aStar))) := by
  intro ℙ γ_known δ_t23 γ_emp δ_t4
  have hδ1 : ∀ i : Fin 2, (1 / 2 : ℝ) < fogRadius i := fun i ↦ by
    fin_cases i <;> simp [fogRadius] <;> norm_num
  have ht2 := theorem2_ae_tendsto_nashEquilibrium isConcaveLipschitzGame_fogGame
    isStrictlyMonotoneGame_fogGame isLossyBanditNoise_fogGame isConvergentStepSchedule_fogGame
    (γ_seq := γ_known) (fun i k _ _ ↦ by dsimp [γ_known]; ring)
  have ht3 := theorem3_mean_squared_rate_ne isConcaveLipschitzGame_fogGame
    isStronglyMonotoneGame_fogGame (by norm_num) (by norm_num) isLossyBanditNoise_fogGame
    (γ_seq := γ_known) (δ_seq := δ_t23) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (by norm_num) hδ1
  have ht4 : ∃! aStar : ProfileSpace fogDim,
      IsNashEquilibriumOn fogActionSets fogUtility aStar.ofLp ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbTrajectory fogActionSets fogCenter fogRadius fogUtility
        γ_emp δ_t4 (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq k ω)
        atTop (𝓝 aStar)) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbApplied fogActionSets fogCenter fogRadius fogUtility
        γ_emp δ_t4 (fun _ ↦ fogInitProfile) canonicalLamSeq canonicalISeq k ω)
        atTop (𝓝 aStar)) := by
    refine theorem4_unknown_prob_ae_tendsto_nashEquilibrium isConcaveLipschitzGame_fogGame
      isStrictlyMonotoneGame_fogGame isLossyBanditNoise_fogGame
      ⟨by norm_num, le_rfl⟩ (fun _ _ _ _ ↦ rfl) (fun k _ ↦ by dsimp [δ_t4]; positivity)
      (fun x hx y _ hxy ↦ by
        have : 1 ≤ x := hx
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (Nat.cast_le.mpr hxy) (by norm_num)) (by norm_num))
      (by simpa [δ_t4] using hδ1)
      (by
        dsimp only [δ_t4]
        simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop
          (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ))
      ?_ ?_
    · refine (summable_const_mul_succ_rpow (1 / 2 : ℝ) (-(5 / 4 : ℝ)) (by norm_num)).congr
        fun n ↦ ?_
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp only [δ_t4]
      rw [Real.rpow_neg_one, ← Real.rpow_neg_one ((n + 1 : ℕ) : ℝ), mul_left_comm,
        ← Real.rpow_add hn]
      congr 2; norm_num
    · refine (summable_const_mul_succ_rpow (4 : ℝ) (-(3 / 2 : ℝ)) (by norm_num)).congr
        fun n ↦ ?_
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp only [δ_t4]
      rw [show (-2 : ℝ) * 1 = -2 by norm_num,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le,
        show (-(1 / 4 : ℝ)) * -2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num, mul_left_comm, ← Real.rpow_add hn]
      congr 2; norm_num
  obtain ⟨aStar, _, huniq⟩ := existsUnique_nashEquilibrium_of_strictlyMonotone
    isConcaveLipschitzGame_fogGame isStrictlyMonotoneGame_fogGame
  obtain ⟨a2, ⟨h2ne, _, h2app⟩, _⟩ := ht2
  obtain ⟨a3, ⟨h3ne, h3rate⟩, _⟩ := ht3
  obtain ⟨a4, ⟨h4ne, _, h4app⟩, _⟩ := ht4
  have ha2 : a2 = aStar := huniq a2 h2ne
  have ha3 : a3 = aStar := huniq a3 h3ne
  have ha4 : a4 = aStar := huniq a4 h4ne
  rw [ha2] at h2app; rw [ha3] at h3rate; rw [ha4] at h4app
  exact ⟨aStar, ⟨ha2 ▸ h2ne, h2app, h3rate, h4app⟩, fun y hy ↦ huniq y hy.1⟩

/-- The chosen initial profile `fogInitProfile` is not a Nash equilibrium of the Fog-Computing
Cournot game, ensuring nontrivial learning dynamics from stage `1`. -/
theorem not_isNashEquilibrium_fogInitProfile :
    ¬ IsNashEquilibriumOn fogActionSets fogUtility fogInitProfile.ofLp := by
  intro hne
  have hvi := ((isNashEquilibriumOn_iff_variationalInequality
    isConcaveLipschitzGame_fogGame).mp hne).2 (0 : ProfileSpace fogDim) (by
    rw [mem_piLpStrategySet_iff]; intro i
    fin_cases i <;> simp [fogActionSets])
  rw [Fin.sum_univ_two] at hvi
  have hzero : fogInitProfile 1 = 0 := by ext j; simp [fogInitProfile]
  have hnorm : ‖fogInitProfile 0‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [fogInitProfile]
  have hinner : ⟪fogDemandVec, fogInitProfile 0⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [fogDemandVec, fogInitProfile]
  have h0 : ⟪partialGrad fogUtility 0 fogInitProfile, (0 : ProfileSpace fogDim) 0 -
      fogInitProfile 0⟫_ℝ = 4 := by
    rw [partialGrad_fogUtility, fogOpponent_zero]
    simp only [PiLp.zero_apply, zero_sub, inner_neg_right, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hzero, sub_zero,
      hinner, hnorm]
    norm_num
  have h1 : ⟪partialGrad fogUtility 1 fogInitProfile, (0 : ProfileSpace fogDim) 1 -
      fogInitProfile 1⟫_ℝ = 0 := by
    simp [hzero]
  linarith

end FogCournotWitness

end Papers.arxiv_2205_06968
