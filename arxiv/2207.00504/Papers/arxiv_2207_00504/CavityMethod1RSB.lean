module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2207_00504.CavityMethodRS
public import Papers.arxiv_2207_00504.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Temperature 1RSB Cavity Equations and Legendre Complexity

Formalizes the finite-temperature 1RSB cavity method (`arXiv:2207.00504v1`, Appendix B.1,
) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. **Legendre complexity (`(80)-(84)`)**: `legendreSup1RSB`, `complexity1RSB`, convexity, and
   inverse-Legendre differentiation.
2. **1RSB updates & Dirac RS lift (`(87)-(133)`, `(206)`)**: `z1RSBVar`, `oneRSBVarMap`,
   `z1RSBFactor`, `oneRSBFactorMap`, `z1RSBFactorPartition`, `z1RSBEdge`, `IsFinite1RSBFixedPoint`,
   `IsPop1RSBFixedPoint`, `potential1RSB`, `freeEnergy1RSB`, Dirac collapse, and
   `Φ^{1rsb}(1) = -β F^{rs}`.

See `Papers.arxiv_2207_00504.CavityMethod1RSBXOne` for `x = 1` simplifications (`(148)-(222)`)
and overlap ordering (`(200)-(204)`).

## Source correspondence & errata
* `sections/cavity_method_equations.tex:60-135`, `206`.
* Errata: `84` (`d/dm → d/dx`), `109` (missing `p_k`).
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset MeasureTheory ProbabilityTheory

private lemma measurable_rpow_const (x : ℝ) : Measurable (fun y : ℝ ↦ y ^ x) := by
  let f : ℝ → ℝ := fun y ↦ if 0 < y then Real.exp (Real.log y * x) else
    if y = 0 then (0 : ℝ) ^ x else Real.exp (Real.log y * x) * Real.cos (x * Real.pi)
  have hf : Measurable f :=
    Measurable.ite measurableSet_Ioi ((Real.measurable_log.mul_const x).exp)
      (Measurable.ite (measurableSet_singleton 0) measurable_const
        (((Real.measurable_log.mul_const x).exp).mul_const _))
  have heq : (fun y : ℝ ↦ y ^ x) = f := by
    ext y; dsimp [f]; rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [not_lt_of_gt hy, hy.ne, Real.rpow_def_of_neg hy]
    · simp
    · simp [hy, Real.rpow_def_of_pos hy]
  exact heq ▸ hf

private lemma measurable_integral_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {κ : α → Measure β} (hκ : Measurable κ) {f : β → ℝ} (hf : Measurable f) :
    Measurable fun a ↦ ∫ x, f x ∂(κ a) := by
  have hS : MeasurableSet {a | Integrable f (κ a)} := by
    simp_rw [Integrable, hf.aestronglyMeasurable, true_and]
    exact measurableSet_lt ((Measure.measurable_lintegral hf.eNorm).comp hκ) measurable_const
  have hfn : Measurable fun a ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(κ a)).toReal -
      (∫⁻ x, ENNReal.ofReal (-f x) ∂(κ a)).toReal :=
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp hκ).ennreal_toReal.sub
      ((Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp hf.neg)).comp hκ).ennreal_toReal
  have heq : (fun a ↦ ∫ x, f x ∂(κ a)) = Set.indicator {a | Integrable f (κ a)}
      (fun a ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(κ a)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(κ a)).toReal) := by
    ext a; by_cases ha : a ∈ {a | Integrable f (κ a)}
    · rw [Set.indicator_of_mem ha]; exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha
    · rw [Set.indicator_of_notMem ha]; exact integral_undef ha
  exact heq ▸ hfn.indicator hS

private lemma measurable_dite_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set α} (hS : MeasurableSet S) [DecidablePred (· ∈ S)] (f : ↥S → β) (hf : Measurable f)
    (b₀ : β) : Measurable fun a ↦ if ha : a ∈ S then f ⟨a, ha⟩ else b₀ := by
  classical
  intro U hU
  have hpre : (fun a ↦ if ha : a ∈ S then f ⟨a, ha⟩ else b₀) ⁻¹' U =
      ((↑) '' (f ⁻¹' U)) ∪ (if b₀ ∈ U then Sᶜ else ∅) := by
    ext a; by_cases ha : a ∈ S
    · simp only [Set.mem_preimage, ha, ↓reduceDIte, Set.mem_union, Set.mem_image]
      refine ⟨fun h ↦ Or.inl ⟨⟨a, ha⟩, h, rfl⟩, ?_⟩
      rintro (⟨x, hx, hxa⟩ | h)
      · exact hxa ▸ hx
      · split_ifs at h with hb; exacts [absurd ha h, by simp at h]
    · simp only [Set.mem_preimage, ha, ↓reduceDIte, Set.mem_union, Set.mem_image]
      split_ifs with hb
      · simp [ha, hb]
      · simp only [hb, Set.mem_empty_iff_false, or_false]
        exact ⟨False.elim, fun ⟨x, _, hxa⟩ ↦ ha (hxa ▸ x.2)⟩
  exact hpre ▸ MeasurableSet.union ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
    (hf hU)) (by split_ifs; exacts [hS.compl, MeasurableSet.empty])

private lemma measure_pi_dirac {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (x : ι → α) : (Measure.pi fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq (μ := fun i ↦ Measure.dirac (x i)) fun s hs ↦ ?_
  classical
  by_cases hx : x ∈ Set.pi Set.univ s
  · rw [Measure.dirac_apply_of_mem hx]
    simp [fun i ↦ Measure.dirac_apply_of_mem (hx i (Set.mem_univ i))]
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi, not_forall] at hx; obtain ⟨i₀, hi₀⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

private lemma ae_pi_isProbDist {ι : Type*} [Fintype ι] {μ : ι → Measure SpinMsg}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ m ∂(μ i), IsProbDist m) :
    ∀ᵐ mVec : ι → SpinMsg ∂(Measure.pi μ), ∀ i : ι, IsProbDist (mVec i) := by
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ i)

private lemma measurableSet_isProbDist : MeasurableSet {m : SpinMsg | IsProbDist m} := by
  have heq : {m : SpinMsg | IsProbDist m} =
      (⋂ x : ZMod 2, {m : SpinMsg | 0 ≤ m x}) ∩ {m : SpinMsg | ∑ x : ZMod 2, m x = 1} := by
    ext m; simp [isProbDist_iff]
  exact heq ▸ (MeasurableSet.iInter fun x ↦ measurableSet_le measurable_const
    (measurable_pi_apply x)).inter ((measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_fun_sum _ fun x _ ↦ measurable_pi_apply x))

/-! ### 1. Finite-`T` 1RSB Legendre Complexity `(80)-(84)` -/

section LegendreComplexity

/-- 1RSB potential as the Legendre transform `⨆ φ, Σ(φ) + x * φ` (`(80)`). -/
noncomputable def legendreSup1RSB (sigma : ℝ → ℝ) (x : ℝ) : ℝ := ⨆ phi : ℝ, sigma phi + x * phi
/-- Definitional unfolding of `legendreSup1RSB`. -/
theorem legendreSup1RSB_def (sigma : ℝ → ℝ) :
    legendreSup1RSB sigma = fun x ↦ ⨆ phi : ℝ, sigma phi + x * phi := by rfl
/-- Pointwise evaluation of `legendreSup1RSB`. -/
@[simp, grind =] theorem legendreSup1RSB_apply (sigma : ℝ → ℝ) (x : ℝ) :
    legendreSup1RSB sigma x = ⨆ phi : ℝ, sigma phi + x * phi := by rfl

/-- 1RSB complexity `Σ(x) = Φ^{1rsb}(x) - x * Φ'(x)` (`(84)`, correcting `d/dm → d/dx`). -/
def complexity1RSB (Phi Phi' x : ℝ) : ℝ := Phi - x * Phi'
/-- Definitional unfolding of `complexity1RSB`. -/
theorem complexity1RSB_def : complexity1RSB = fun Phi Phi' x : ℝ ↦ Phi - x * Phi' := by rfl
/-- Pointwise evaluation of `complexity1RSB`. -/
@[simp, grind =] theorem complexity1RSB_apply (Phi Phi' x : ℝ) :
    complexity1RSB Phi Phi' x = Phi - x * Phi' := by rfl

/-- Upper bound property `sigma phi + x * phi ≤ legendreSup1RSB sigma x`. -/
theorem le_legendreSup1RSB {sigma : ℝ → ℝ} {x : ℝ}
    (hbdd : BddAbove (Set.range fun phi : ℝ ↦ sigma phi + x * phi)) (phi : ℝ) :
    sigma phi + x * phi ≤ legendreSup1RSB sigma x := by
  rw [legendreSup1RSB_apply]; exact le_ciSup hbdd phi

/-- Convexity of `legendreSup1RSB sigma` on any convex set where the supremum is bounded above. -/
theorem convexOn_legendreSup1RSB {sigma : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hbdd : ∀ x ∈ s, BddAbove (Set.range fun phi : ℝ ↦ sigma phi + x * phi)) :
    ConvexOn ℝ s (legendreSup1RSB sigma) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [legendreSup1RSB_apply]; refine ciSup_le fun phi ↦ ?_
  have hid : sigma phi + (a • x + b • y) * phi =
      a * (sigma phi + x * phi) + b * (sigma phi + y * phi) := by
    simp only [smul_eq_mul]
    calc sigma phi + (a * x + b * y) * phi
        = (a + b) * sigma phi + (a * x + b * y) * phi := by rw [hab, one_mul]
      _ = a * (sigma phi + x * phi) + b * (sigma phi + y * phi) := by ring
  rw [hid]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_legendreSup1RSB (hbdd x hx) phi) ha)
    (mul_le_mul_of_nonneg_left (le_legendreSup1RSB (hbdd y hy) phi) hb)

/-- When `legendreSup1RSB sigma` attains its supremum at `phi₀` and is differentiable at `x` with
derivative `Phi'`, we have `Phi' = phi₀` and `complexity1RSB = sigma phi₀`. -/
theorem deriv_eq_of_legendreSup1RSB_attained {sigma : ℝ → ℝ} {x phi₀ Phi' : ℝ}
    (hbdd : ∀ z : ℝ, BddAbove (Set.range fun phi : ℝ ↦ sigma phi + z * phi))
    (hatt : legendreSup1RSB sigma x = sigma phi₀ + x * phi₀)
    (hderiv : HasDerivAt (legendreSup1RSB sigma) Phi' x) :
    Phi' = phi₀ ∧ complexity1RSB (legendreSup1RSB sigma x) Phi' x = sigma phi₀ := by
  let g : ℝ → ℝ := fun z ↦ legendreSup1RSB sigma z - (sigma phi₀ + z * phi₀)
  have hmin : IsLocalMin g x := Filter.Eventually.of_forall fun z ↦ by
    change g x ≤ g z; dsimp [g]
    have hx0 : legendreSup1RSB sigma x - (sigma phi₀ + x * phi₀) = 0 := sub_eq_zero.mpr hatt
    linarith [sub_nonneg.mpr (le_legendreSup1RSB (hbdd z) phi₀)]
  have hg_deriv : HasDerivAt g (Phi' - phi₀) x := by
    have hlin : HasDerivAt (fun z : ℝ ↦ sigma phi₀ + z * phi₀) (0 + 1 * phi₀) x :=
      (hasDerivAt_const x (sigma phi₀)).add ((hasDerivAt_id x).mul_const phi₀)
    simpa only [g, zero_add, one_mul] using hderiv.fun_sub hlin
  have hPhi' : Phi' = phi₀ := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hg_deriv)
  exact ⟨hPhi', by rw [complexity1RSB_apply, hatt, hPhi']; ring⟩

/-- Derivative of `x ↦ complexity1RSB (Phi x) (Phi' x) x` equals `-x * Phi''`. -/
theorem hasDerivAt_complexity1RSB {Phi Phi' : ℝ → ℝ} {x Phi'' : ℝ}
    (h1 : HasDerivAt Phi (Phi' x) x) (h2 : HasDerivAt Phi' Phi'' x) :
    HasDerivAt (fun t ↦ complexity1RSB (Phi t) (Phi' t) t) (-x * Phi'') x := by
  simp_rw [complexity1RSB_apply]
  exact (h1.fun_sub ((hasDerivAt_id x).fun_mul h2)).congr_deriv (by simp)

/-- Sign equivalence `0 ≤ complexity1RSB Phi Phi' x ↔ x * Phi' ≤ Phi`. -/
theorem complexity1RSB_nonneg_iff (Phi Phi' x : ℝ) :
    0 ≤ complexity1RSB Phi Phi' x ↔ x * Phi' ≤ Phi := by rw [complexity1RSB_apply, sub_nonneg]

end LegendreComplexity

/-! ### 2. Single-Instance and Population 1RSB Equations `(87)-(133)` -/

section FiniteAndPop1RSB

/-- 1RSB variable-node partition integral `Z^{1rsb}_{i→a} = ∫ (z_{i→a})^x d(∏ Q_a)` (`(89)`,
`(118)`). -/
noncomputable def z1RSBVar (β s x : ℝ) {d : ℕ} (Q : Fin d → Measure SpinMsg) : ℝ :=
  ∫ mHat : Fin d → SpinMsg, (bpVarNorm β s mHat) ^ x ∂(Measure.pi Q)
/-- Definitional unfolding of `z1RSBVar`. -/
theorem z1RSBVar_def (β s x : ℝ) {d : ℕ} : (z1RSBVar β s x : (Fin d → Measure SpinMsg) → ℝ) =
    fun Q ↦ ∫ mHat : Fin d → SpinMsg, (bpVarNorm β s mHat) ^ x ∂(Measure.pi Q) := by rfl
/-- Pointwise evaluation of `z1RSBVar`. -/
@[simp, grind =] theorem z1RSBVar_apply (β s x : ℝ) {d : ℕ} (Q : Fin d → Measure SpinMsg) :
    z1RSBVar β s x Q = ∫ mHat : Fin d → SpinMsg, (bpVarNorm β s mHat) ^ x ∂(Measure.pi Q) := by rfl

/-- 1RSB variable-to-factor distribution update `F(Q₁, ..., Q_d; s)` (`(89)-(90)`). -/
noncomputable def oneRSBVarMap (β s x : ℝ) {d : ℕ} (Q : Fin d → Measure SpinMsg) :
    Measure SpinMsg :=
  Measure.map (bpVarOp β s) ((Measure.pi Q).withDensity fun mHat ↦
    ENNReal.ofReal ((bpVarNorm β s mHat) ^ x / z1RSBVar β s x Q))
/-- Definitional unfolding of `oneRSBVarMap`. -/
theorem oneRSBVarMap_def (β s x : ℝ) {d : ℕ} :
    (oneRSBVarMap β s x : (Fin d → Measure SpinMsg) → Measure SpinMsg) = fun Q ↦
      Measure.map (bpVarOp β s) ((Measure.pi Q).withDensity fun mHat ↦
        ENNReal.ofReal ((bpVarNorm β s mHat) ^ x / z1RSBVar β s x Q)) := by rfl
/-- Pointwise evaluation of `oneRSBVarMap`. -/
@[simp, grind =] theorem oneRSBVarMap_apply (β s x : ℝ) {d : ℕ} (Q : Fin d → Measure SpinMsg) :
    oneRSBVarMap β s x Q = Measure.map (bpVarOp β s) ((Measure.pi Q).withDensity fun mHat ↦
      ENNReal.ofReal ((bpVarNorm β s mHat) ^ x / z1RSBVar β s x Q)) := by rfl

/-- 1RSB factor-to-variable normalization `\hat{Z}^{1rsb}_{a→i}` (`(91)-(92)`). -/
noncomputable def z1RSBFactor (x : ℝ) {k : ℕ} (P : Fin k → Measure SpinMsg) : ℝ :=
  ∫ m : Fin k → SpinMsg, (bpFactorNorm m) ^ x ∂(Measure.pi P)
/-- Definitional unfolding of `z1RSBFactor`. -/
theorem z1RSBFactor_def (x : ℝ) {k : ℕ} : (z1RSBFactor x : (Fin k → Measure SpinMsg) → ℝ) =
    fun P ↦ ∫ m : Fin k → SpinMsg, (bpFactorNorm m) ^ x ∂(Measure.pi P) := by rfl
/-- Pointwise evaluation of `z1RSBFactor`. -/
@[simp, grind =] theorem z1RSBFactor_apply (x : ℝ) {k : ℕ} (P : Fin k → Measure SpinMsg) :
    z1RSBFactor x P = ∫ m : Fin k → SpinMsg, (bpFactorNorm m) ^ x ∂(Measure.pi P) := by rfl

/-- 1RSB factor-to-variable distribution update `\hat{F}(P₁, ..., P_k)` (`(91)-(92)`). -/
noncomputable def oneRSBFactorMap (x : ℝ) {k : ℕ} (P : Fin k → Measure SpinMsg) :
    Measure SpinMsg :=
  Measure.map bpFactorOp ((Measure.pi P).withDensity fun m ↦
    ENNReal.ofReal ((bpFactorNorm m) ^ x / z1RSBFactor x P))
/-- Definitional unfolding of `oneRSBFactorMap`. -/
theorem oneRSBFactorMap_def (x : ℝ) {k : ℕ} :
    (oneRSBFactorMap x : (Fin k → Measure SpinMsg) → Measure SpinMsg) = fun P ↦
      Measure.map bpFactorOp ((Measure.pi P).withDensity fun m ↦
        ENNReal.ofReal ((bpFactorNorm m) ^ x / z1RSBFactor x P)) := by rfl
/-- Pointwise evaluation of `oneRSBFactorMap`. -/
@[simp, grind =] theorem oneRSBFactorMap_apply (x : ℝ) {k : ℕ} (P : Fin k → Measure SpinMsg) :
    oneRSBFactorMap x P = Measure.map bpFactorOp ((Measure.pi P).withDensity fun m ↦
      ENNReal.ofReal ((bpFactorNorm m) ^ x / z1RSBFactor x P)) := by rfl

/-- 1RSB factor-node partition integral `Z^{1rsb}_a = ∫ (Z_a)^x d(∏ P_i)` (`(117)`). -/
noncomputable def z1RSBFactorPartition (x : ℝ) {k : ℕ} (P : Fin k → Measure SpinMsg) : ℝ :=
  ∫ m : Fin k → SpinMsg, (bpFactorPartition m) ^ x ∂(Measure.pi P)
/-- Definitional unfolding of `z1RSBFactorPartition`. -/
theorem z1RSBFactorPartition_def (x : ℝ) {k : ℕ} :
    (z1RSBFactorPartition x : (Fin k → Measure SpinMsg) → ℝ) = fun P ↦
      ∫ m : Fin k → SpinMsg, (bpFactorPartition m) ^ x ∂(Measure.pi P) := by rfl
/-- Pointwise evaluation of `z1RSBFactorPartition`. -/
@[simp, grind =] theorem z1RSBFactorPartition_apply (x : ℝ) {k : ℕ}
    (P : Fin k → Measure SpinMsg) : z1RSBFactorPartition x P =
      ∫ m : Fin k → SpinMsg, (bpFactorPartition m) ^ x ∂(Measure.pi P) := by rfl

/-- 1RSB edge partition integral `Z^{1rsb}_{ia} = ∫ (Z_{ia})^x d(P × Q)` (`(119)`). -/
noncomputable def z1RSBEdge (x : ℝ) (P Q : Measure SpinMsg) : ℝ :=
  ∫ pq : SpinMsg × SpinMsg, (bpEdgeNorm pq.1 pq.2) ^ x ∂(P.prod Q)
/-- Definitional unfolding of `z1RSBEdge`. -/
theorem z1RSBEdge_def (x : ℝ) : z1RSBEdge x = fun P Q ↦
    ∫ pq : SpinMsg × SpinMsg, (bpEdgeNorm pq.1 pq.2) ^ x ∂(P.prod Q) := by rfl
/-- Pointwise evaluation of `z1RSBEdge`. -/
@[simp, grind =] theorem z1RSBEdge_apply (x : ℝ) (P Q : Measure SpinMsg) :
    z1RSBEdge x P Q = ∫ pq : SpinMsg × SpinMsg, (bpEdgeNorm pq.1 pq.2) ^ x ∂(P.prod Q) := by rfl

/-- Single-instance finite-`T` 1RSB fixed-point equations `(87)-(95)` on a Tanner graph `G`. -/
def IsFinite1RSBFixedPoint {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (β x : ℝ) (s : V → ℝ)
    (P : V → F → Measure SpinMsg) (Q : F → V → Measure SpinMsg) : Prop :=
  (∀ i a, G.adj i a → P i a = oneRSBVarMap β (s i) x
    fun idx : Fin (Fintype.card ↥((G.checkNeighbors i).erase a)) ↦
      Q ((Fintype.equivFin ((G.checkNeighbors i).erase a)).symm idx).1 i) ∧
  (∀ a i, G.adj i a → Q a i = oneRSBFactorMap x
    fun idx : Fin (Fintype.card ↥((G.vnNeighbors a).erase i)) ↦
      P ((Fintype.equivFin ((G.vnNeighbors a).erase i)).symm idx).1 a)
/-- Definitional unfolding of `IsFinite1RSBFixedPoint`. -/
theorem isFinite1RSBFixedPoint_def {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (β x : ℝ) (s : V → ℝ)
    (P : V → F → Measure SpinMsg) (Q : F → V → Measure SpinMsg) :
    IsFinite1RSBFixedPoint G β x s P Q = ((∀ i a, G.adj i a → P i a = oneRSBVarMap β (s i) x
      fun idx : Fin (Fintype.card ↥((G.checkNeighbors i).erase a)) ↦
        Q ((Fintype.equivFin ((G.checkNeighbors i).erase a)).symm idx).1 i) ∧
      (∀ a i, G.adj i a → Q a i = oneRSBFactorMap x
        fun idx : Fin (Fintype.card ↥((G.vnNeighbors a).erase i)) ↦
          P ((Fintype.equivFin ((G.vnNeighbors a).erase i)).symm idx).1 a)) := by rfl
/-- Characterization of `IsFinite1RSBFixedPoint`. -/
@[simp, grind =] theorem isFinite1RSBFixedPoint_iff {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (β x : ℝ) (s : V → ℝ)
    (P : V → F → Measure SpinMsg) (Q : F → V → Measure SpinMsg) :
    IsFinite1RSBFixedPoint G β x s P Q ↔ (∀ i a, G.adj i a → P i a = oneRSBVarMap β (s i) x
      fun idx : Fin (Fintype.card ↥((G.checkNeighbors i).erase a)) ↦
        Q ((Fintype.equivFin ((G.checkNeighbors i).erase a)).symm idx).1 i) ∧
      (∀ a i, G.adj i a → Q a i = oneRSBFactorMap x
        fun idx : Fin (Fintype.card ↥((G.vnNeighbors a).erase i)) ↦
          P ((Fintype.equivFin ((G.vnNeighbors a).erase i)).symm idx).1 a) := by rfl

/-- Trivial RS Dirac lift `P ↦ ∫ dP(m) δ(· - δ(· - m))` (`(131)`). -/
noncomputable def diracLift (P : Measure SpinMsg) : Measure (Measure SpinMsg) :=
  Measure.map Measure.dirac P
/-- Definitional unfolding of `diracLift`. -/
theorem diracLift_def : diracLift = fun P : Measure SpinMsg ↦ Measure.map Measure.dirac P := by rfl
/-- Pointwise evaluation of `diracLift`. -/
@[simp, grind =] theorem diracLift_apply (P : Measure SpinMsg) :
    diracLift P = Measure.map Measure.dirac P := by rfl

/-- Population-level 1RSB variable update `\cP` (`(100)-(101)`). -/
noncomputable def oneRSBPopVarUpdate (lam : ℕ → ℝ) (dMax : ℕ) (β x : ℝ)
    (cQ : Measure (Measure SpinMsg)) : Measure (Measure SpinMsg) :=
  ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
    (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2,
      Measure.map (oneRSBVarMap β (spinOfBit y) x) (Measure.pi fun _ : Fin d ↦ cQ))
/-- Definitional unfolding of `oneRSBPopVarUpdate`. -/
theorem oneRSBPopVarUpdate_def (lam : ℕ → ℝ) (dMax : ℕ) (β x : ℝ) :
    oneRSBPopVarUpdate lam dMax β x = fun cQ ↦ ∑ d ∈ Finset.range dMax,
      ENNReal.ofReal (excessDegreeResidual lam dMax d) • (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2,
        Measure.map (oneRSBVarMap β (spinOfBit y) x) (Measure.pi fun _ : Fin d ↦ cQ)) := by rfl
/-- Pointwise evaluation of `oneRSBPopVarUpdate`. -/
@[simp, grind =] theorem oneRSBPopVarUpdate_apply (lam : ℕ → ℝ) (dMax : ℕ) (β x : ℝ)
    (cQ : Measure (Measure SpinMsg)) : oneRSBPopVarUpdate lam dMax β x cQ =
      ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
        (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2,
          Measure.map (oneRSBVarMap β (spinOfBit y) x) (Measure.pi fun _ : Fin d ↦ cQ)) := by rfl

/-- Population-level 1RSB factor update `\cQ` (`(102)`). -/
noncomputable def oneRSBPopFactorUpdate (p : ℕ → ℝ) (kMax : ℕ) (x : ℝ)
    (cP : Measure (Measure SpinMsg)) : Measure (Measure SpinMsg) :=
  ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
    Measure.map (oneRSBFactorMap x) (Measure.pi fun _ : Fin k ↦ cP)
/-- Definitional unfolding of `oneRSBPopFactorUpdate`. -/
theorem oneRSBPopFactorUpdate_def (p : ℕ → ℝ) (kMax : ℕ) (x : ℝ) :
    oneRSBPopFactorUpdate p kMax x = fun cP ↦ ∑ k ∈ Finset.range kMax,
      ENNReal.ofReal (excessDegreeResidual p kMax k) •
        Measure.map (oneRSBFactorMap x) (Measure.pi fun _ : Fin k ↦ cP) := by rfl
/-- Pointwise evaluation of `oneRSBPopFactorUpdate`. -/
@[simp, grind =] theorem oneRSBPopFactorUpdate_apply (p : ℕ → ℝ) (kMax : ℕ) (x : ℝ)
    (cP : Measure (Measure SpinMsg)) : oneRSBPopFactorUpdate p kMax x cP =
      ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
        Measure.map (oneRSBFactorMap x) (Measure.pi fun _ : Fin k ↦ cP) := by rfl

/-- Population-level finite-`T` 1RSB fixed-point equations `(98)-(104)`. -/
def IsPop1RSBFixedPoint (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β x : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) : Prop :=
  cP = oneRSBPopVarUpdate lam dMax β x cQ ∧ cQ = oneRSBPopFactorUpdate p kMax x cP
/-- Definitional unfolding of `IsPop1RSBFixedPoint`. -/
theorem isPop1RSBFixedPoint_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β x : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) : IsPop1RSBFixedPoint lam p dMax kMax β x cP cQ =
      (cP = oneRSBPopVarUpdate lam dMax β x cQ ∧ cQ = oneRSBPopFactorUpdate p kMax x cP) := by rfl
/-- Characterization of `IsPop1RSBFixedPoint`. -/
@[simp, grind =] theorem isPop1RSBFixedPoint_iff (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β x : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) : IsPop1RSBFixedPoint lam p dMax kMax β x cP cQ ↔
      cP = oneRSBPopVarUpdate lam dMax β x cQ ∧ cQ = oneRSBPopFactorUpdate p kMax x cP := by rfl

/-- Population 1RSB potential `Φ^{1rsb}(x, β)` (`(107)-(121)`, restoring `p_k` in `(109)`). -/
noncomputable def potential1RSB (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β x : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) : ℝ :=
  (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax, p k *
      ∫ P : Fin k → Measure SpinMsg, Real.log (z1RSBFactorPartition x P)
        ∂(Measure.pi fun _ : Fin k ↦ cP) +
    (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
      ∫ Q : Fin d → Measure SpinMsg, Real.log (z1RSBVar β (spinOfBit y) x Q)
        ∂(Measure.pi fun _ : Fin d ↦ cQ) -
    profileAvgDeg lam dMax *
      ∫ PQ : Measure SpinMsg × Measure SpinMsg, Real.log (z1RSBEdge x PQ.1 PQ.2) ∂(cP.prod cQ)
/-- Definitional unfolding of `potential1RSB`. -/
theorem potential1RSB_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β x : ℝ) :
    potential1RSB lam p dMax kMax β x = fun cP cQ ↦
      (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax, p k *
          ∫ P : Fin k → Measure SpinMsg, Real.log (z1RSBFactorPartition x P)
            ∂(Measure.pi fun _ : Fin k ↦ cP) +
        (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∫ Q : Fin d → Measure SpinMsg, Real.log (z1RSBVar β (spinOfBit y) x Q)
            ∂(Measure.pi fun _ : Fin d ↦ cQ) -
        profileAvgDeg lam dMax * ∫ PQ : Measure SpinMsg × Measure SpinMsg,
          Real.log (z1RSBEdge x PQ.1 PQ.2) ∂(cP.prod cQ) := by rfl
/-- Pointwise evaluation of `potential1RSB`. -/
@[simp, grind =] theorem potential1RSB_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β x : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) : potential1RSB lam p dMax kMax β x cP cQ =
      (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax, p k *
          ∫ P : Fin k → Measure SpinMsg, Real.log (z1RSBFactorPartition x P)
            ∂(Measure.pi fun _ : Fin k ↦ cP) +
        (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∫ Q : Fin d → Measure SpinMsg, Real.log (z1RSBVar β (spinOfBit y) x Q)
            ∂(Measure.pi fun _ : Fin d ↦ cQ) -
        profileAvgDeg lam dMax * ∫ PQ : Measure SpinMsg × Measure SpinMsg,
          Real.log (z1RSBEdge x PQ.1 PQ.2) ∂(cP.prod cQ) := by rfl

/-- 1RSB free-entropy density `-β F^{1rsb} = \inf_{x ∈ (0, 1]} Φ^{1rsb}(x) / x` (`(126)`). -/
noncomputable def negBetaFreeEnergy1RSB (Phi : ℝ → ℝ) : ℝ :=
  sInf ((fun x : ℝ ↦ Phi x / x) '' Set.Ioc 0 1)
/-- Definitional unfolding of `negBetaFreeEnergy1RSB`. -/
theorem negBetaFreeEnergy1RSB_def : negBetaFreeEnergy1RSB = fun Phi : ℝ → ℝ ↦
    sInf ((fun x : ℝ ↦ Phi x / x) '' Set.Ioc 0 1) := by rfl
/-- Pointwise evaluation of `negBetaFreeEnergy1RSB`. -/
@[simp, grind =] theorem negBetaFreeEnergy1RSB_apply (Phi : ℝ → ℝ) :
    negBetaFreeEnergy1RSB Phi = sInf ((fun x : ℝ ↦ Phi x / x) '' Set.Ioc 0 1) := by rfl

/-- 1RSB free energy `F^{1rsb} = -(-β F^{1rsb}) / β` (`(126)`). -/
noncomputable def freeEnergy1RSB (Phi : ℝ → ℝ) (β : ℝ) : ℝ := -negBetaFreeEnergy1RSB Phi / β
/-- Definitional unfolding of `freeEnergy1RSB`. -/
theorem freeEnergy1RSB_def (Phi : ℝ → ℝ) (β : ℝ) :
    freeEnergy1RSB Phi β = -negBetaFreeEnergy1RSB Phi / β := by rfl
/-- Pointwise evaluation of `freeEnergy1RSB`. -/
@[simp, grind =] theorem freeEnergy1RSB_apply (Phi : ℝ → ℝ) (β : ℝ) :
    freeEnergy1RSB Phi β = -negBetaFreeEnergy1RSB Phi / β := by rfl

private lemma measurable_bpEdgeNorm_rpow (x : ℝ) :
    Measurable fun pq : SpinMsg × SpinMsg ↦ (bpEdgeNorm pq.1 pq.2) ^ x :=
  (measurable_rpow_const x).comp measurable_bpEdgeNorm

/-- `z1RSBFactor x P = 1` identically whenever every `P j` is a probability measure supported on
`IsProbDist`. -/
theorem z1RSBFactor_eq_one (x : ℝ) {k : ℕ} {P : Fin k → Measure SpinMsg}
    [∀ j, IsProbabilityMeasure (P j)] (hP : ∀ j, ∀ᵐ m ∂(P j), IsProbDist m) :
    z1RSBFactor x P = 1 := by
  rw [z1RSBFactor_apply]
  have hae : (fun m : Fin k → SpinMsg ↦ (bpFactorNorm m) ^ x) =ᵐ[Measure.pi P]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_pi_isProbDist hP] with m hm
    rw [bpFactorNorm_eq_one_of_isProbDist hm, Real.one_rpow]
  rw [integral_congr_ae hae]; simp

/-- `oneRSBVarMap β s x Q` is a probability measure whenever `Q` consists of probability measures
supported on `IsProbDist` and `0 < z1RSBVar β s x Q`. -/
theorem isProbabilityMeasure_oneRSBVarMap (β s x : ℝ) {d : ℕ} {Q : Fin d → Measure SpinMsg}
    [∀ a, IsProbabilityMeasure (Q a)] (hQ : ∀ a, ∀ᵐ mHat ∂(Q a), IsProbDist mHat)
    (hz : 0 < z1RSBVar β s x Q) : IsProbabilityMeasure (oneRSBVarMap β s x Q) := by
  have hint : Integrable (fun mHat : Fin d → SpinMsg ↦ (bpVarNorm β s mHat) ^ x) (Measure.pi Q) :=
    by_contra fun hnot ↦ by rw [z1RSBVar_apply, integral_undef hnot] at hz; exact lt_irrefl 0 hz
  have hnn : ∀ᵐ mHat ∂(Measure.pi Q), 0 ≤ (bpVarNorm β s mHat) ^ x / z1RSBVar β s x Q := by
    filter_upwards [ae_pi_isProbDist hQ] with mHat hmHat
    exact div_nonneg (Real.rpow_nonneg (bpVarNorm_nonneg β s fun a z ↦ (hmHat a).nonneg z) x)
      hz.le
  have huniv : ((Measure.pi Q).withDensity fun mHat ↦
      ENNReal.ofReal ((bpVarNorm β s mHat) ^ x / z1RSBVar β s x Q)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) hnn, integral_div, ← z1RSBVar_apply,
      div_self hz.ne', ENNReal.ofReal_one]
  rw [oneRSBVarMap_apply]
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_bpVarOp β s d) MeasurableSet.univ, Set.preimage_univ]
  exact huniv

/-- `oneRSBFactorMap x P` is a probability measure whenever `P` consists of probability measures
supported on `IsProbDist`. -/
theorem isProbabilityMeasure_oneRSBFactorMap (x : ℝ) {k : ℕ} {P : Fin k → Measure SpinMsg}
    [∀ j, IsProbabilityMeasure (P j)] (hP : ∀ j, ∀ᵐ m ∂(P j), IsProbDist m) :
    IsProbabilityMeasure (oneRSBFactorMap x P) := by
  have hz : z1RSBFactor x P = 1 := z1RSBFactor_eq_one x hP
  have hdens : (Measure.pi P).withDensity (fun m ↦
      ENNReal.ofReal ((bpFactorNorm m) ^ x / z1RSBFactor x P)) = Measure.pi P := by
    have hae : (fun m : Fin k → SpinMsg ↦
        ENNReal.ofReal ((bpFactorNorm m) ^ x / z1RSBFactor x P)) =ᵐ[Measure.pi P] 1 := by
      filter_upwards [ae_pi_isProbDist hP] with m hm
      rw [hz, bpFactorNorm_eq_one_of_isProbDist hm, Real.one_rpow, div_one, ENNReal.ofReal_one]; rfl
    rw [withDensity_congr_ae hae, withDensity_one]
  rw [oneRSBFactorMap_apply, hdens]
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_bpFactorOp k) MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

private lemma oneRSBMap_dirac {n : ℕ} (norm : (Fin n → SpinMsg) → ℝ)
    (op : (Fin n → SpinMsg) → SpinMsg) (hnorm : Measurable norm) (hop : Measurable op)
    (x : ℝ) (v : Fin n → SpinMsg) (hz : 0 < norm v) :
    Measure.map op ((Measure.pi fun i ↦ Measure.dirac (v i)).withDensity fun u ↦
      ENNReal.ofReal ((norm u) ^ x / ∫ w, (norm w) ^ x ∂(Measure.pi fun i ↦ Measure.dirac (v i)))) =
      Measure.dirac (op v) := by
  have hrpow_meas : Measurable fun u ↦ (norm u) ^ x := (measurable_rpow_const x).comp hnorm
  have hz_eq : (∫ w, (norm w) ^ x ∂(Measure.pi fun i ↦ Measure.dirac (v i))) = (norm v) ^ x := by
    rw [measure_pi_dirac, integral_dirac' _ _ hrpow_meas.stronglyMeasurable]
  have hrpow : 0 < (norm v) ^ x := Real.rpow_pos_of_pos hz x
  have hdens : (Measure.pi fun i ↦ Measure.dirac (v i)).withDensity (fun u ↦ ENNReal.ofReal
      ((norm u) ^ x / ∫ w, (norm w) ^ x ∂(Measure.pi fun i ↦ Measure.dirac (v i)))) =
      Measure.dirac v := by
    rw [hz_eq, measure_pi_dirac]; ext A hA
    have hm_ind : Measurable (A.indicator fun u ↦ ENNReal.ofReal ((norm u) ^ x / (norm v) ^ x)) :=
      (ENNReal.measurable_ofReal.comp (hrpow_meas.div_const _)).indicator hA
    rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_dirac' _ hm_ind]
    by_cases hm : v ∈ A
    · simp [hm, div_self hrpow.ne', Measure.dirac_apply_of_mem]
    · simp [hm, Measure.dirac_apply' _ hA]
  rw [hdens, Measure.map_dirac' hop]

/-- On Dirac inputs `fun a ↦ Measure.dirac (mHat a)` with `0 < bpVarNorm β s mHat`,
`oneRSBVarMap β s x` collapses to `Measure.dirac (bpVarOp β s mHat)` (`(129)-(133)`). -/
theorem oneRSBVarMap_dirac (β s x : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg)
    (hz : 0 < bpVarNorm β s mHat) :
    oneRSBVarMap β s x (fun a ↦ Measure.dirac (mHat a)) = Measure.dirac (bpVarOp β s mHat) := by
  rw [oneRSBVarMap_apply]
  exact oneRSBMap_dirac (bpVarNorm β s) (bpVarOp β s) (measurable_bpVarNorm β s d)
    (measurable_bpVarOp β s d) x mHat hz

/-- On Dirac inputs `fun j ↦ Measure.dirac (m j)` with `0 < bpFactorNorm m`, `oneRSBFactorMap x`
collapses to `Measure.dirac (bpFactorOp m)` (`(129)-(133)`). -/
theorem oneRSBFactorMap_dirac (x : ℝ) {k : ℕ} (m : Fin k → SpinMsg) (hz : 0 < bpFactorNorm m) :
    oneRSBFactorMap x (fun j ↦ Measure.dirac (m j)) = Measure.dirac (bpFactorOp m) := by
  rw [oneRSBFactorMap_apply]
  exact oneRSBMap_dirac bpFactorNorm bpFactorOp (measurable_bpFactorNorm k)
    (measurable_bpFactorOp k) x m hz

private noncomputable def piProb (d : ℕ) (Qs : Fin d → Measure SpinMsg) :
    Measure (Fin d → SpinMsg) :=
  if _ : ∀ a, Qs a Set.univ = 1 then Measure.pi Qs else 0

private lemma measurableSet_probTuple (d : ℕ) :
    MeasurableSet {Qs : Fin d → Measure SpinMsg | ∀ a, Qs a Set.univ = 1} := by
  have heq : {Qs : Fin d → Measure SpinMsg | ∀ a, Qs a Set.univ = 1} =
      ⋂ a : Fin d, {Qs : Fin d → Measure SpinMsg | Qs a Set.univ = 1} := by ext Qs; simp
  exact heq ▸ MeasurableSet.iInter fun a ↦ (measurableSet_singleton (1 : ENNReal)).preimage
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_pi_apply a))

private lemma measurable_piProb (d : ℕ) : Measurable (piProb d) := by
  refine measurable_dite_set (measurableSet_probTuple d) (fun q ↦ Measure.pi q.1) ?_ 0
  have : ∀ q : ↥{Qs : Fin d → Measure SpinMsg | ∀ a, Qs a Set.univ = 1},
      ∀ a : Fin d, IsProbabilityMeasure (q.1 a) := fun q a ↦ ⟨q.2 a⟩
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  have hfun : (fun q : ↥{Qs : Fin d → Measure SpinMsg | ∀ a, Qs a Set.univ = 1} ↦
      Measure.pi q.1 (Set.pi Set.univ s)) = fun q ↦ ∏ a : Fin d, q.1 a (s a) := by
    ext q; exact Measure.pi_pi q.1 s
  exact hfun ▸ Finset.measurable_fun_prod _ fun a _ ↦ (Measure.measurable_coe
    (hs a (Set.mem_univ a))).comp ((measurable_pi_apply a).comp measurable_subtype_coe)

private noncomputable def prodProb (PQ : Measure SpinMsg × Measure SpinMsg) :
    Measure (SpinMsg × SpinMsg) :=
  if _ : PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1 then PQ.1.prod PQ.2 else 0

private lemma measurableSet_probPair :
    MeasurableSet {PQ : Measure SpinMsg × Measure SpinMsg |
      PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1} :=
  ((measurableSet_singleton (1 : ENNReal)).preimage
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_fst)).inter
    ((measurableSet_singleton (1 : ENNReal)).preimage
      ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd))

private lemma measurable_prodProb : Measurable prodProb := by
  refine measurable_dite_set measurableSet_probPair (fun pq ↦ pq.1.1.prod pq.1.2) ?_ 0
  have : ∀ pq : ↥{PQ : Measure SpinMsg × Measure SpinMsg |
      PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1}, IsProbabilityMeasure pq.1.1 := fun pq ↦ ⟨pq.2.1⟩
  have : ∀ pq : ↥{PQ : Measure SpinMsg × Measure SpinMsg |
      PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1}, IsProbabilityMeasure pq.1.2 := fun pq ↦ ⟨pq.2.2⟩
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_prod.symm isPiSystem_prod ?_
  simp only [Set.mem_image2, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  rintro _ s hs t ht rfl
  have hfun : (fun pq : ↥{PQ : Measure SpinMsg × Measure SpinMsg |
      PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1} ↦ (pq.1.1.prod pq.1.2) (s ×ˢ t)) =
      fun pq ↦ pq.1.1 s * pq.1.2 t := by ext pq; exact Measure.prod_prod s t
  exact hfun ▸ ((Measure.measurable_coe hs).comp (measurable_fst.comp measurable_subtype_coe)).mul
    ((Measure.measurable_coe ht).comp (measurable_snd.comp measurable_subtype_coe))

private lemma measurable_dirac_pi (n : ℕ) :
    Measurable (fun (v : Fin n → SpinMsg) i ↦ Measure.dirac (v i)) :=
  measurable_pi_iff.mpr fun i ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma measure_pi_diracLift {n : ℕ} (μ : Measure SpinMsg) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin n ↦ diracLift μ) =
      Measure.map (fun (v : Fin n → SpinMsg) i ↦ Measure.dirac (v i))
        (Measure.pi fun _ : Fin n ↦ μ) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (diracLift μ) := fun _ ↦ by
    rw [diracLift_apply]; infer_instance
  have : ∀ _ : Fin n, SigmaFinite (μ.map (Measure.dirac : SpinMsg → Measure SpinMsg)) :=
    fun _ ↦ inferInstance
  exact (Measure.pi_map_pi fun _ ↦ Measure.measurable_dirac.aemeasurable).symm

private lemma ae_pi_diracLift_mem {Q : Measure SpinMsg} [IsProbabilityMeasure Q] (d : ℕ) :
    ∀ᵐ Qs : Fin d → Measure SpinMsg ∂(Measure.pi fun _ : Fin d ↦ diracLift Q),
      ∀ a, Qs a Set.univ = 1 := by
  rw [ae_iff]
  change (Measure.pi fun _ : Fin d ↦ diracLift Q)
    {Qs : Fin d → Measure SpinMsg | ∀ a, Qs a Set.univ = 1}ᶜ = 0
  rw [measure_pi_diracLift,
    Measure.map_apply (measurable_dirac_pi d) (measurableSet_probTuple d).compl]
  have hpre : (fun (mHat : Fin d → SpinMsg) a ↦ Measure.dirac (mHat a)) ⁻¹'
      {Qs : Fin d → Measure SpinMsg | ∀ a, Qs a Set.univ = 1}ᶜ = ∅ := by ext mHat; simp
  rw [hpre, measure_empty]

private lemma diracLift_finsetSum {ι : Type*} (s : Finset ι) (μ : ι → Measure SpinMsg) :
    diracLift (∑ i ∈ s, μ i) = ∑ i ∈ s, diracLift (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracLift_apply, Measure.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, diracLift_apply,
      Measure.map_add _ _ Measure.measurable_dirac, ← diracLift_apply, ← diracLift_apply, ih]

private lemma diracLift_smul {R : Type*} [SMul R ENNReal] [IsScalarTower R ENNReal ENNReal]
    (c : R) (μ : Measure SpinMsg) : diracLift (c • μ) = c • diracLift μ := by
  rw [diracLift_apply, diracLift_apply, Measure.map_smul _ Measure.measurable_dirac.aemeasurable]

private lemma aemeasurable_oneRSBMap_pi_diracLift {n : ℕ} (norm : (Fin n → SpinMsg) → ℝ)
    (op : (Fin n → SpinMsg) → SpinMsg) (hnorm : Measurable norm) (hop : Measurable op)
    (x : ℝ) {μ : Measure SpinMsg} [IsProbabilityMeasure μ] (hμ : ∀ᵐ m ∂μ, IsProbDist m)
    (hnn_prob : ∀ v : Fin n → SpinMsg, (∀ i, IsProbDist (v i)) → 0 ≤ norm v) :
    AEMeasurable (fun Ms : Fin n → Measure SpinMsg ↦
      Measure.map op ((Measure.pi Ms).withDensity fun v ↦
        ENNReal.ofReal ((norm v) ^ x / ∫ w, (norm w) ^ x ∂(Measure.pi Ms))))
      (Measure.pi fun _ : Fin n ↦ diracLift μ) := by
  let g_norm : (Fin n → SpinMsg) → ℝ := fun v ↦ max 0 (norm v)
  have hg_rpow : Measurable fun v ↦ (g_norm v) ^ x :=
    (measurable_rpow_const x).comp (measurable_const.max hnorm)
  let z_prob : (Fin n → Measure SpinMsg) → ℝ := fun Ms ↦ ∫ v, (g_norm v) ^ x ∂(piProb n Ms)
  have hz_meas : Measurable z_prob :=
    measurable_integral_of_measurable (measurable_piProb n) hg_rpow
  have hz_nn : ∀ Ms, 0 ≤ z_prob Ms :=
    fun Ms ↦ integral_nonneg fun v ↦ Real.rpow_nonneg (le_max_left 0 _) x
  let w_prob : (Fin n → Measure SpinMsg) → Measure (Fin n → SpinMsg) := fun Ms ↦
    (piProb n Ms).withDensity fun v ↦ ENNReal.ofReal ((g_norm v) ^ x / z_prob Ms)
  have hw_meas : Measurable w_prob := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have heq : (fun Ms ↦ w_prob Ms A) = fun Ms ↦ ENNReal.ofReal (1 / z_prob Ms) *
        ∫⁻ v, A.indicator (fun u ↦ ENNReal.ofReal ((g_norm u) ^ x)) v ∂(piProb n Ms) := by
      ext Ms; dsimp [w_prob]; rw [withDensity_apply _ hA, ← lintegral_indicator hA]
      have hconst : (fun v ↦ A.indicator (fun u ↦ ENNReal.ofReal ((g_norm u) ^ x / z_prob Ms)) v) =
          fun v ↦ ENNReal.ofReal (1 / z_prob Ms) *
            A.indicator (fun u ↦ ENNReal.ofReal ((g_norm u) ^ x)) v := by
        ext v; by_cases hv : v ∈ A
        · simp only [Set.indicator_of_mem hv]
          rw [div_eq_mul_one_div, mul_comm _ (1 / z_prob Ms),
            ENNReal.ofReal_mul (div_nonneg zero_le_one (hz_nn Ms))]
        · simp [hv]
      exact hconst ▸ lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp hg_rpow).indicator hA)
    exact heq ▸ (ENNReal.measurable_ofReal.comp (measurable_const.div hz_meas)).mul
      ((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp hg_rpow).indicator hA)).comp
        (measurable_piProb n))
  refine ⟨fun Ms ↦ Measure.map op (w_prob Ms), (Measure.measurable_map op hop).comp hw_meas, ?_⟩
  let S_prob : Set (Fin n → Measure SpinMsg) :=
    {Ms | (∀ i, Ms i Set.univ = 1) ∧ ∀ i, Ms i {m | IsProbDist m}ᶜ = 0}
  have hS_meas : MeasurableSet S_prob := by
    have hset : S_prob = {Ms : Fin n → Measure SpinMsg | ∀ i, Ms i Set.univ = 1} ∩
        ⋂ i : Fin n, {Ms : Fin n → Measure SpinMsg | Ms i {m | IsProbDist m}ᶜ = 0} := by
      ext Ms; simp [S_prob]
    exact hset ▸ (measurableSet_probTuple n).inter (MeasurableSet.iInter fun i : Fin n ↦
      (measurableSet_singleton (0 : ENNReal)).preimage
        ((Measure.measurable_coe measurableSet_isProbDist.compl).comp (measurable_pi_apply i)))
  have hae_S : ∀ᵐ Ms ∂(Measure.pi fun _ : Fin n ↦ diracLift μ), Ms ∈ S_prob := by
    rw [ae_iff, measure_pi_diracLift]
    change (Measure.map (fun (v : Fin n → SpinMsg) i ↦ Measure.dirac (v i))
      (Measure.pi fun _ : Fin n ↦ μ)) S_probᶜ = 0
    rw [Measure.map_apply (measurable_dirac_pi n) hS_meas.compl]
    have hpre : (fun (v : Fin n → SpinMsg) i ↦ Measure.dirac (v i)) ⁻¹' S_probᶜ =
        {v : Fin n → SpinMsg | ∀ i, IsProbDist (v i)}ᶜ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_compl_iff, S_prob, Set.mem_ofPred_eq, not_and,
        not_forall]
      constructor
      · intro h; obtain ⟨i, hi⟩ := h fun i ↦ by simp
        refine ⟨i, fun hv ↦ hi ?_⟩
        rw [Measure.dirac_apply' _ measurableSet_isProbDist.compl, Set.indicator_of_notMem]
        simpa using hv
      · rintro ⟨i, hi⟩ _; refine ⟨i, ?_⟩
        rw [Measure.dirac_apply' _ measurableSet_isProbDist.compl, Set.indicator_of_mem]
        · exact one_ne_zero
        · simpa using hi
    exact hpre ▸ ae_iff.mp (ae_pi_isProbDist fun _ ↦ hμ)
  filter_upwards [hae_S] with Ms ⟨hMs_univ, hMs_supp⟩
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (Ms i) := fun i ↦ ⟨hMs_univ i⟩
  have hsupp : ∀ i : Fin n, ∀ᵐ m ∂(Ms i), IsProbDist m := fun i ↦ ae_iff.mpr (hMs_supp i)
  have hpi : piProb n Ms = Measure.pi Ms := by simp [piProb, hMs_univ]
  have hae_rpow : (fun v ↦ (g_norm v) ^ x) =ᵐ[Measure.pi Ms] fun v ↦ (norm v) ^ x := by
    filter_upwards [ae_pi_isProbDist hsupp] with v hv
    simp [g_norm, max_eq_right (hnn_prob v hv)]
  have hz_eq : z_prob Ms = ∫ w, (norm w) ^ x ∂(Measure.pi Ms) := by
    dsimp [z_prob]; rw [hpi]; exact integral_congr_ae hae_rpow
  have hw_eq : w_prob Ms = (Measure.pi Ms).withDensity fun v ↦
      ENNReal.ofReal ((norm v) ^ x / ∫ w, (norm w) ^ x ∂(Measure.pi Ms)) := by
    dsimp [w_prob]; rw [hpi, hz_eq]
    exact withDensity_congr_ae (hae_rpow.mono fun v hv ↦ by simp [hv])
  rw [hw_eq]

private lemma integral_log_z1RSB_pi_diracLift {n : ℕ} (norm : (Fin n → SpinMsg) → ℝ)
    (hnorm : Measurable norm) {μ : Measure SpinMsg} [IsProbabilityMeasure μ] :
    (∫ Ms : Fin n → Measure SpinMsg,
        Real.log (∫ v : Fin n → SpinMsg, (norm v) ^ (1 : ℝ) ∂(Measure.pi Ms))
        ∂(Measure.pi fun _ : Fin n ↦ diracLift μ)) =
      ∫ v : Fin n → SpinMsg, Real.log (norm v) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  let f_prob : (Fin n → Measure SpinMsg) → ℝ := fun Ms ↦
    Real.log (∫ v : Fin n → SpinMsg, (norm v) ^ (1 : ℝ) ∂(piProb n Ms))
  have hf_meas : Measurable f_prob := Real.measurable_log.comp
    (measurable_integral_of_measurable (measurable_piProb n) ((measurable_rpow_const 1).comp hnorm))
  have hae_eq : (fun Ms ↦ Real.log (∫ v, (norm v) ^ (1 : ℝ) ∂(Measure.pi Ms)))
      =ᵐ[Measure.pi fun _ ↦ diracLift μ] f_prob := by
    filter_upwards [ae_pi_diracLift_mem (Q := μ) n] with Ms hMs; simp [f_prob, piProb, hMs]
  rw [integral_congr_ae hae_eq, measure_pi_diracLift,
    integral_map (measurable_dirac_pi n).aemeasurable hf_meas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have hprob : ∀ i : Fin n, Measure.dirac (v i) Set.univ = 1 := fun i ↦ by simp
  simp [f_prob, piProb, hprob, measure_pi_dirac]

/-- Trivial RS Dirac lift theorem `(129)-(133)`: if `(P, Q)` is an RS fixed point supported on
`IsProbDist` with `0 < bpVarNorm` a.e., then `(diracLift P, diracLift Q)` solves
`IsPop1RSBFixedPoint` for every `x : ℝ`. -/
theorem isPop1RSBFixedPoint_diracLift_of_isRSMeasureFixedPoint {lam p : ℕ → ℝ}
    {dMax kMax : ℕ} {β x : ℝ} {P Q : Measure SpinMsg}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ m ∂P, IsProbDist m) (hQ : ∀ᵐ m ∂Q, IsProbDist m)
    (hrs : IsRSMeasureFixedPoint lam p dMax kMax β P Q)
    (hpos : ∀ d (y : ZMod 2), ∀ᵐ mHat : Fin d → SpinMsg ∂(Measure.pi fun _ : Fin d ↦ Q),
      0 < bpVarNorm β (spinOfBit y) mHat) :
    IsPop1RSBFixedPoint lam p dMax kMax β x (diracLift P) (diracLift Q) := by
  obtain ⟨hRS_P, hRS_Q⟩ := (isRSMeasureFixedPoint_iff _ _ _ _ _ _ _).mp hrs
  have hvar : diracLift P = oneRSBPopVarUpdate lam dMax β x (diracLift Q) := by
    conv_lhs => rw [hRS_P, rsVarUpdateMeasure_apply]
    rw [diracLift_finsetSum, oneRSBPopVarUpdate_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [diracLift_smul, diracLift_smul, diracLift_finsetSum]; congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hae : AEMeasurable (oneRSBVarMap β (spinOfBit y) x : (Fin d → Measure SpinMsg) → _)
        (Measure.map (fun (mHat : Fin d → SpinMsg) a ↦ Measure.dirac (mHat a))
          (Measure.pi fun _ : Fin d ↦ Q)) := by
      rw [← measure_pi_diracLift]; simp_rw [oneRSBVarMap_def]
      exact aemeasurable_oneRSBMap_pi_diracLift (bpVarNorm β (spinOfBit y))
        (bpVarOp β (spinOfBit y)) (measurable_bpVarNorm β (spinOfBit y) d)
        (measurable_bpVarOp β (spinOfBit y) d) x hQ fun v hv ↦
          bpVarNorm_nonneg β (spinOfBit y) fun a z ↦ (hv a).nonneg z
    rw [bpStarPushforwardVar_apply, diracLift_apply,
      Measure.map_map Measure.measurable_dirac (measurable_bpVarOp β (spinOfBit y) d),
      measure_pi_diracLift,
      AEMeasurable.map_map_of_aemeasurable hae (measurable_dirac_pi d).aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hpos d y] with mHat hmHat
    exact (oneRSBVarMap_dirac β (spinOfBit y) x mHat hmHat).symm
  have hfac : diracLift Q = oneRSBPopFactorUpdate p kMax x (diracLift P) := by
    conv_lhs => rw [hRS_Q, rsFactorUpdateMeasure_apply]
    rw [diracLift_finsetSum, oneRSBPopFactorUpdate_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diracLift_smul]; congr 1
    have hae : AEMeasurable (oneRSBFactorMap x : (Fin k → Measure SpinMsg) → _)
        (Measure.map (fun (m : Fin k → SpinMsg) j ↦ Measure.dirac (m j))
          (Measure.pi fun _ : Fin k ↦ P)) := by
      rw [← measure_pi_diracLift]; simp_rw [oneRSBFactorMap_def]
      exact aemeasurable_oneRSBMap_pi_diracLift bpFactorNorm bpFactorOp
        (measurable_bpFactorNorm k) (measurable_bpFactorOp k) x hP fun v hv ↦ by
          rw [bpFactorNorm_eq_one_of_isProbDist hv]; norm_num
    rw [bpStarPushforwardFactor_apply, diracLift_apply,
      Measure.map_map Measure.measurable_dirac (measurable_bpFactorOp k),
      measure_pi_diracLift,
      AEMeasurable.map_map_of_aemeasurable hae (measurable_dirac_pi k).aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_pi_isProbDist fun _ ↦ hP] with m hm
    exact (oneRSBFactorMap_dirac x m (by rw [bpFactorNorm_eq_one_of_isProbDist hm]; norm_num)).symm
  exact (isPop1RSBFixedPoint_iff _ _ _ _ _ _ _ _).mpr ⟨hvar, hfac⟩

/-- Exact equality `(206)` on the Dirac lift at `x = 1`: `potential1RSB` evaluated at
`(diracLift P, diracLift Q)` and `x = 1` equals `rsNegBetaFreeEnergy lam p dMax kMax β P Q`. -/
theorem potential1RSB_dirac_eq_rsNegBetaFreeEnergy (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    {P Q : Measure SpinMsg} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    potential1RSB lam p dMax kMax β 1 (diracLift P) (diracLift Q) =
      rsNegBetaFreeEnergy lam p dMax kMax β P Q := by
  have hfac_term : ∀ k : ℕ, (∫ Ps : Fin k → Measure SpinMsg,
      Real.log (z1RSBFactorPartition 1 Ps) ∂(Measure.pi fun _ : Fin k ↦ diracLift P)) =
      rsFactorFreeEnergyTerm k P := fun k ↦ by
    simp_rw [z1RSBFactorPartition_apply]
    rw [integral_log_z1RSB_pi_diracLift bpFactorPartition (measurable_bpFactorPartition k),
      rsFactorFreeEnergyTerm_apply]
  have hvar_term : ∀ (y : ZMod 2) (d : ℕ), (∫ Qs : Fin d → Measure SpinMsg,
      Real.log (z1RSBVar β (spinOfBit y) 1 Qs) ∂(Measure.pi fun _ : Fin d ↦ diracLift Q)) =
      rsVarFreeEnergyTerm β (spinOfBit y) d Q := fun y d ↦ by
    simp_rw [z1RSBVar_apply]
    rw [integral_log_z1RSB_pi_diracLift (bpVarNorm β (spinOfBit y))
      (measurable_bpVarNorm β (spinOfBit y) d), rsVarFreeEnergyTerm_apply]
  have hedge_term : (∫ PQ : Measure SpinMsg × Measure SpinMsg,
      Real.log (z1RSBEdge 1 PQ.1 PQ.2) ∂((diracLift P).prod (diracLift Q))) =
      rsEdgeFreeEnergyTerm P Q := by
    have : IsProbabilityMeasure (diracLift P) := by rw [diracLift_apply]; infer_instance
    have : IsProbabilityMeasure (diracLift Q) := by rw [diracLift_apply]; infer_instance
    have hmap_prod : (diracLift P).prod (diracLift Q) =
        Measure.map (Prod.map Measure.dirac Measure.dirac) (P.prod Q) := by
      rw [diracLift_apply, diracLift_apply,
        Measure.map_prod_map P Q Measure.measurable_dirac Measure.measurable_dirac]
    have hmeas_pair : Measurable (Prod.map (Measure.dirac : SpinMsg → Measure SpinMsg)
        (Measure.dirac : SpinMsg → Measure SpinMsg)) :=
      (Measure.measurable_dirac.comp measurable_fst).prodMk
        (Measure.measurable_dirac.comp measurable_snd)
    let f_prob : Measure SpinMsg × Measure SpinMsg → ℝ := fun PQ ↦
      Real.log (∫ pq : SpinMsg × SpinMsg, (bpEdgeNorm pq.1 pq.2) ^ (1 : ℝ) ∂(prodProb PQ))
    have hf_meas : Measurable f_prob := Real.measurable_log.comp
      (measurable_integral_of_measurable measurable_prodProb (measurable_bpEdgeNorm_rpow 1))
    have hae_pair : ∀ᵐ PQ ∂((diracLift P).prod (diracLift Q)),
        PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1 := by
      rw [ae_iff]
      change ((diracLift P).prod (diracLift Q))
        {PQ : Measure SpinMsg × Measure SpinMsg | PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1}ᶜ = 0
      rw [hmap_prod, Measure.map_apply hmeas_pair measurableSet_probPair.compl]
      have hpre : Prod.map (Measure.dirac : SpinMsg → Measure SpinMsg) Measure.dirac ⁻¹'
          {PQ : Measure SpinMsg × Measure SpinMsg | PQ.1 Set.univ = 1 ∧ PQ.2 Set.univ = 1}ᶜ =
          ∅ := by ext ⟨m, mHat⟩; simp
      rw [hpre, measure_empty]
    have hae_eq : (fun PQ ↦ Real.log (z1RSBEdge 1 PQ.1 PQ.2))
        =ᵐ[(diracLift P).prod (diracLift Q)] f_prob := by
      filter_upwards [hae_pair] with PQ hPQ; simp [f_prob, z1RSBEdge_apply, prodProb, hPQ]
    rw [integral_congr_ae hae_eq, hmap_prod,
      integral_map hmeas_pair.aemeasurable hf_meas.aestronglyMeasurable, rsEdgeFreeEnergyTerm_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq ↦ ?_)
    have hprob : (Measure.dirac pq.1) Set.univ = 1 ∧ (Measure.dirac pq.2) Set.univ = 1 := by simp
    have hdir : (Measure.dirac pq.1).prod (Measure.dirac pq.2) = Measure.dirac pq := by
      rw [Measure.dirac_prod_dirac, Prod.mk.eta]
    simp [f_prob, prodProb, hprob, hdir]
  rw [potential1RSB_apply, rsNegBetaFreeEnergy_apply]
  simp_rw [hfac_term, hvar_term]; rw [hedge_term]; ring

end FiniteAndPop1RSB

end Papers.arxiv_2207_00504
