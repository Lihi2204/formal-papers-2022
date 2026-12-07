module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Probability Calculus and Simplex Topology

Foundational finite-alphabet probability mass calculus, simplex metric and compactness, total
variation bridge to `ProbabilityTheory.probTvDist`, and data-processing contraction used across
`arXiv:2204.10982v2`.

## Main declarations

- **Finite-alphabet probability calculus**: `prob`, `pmfOfReal`, `pmfConvexComb`,
  `IsFullSupport`, `isOpen_isFullSupport`, `pmfL1Dist`, `pmfTVDist`, `pmfTVDist_eq_probTvDist`,
  `pmfL1Dist_map_le`, `instMetricSpacePMF`, `instCompactSpacePMF`.

## Source correspondence

- `CAD-PID.tex` (Section 1 and Section 2 probability simplex
  setup).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section BaseProb

variable {α : Type*}

/-- Real-valued probability mass `p a` of an atom `a` under `p : PMF α`. -/
def prob (p : PMF α) (a : α) : ℝ := (p a).toReal

lemma prob_def (p : PMF α) (a : α) : prob p a = (p a).toReal := rfl

@[simp]
lemma prob_nonneg (p : PMF α) (a : α) : 0 ≤ prob p a := ENNReal.toReal_nonneg

lemma prob_le_one (p : PMF α) (a : α) : prob p a ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)

lemma prob_eq_zero_iff (p : PMF α) (a : α) : prob p a = 0 ↔ p a = 0 :=
  (ENNReal.toReal_eq_zero_iff (p a)).trans (or_iff_left (p.apply_ne_top a))

lemma prob_pos_iff (p : PMF α) (a : α) : 0 < prob p a ↔ p a ≠ 0 :=
  ENNReal.toReal_pos_iff.trans ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.2 h, p.apply_lt_top a⟩⟩

lemma prob_ne_zero_iff (p : PMF α) (a : α) : prob p a ≠ 0 ↔ p a ≠ 0 :=
  not_congr (prob_eq_zero_iff p a)

@[scoped ext]
lemma pmf_ext_prob {p q : PMF α} (h : ∀ a : α, prob p a = prob q a) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).1 (h a)

/-- Full-support predicate `∀ a, P a > 0` for a discrete distribution `P`. -/
def IsFullSupport (p : PMF α) : Prop := ∀ a : α, 0 < prob p a

lemma isFullSupport_iff (p : PMF α) : IsFullSupport p ↔ ∀ a : α, 0 < prob p a := Iff.rfl

lemma IsFullSupport.pos {p : PMF α} (hp : IsFullSupport p) (a : α) : 0 < prob p a := hp a

lemma IsFullSupport.ne_zero {p : PMF α} (hp : IsFullSupport p) (a : α) : prob p a ≠ 0 :=
  (hp a).ne'

end BaseProb

@[simp]
lemma sum_prob_eq_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, prob p a = 1 := by
  simp_rw [prob_def]
  exact p.sum_toReal_eq_one

/-- Construct a `PMF α` from real-valued nonnegative weights summing to `1`. -/
def pmfOfReal {α : Type*} [Fintype α] (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) :
    PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (f a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hf0 a, hf1, ENNReal.ofReal_one])

@[simp, grind =]
lemma prob_pmfOfReal {α : Type*} [Fintype α] (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a)
    (hf1 : ∑ a, f a = 1) (a : α) : prob (pmfOfReal f hf0 hf1) a = f a := by
  rw [prob_def, pmfOfReal, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hf0 a)]

/-- Convex combination `(1 - t) p + t q` of two `PMF`s for `0 ≤ t ≤ 1`. -/
def pmfConvexComb {α : Type*} [Fintype α] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : PMF α) : PMF α :=
  pmfOfReal (fun a ↦ (1 - t) * prob p a + t * prob q a)
    (fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (prob_nonneg p a))
      (mul_nonneg ht0 (prob_nonneg q a)))
    (by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob_eq_one]
      ring)

@[simp, grind =]
lemma prob_pmfConvexComb {α : Type*} [Fintype α] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : PMF α) (a : α) :
    prob (pmfConvexComb t ht0 ht1 p q) a = (1 - t) * prob p a + t * prob q a := by
  rw [pmfConvexComb, prob_pmfOfReal]

@[simp, grind =]
lemma prob_map {α β : Type*} [Fintype α] [DecidableEq β] (p : PMF α) (f : α → β) (b : β) :
    prob (p.map f) b = ∑ a : α, if b = f a then prob p a else 0 := by
  rw [prob_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top a]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp [prob_def]

lemma prob_map_fst {α β : Type*} [Finite α] [Fintype β] (p : PMF (α × β)) (a : α) :
    prob (p.map Prod.fst) a = ∑ b : β, prob p (a, b) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [prob_def, p.map_fst_apply_fintype, ENNReal.toReal_sum fun b _ ↦ p.apply_ne_top _]
  rfl

lemma prob_map_snd {α β : Type*} [Fintype α] [Finite β] (p : PMF (α × β)) (b : β) :
    prob (p.map Prod.snd) b = ∑ a : α, prob p (a, b) := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [prob_def, p.map_snd_apply_fintype, ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top _]
  rfl

lemma prob_le_prob_map_fst {α β : Type*} [Finite α] [Finite β]
    (p : PMF (α × β)) (a : α) (b : β) :
    prob p (a, b) ≤ prob (p.map Prod.fst) a := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [prob_map_fst]
  exact Finset.single_le_sum (fun b' _ ↦ prob_nonneg p (a, b')) (Finset.mem_univ b)

lemma prob_le_prob_map_snd {α β : Type*} [Finite α] [Finite β]
    (p : PMF (α × β)) (a : α) (b : β) :
    prob p (a, b) ≤ prob (p.map Prod.snd) b := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [prob_map_snd]
  exact Finset.single_le_sum (fun a' _ ↦ prob_nonneg p (a', b)) (Finset.mem_univ a)

lemma prob_eq_zero_of_map_fst_eq_zero {α β : Type*} [Finite α] [Finite β]
    {p : PMF (α × β)} {a : α} (ha : prob (p.map Prod.fst) a = 0) (b : β) :
    prob p (a, b) = 0 :=
  le_antisymm ((prob_le_prob_map_fst p a b).trans_eq ha) (prob_nonneg p (a, b))

lemma prob_eq_zero_of_map_snd_eq_zero {α β : Type*} [Finite α] [Finite β]
    {p : PMF (α × β)} {b : β} (hb : prob (p.map Prod.snd) b = 0) (a : α) :
    prob p (a, b) = 0 :=
  le_antisymm ((prob_le_prob_map_snd p a b).trans_eq hb) (prob_nonneg p (a, b))

lemma prob_map_pos_of_pos {α β : Type*} [Finite α] {p : PMF α} {f : α → β} {a : α}
    (ha : 0 < prob p a) : 0 < prob (p.map f) (f a) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hle : prob p a ≤ prob (p.map f) (f a) := by
    rw [prob_map]
    simpa using Finset.single_le_sum
      (f := fun a' ↦ if f a = f a' then prob p a' else 0)
      (fun a' _ ↦ by split_ifs <;> [exact prob_nonneg p a'; exact le_rfl])
      (Finset.mem_univ a)
  exact lt_of_lt_of_le ha hle

lemma prob_map_injective {α β : Type*} [Finite α]
    (p : PMF α) {f : α → β} (hf : Function.Injective f) (a : α) :
    prob (p.map f) (f a) = prob p a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  simp [prob_map, hf.eq_iff]

lemma prob_eq_toMeasure_real {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (a : α) : p.toMeasure.real {a} = prob p a := by
  rw [Measure.real, p.toMeasure_apply_singleton _ (measurableSet_singleton _), prob_def]

lemma prob_map_eq_toMeasure_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → β) (hf : Measurable f) (b : β) :
    (p.toMeasure.map f).real {b} = prob (p.map f) b := by
  have hmap : p.toMeasure.map f = (p.map f).toMeasure := PMF.toMeasure_map f p hf
  rw [hmap, prob_eq_toMeasure_real]

section MetricAndCompactness

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Total `ℓ¹` distance `‖p - q‖₁ = ∑ a, |p a - q a|` between finite `PMF`s. -/
def pmfL1Dist (p q : PMF α) : ℝ := ∑ a : α, |prob p a - prob q a|

lemma pmfL1Dist_def (p q : PMF α) : pmfL1Dist p q = ∑ a : α, |prob p a - prob q a| := rfl

/-- Total variation distance `½ ‖p - q‖₁` between finite `PMF`s. -/
def pmfTVDist (p q : PMF α) : ℝ := (1 / 2 : ℝ) * pmfL1Dist p q

lemma pmfTVDist_def (p q : PMF α) : pmfTVDist p q = (1 / 2 : ℝ) * pmfL1Dist p q := rfl

/-- Bridge connecting `pmfTVDist` to `ProbabilityTheory.probTvDist` on `PMF.toMeasure`. -/
theorem pmfTVDist_eq_probTvDist [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) : pmfTVDist p q = probTvDist p.toMeasure q.toMeasure := by
  rw [pmfTVDist_def, pmfL1Dist_def, probTvDist_eq_half_sum_abs]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [prob_eq_toMeasure_real, prob_eq_toMeasure_real]

lemma pmfL1Dist_nonneg (p q : PMF α) : 0 ≤ pmfL1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma pmfL1Dist_self (p : PMF α) : pmfL1Dist p p = 0 := by
  simp [pmfL1Dist]

lemma pmfL1Dist_comm (p q : PMF α) : pmfL1Dist p q = pmfL1Dist q p :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

lemma pmfL1Dist_triangle (p q r : PMF α) :
    pmfL1Dist p r ≤ pmfL1Dist p q + pmfL1Dist q r := by
  rw [pmfL1Dist, pmfL1Dist, pmfL1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ abs_sub_le (prob p a) (prob q a) (prob r a)

lemma pmfL1Dist_eq_zero_iff {p q : PMF α} : pmfL1Dist p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ pmf_ext_prob fun a ↦ ?_, fun h ↦ h ▸ pmfL1Dist_self p⟩
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ abs_nonneg (prob p x - prob q x)).1 h
    a (Finset.mem_univ a)
  exact sub_eq_zero.1 (abs_eq_zero.1 ha)

lemma pmfL1Dist_le_two (p q : PMF α) : pmfL1Dist p q ≤ 2 := by
  calc pmfL1Dist p q = ∑ a : α, |prob p a - prob q a| := rfl
    _ ≤ ∑ a : α, (prob p a + prob q a) :=
      Finset.sum_le_sum fun a _ ↦ (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (prob_nonneg p a), abs_of_nonneg (prob_nonneg q a)])
    _ = (∑ a : α, prob p a) + ∑ a : α, prob q a := Finset.sum_add_distrib
    _ = 2 := by rw [sum_prob_eq_one, sum_prob_eq_one]; norm_num

lemma pmfTVDist_le_one (p q : PMF α) : pmfTVDist p q ≤ 1 := by
  rw [pmfTVDist]; linarith [pmfL1Dist_le_two p q]

lemma pmfTVDist_nonneg (p q : PMF α) : 0 ≤ pmfTVDist p q :=
  mul_nonneg (by norm_num) (pmfL1Dist_nonneg p q)

lemma pmfTVDist_comm (p q : PMF α) : pmfTVDist p q = pmfTVDist q p := by
  rw [pmfTVDist, pmfTVDist, pmfL1Dist_comm]

lemma pmfTVDist_eq_zero_iff {p q : PMF α} : pmfTVDist p q = 0 ↔ p = q := by
  rw [pmfTVDist, mul_eq_zero, or_iff_right (by norm_num), pmfL1Dist_eq_zero_iff]

lemma pmfL1Dist_pmfConvexComb_left (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : PMF α) :
    pmfL1Dist (pmfConvexComb t ht0 ht1 p q) p = t * pmfL1Dist p q := by
  rw [pmfL1Dist, pmfL1Dist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [prob_pmfConvexComb, show ((1 - t) * prob p a + t * prob q a) - prob p a =
      t * (prob q a - prob p a) by ring, abs_mul, abs_of_nonneg ht0, abs_sub_comm]

lemma pmfL1Dist_pmfConvexComb_right (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : PMF α) :
    pmfL1Dist (pmfConvexComb t ht0 ht1 p q) q = (1 - t) * pmfL1Dist p q := by
  rw [pmfL1Dist, pmfL1Dist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [prob_pmfConvexComb, show ((1 - t) * prob p a + t * prob q a) - prob q a =
      (1 - t) * (prob p a - prob q a) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]

/-- Data processing inequality for `pmfL1Dist`: pushforward along `f : α → β` contracts `‖·‖₁`. -/
lemma pmfL1Dist_map_le (p q : PMF α) (f : α → β) :
    pmfL1Dist (p.map f) (q.map f) ≤ pmfL1Dist p q := by
  classical
  rw [pmfL1Dist, pmfL1Dist]
  have hterm : ∀ b : β, |prob (p.map f) b - prob (q.map f) b| ≤
      ∑ a : α, if b = f a then |prob p a - prob q a| else 0 := fun b ↦ by
    have hsub : prob (p.map f) b - prob (q.map f) b =
        ∑ a : α, if b = f a then prob p a - prob q a else 0 := by
      rw [prob_map, prob_map, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    split_ifs <;> simp
  calc ∑ b : β, |prob (p.map f) b - prob (q.map f) b|
      ≤ ∑ b : β, ∑ a : α, if b = f a then |prob p a - prob q a| else 0 :=
        Finset.sum_le_sum fun b _ ↦ hterm b
    _ = ∑ a : α, ∑ b : β, if b = f a then |prob p a - prob q a| else 0 := Finset.sum_comm
    _ = ∑ a : α, |prob p a - prob q a| :=
        Finset.sum_congr rfl fun a _ ↦ by simp

lemma pmfTVDist_map_le (p q : PMF α) (f : α → β) :
    pmfTVDist (p.map f) (q.map f) ≤ pmfTVDist p q := by
  rw [pmfTVDist, pmfTVDist]
  exact mul_le_mul_of_nonneg_left (pmfL1Dist_map_le p q f) (by norm_num)

/-- Canonical `ℓ¹` metric on `PMF α` inducing the simplex topology on finite alphabets. -/
scoped instance instMetricSpacePMF : MetricSpace (PMF α) where
  dist := pmfL1Dist
  dist_self := pmfL1Dist_self
  dist_comm := pmfL1Dist_comm
  dist_triangle := pmfL1Dist_triangle
  eq_of_dist_eq_zero := pmfL1Dist_eq_zero_iff.1

lemma dist_pmf_eq (p q : PMF α) : dist p q = pmfL1Dist p q := rfl

lemma abs_prob_sub_le_dist (p q : PMF α) (a : α) : |prob p a - prob q a| ≤ dist p q :=
  Finset.single_le_sum (f := fun x : α ↦ |prob p x - prob q x|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)

lemma tendsto_sum_univ {ι X M : Type*} [Fintype ι] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {l : Filter X} {f : ι → X → M} {b : ι → M}
    (hf : ∀ i, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun x ↦ ∑ i : ι, f i x) l (nhds (∑ i : ι, b i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i _ hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

lemma tendsto_iff_forall_prob_tendsto {ι : Type*} {l : Filter ι} {u : ι → PMF α} {p : PMF α} :
    Tendsto u l (nhds p) ↔ ∀ a : α, Tendsto (fun i ↦ prob (u i) a) l (nhds (prob p a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine ⟨fun h a ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_, fun h ↦ ?_⟩
  · exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ abs_prob_sub_le_dist (u i) p a) h
  · simp_rw [dist_pmf_eq, pmfL1Dist]
    simpa only [Finset.sum_const_zero, Real.norm_eq_abs] using
      tendsto_sum_univ fun a ↦ tendsto_iff_norm_sub_tendsto_zero.1 (h a)

@[fun_prop]
lemma continuous_prob (a : α) : Continuous (fun p : PMF α ↦ prob p a) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_forall_prob_tendsto.1 continuous_id.continuousAt a

@[scoped fun_prop]
lemma continuous_pmf_map (f : α → β) : Continuous (fun p : PMF α ↦ p.map f) := by
  classical
  refine continuous_iff_continuousAt.2 fun _ ↦ tendsto_iff_forall_prob_tendsto.2 fun b ↦ ?_
  simp_rw [prob_map]
  refine tendsto_sum_univ fun a ↦ ?_
  by_cases hba : b = f a
  · simp_rw [ite_eq_left hba]
    exact (continuous_prob a).continuousAt
  · simp_rw [ite_eq_right hba]
    exact continuous_const.continuousAt

/-- The full-support locus `{p : PMF α | IsFullSupport p}` is open in `PMF α`. -/
lemma isOpen_isFullSupport : IsOpen { p : PMF α | IsFullSupport p } := by
  have heq : { p : PMF α | IsFullSupport p } = ⋂ a : α, { p : PMF α | 0 < prob p a } := by
    ext p; simp [IsFullSupport]
  rw [heq]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const (continuous_prob a)

private lemma isClosed_simplexFun (γ : Type*) [Fintype γ] :
    IsClosed { f : γ → ℝ | (∀ a, 0 ≤ f a) ∧ ∑ a, f a = 1 } := by
  have h1 : IsClosed { f : γ → ℝ | ∀ a, 0 ≤ f a } := by
    have heq : { f : γ → ℝ | ∀ a, 0 ≤ f a } = ⋂ a : γ, { f : γ → ℝ | (0 : ℝ) ≤ f a } := by
      ext f; simp
    rw [heq]
    exact isClosed_iInter fun a : γ ↦
      isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply a)
  have h2 : IsClosed { f : γ → ℝ | ∑ a : γ, f a = 1 } :=
    isClosed_eq
      (continuous_iff_continuousAt.2 fun _ ↦
        tendsto_sum_univ fun a ↦ (continuous_apply a).continuousAt)
      (continuous_const (y := (1 : ℝ)))
  exact h1.inter h2

lemma isCompact_setOf_prob (s : Set (PMF α))
    (hs : IsClosed { f : α → ℝ | (∀ a, 0 ≤ f a) ∧ (∑ a, f a = 1) ∧
      ∃ p ∈ s, ∀ a, prob p a = f a }) :
    IsCompact s := by
  have himg : s = (fun f : { f : α → ℝ // (∀ a, 0 ≤ f a) ∧ (∑ a, f a = 1) } ↦
      pmfOfReal f.1 f.2.1 f.2.2) '' { f | ∃ p ∈ s, ∀ a, prob p a = f.1 a } := by
    ext p
    refine ⟨fun hp ↦ ⟨⟨fun a ↦ prob p a, fun a ↦ prob_nonneg p a, sum_prob_eq_one p⟩,
      ⟨p, hp, fun _ ↦ rfl⟩, pmf_ext_prob fun a ↦ prob_pmfOfReal _ _ _ a⟩, ?_⟩
    rintro ⟨f, ⟨p, hp, hpf⟩, rfl⟩
    have hpeq : p = pmfOfReal f.1 f.2.1 f.2.2 :=
      pmf_ext_prob fun a ↦ (hpf a).trans (prob_pmfOfReal _ _ _ a).symm
    dsimp only
    rw [← hpeq]
    exact hp
  rw [himg]
  have hcomp_univ : IsCompact { f : α → ℝ | (∀ a, 0 ≤ f a) ∧ ∑ a, f a = 1 } :=
    IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1)
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) (isClosed_simplexFun α) fun f ⟨hf0, hf1⟩ a _ ↦
      ⟨hf0 a, hf1 ▸ Finset.single_le_sum (fun x _ ↦ hf0 x) (Finset.mem_univ a)⟩
  have hcomp_sub : IsCompact { f : α → ℝ | (∀ a, 0 ≤ f a) ∧ (∑ a, f a = 1) ∧
      ∃ p ∈ s, ∀ a, prob p a = f a } :=
    IsCompact.of_isClosed_subset hcomp_univ hs fun f ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩
  have hcomp_sub' : IsCompact { f : { f : α → ℝ // (∀ a, 0 ≤ f a) ∧ (∑ a, f a = 1) } |
      ∃ p ∈ s, ∀ a, prob p a = f.1 a } := by
    rw [Subtype.isCompact_iff]
    convert hcomp_sub using 1
    ext f
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
    tauto
  refine hcomp_sub'.image ?_
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_forall_prob_tendsto]
  intro a
  simp_rw [prob_pmfOfReal]
  exact ((continuous_apply a).comp continuous_subtype_val).continuousAt

/-- Compactness of the probability simplex `PMF α` on any finite alphabet `α`. -/
scoped instance instCompactSpacePMF : CompactSpace (PMF α) where
  isCompact_univ := by
    refine isCompact_setOf_prob Set.univ ?_
    have heq : { f : α → ℝ | (∀ a, 0 ≤ f a) ∧ (∑ a, f a = 1) ∧
        ∃ p ∈ (Set.univ : Set (PMF α)), ∀ a, prob p a = f a } =
        { f : α → ℝ | (∀ a, 0 ≤ f a) ∧ ∑ a, f a = 1 } := by
      ext f
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2,
        ⟨pmfOfReal f h1 h2, Set.mem_univ _, fun a ↦ prob_pmfOfReal f h1 h2 a⟩⟩⟩
    rw [heq]
    exact isClosed_simplexFun α

end MetricAndCompactness

end Papers.arxiv_2204_10982
