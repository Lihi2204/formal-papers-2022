module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13695.DirectVisitProb

import PaperLib.Probability.BranchingProcess.Extinction
import TauCeti.Probability.Independence.InfinitePi

/-!
# Renewal Recursion and Phase Implications for the Oriented Frog Model

Formalization of the oriented ray activation probabilities $u_n(p, d)$, the renewal recursion
(`\eqref{eq:popov_at_n}`), the subcritical union bound (`\eqref{eq:lower_implication}`), and the
supercritical embedded Galton–Watson survival argument (`\eqref{eq:implication_upper}`) from
Subsection 3.2 of Sandro Gallo and Caio Pena, *Critical Parameter of the Frog Model on Homogeneous
Trees with Geometric Lifetime* (`arXiv:2206.13695`).

## Main declarations

- `Papers.arxiv_2206_13695.orientedRayProb`: oriented activation probability
  $u_n(p, d) := \mathbb{P}_p(o \rightsquigarrow x_n)$ along the canonical ray `rayVertex d n`.
- `Papers.arxiv_2206_13695.orientedRayProb_succ`: renewal recursion (`\eqref{eq:popov_at_n}`)
  $u_{n+1} = \sum_{k=1}^{n+1} r^k \prod_{i=1}^{k-1} (1 - r^i)\, u_{n+1-k}$.
- `Papers.arxiv_2206_13695.
  measureReal_orientedFrogSurvives_eq_zero_of_tendsto_mul_orientedRayProb`
  (`\eqref{eq:lower_implication}`): $d^n u_n(p, d) \to 0$ implies
  $\mathbb{P}_p(\text{oriented survival}) = 0$.
- `Papers.arxiv_2206_13695.measureReal_orientedFrogSurvives_pos_of_exists_one_lt`:
  supercritical implication (`\eqref{eq:implication_upper}`): $\exists N \ge 1,\; d^N u_N(p, d) > 1$
  implies $\mathbb{P}_p(\text{oriented survival}) > 0$ via embedded Galton–Watson block domination.

## Source correspondence

`arxiv.tex`:
- Subsection 3.2 (`\eqref{eq:popov_at_n}`, `\eqref{eq:lower_implication}`, and
  `\eqref{eq:implication_upper}`): `Papers.arxiv_2206_13695.orientedRayProb`,
  `Papers.arxiv_2206_13695.orientedRayProb_succ`,
  `Papers.arxiv_2206_13695.
  measureReal_orientedFrogSurvives_eq_zero_of_tendsto_mul_orientedRayProb`,
  `Papers.arxiv_2206_13695.measureReal_orientedFrogSurvives_pos_of_exists_one_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_13695

private instance instMeasurableSpaceRegularTreeBranch (d : ℕ) :
    MeasurableSpace (RegularTreeBranch d) := ⊤

private instance instDiscreteMeasurableSpaceRegularTreeBranch (d : ℕ) :
    DiscreteMeasurableSpace (RegularTreeBranch d) := ⟨fun _ ↦ trivial⟩

private lemma measureReal_biUnion_finset_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : (↑s : Set ι).PairwiseDisjoint f) (hmeas : ∀ i ∈ s, MeasurableSet (f i)) :
    μ.real (⋃ i ∈ s, f i) = ∑ i ∈ s, μ.real (f i) := by
  simp_rw [measureReal_def]
  rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]

private lemma measureReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-! ### 1. Oriented ray activation probability and renewal recursion (`\eqref{eq:popov_at_n}`) -/

section RenewalRecursion

/-- Oriented activation probability $u_n(p, d) := \mathbb{P}_p(o \rightsquigarrow x_n)$ along the
canonical ray `rayVertex d n`. -/
def orientedRayProb (d : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (frogMeasure d p).real {ω | OrientedActivatedBy d ω .base (rayVertex d n)}

/-- Unfolding lemma for `orientedRayProb`. -/
theorem orientedRayProb_def (d : ℕ) (p : ℝ) (n : ℕ) :
    orientedRayProb d p n =
      (frogMeasure d p).real {ω | OrientedActivatedBy d ω .base (rayVertex d n)} := rfl

/-- At $n = 0$, $u_0(p, d) = 1$. -/
@[simp]
theorem orientedRayProb_zero (d : ℕ) (p : ℝ) : orientedRayProb d p 0 = 1 := by
  have heq : {ω : FrogSample d | OrientedActivatedBy d ω .base (rayVertex d 0)} = Set.univ := by
    ext ω; simp only [rayVertex_zero, orientedActivatedBy_def, mem_ofPred_eq, Set.mem_univ,
      iff_true]
    exact Relation.ReflTransGen.refl
  rw [orientedRayProb_def, heq, probReal_univ]

/-- Nonnegativity of $u_n(p, d)$. -/
theorem orientedRayProb_nonneg (d : ℕ) (p : ℝ) (n : ℕ) : 0 ≤ orientedRayProb d p n :=
  measureReal_nonneg

private lemma measurableSet_orientedActivatedBy_local (d : ℕ) (u v : RegularTreeBranch d) :
    MeasurableSet {ω : FrogSample d | OrientedActivatedBy d ω u v} := by
  have heq : {ω : FrogSample d | OrientedActivatedBy d ω u v} =
      ⋃ n : ℕ, ⋃ path ∈ {p : Fin (n + 1) → RegularTreeBranch d | p 0 = u ∧ p (Fin.last n) = v},
        ⋂ i : Fin n, {ω | OrientedDirectVisits d ω (path i.castSucc) (path i.succ)} := by
    ext ω; simp only [orientedActivatedBy_def, mem_ofPred_eq, mem_iUnion, exists_prop, mem_iInter]
    constructor
    · intro hori; induction hori using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, fun _ ↦ v, ⟨rfl, rfl⟩, fun i ↦ Fin.elim0 i⟩
      | @head a b hab _ ih =>
        rcases ih with ⟨n, p, ⟨hp0, hplast⟩, hsteps⟩
        refine ⟨n + 1, Fin.cons a p, ⟨rfl, ?_⟩, fun i ↦ ?_⟩
        · simpa [Fin.cons_last] using hplast
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa [hp0] using hab
          · simpa using hsteps j
    · rintro ⟨n, p, ⟨hp0, hplast⟩, hsteps⟩
      have hreach : ∀ k (hk : k ≤ n), Relation.ReflTransGen (OrientedDirectVisits d ω) (p 0)
          (p ⟨k, Nat.lt_succ_of_le hk⟩) := by
        intro k hk
        induction k with
        | zero => exact Relation.ReflTransGen.refl
        | succ k ih =>
          exact (ih (Nat.le_of_succ_le hk)).tail (hsteps ⟨k, Nat.lt_of_succ_le hk⟩)
      rw [← hp0, ← hplast]; exact hreach n le_rfl
  rw [heq]; refine MeasurableSet.iUnion fun n ↦ ?_
  have : Countable (Fin (n + 1) → RegularTreeBranch d) := inferInstance
  refine MeasurableSet.biUnion (Set.to_countable _) fun path _ ↦ MeasurableSet.iInter fun i ↦ ?_
  by_cases hanc : StrictTreeAncestor (path i.castSucc) (path i.succ)
  · have hsub : {ω : FrogSample d | OrientedDirectVisits d ω (path i.castSucc) (path i.succ)} =
        {ω | DirectVisits d ω (path i.castSucc) (path i.succ)} := by
      ext ω; simp [orientedDirectVisits_iff, hanc]
    rw [hsub]; exact measurableSet_directVisits_local d _ _
  · have hsub : {ω : FrogSample d | OrientedDirectVisits d ω (path i.castSucc) (path i.succ)} =
        ∅ := by ext ω; simp [orientedDirectVisits_iff, hanc]
    rw [hsub]; exact MeasurableSet.empty

private lemma measureReal_iInter_disjoint_vertexSets {d : ℕ} (p : ℝ) :
    ∀ (m : ℕ) (V : Fin m → Set (RegularTreeBranch d)) (E : Fin m → Set (FrogSample d)),
      (Pairwise fun i j ↦ Disjoint (V i) (V j)) →
      (∀ b : Fin m, MeasurableSet (E b)) →
      (∀ b : Fin m, ∀ ω₁ ω₂ : FrogSample d,
        (∀ v ∈ V b, ω₁ v = ω₂ v) → (ω₁ ∈ E b ↔ ω₂ ∈ E b)) →
      (frogMeasure d p).real (⋂ b : Fin m, E b) = ∏ b : Fin m, (frogMeasure d p).real (E b)
  | 0, _, _, _, _, _ => by simp
  | m + 1, V, E, hdisj, hmeas, hdep => by
      classical
      have hinter_succ : (⋂ b : Fin (m + 1), E b) = E 0 ∩ ⋂ j : Fin m, E j.succ := by
        ext ω; simp [Fin.forall_fin_succ]
      rw [hinter_succ, Fin.prod_univ_succ]
      let S₀ : Set (RegularTreeBranch d) := V 0
      let S₁ : Set (RegularTreeBranch d) := ⋃ j : Fin m, V j.succ
      have hdisj01 : Disjoint S₀ S₁ :=
        Set.disjoint_iUnion_right.mpr fun j ↦ hdisj (Fin.succ_ne_zero j).symm
      let extFn (S : Set (RegularTreeBranch d)) (f : S → ℕ → StepOutcome d) : FrogSample d :=
        fun v ↦ if hv : v ∈ S then f ⟨v, hv⟩ else fun _ ↦ (false, ⟨0, Nat.succ_pos d⟩)
      have hext_meas (S : Set (RegularTreeBranch d)) : Measurable (extFn S) :=
        Measurable.of_eval fun v ↦ by
          by_cases hv : v ∈ S
          · simp only [extFn, hv, ↓reduceDIte]; fun_prop
          · simp only [extFn, hv, ↓reduceDIte]; exact measurable_const
      let B₀ : Set (S₀ → ℕ → StepOutcome d) := (extFn S₀) ⁻¹' (E 0)
      let B₁ : Set (S₁ → ℕ → StepOutcome d) := (extFn S₁) ⁻¹' (⋂ j : Fin m, E j.succ)
      have hpre₀ : E 0 = S₀.domRestrict ⁻¹' B₀ := by
        ext ω; simp only [B₀, Set.mem_preimage]
        exact hdep 0 ω (extFn S₀ fun v ↦ ω v.1) fun v hv ↦ by simp [extFn, S₀, hv]
      have hpre₁ : (⋂ j : Fin m, E j.succ) = S₁.domRestrict ⁻¹' B₁ := by
        ext ω; simp only [B₁, Set.mem_preimage, mem_iInter]
        refine forall_congr' fun j ↦ hdep j.succ ω (extFn S₁ fun v ↦ ω v.1) fun v hv ↦ ?_
        have hv' : v ∈ S₁ := Set.mem_iUnion.mpr ⟨j, hv⟩
        simp [extFn, hv']
      have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : RegularTreeBranch d ↦ Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)) hdisj01
      have hmul : (frogMeasure d p) (S₀.domRestrict ⁻¹' B₀ ∩ S₁.domRestrict ⁻¹' B₁) =
          (frogMeasure d p) (S₀.domRestrict ⁻¹' B₀) *
            (frogMeasure d p) (S₁.domRestrict ⁻¹' B₁) :=
        (ProbabilityTheory.IndepFun_iff _ _ _).mp hind _ _
          ⟨B₀, (hmeas 0).preimage (hext_meas S₀), rfl⟩
          ⟨B₁, (MeasurableSet.iInter fun j : Fin m ↦ hmeas j.succ).preimage (hext_meas S₁), rfl⟩
      rw [hpre₀, hpre₁, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, ← hpre₀, ← hpre₁,
        measureReal_iInter_disjoint_vertexSets p m (fun j ↦ V j.succ) (fun j ↦ E j.succ)
          (fun j₁ j₂ hne ↦ hdisj (Fin.succ_injective _ |>.ne hne))
          (fun j ↦ hmeas j.succ) (fun j ↦ hdep j.succ)]

private lemma orientedActivatedBy_dependsOn_ancestors {d : ℕ} (u v : RegularTreeBranch d)
    {ω₁ ω₂ : FrogSample d}
    (hagree : ∀ x ∈ {x : RegularTreeBranch d | IsTreeAncestor u x ∧ StrictTreeAncestor x v},
      ω₁ x = ω₂ x) :
    OrientedActivatedBy d ω₁ u v ↔ OrientedActivatedBy d ω₂ u v := by
  have himpl : ∀ (f g : FrogSample d),
      (∀ x, IsTreeAncestor u x → StrictTreeAncestor x v → f x = g x) →
      ∀ {a b : RegularTreeBranch d},
        OrientedActivatedBy d f a b → IsTreeAncestor u a → IsTreeAncestor b v →
        OrientedActivatedBy d g a b := by
    intro f g hfg a b hab hua hbv; induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy hyb ih =>
      have hy_anc : IsTreeAncestor y v := by
        have hstep : ∀ {z}, Relation.ReflTransGen (OrientedDirectVisits d f) z b →
            IsTreeAncestor z v := by
          intro z hzb; induction hzb using Relation.ReflTransGen.head_induction_on with
          | refl => exact hbv
          | @head p q hpq _ ih2 => exact isTreeAncestor_trans hpq.1.1 ih2
        exact hstep hyb
      have hx_strict : StrictTreeAncestor x v := by
        refine ⟨isTreeAncestor_trans hxy.1.1 hy_anc, fun heq ↦ ?_⟩
        subst heq; have h1 := depth_lt_of_strictTreeAncestor hxy.1
        have h2 := depth_le_of_isTreeAncestor hy_anc; omega
      have hxy' : OrientedDirectVisits d g x y := by
        rcases hxy with ⟨hanc, k, halive, hpos⟩
        refine ⟨hanc, k, fun s hs ↦ by simpa [hfg x hua hx_strict] using halive s hs, ?_⟩
        have heq_seq : frogWalkPos d f x k = frogWalkPos d g x k := by
          rw [← seqWalkPos_eq_frogWalkPos, ← seqWalkPos_eq_frogWalkPos, hfg x hua hx_strict]
        exact heq_seq ▸ hpos
      exact Relation.ReflTransGen.head hxy' (ih (isTreeAncestor_trans hua hxy.1.1))
  exact ⟨fun h ↦ himpl ω₁ ω₂ (fun x h1 h2 ↦ hagree x ⟨h1, h2⟩) h
      (isTreeAncestor_refl _) (isTreeAncestor_refl _),
    fun h ↦ himpl ω₂ ω₁ (fun x h1 h2 ↦ (hagree x ⟨h1, h2⟩).symm) h
      (isTreeAncestor_refl _) (isTreeAncestor_refl _)⟩

/-- **Renewal recursion for $u_n(p, d)$ (`\eqref{eq:popov_at_n}`)**: for every $d \ge 2$,
$p \in [0, 1]$, and $n \ge 0$,
$$u_{n+1} = \sum_{k=1}^{n+1} r^k \left(\prod_{i=1}^{k-1} (1 - r^i)\right) u_{n+1-k}.$$ -/
theorem orientedRayProb_succ {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    orientedRayProb d p (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (paramR d p) ^ k * (∏ i ∈ Finset.Ico 1 k, (1 - (paramR d p) ^ i)) *
          orientedRayProb d p (n + 1 - k) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let LastRenEvent (k : ℕ) : Set (FrogSample d) :=
    {ω | OrientedActivatedBy d ω .base (rayVertex d (n + 1 - k))} ∩
      {ω | DirectVisits d ω (rayVertex d (n + 1 - k)) (rayVertex d (n + 1))} ∩
      ⋂ i ∈ Finset.Ico 1 k,
        {ω | ¬ DirectVisits d ω (rayVertex d (n + 1 - k + i)) (rayVertex d (n + 1))}
  have hLR_meas (k : ℕ) : MeasurableSet (LastRenEvent k) :=
    ((measurableSet_orientedActivatedBy_local d .base (rayVertex d (n + 1 - k))).inter
      (measurableSet_directVisits_local d (rayVertex d (n + 1 - k)) (rayVertex d (n + 1)))).inter
      (Finset.measurableSet_biInter _ fun i _ ↦
        (measurableSet_directVisits_local d
          (rayVertex d (n + 1 - k + i)) (rayVertex d (n + 1))).compl)
  have hLR_disj : (↑(Finset.Icc 1 (n + 1)) : Set ℕ).PairwiseDisjoint LastRenEvent := by
    intro k₁ hk₁ k₂ hk₂ hk_ne; simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
    rw [Function.onFun, Set.disjoint_left]; intro ω hs₁ hs₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hnot := Set.mem_iInter₂.mp hs₂.2 (k₂ - k₁) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [show n + 1 - k₂ + (k₂ - k₁) = n + 1 - k₁ by omega] at hnot; exact hnot hs₁.1.2
    · exact hk_ne rfl
    · have hnot := Set.mem_iInter₂.mp hs₁.2 (k₁ - k₂) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [show n + 1 - k₁ + (k₁ - k₂) = n + 1 - k₂ by omega] at hnot; exact hnot hs₂.1.2
  have hLR_union : {ω : FrogSample d | OrientedActivatedBy d ω .base (rayVertex d (n + 1))} =
      ⋃ k ∈ Finset.Icc 1 (n + 1), LastRenEvent k := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_Icc, LastRenEvent,
      mem_inter_iff, mem_iInter, Finset.mem_Ico]; constructor
    · intro hori
      have hlast_step : ∃ j < n + 1, OrientedActivatedBy d ω .base (rayVertex d j) ∧
          DirectVisits d ω (rayVertex d j) (rayVertex d (n + 1)) := by
        rcases Relation.ReflTransGen.cases_tail hori with heq | ⟨u, hbu, hstep⟩
        · have hdep := congrArg RegularTreeBranch.depth heq; simp [depth_rayVertex hd1] at hdep
        · have hu_eq := eq_rayVertex_of_isTreeAncestor_rayVertex hd1 hstep.1.1
          have hu_lt : u.depth < n + 1 := by
            have := depth_lt_of_strictTreeAncestor hstep.1; simpa [depth_rayVertex hd1] using this
          exact ⟨u.depth, hu_lt, hu_eq ▸ hbu, hu_eq ▸ hstep.2⟩
      let cand : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦
        OrientedActivatedBy d ω .base (rayVertex d j) ∧
          DirectVisits d ω (rayVertex d j) (rayVertex d (n + 1))
      have hcand_ne : cand.Nonempty := by
        rcases hlast_step with ⟨j, hj, h1, h2⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1, h2⟩⟩
      let jMax := cand.max' hcand_ne
      obtain ⟨hjMax_rng, hori_jMax, hvis_jMax⟩ := Finset.mem_filter.mp (cand.max'_mem hcand_ne)
      have hjMax_lt : jMax < n + 1 := Finset.mem_range.mp hjMax_rng
      have hsub_eq : n + 1 - (n + 1 - jMax) = jMax := by omega
      refine ⟨n + 1 - jMax, ⟨by omega, by omega⟩, ⟨by rwa [hsub_eq], by rwa [hsub_eq]⟩,
        fun i hi hvisit ↦ ?_⟩
      have hvisit' : DirectVisits d ω (rayVertex d (jMax + i)) (rayVertex d (n + 1)) := by
        rwa [hsub_eq] at hvisit
      have hcand_m : jMax + i ∈ cand := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, hvisit'⟩
        refine hori_jMax.tail ⟨(strictTreeAncestor_rayVertex_iff hd1).mpr (by omega), ?_⟩
        obtain ⟨m₀, hm₀_le, hm₀_pos⟩ := exists_le_frogWalkPos_eq_of_sep (d := d) ω
          (u := rayVertex d jMax) (x := rayVertex d (jMax + i))
          (k := Classical.choose hvis_jMax) (by
            rw [(Classical.choose_spec hvis_jMax).2]
            have h1 := (isTreeAncestor_rayVertex_iff hd1 (m := jMax + i) (n := jMax)).mp
            have h2 := (isTreeAncestor_rayVertex_iff hd1 (m := jMax + i) (n := n + 1)).mpr
              (by omega)
            exact ⟨fun h ↦ False.elim (by have := h1 h; omega), fun hnot ↦ False.elim (hnot h2)⟩)
        exact ⟨m₀, fun s hs ↦ (Classical.choose_spec hvis_jMax).1 s (hs.trans_le hm₀_le), hm₀_pos⟩
      have hle := Finset.le_max' cand _ hcand_m; omega
    · rintro ⟨k, hk, ⟨hori_pre, hvis⟩, _⟩
      exact hori_pre.tail ⟨(strictTreeAncestor_rayVertex_iff hd1).mpr (by omega), hvis⟩
  have hLR_prob (k : ℕ) (hk : k ∈ Finset.Icc 1 (n + 1)) :
      (frogMeasure d p).real (LastRenEvent k) =
        (paramR d p) ^ k * (∏ i ∈ Finset.Ico 1 k, (1 - (paramR d p) ^ i)) *
          orientedRayProb d p (n + 1 - k) := by
    simp only [Finset.mem_Icc] at hk
    let V (b : Fin (k + 1)) : Set (RegularTreeBranch d) :=
      Fin.cases {x : RegularTreeBranch d | StrictTreeAncestor x (rayVertex d (n + 1 - k))}
        (fun i : Fin k ↦ {rayVertex d (n + 1 - k + i.val)}) b
    let E (b : Fin (k + 1)) : Set (FrogSample d) :=
      Fin.cases {ω | OrientedActivatedBy d ω .base (rayVertex d (n + 1 - k))}
        (fun i : Fin k ↦ if i.val = 0 then
            {ω | DirectVisits d ω (rayVertex d (n + 1 - k)) (rayVertex d (n + 1))}
          else
            {ω | ¬ DirectVisits d ω (rayVertex d (n + 1 - k + i.val)) (rayVertex d (n + 1))}) b
    have hV_disj : Pairwise fun b₁ b₂ ↦ Disjoint (V b₁) (V b₂) := by
      intro b₁ b₂ hne; revert hne
      refine Fin.cases ?_ (fun i₁ ↦ ?_) b₁ <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) b₂
      · exact fun h ↦ (h rfl).elim
      · intro _; dsimp only [V, Fin.cases_zero, Fin.cases_succ]; rw [Set.disjoint_singleton_right]
        intro hanc; have hdep := depth_lt_of_strictTreeAncestor hanc
        simp [depth_rayVertex hd1] at hdep
      · intro _; dsimp only [V, Fin.cases_zero, Fin.cases_succ]; rw [Set.disjoint_singleton_left]
        intro hanc; have hdep := depth_lt_of_strictTreeAncestor hanc
        simp [depth_rayVertex hd1] at hdep
      · intro hne; dsimp only [V, Fin.cases_succ]; rw [Set.disjoint_singleton]; intro heq
        have hdep := congrArg RegularTreeBranch.depth heq; simp [depth_rayVertex hd1] at hdep
        exact hne (congrArg Fin.succ (Fin.ext (by omega)))
    have hE_meas (b : Fin (k + 1)) : MeasurableSet (E b) := by
      refine Fin.cases (measurableSet_orientedActivatedBy_local d _ _) (fun i ↦ ?_) b
      dsimp only [E, Fin.cases_succ]; split_ifs
      · exact measurableSet_directVisits_local d _ _
      · exact (measurableSet_directVisits_local d _ _).compl
    have hE_dep (b : Fin (k + 1)) (ω₁ ω₂ : FrogSample d)
        (hagree : ∀ v ∈ V b, ω₁ v = ω₂ v) : ω₁ ∈ E b ↔ ω₂ ∈ E b := by
      revert hagree; refine Fin.cases ?_ (fun i ↦ ?_) b
      · intro hagree; dsimp only [E, V, Fin.cases_zero] at hagree ⊢
        exact orientedActivatedBy_dependsOn_ancestors .base _ fun x hx ↦ hagree x hx.2
      · intro hagree; dsimp only [E, V, Fin.cases_succ] at hagree ⊢
        have hv : ω₁ (rayVertex d (n + 1 - k + i.val)) =
            ω₂ (rayVertex d (n + 1 - k + i.val)) := hagree _ (Set.mem_singleton _)
        split_ifs with hi0
        · simp only [hi0, Nat.add_zero] at hv
          simp only [directVisits_iff, frogAliveBefore_iff, ← seqWalkPos_eq_frogWalkPos,
            mem_ofPred_eq] at hv ⊢
          rw [hv]
        · simp only [directVisits_iff, frogAliveBefore_iff, ← seqWalkPos_eq_frogWalkPos,
            mem_ofPred_eq] at hv ⊢
          rw [hv]
    have hinter_eq : LastRenEvent k = ⋂ b : Fin (k + 1), E b := by
      ext ω; simp only [LastRenEvent, mem_inter_iff, mem_iInter, Finset.mem_Ico]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ b; refine Fin.cases h1 (fun i ↦ ?_) b
        dsimp only [E, Fin.cases_succ]; split_ifs with hi0
        · exact h2
        · exact h3 i.val ⟨by omega, i.isLt⟩
      · intro hall; have hall1 : ω ∈ E (⟨1, by omega⟩ : Fin (k + 1)) := hall ⟨1, by omega⟩
        rw [show (⟨1, by omega⟩ : Fin (k + 1)) = (⟨0, by omega⟩ : Fin k).succ from rfl] at hall1
        simp only [E, Fin.cases_succ, ↓reduceIte, mem_ofPred_eq] at hall1
        refine ⟨⟨hall 0, hall1⟩, fun i hi ↦ ?_⟩
        have hi' : ω ∈ E (⟨i, by omega⟩ : Fin k).succ := hall ⟨i + 1, by omega⟩
        have hne0 : (⟨i, by omega⟩ : Fin k).val ≠ 0 := by dsimp; omega
        simpa [E, hne0] using hi'
    rw [hinter_eq, measureReal_iInter_disjoint_vertexSets p (k + 1) V E hV_disj hE_meas hE_dep,
      Fin.prod_univ_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rw [Fin.prod_univ_succ]
    have h0_prob : (frogMeasure d p).real (E 0) = orientedRayProb d p (n + 1 - (m + 1)) := rfl
    have h1_prob : (frogMeasure d p).real (E (Fin.succ 0)) = (paramR d p) ^ (m + 1) := by
      have heq0 : E (Fin.succ 0) =
          {ω | DirectVisits d ω (rayVertex d (n + 1 - (m + 1))) (rayVertex d (n + 1))} := by
        dsimp only [E, Fin.cases_succ]; simp
      rw [heq0, measureReal_directVisits_eq_paramR_pow hd hp,
        treeDist_rayVertex_of_le hd1 (by omega : n + 1 - (m + 1) ≤ n + 1)]; congr 1; omega
    have hrest : (∏ j : Fin m, (frogMeasure d p).real (E (Fin.succ j.succ))) =
          ∏ i ∈ Finset.Ico 1 (m + 1), (1 - (paramR d p) ^ i) := by
      have hprod_fin : (∏ j : Fin m, (frogMeasure d p).real (E (Fin.succ j.succ))) =
            ∏ j ∈ Finset.range m, (1 - (paramR d p) ^ (m - j)) := by
        rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne0 : (j.succ : Fin (m + 1)).val ≠ 0 := Nat.succ_ne_zero j.val
        have heqj : E (Fin.succ j.succ) =
            {ω | ¬ DirectVisits d ω (rayVertex d (n + 1 - (m + 1) + (j.val + 1)))
              (rayVertex d (n + 1))} := by dsimp only [E, Fin.cases_succ]; simp
        have hmeas_j := measurableSet_directVisits_local d
          (rayVertex d (n + 1 - (m + 1) + (j.val + 1))) (rayVertex d (n + 1))
        rw [heqj, ← Set.compl_ofPred, measureReal_compl_eq_one_sub (frogMeasure d p) hmeas_j,
          measureReal_directVisits_eq_paramR_pow hd hp,
          treeDist_rayVertex_of_le hd1 (by omega : n + 1 - (m + 1) + (j.val + 1) ≤ n + 1)]
        congr 2; omega
      rw [hprod_fin]; refine Finset.prod_bij (fun (j : ℕ) (_ : j ∈ Finset.range m) ↦ m - j)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by simp at hj; omega, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨m - i, Finset.mem_range.mpr (by simp at hi; omega), by simp at hi; omega⟩)
        (fun _ _ ↦ rfl)
    rw [h0_prob, h1_prob, hrest]
    have hsub_eq : n + 1 - (m + 1) = n - m := Nat.succ_sub_succ_eq_sub n m
    simp only [Nat.succ_eq_add_one, hsub_eq]; ring
  rw [orientedRayProb_def, hLR_union,
    measureReal_biUnion_finset_eq_sum (frogMeasure d p) _ _ hLR_disj fun k _ ↦ hLR_meas k]
  exact Finset.sum_congr rfl fun k hk ↦ hLR_prob k hk

end RenewalRecursion

/-! ### 2. Subcritical union bound (`\eqref{eq:lower_implication}`) and supercritical
Galton–Watson survival (`\eqref{eq:implication_upper}`) -/

section PhaseImplications

private def sphereVertices (d : ℕ) : ℕ → Finset (RegularTreeBranch d)
  | 0 => {.base}
  | n + 1 => (Finset.univ : Finset (Fin (d + 1) × (Fin n → Fin d))).image fun q ↦
      .branch q.1 (List.ofFn q.2)

private lemma mem_sphereVertices_iff {d n : ℕ} {v : RegularTreeBranch d} :
    v ∈ sphereVertices d n ↔ v.depth = n := by
  cases n with
  | zero => cases v <;> simp [sphereVertices]
  | succ n =>
    cases v with
    | base => simp [sphereVertices]
    | branch j l =>
      simp only [sphereVertices, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
        RegularTreeBranch.branch.injEq, RegularTreeBranch.depth_branch, Nat.add_right_cancel_iff]
      refine ⟨fun ⟨_, f, hf⟩ ↦ by rw [← hf.2]; simp, fun hlen ↦ ?_⟩
      exact ⟨j, fun i ↦ l.get (i.cast hlen.symm), rfl,
        List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ by simp⟩

private lemma card_sphereVertices_le {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    (sphereVertices d n).card ≤ 2 * d ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [sphereVertices]
  calc ((Finset.univ : Finset (Fin (d + 1) × (Fin m → Fin d))).image _).card
      ≤ (Finset.univ : Finset (Fin (d + 1) × (Fin m → Fin d))).card := Finset.card_image_le
    _ = (d + 1) * d ^ m := by simp
    _ ≤ (2 * d) * d ^ m := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * d ^ (m + 1) := by rw [pow_succ']; ring

private lemma isTreeAncestor_aut_of_fix_base {d : ℕ}
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (hbase : φ .base = .base) {u v : RegularTreeBranch d} :
    IsTreeAncestor (φ u) (φ v) ↔ IsTreeAncestor u v := by
  suffices hfwd : ∀ (ψ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d),
      ψ .base = .base → ∀ a b, IsTreeAncestor a b → IsTreeAncestor (ψ a) (ψ b) by
    exact ⟨fun h ↦ by
      simpa using hfwd φ.symm (φ.symm_apply_eq.mpr hbase.symm) (φ u) (φ v) h, hfwd φ hbase u v⟩
  intro ψ hψ a b hab
  have hdep (x : RegularTreeBranch d) : (ψ x).depth = x.depth := by
    have h1 : (regularTreeBranchGraph d).dist .base (ψ x) =
        (regularTreeBranchGraph d).dist .base x := by
      conv_lhs => rw [← hψ]
      rw [ψ.dist_eq]
    simpa [dist_base_regularTreeBranchGraph_eq_depth] using h1
  cases a with
  | base => rw [hψ]; exact isTreeAncestor_base_left _
  | branch j₁ l₁ =>
    cases b with
    | base => exact False.elim hab
    | branch j₂ l₂ =>
      rcases hab with ⟨rfl, p, rfl⟩
      induction p with
      | nil => exact isTreeAncestor_refl _
      | cons c t ih =>
        have hadj' := ψ.map_rel_iff.mpr (regularTreeBranchGraph_adj.mpr (Or.inl rfl) :
          (regularTreeBranchGraph d).Adj (.branch j₁ (t ++ l₁)) (.branch j₁ (c :: (t ++ l₁))))
        refine isTreeAncestor_trans ih ?_
        rcases regularTreeBranchGraph_adj.mp hadj' with hpar | hpar
        · exact (parent_imp_isTreeAncestor_and_depth hpar).1
        · have hdep_lt := (parent_imp_isTreeAncestor_and_depth hpar).2
          have h1 := hdep (.branch j₁ (t ++ l₁)); have h2 := hdep (.branch j₁ (c :: (t ++ l₁)))
          simp at h1 h2; omega

private lemma orientedActivatedBy_autSampleMap_iff {d : ℕ}
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (hbase : φ .base = .base) (ω : FrogSample d) (u v : RegularTreeBranch d) :
    OrientedActivatedBy d (autSampleMap d φ ω) (φ u) (φ v) ↔ OrientedActivatedBy d ω u v := by
  have hstrict (a b : RegularTreeBranch d) :
      StrictTreeAncestor (φ a) (φ b) ↔ StrictTreeAncestor a b := by
    simp [strictTreeAncestor_iff, isTreeAncestor_aut_of_fix_base φ hbase, φ.injective.eq_iff]
  constructor
  · intro h
    have himpl : ∀ a b, OrientedActivatedBy d (autSampleMap d φ ω) a b →
        OrientedActivatedBy d ω (φ.symm a) (φ.symm b) := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hxy _ ih =>
        refine Relation.ReflTransGen.head ⟨?_, ?_⟩ ih
        · rw [← hstrict, RelIso.apply_symm_apply, RelIso.apply_symm_apply]; exact hxy.1
        · rw [← directVisits_autSampleMap_iff d φ, RelIso.apply_symm_apply, RelIso.apply_symm_apply]
          exact hxy.2
    simpa using himpl (φ u) (φ v) h
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih =>
      exact Relation.ReflTransGen.head
        ⟨(hstrict x y).mpr hxy.1, (directVisits_autSampleMap_iff d φ ω x y).mpr hxy.2⟩ ih

private lemma orientedActivatedBy_of_isTreeAncestor {d : ℕ} (ω : FrogSample d)
    {v w : RegularTreeBranch d} (hori : OrientedActivatedBy d ω .base w)
    (hanc : IsTreeAncestor v w) : OrientedActivatedBy d ω .base v := by
  revert hanc; induction hori with
  | refl =>
    intro hanc; have hv := isTreeAncestor_antisymm (isTreeAncestor_base_left v) hanc; subst hv
    exact Relation.ReflTransGen.refl
  | @tail a b hori_a hab ih =>
    intro hanc; by_cases hva : IsTreeAncestor v a
    · exact ih hva
    · have hav : StrictTreeAncestor a v := by
        refine ⟨isTreeAncestor_of_isTreeAncestor_of_depth_le hab.1.1 hanc ?_, fun heq ↦ ?_⟩
        · by_contra hgt; push Not at hgt
          exact hva (isTreeAncestor_of_isTreeAncestor_of_depth_le hanc hab.1.1 (by omega))
        · rw [← heq] at hva; exact hva (isTreeAncestor_refl _)
      rcases hab with ⟨_, k, halive, hpos⟩
      obtain ⟨m, hm_le, hm_pos⟩ := exists_le_frogWalkPos_eq_of_sep ω
        (by rw [hpos]; exact ⟨fun h ↦ (hva h).elim, fun hnb ↦ False.elim (hnb hanc)⟩)
      exact hori_a.tail ⟨hav, m, fun s hs ↦ halive s (hs.trans_le hm_le), hm_pos⟩

/-- **Subcritical union bound (`\eqref{eq:lower_implication}`)**: if
$\lim_{n \to \infty} d^n u_n(p, d) = 0$, then $\mathbb{P}_p(\text{oriented survival}) = 0$. -/
theorem measureReal_orientedFrogSurvives_eq_zero_of_tendsto_mul_orientedRayProb
    {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (d : ℝ) ^ n * orientedRayProb d p n) atTop (𝓝 0)) :
    (frogMeasure d p).real (OrientedFrogSurvives d) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hsub (n : ℕ) :
      OrientedFrogSurvives d ⊆ ⋃ v ∈ sphereVertices d n, {ω | OrientedActivatedBy d ω .base v} := by
    intro ω hω
    let ball : Finset (RegularTreeBranch d) := (Finset.range n).biUnion (sphereVertices d)
    have hnot_sub : ¬ (orientedActivatedCluster d ω ⊆ (ball : Set (RegularTreeBranch d))) :=
      fun hsub_ball ↦ hω (ball.finite_toSet.subset hsub_ball)
    rw [Set.not_subset] at hnot_sub; rcases hnot_sub with ⟨w, hw_mem, hw_not_ball⟩
    have hn_le : n ≤ w.depth := by
      by_contra hlt; push Not at hlt; apply hw_not_ball
      simp only [ball, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
        Finset.mem_coe, mem_sphereVertices_iff]; exact ⟨w.depth, hlt, rfl⟩
    have hex_v : ∃ v : RegularTreeBranch d, v.depth = n ∧ IsTreeAncestor v w := by
      cases w with
      | base =>
        simp only [RegularTreeBranch.depth_base, Nat.le_zero] at hn_le; subst hn_le
        exact ⟨.base, rfl, isTreeAncestor_refl _⟩
      | branch j l =>
        cases n with
        | zero => exact ⟨.base, rfl, isTreeAncestor_base_left _⟩
        | succ m =>
          simp only [RegularTreeBranch.depth_branch] at hn_le
          exact ⟨.branch j (List.drop (l.length - m) l),
            by simp only [RegularTreeBranch.depth_branch, List.length_drop]; omega,
            ⟨rfl, List.drop_suffix _ l⟩⟩
    obtain ⟨v, hv_dep, hv_anc⟩ := hex_v
    simp only [Set.mem_iUnion, mem_sphereVertices_iff, mem_ofPred_eq]
    exact ⟨v, hv_dep, orientedActivatedBy_of_isTreeAncestor ω hw_mem hv_anc⟩
  have hvert_prob {v : RegularTreeBranch d} {n : ℕ} (hv : v.depth = n) :
      (frogMeasure d p).real {ω | OrientedActivatedBy d ω .base v} = orientedRayProb d p n := by
    obtain ⟨φ, hbase, hray⟩ := exists_iso_fix_base_map_ray hd1 v
    rw [hv, ← rayVertex_eq_treeRayVertex hd1 n] at hray
    have hpre : autSampleMap d φ ⁻¹' {ω | OrientedActivatedBy d ω .base (rayVertex d n)} =
        {ω | OrientedActivatedBy d ω .base v} := by
      ext ω; conv_lhs => rw [Set.mem_preimage, mem_ofPred_eq, ← hbase, ← hray]
      exact orientedActivatedBy_autSampleMap_iff φ hbase ω .base v
    rw [orientedRayProb_def, ← hpre, measureReal_def,
      (measurePreserving_autSampleMap d p φ).measure_preimage
        (measurableSet_orientedActivatedBy_local d .base (rayVertex d n)).nullMeasurableSet,
      ← measureReal_def]
  have hle0 : (frogMeasure d p).real (OrientedFrogSurvives d) ≤ 0 := by
    refine ge_of_tendsto' (by simpa using htend.const_mul 2) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : (frogMeasure d p).real (OrientedFrogSurvives d) ≤ 1 := by
        rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      simp only [pow_zero, one_mul, orientedRayProb_zero]; linarith
    · calc (frogMeasure d p).real (OrientedFrogSurvives d)
          ≤ (frogMeasure d p).real
              (⋃ v ∈ sphereVertices d n, {ω | OrientedActivatedBy d ω .base v}) :=
            measureReal_mono (hsub n) (measure_ne_top _ _)
        _ ≤ ∑ v ∈ sphereVertices d n,
              (frogMeasure d p).real {ω | OrientedActivatedBy d ω .base v} := by
            simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
            exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
              (measure_biUnion_finset_le (sphereVertices d n) _)
        _ = ((sphereVertices d n).card : ℝ) * orientedRayProb d p n := by
            rw [Finset.sum_congr rfl fun v hv ↦ hvert_prob (mem_sphereVertices_iff.mp hv)]; simp
        _ ≤ (2 * (d : ℝ) ^ n) * orientedRayProb d p n :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_sphereVertices_le hd hpos)
              (orientedRayProb_nonneg d p n)
        _ = 2 * ((d : ℝ) ^ n * orientedRayProb d p n) := by ring
  exact le_antisymm hle0 measureReal_nonneg

private def blockChildren (d N : ℕ) : RegularTreeBranch d → Finset (RegularTreeBranch d)
  | .base => (Finset.univ : Finset (Fin d × (Fin (N - 1) → Fin d))).image fun q ↦
      .branch q.1.castSucc (List.ofFn q.2)
  | .branch j l => (Finset.univ : Finset (Fin N → Fin d)).image fun w ↦
      .branch j (List.ofFn w ++ l)

private lemma card_blockChildren {d N : ℕ} (hn : 1 ≤ N) (u : RegularTreeBranch d) :
    (blockChildren d N u).card = d ^ N := by
  cases u with
  | base =>
    rw [blockChildren, Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        ← pow_succ']; congr 1; omega
    · rintro ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ h
      simp only [RegularTreeBranch.branch.injEq, Fin.castSucc_inj, List.ofFn_inj] at h
      exact Prod.ext h.1 h.2
  | branch j l =>
    rw [blockChildren, Finset.card_image_of_injective]
    · simp
    · intro w₁ w₂ h; simp only [RegularTreeBranch.branch.injEq, true_and,
        List.append_cancel_right_eq, List.ofFn_inj] at h; exact h

private lemma strictTreeAncestor_of_mem_blockChildren {d N : ℕ} (hn : 1 ≤ N)
    {u v : RegularTreeBranch d} (hv : v ∈ blockChildren d N u) :
    StrictTreeAncestor u v ∧ v.depth = u.depth + N := by
  cases u with
  | base =>
    simp only [blockChildren, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hv
    rcases hv with ⟨c, w, rfl⟩; refine ⟨⟨trivial, fun h ↦ by cases h⟩, ?_⟩
    simp only [RegularTreeBranch.depth_branch, List.length_ofFn, RegularTreeBranch.depth_base]
    omega
  | branch j l =>
    simp only [blockChildren, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨w, rfl⟩; refine ⟨⟨⟨rfl, List.suffix_append _ _⟩, fun h ↦ ?_⟩, ?_⟩
    · have hlen := congrArg List.length (RegularTreeBranch.branch.inj h).2
      simp only [List.length_append, List.length_ofFn] at hlen; omega
    · simp only [RegularTreeBranch.depth_branch, List.length_append, List.length_ofFn]; omega

private lemma mem_blockChildren_nonroot_iff {d N : ℕ} {u x : RegularTreeBranch d}
    (hu : u ≠ .base) :
    x ∈ blockChildren d N u ↔
      IsTreeAncestor u x ∧ (regularTreeBranchGraph d).dist u x = N := by
  cases u with
  | base => exact (hu rfl).elim
  | branch j l =>
    simp only [blockChildren, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨w, rfl⟩
      have hanc : IsTreeAncestor (.branch j l) (.branch j (List.ofFn w ++ l)) :=
        ⟨rfl, List.suffix_append _ _⟩
      rw [dist_eq_depth_sub_of_isTreeAncestor hanc]
      simp only [RegularTreeBranch.depth_branch, List.length_append, List.length_ofFn]
      exact ⟨hanc, by omega⟩
    · rintro ⟨hanc, hdist⟩; rw [dist_eq_depth_sub_of_isTreeAncestor hanc] at hdist
      cases x with
      | base => exact False.elim hanc
      | branch jx lx =>
        rcases hanc with ⟨rfl, t, rfl⟩
        simp only [RegularTreeBranch.depth_branch, List.length_append] at hdist
        refine ⟨fun i : Fin N ↦ t[i.val]'(by omega), ?_⟩
        congr 2; exact List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ by simp

private lemma orientedActivatedBy_autSampleMap_segment_iff {d : ℕ}
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) (ω : FrogSample d)
    {u v : RegularTreeBranch d}
    (hfwd : ∀ a b, IsTreeAncestor u a → IsTreeAncestor a b → IsTreeAncestor b v →
      StrictTreeAncestor a b → StrictTreeAncestor (φ a) (φ b))
    (hbwd : ∀ a' b', IsTreeAncestor (φ u) a' → IsTreeAncestor a' b' → IsTreeAncestor b' (φ v) →
      StrictTreeAncestor a' b' →
      ∃ a b, IsTreeAncestor u a ∧ IsTreeAncestor a b ∧ IsTreeAncestor b v ∧
        φ a = a' ∧ φ b = b' ∧ StrictTreeAncestor a b) :
    OrientedActivatedBy d (autSampleMap d φ ω) (φ u) (φ v) ↔ OrientedActivatedBy d ω u v := by
  constructor
  · intro h; have himpl : ∀ a' b', OrientedActivatedBy d (autSampleMap d φ ω) a' b' →
        IsTreeAncestor (φ u) a' → IsTreeAncestor b' (φ v) →
        OrientedActivatedBy d ω (φ.symm a') (φ.symm b') := by
      intro a' b' hab ha' hb'
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x' y' hx'y' hy'b ih =>
        have hy'v : IsTreeAncestor y' (φ v) := by
          have hstep : ∀ {z'}, Relation.ReflTransGen (OrientedDirectVisits d (autSampleMap d φ ω))
              z' b' → IsTreeAncestor z' (φ v) := by
            intro z' hz'b; induction hz'b using Relation.ReflTransGen.head_induction_on with
            | refl => exact hb'
            | @head p' q' hp'q' _ ih2 => exact isTreeAncestor_trans hp'q'.1.1 ih2
          exact hstep hy'b
        obtain ⟨x, y, hux, hxy, hyv, rfl, rfl, hstr⟩ := hbwd x' y' ha' hx'y'.1.1 hy'v hx'y'.1
        refine Relation.ReflTransGen.head ⟨?_, ?_⟩ (ih (isTreeAncestor_trans ha' hx'y'.1.1))
        · simpa using hstr
        · rw [← directVisits_autSampleMap_iff d φ, RelIso.apply_symm_apply,
            RelIso.apply_symm_apply]; exact hx'y'.2
    simpa using himpl (φ u) (φ v) h (isTreeAncestor_refl _) (isTreeAncestor_refl _)
  · intro h; have himpl : ∀ a b, OrientedActivatedBy d ω a b →
        IsTreeAncestor u a → IsTreeAncestor b v →
        OrientedActivatedBy d (autSampleMap d φ ω) (φ a) (φ b) := by
      intro a b hab ha hb; induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hxy hyb ih =>
        have hyv : IsTreeAncestor y v := by
          have hstep : ∀ {z}, Relation.ReflTransGen (OrientedDirectVisits d ω) z b →
              IsTreeAncestor z v := by
            intro z hzb; induction hzb using Relation.ReflTransGen.head_induction_on with
            | refl => exact hb
            | @head p q hpq _ ih2 => exact isTreeAncestor_trans hpq.1.1 ih2
          exact hstep hyb
        exact Relation.ReflTransGen.head
          ⟨hfwd x y ha hxy.1.1 hyv hxy.1, (directVisits_autSampleMap_iff d φ ω x y).mpr hxy.2⟩
          (ih (isTreeAncestor_trans ha hxy.1.1))
    exact himpl u v h (isTreeAncestor_refl _) (isTreeAncestor_refl _)

private lemma measureReal_orientedActivatedBy_blockChild {d N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ N)
    (p : ℝ) {u v : RegularTreeBranch d} (hv : v ∈ blockChildren d N u) :
    (frogMeasure d p).real {ω | OrientedActivatedBy d ω u v} = orientedRayProb d p N := by
  obtain ⟨hstrict, hdep⟩ := strictTreeAncestor_of_mem_blockChildren hn hv
  have hdist_eq : treeDist d u v = treeDist d .base (rayVertex d N) := by
    rw [treeDist_def, treeDist_def, dist_eq_depth_sub_of_isTreeAncestor hstrict.1,
      dist_base_regularTreeBranchGraph_eq_depth, depth_rayVertex hd]; omega
  obtain ⟨φ, hu_eq, hv_eq⟩ := exists_iso_map_pair_of_dist_eq hd hdist_eq
  have hseg_φ : ∀ x, IsTreeAncestor u x → IsTreeAncestor x v →
      IsTreeAncestor .base (φ x) ∧ IsTreeAncestor (φ x) (rayVertex d N) := by
    intro x hux hxv; refine ⟨isTreeAncestor_base_left _, ?_⟩
    rw [isTreeAncestor_of_isTreeAncestor_iff_dist_add (isTreeAncestor_base_left _)
      (isTreeAncestor_base_left _), ← hu_eq, ← hv_eq, φ.dist_eq, φ.dist_eq, φ.dist_eq]
    exact (isTreeAncestor_of_isTreeAncestor_iff_dist_add hux hstrict.1).mp hxv
  have hseg_symm : ∀ x', IsTreeAncestor .base x' → IsTreeAncestor x' (rayVertex d N) →
      IsTreeAncestor u (φ.symm x') ∧ IsTreeAncestor (φ.symm x') v := by
    intro x' _ hx'v
    have hadd' := (isTreeAncestor_of_isTreeAncestor_iff_dist_add (isTreeAncestor_base_left x')
      (isTreeAncestor_base_left (rayVertex d N))).mp hx'v
    rw [← hu_eq, ← hv_eq, ← RelIso.apply_symm_apply φ x', φ.dist_eq, φ.dist_eq, φ.dist_eq] at hadd'
    exact isTreeAncestor_of_dist_add_eq hstrict.1 hadd'
  have hpre : autSampleMap d φ ⁻¹' {ω | OrientedActivatedBy d ω .base (rayVertex d N)} =
      {ω | OrientedActivatedBy d ω u v} := by
    ext ω; conv_lhs => rw [Set.mem_preimage, mem_ofPred_eq, ← hu_eq, ← hv_eq]
    refine orientedActivatedBy_autSampleMap_segment_iff φ ω ?_ ?_
    · intro a b hua hab hbv hstr
      obtain ⟨ha0, _⟩ := hseg_φ a hua (isTreeAncestor_trans hab hbv)
      obtain ⟨hb0, _⟩ := hseg_φ b (isTreeAncestor_trans hua hab) hbv
      refine ⟨(isTreeAncestor_of_isTreeAncestor_iff_dist_add ha0 hb0).mpr ?_,
        fun h ↦ hstr.2 (φ.injective h)⟩
      rw [← hu_eq, φ.dist_eq, φ.dist_eq, φ.dist_eq]
      exact (isTreeAncestor_of_isTreeAncestor_iff_dist_add hua
        (isTreeAncestor_trans hua hab)).mp hab
    · intro a' b' ha' ha'b' hb' hstr'
      rw [hu_eq] at ha'; rw [hv_eq] at hb'
      obtain ⟨hua, hav⟩ := hseg_symm a' ha' (isTreeAncestor_trans ha'b' hb')
      obtain ⟨hub, hbv⟩ := hseg_symm b' (isTreeAncestor_trans ha' ha'b') hb'
      have hab : IsTreeAncestor (φ.symm a') (φ.symm b') := by
        have h1 := (isTreeAncestor_of_isTreeAncestor_iff_dist_add ha'
          (isTreeAncestor_trans ha' ha'b')).mp ha'b'
        rw [← hu_eq, ← RelIso.apply_symm_apply φ a', ← RelIso.apply_symm_apply φ b',
          φ.dist_eq, φ.dist_eq, φ.dist_eq] at h1
        exact (isTreeAncestor_of_isTreeAncestor_iff_dist_add hua hub).mpr h1
      exact ⟨φ.symm a', φ.symm b', hua, hab, hbv, RelIso.apply_symm_apply φ a',
        RelIso.apply_symm_apply φ b', ⟨hab, fun h ↦ hstr'.2 (φ.symm.injective h)⟩⟩
  rw [orientedRayProb_def, ← hpre, measureReal_def,
    (measurePreserving_autSampleMap d p φ).measure_preimage
      (measurableSet_orientedActivatedBy_local d .base (rayVertex d N)).nullMeasurableSet,
    ← measureReal_def]

private def blockFilter (d N : ℕ) (u : RegularTreeBranch d) (ω : FrogSample d) :
    Finset (RegularTreeBranch d) := by
  classical exact (blockChildren d N u).filter fun v ↦ OrientedActivatedBy d ω u v

private lemma mem_blockFilter {d N : ℕ} {u v : RegularTreeBranch d} {ω : FrogSample d} :
    v ∈ blockFilter d N u ω ↔ v ∈ blockChildren d N u ∧ OrientedActivatedBy d ω u v := by
  classical
  unfold blockFilter
  exact Finset.mem_filter

private lemma blockFilter_subset {d N : ℕ} (u : RegularTreeBranch d) (ω : FrogSample d) :
    blockFilter d N u ω ⊆ blockChildren d N u := by
  classical
  unfold blockFilter
  exact Finset.filter_subset _ _

private lemma measurableSet_blockFilter_eq (d N : ℕ) (u : RegularTreeBranch d)
    (S : Finset (RegularTreeBranch d)) :
    MeasurableSet {ω : FrogSample d | blockFilter d N u ω = S} := by
  classical
  have heq : {ω : FrogSample d | blockFilter d N u ω = S} =
      (⋂ v ∈ S, {ω | OrientedActivatedBy d ω u v}) ∩
        (⋂ v ∈ (blockChildren d N u \ S), {ω | ¬ OrientedActivatedBy d ω u v}) ∩
        if S ⊆ blockChildren d N u then Set.univ else ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_sdiff]
    split_ifs with hsub
    · simp only [Set.mem_univ, and_true, Finset.ext_iff, mem_blockFilter]
      exact ⟨fun h ↦ ⟨fun v hv ↦ ((h v).mpr hv).2, fun v hvc ho ↦ hvc.2 ((h v).mp ⟨hvc.1, ho⟩)⟩,
        fun ⟨h1, h2⟩ v ↦ ⟨fun ⟨hvc, ho⟩ ↦ by by_contra hvs; exact h2 v ⟨hvc, hvs⟩ ho,
          fun hv ↦ ⟨hsub hv, h1 v hv⟩⟩⟩
    · simp only [mem_empty_iff_false, and_false, iff_false]
      intro h; apply hsub; rw [← h]; exact blockFilter_subset u ω
  rw [heq]; refine ((Finset.measurableSet_biInter _ fun v _ ↦
    measurableSet_orientedActivatedBy_local d u v).inter
    (Finset.measurableSet_biInter _ fun v _ ↦
      (measurableSet_orientedActivatedBy_local d u v).compl)).inter ?_
  split_ifs <;> simp

private lemma measureReal_blockFilter_pred {d N : ℕ} (p : ℝ) (u : RegularTreeBranch d)
    (P : Finset (RegularTreeBranch d) → Prop) [DecidablePred P] :
    (frogMeasure d p).real {ω | P (blockFilter d N u ω)} =
      ∑ S ∈ (blockChildren d N u).powerset.filter P,
        (frogMeasure d p).real {ω | blockFilter d N u ω = S} := by
  have hunion : {ω : FrogSample d | P (blockFilter d N u ω)} =
      ⋃ S ∈ (blockChildren d N u).powerset.filter P, {ω | blockFilter d N u ω = S} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_powerset, exists_prop]
    exact ⟨fun h ↦ ⟨blockFilter d N u ω, ⟨blockFilter_subset u ω, h⟩, rfl⟩,
      fun ⟨S, ⟨_, hS⟩, heq⟩ ↦ heq ▸ hS⟩
  rw [hunion]; exact measureReal_biUnion_finset_eq_sum (frogMeasure d p) _ _
    (fun S₁ _ S₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [mem_ofPred_eq] at h1 h2; exact hne (h1.symm.trans h2))
    fun S _ ↦ measurableSet_blockFilter_eq d N u S

private lemma sum_blockFilter_card_eq {d N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ N) (p : ℝ)
    (u : RegularTreeBranch d) :
    ∑ S ∈ (blockChildren d N u).powerset,
      (frogMeasure d p).real {ω | blockFilter d N u ω = S} * (S.card : ℝ) =
    (d : ℝ) ^ N * orientedRayProb d p N := by
  classical
  have hcard_eq : ∀ S ∈ (blockChildren d N u).powerset,
      (S.card : ℝ) = ∑ v ∈ blockChildren d N u, if v ∈ S then (1 : ℝ) else 0 := by
    intro S hS; have hsub := Finset.mem_powerset.mp hS
    have hfilt : (blockChildren d N u).filter (· ∈ S) = S := by
      ext v
      exact ⟨fun hv ↦ (Finset.mem_filter.mp hv).2, fun hv ↦ Finset.mem_filter.mpr ⟨hsub hv, hv⟩⟩
    conv_lhs => rw [← hfilt]; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  calc ∑ S ∈ (blockChildren d N u).powerset,
          (frogMeasure d p).real {ω | blockFilter d N u ω = S} * (S.card : ℝ)
      = ∑ S ∈ (blockChildren d N u).powerset, ∑ v ∈ blockChildren d N u,
          if v ∈ S then (frogMeasure d p).real {ω | blockFilter d N u ω = S} else 0 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [hcard_eq S hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    _ = ∑ v ∈ blockChildren d N u,
          ∑ S ∈ (blockChildren d N u).powerset.filter (fun S ↦ v ∈ S),
            (frogMeasure d p).real {ω | blockFilter d N u ω = S} := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ v ∈ blockChildren d N u,
          (frogMeasure d p).real {ω | OrientedActivatedBy d ω u v} := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [← measureReal_blockFilter_pred p u (fun S ↦ v ∈ S)]; congr 1; ext ω
        simp only [mem_ofPred_eq, mem_blockFilter, hv, true_and]
    _ = (d : ℝ) ^ N * orientedRayProb d p N := by
        rw [Finset.sum_congr rfl fun v hv ↦
          measureReal_orientedActivatedBy_blockChild hd hn p hv]
        simp [card_blockChildren hn]

private def keptIter (d N : ℕ) (ω : FrogSample d) (u : RegularTreeBranch d) :
    ℕ → Finset (RegularTreeBranch d)
  | 0 => {u}
  | i + 1 => (keptIter d N ω u i).biUnion fun x ↦ blockFilter d N x ω

private lemma keptIter_succ_eq_biUnion (d N : ℕ) (ω : FrogSample d)
    (u : RegularTreeBranch d) (i : ℕ) :
    keptIter d N ω u (i + 1) = (blockFilter d N u ω).biUnion fun v ↦ keptIter d N ω v i := by
  induction i with
  | zero => simp [keptIter]
  | succ i ih =>
    rw [keptIter, ih, Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun _ _ ↦ ?_; rw [keptIter]

private lemma mem_keptIter_props {d N : ℕ} (hn : 1 ≤ N) (ω : FrogSample d)
    (u : RegularTreeBranch d) (i : ℕ) {w : RegularTreeBranch d}
    (hw : w ∈ keptIter d N ω u i) :
    OrientedActivatedBy d ω u w ∧ IsTreeAncestor u w ∧ w.depth = u.depth + i * N := by
  induction i generalizing w with
  | zero =>
    simp only [keptIter, Finset.mem_singleton] at hw; subst hw
    exact ⟨Relation.ReflTransGen.refl, isTreeAncestor_refl _, by simp⟩
  | succ i ih =>
    simp only [keptIter, Finset.mem_biUnion, mem_blockFilter] at hw
    rcases hw with ⟨x, hx, hv, hori⟩; obtain ⟨hori_x, hanc_x, hdep_x⟩ := ih hx
    obtain ⟨hstrict_v, hdep_v⟩ := strictTreeAncestor_of_mem_blockChildren hn hv
    exact ⟨hori_x.trans hori, isTreeAncestor_trans hanc_x hstrict_v.1, by rw [hdep_v, hdep_x]; ring⟩

private lemma exists_iso_map_nonroot_to_rayN {d N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ N)
    {u : RegularTreeBranch d} (hu : u ≠ .base) :
    ∃ φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d,
      φ u = rayVertex d N ∧
      (blockChildren d N u).image φ = blockChildren d N (rayVertex d N) ∧
      (∀ y : RegularTreeBranch d,
        IsTreeAncestor (rayVertex d N) y ↔ ∃ x, IsTreeAncestor u x ∧ φ x = y) ∧
      ∀ a b : RegularTreeBranch d,
        IsTreeAncestor u a → IsTreeAncestor u b →
          (StrictTreeAncestor (φ a) (φ b) ↔ StrictTreeAncestor a b) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨uPar, huPar⟩ : ∃ wPar, u.parent = some wPar := by
    cases u with
    | base => exact (hu rfl).elim
    | branch j l =>
      cases l with
      | nil => exact ⟨.base, rfl⟩
      | cons c l' => exact ⟨.branch j l', rfl⟩
  have hd0 : 0 < d := hd
  have hrPar : (rayVertex d (N' + 1)).parent = some (rayVertex d N') := by
    cases N' with
    | zero => simp [rayVertex_succ hd0]
    | succ N' => simp [rayVertex_succ hd0, List.replicate_succ]
  have hdist_par : treeDist d u uPar = treeDist d (rayVertex d (N' + 1)) (rayVertex d N') := by
    have h1 := regularTreeBranchGraph_adj.mpr (Or.inr huPar)
    have h2 := regularTreeBranchGraph_adj.mpr (Or.inr hrPar)
    rw [treeDist_def, treeDist_def,
      (regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr h1,
      (regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr h2]
  obtain ⟨φ, hu_eq, hpar_eq⟩ := exists_iso_map_pair_of_dist_eq hd hdist_par
  have hanc_φ (x : RegularTreeBranch d) :
      IsTreeAncestor (rayVertex d (N' + 1)) (φ x) ↔ IsTreeAncestor u x := by
    rw [isTreeAncestor_iff_dist_parent hrPar, isTreeAncestor_iff_dist_parent huPar,
      ← hu_eq, ← hpar_eq, φ.dist_eq, φ.dist_eq]
  have hr_ne : rayVertex d (N' + 1) ≠ .base := by simp [rayVertex_succ hd0]
  refine ⟨φ, hu_eq, ?_, ?_, ?_⟩
  · ext y; simp only [Finset.mem_image, mem_blockChildren_nonroot_iff hu,
      mem_blockChildren_nonroot_iff hr_ne]
    refine ⟨?_, fun ⟨hy_anc, hy_dist⟩ ↦ ⟨φ.symm y, ⟨?_, ?_⟩, RelIso.apply_symm_apply φ y⟩⟩
    · rintro ⟨x, ⟨hx_anc, hx_dist⟩, rfl⟩
      refine ⟨(hanc_φ x).mpr hx_anc, ?_⟩; rw [← hu_eq, φ.dist_eq]; exact hx_dist
    · rw [← hanc_φ, RelIso.apply_symm_apply]; exact hy_anc
    · rw [← φ.dist_eq, hu_eq, RelIso.apply_symm_apply]; exact hy_dist
  · intro y; refine ⟨fun hy ↦ ⟨φ.symm y, (hanc_φ (φ.symm y)).mp (by simpa using hy),
      RelIso.apply_symm_apply φ y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; exact (hanc_φ x).mpr hx
  · intro a b ha hb; have ha' := (hanc_φ a).mpr ha; have hb' := (hanc_φ b).mpr hb
    simp only [strictTreeAncestor_iff, isTreeAncestor_of_isTreeAncestor_iff_dist_add ha hb,
      isTreeAncestor_of_isTreeAncestor_iff_dist_add ha' hb', ← hu_eq, φ.dist_eq,
      φ.injective.ne_iff]

/-- **Supercritical embedded Galton–Watson survival (`\eqref{eq:implication_upper}`)**:
if there exists $N \ge 1$ such that $d^N u_N(p, d) > 1$, then
$\mathbb{P}_p(\text{oriented survival}) > 0$. -/
theorem measureReal_orientedFrogSurvives_pos_of_exists_one_lt {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hex : ∃ N : ℕ, 1 ≤ N ∧ 1 < (d : ℝ) ^ N * orientedRayProb d p N) :
    0 < (frogMeasure d p).real (OrientedFrogSurvives d) := by
  classical
  have hd1 : 1 ≤ d := by omega
  rcases hex with ⟨N, hN1, hmean_gt⟩; let u₀ : RegularTreeBranch d := rayVertex d N
  have hu₀_ne : u₀ ≠ .base := by
    intro h; have := congrArg RegularTreeBranch.depth h
    simp [u₀, depth_rayVertex hd1] at this; omega
  let offFn (u : RegularTreeBranch d) (ω : FrogSample d) : ℕ := (blockFilter d N u ω).card
  have hoff_meas (u : RegularTreeBranch d) : Measurable (offFn u) := by
    intro s _; have hpre : offFn u ⁻¹' s =
        ⋃ S ∈ (blockChildren d N u).powerset.filter (fun S ↦ S.card ∈ s),
          {ω | blockFilter d N u ω = S} := by
      ext ω; simp only [offFn, Set.mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
        mem_ofPred_eq, exists_prop]
      exact ⟨fun h ↦ ⟨blockFilter d N u ω, ⟨blockFilter_subset u ω, h⟩, rfl⟩,
        fun ⟨S, ⟨_, hs⟩, heq⟩ ↦ heq ▸ hs⟩
    rw [hpre]; exact Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_blockFilter_eq d N u S
  let μOff : Measure ℕ := (frogMeasure d p).map (offFn u₀)
  have hμOff_prob : IsProbabilityMeasure μOff :=
    ⟨by rw [Measure.map_apply (hoff_meas u₀) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hid_aesm : AEStronglyMeasurable (fun k : ℕ ↦ (k : ℝ)) μOff :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
  have hμOff_fin : ProbabilityTheory.HasFiniteOffspringMean μOff := by
    refine ⟨hμOff_prob, ?_⟩
    rw [integrable_map_measure hid_aesm (hoff_meas u₀).aemeasurable]
    refine Integrable.mono' (integrable_const ((d ^ N : ℕ) : ℝ))
      (hid_aesm.comp_aemeasurable (hoff_meas u₀).aemeasurable) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_le_card (blockFilter_subset u₀ ω)).trans_eq
      (card_blockChildren hN1 u₀)
  have hμOff_mean : ProbabilityTheory.offspringMean μOff = (d : ℝ) ^ N * orientedRayProb d p N := by
    let rng := Finset.range (d ^ N + 1)
    have hcompl0 : μOff (↑rng : Set ℕ)ᶜ = 0 := by
      rw [Measure.map_apply (hoff_meas u₀) rng.measurableSet.compl]
      have hemp : offFn u₀ ⁻¹' (↑rng : Set ℕ)ᶜ = ∅ := by
        ext ω; simp only [rng, offFn, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe,
          Finset.mem_range, not_lt, mem_empty_iff_false, iff_false, not_le]
        exact Nat.lt_succ_of_le
          ((Finset.card_le_card (blockFilter_subset u₀ ω)).trans_eq (card_blockChildren hN1 u₀))
      rw [hemp, measure_empty]
    rw [ProbabilityTheory.offspringMean_def,
      ← integral_add_compl rng.measurableSet hμOff_fin.integrable_natCast,
      setIntegral_measure_zero _ hcompl0, add_zero,
      setIntegral_finset rng hμOff_fin.integrable_natCast.integrableOn]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (blockChildren d N u₀).powerset) (t := rng) (g := Finset.card)
      (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans_eq (card_blockChildren hN1 u₀))))
      (fun S ↦ (frogMeasure d p).real {ω | blockFilter d N u₀ ω = S} * (S.card : ℝ))
    rw [← sum_blockFilter_card_eq hd1 hN1 p u₀, ← hfiber]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (∑ S ∈ (blockChildren d N u₀).powerset with S.card = k,
        (frogMeasure d p).real {ω | blockFilter d N u₀ ω = S} * (S.card : ℝ)) =
        (∑ S ∈ (blockChildren d N u₀).powerset with S.card = k,
          (frogMeasure d p).real {ω | blockFilter d N u₀ ω = S}) * (k : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    rw [h1, ← measureReal_blockFilter_pred p u₀ (fun S ↦ S.card = k), smul_eq_mul]
    congr 1; rw [measureReal_def, measureReal_def,
      Measure.map_apply (hoff_meas u₀) (measurableSet_singleton k)]; rfl
  have hμOff_sup : ProbabilityTheory.IsSupercriticalOffspring μOff :=
    ⟨hμOff_fin, by rwa [hμOff_mean]⟩
  have hq_lt1 : ProbabilityTheory.gwExtinctionProb μOff < 1 :=
    ProbabilityTheory.gwExtinctionProb_lt_one_of_isSupercriticalOffspring μOff
  have hnonroot_law : ∀ {u : RegularTreeBranch d} (hu : u ≠ .base),
      (frogMeasure d p).map (offFn u) = μOff := by
    intro u hu
    obtain ⟨φ, hu_eq, hblock_eq, hsub_eq, hstrict_eq⟩ := exists_iso_map_nonroot_to_rayN hd1 hN1 hu
    have hcomp : offFn u = (offFn u₀) ∘ (autSampleMap d φ) := by
      ext ω; simp only [Function.comp_apply, offFn]
      rw [← Finset.card_image_of_injective (blockFilter d N u ω) φ.injective]; congr 1
      ext y; simp only [Finset.mem_image, mem_blockFilter]; rw [← hblock_eq]
      simp only [Finset.mem_image]
      have hseg (v : RegularTreeBranch d) (hv : v ∈ blockChildren d N u) :
          OrientedActivatedBy d (autSampleMap d φ ω) (φ u) (φ v) ↔
            OrientedActivatedBy d ω u v := by
        have huv : IsTreeAncestor u v := (mem_blockChildren_nonroot_iff hu).mp hv |>.1
        refine orientedActivatedBy_autSampleMap_segment_iff φ ω
          (fun a b hua hab _ hstr ↦ (hstrict_eq a b hua (isTreeAncestor_trans hua hab)).mpr hstr)
          (fun a' b' ha' ha'b' hb' hstr' ↦ ?_)
        rw [hu_eq] at ha'
        obtain ⟨a, ha, rfl⟩ := (hsub_eq a').mp ha'
        obtain ⟨b, hb, rfl⟩ := (hsub_eq b').mp (isTreeAncestor_trans ha' ha'b')
        have hbv : IsTreeAncestor b v := by
          have hu_anc_v : IsTreeAncestor (φ u) (φ v) := by
            rw [hu_eq]; exact (hsub_eq (φ v)).mpr ⟨v, huv, rfl⟩
          have hu_anc_b : IsTreeAncestor (φ u) (φ b) := by
            rw [hu_eq]; exact (hsub_eq (φ b)).mpr ⟨b, hb, rfl⟩
          rw [isTreeAncestor_of_isTreeAncestor_iff_dist_add hu_anc_b hu_anc_v,
            φ.dist_eq, φ.dist_eq, φ.dist_eq] at hb'
          exact (isTreeAncestor_of_isTreeAncestor_iff_dist_add hb huv).mpr hb'
        exact ⟨a, b, ha, (hstrict_eq a b ha hb).mp hstr' |>.1, hbv, rfl, rfl,
          (hstrict_eq a b ha hb).mp hstr'⟩
      constructor
      · rintro ⟨v, ⟨hv, hori⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, by dsimp only [u₀]; rw [← hu_eq]; exact (hseg v hv).mpr hori⟩
      · rintro ⟨⟨v, hv, rfl⟩, hori⟩
        refine ⟨v, ⟨hv, (hseg v hv).mp ?_⟩, rfl⟩; dsimp only [u₀] at hori; rwa [hu_eq]
    rw [hcomp, ← Measure.map_map (hoff_meas u₀) (measurable_autSampleMap d φ),
      (measurePreserving_autSampleMap d p φ).map_eq]
  have hkept_union (i : ℕ) (u : RegularTreeBranch d) :
      {ω : FrogSample d | keptIter d N ω u (i + 1) = ∅} =
        ⋃ S ∈ (blockChildren d N u).powerset,
          {ω | blockFilter d N u ω = S} ∩ ⋂ v ∈ S, {ω | keptIter d N ω v i = ∅} := by
    ext ω; simp only [keptIter_succ_eq_biUnion, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_biUnion, not_exists, not_and, mem_ofPred_eq, mem_iUnion,
      Finset.mem_powerset, mem_inter_iff, mem_iInter, exists_prop]
    exact ⟨fun h ↦ ⟨blockFilter d N u ω, blockFilter_subset u ω, rfl,
      fun v hv x hx ↦ h x v hv hx⟩,
      fun ⟨S, _, heqS, hS⟩ x v hv hx ↦ hS v (heqS ▸ hv) x hx⟩
  have hkept_meas : ∀ (i : ℕ) (u : RegularTreeBranch d),
      MeasurableSet {ω : FrogSample d | keptIter d N ω u i = ∅} := by
    intro i; induction i with
    | zero => intro u; simp [keptIter]
    | succ i ih =>
      intro u; rw [hkept_union i u]
      exact Finset.measurableSet_biUnion _ fun S _ ↦ (measurableSet_blockFilter_eq d N u S).inter
        (Finset.measurableSet_biInter _ fun v _ ↦ ih v)
  have hkept_dep : ∀ (i : ℕ) (u : RegularTreeBranch d) (ω₁ ω₂ : FrogSample d),
      (∀ x ∈ {x : RegularTreeBranch d | IsTreeAncestor u x ∧ x.depth < u.depth + (i + 1) * N},
        ω₁ x = ω₂ x) →
      (ω₁ ∈ {ω | keptIter d N ω u (i + 1) = ∅} ↔ ω₂ ∈ {ω | keptIter d N ω u (i + 1) = ∅}) := by
    suffices hset : ∀ (i : ℕ) (u : RegularTreeBranch d) (ω₁ ω₂ : FrogSample d),
        (∀ x ∈ {x : RegularTreeBranch d | IsTreeAncestor u x ∧ x.depth < u.depth + i * N},
          ω₁ x = ω₂ x) → keptIter d N ω₁ u i = keptIter d N ω₂ u i by
      intro i u ω₁ ω₂ hagree; simp only [mem_ofPred_eq, hset (i + 1) u ω₁ ω₂ hagree]
    intro i; induction i with
    | zero => intro _ _ _ _; simp [keptIter]
    | succ i ih =>
      intro u ω₁ ω₂ hagree; simp only [keptIter]
      rw [ih u ω₁ ω₂ fun x hx ↦ hagree x ⟨hx.1, hx.2.trans_le (by nlinarith)⟩]
      refine Finset.biUnion_congr rfl fun x hx ↦ ?_
      obtain ⟨_, hanc_x, hdep_x⟩ := mem_keptIter_props hN1 ω₂ u i hx
      ext v; simp only [mem_blockFilter]; refine and_congr_right fun hv ↦ ?_
      obtain ⟨_, hdep_v⟩ := strictTreeAncestor_of_mem_blockChildren hN1 hv
      refine orientedActivatedBy_dependsOn_ancestors x v fun z hz ↦ hagree z ?_
      have hlt := depth_lt_of_strictTreeAncestor hz.2
      refine ⟨isTreeAncestor_trans hanc_x hz.1, ?_⟩
      have hmulN1 : i * N + N = (i + 1) * N := by ring
      have hmulN2 : (i + 1) * N + N = (i + 1 + 1) * N := by ring
      omega
  have hdecomp : ∀ (i : ℕ) (u₀' : RegularTreeBranch d)
      (hchild : ∀ v ∈ blockChildren d N u₀',
        (frogMeasure d p).real {ω | keptIter d N ω v i = ∅} =
          (TauCeti.Probability.pgf id μOff)^[i] 0),
      (frogMeasure d p).real {ω | keptIter d N ω u₀' (i + 1) = ∅} =
        ∑ S ∈ (blockChildren d N u₀').powerset,
          (frogMeasure d p).real {ω | blockFilter d N u₀' ω = S} *
            ((TauCeti.Probability.pgf id μOff)^[i] 0) ^ S.card := by
    intro i u₀' hchild
    rw [hkept_union i u₀', measureReal_biUnion_finset_eq_sum (frogMeasure d p) _ _
        (fun S₁ _ S₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          simp only [Set.mem_inter_iff, mem_ofPred_eq] at h1 h2; exact hne (h1.1.symm.trans h2.1))
        (fun S _ ↦ (measurableSet_blockFilter_eq d N u₀' S).inter
          (Finset.measurableSet_biInter _ fun v _ ↦ hkept_meas i v))]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS_sub : S ⊆ blockChildren d N u₀' := Finset.mem_powerset.mp hS
    cases i with
    | zero =>
      by_cases hS0 : S = ∅
      · subst hS0; simp
      · have hinter0 : (⋂ v ∈ S, {ω : FrogSample d | keptIter d N ω v 0 = ∅}) = ∅ := by
          ext ω; simp only [mem_iInter, mem_ofPred_eq, keptIter, Finset.singleton_ne_empty,
            mem_empty_iff_false, iff_false, not_forall]
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS0; exact ⟨v, hv, id⟩
        rw [hinter0, Set.inter_empty, measureReal_empty]
        simp [Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)]
    | succ m =>
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let V (b : Fin (S.card + 1)) : Set (RegularTreeBranch d) :=
        Fin.cases {x | IsTreeAncestor u₀' x ∧ x.depth < u₀'.depth + N}
          (fun j : Fin S.card ↦
            {x | IsTreeAncestor (eS j).1 x ∧ x.depth < (eS j).1.depth + (m + 1) * N}) b
      let E (b : Fin (S.card + 1)) : Set (FrogSample d) :=
        Fin.cases {ω | blockFilter d N u₀' ω = S}
          (fun j : Fin S.card ↦ {ω | keptIter d N ω (eS j).1 (m + 1) = ∅}) b
      have hV_disj : Pairwise fun b₁ b₂ ↦ Disjoint (V b₁) (V b₂) := by
        intro b₁ b₂ hne; revert hne
        refine Fin.cases ?_ (fun j₁ ↦ ?_) b₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) b₂
        · exact fun h ↦ (h rfl).elim
        · intro _; dsimp only [V, Fin.cases_zero, Fin.cases_succ]; rw [Set.disjoint_left]
          rintro x ⟨_, hx1⟩ ⟨hx2, _⟩
          obtain ⟨_, hdep_v⟩ := strictTreeAncestor_of_mem_blockChildren hN1 (hS_sub (eS j₂).2)
          have := depth_le_of_isTreeAncestor hx2; omega
        · intro _; dsimp only [V, Fin.cases_zero, Fin.cases_succ]; rw [Set.disjoint_left]
          rintro x ⟨hx1, _⟩ ⟨_, hx2⟩
          obtain ⟨_, hdep_v⟩ := strictTreeAncestor_of_mem_blockChildren hN1 (hS_sub (eS j₁).2)
          have := depth_le_of_isTreeAncestor hx1; omega
        · intro hne; dsimp only [V, Fin.cases_succ]; rw [Set.disjoint_left]
          rintro x ⟨hx1, _⟩ ⟨hx2, _⟩
          have hv1 := strictTreeAncestor_of_mem_blockChildren hN1 (hS_sub (eS j₁).2)
          have hv2 := strictTreeAncestor_of_mem_blockChildren hN1 (hS_sub (eS j₂).2)
          have heq_v : (eS j₁).1 = (eS j₂).1 := isTreeAncestor_antisymm
            (isTreeAncestor_of_isTreeAncestor_of_depth_le hx1 hx2 (by omega))
            (isTreeAncestor_of_isTreeAncestor_of_depth_le hx2 hx1 (by omega))
          exact hne (congrArg Fin.succ (eS.injective (Subtype.ext heq_v)))
      have hE_dep (b : Fin (S.card + 1)) (ω₁ ω₂ : FrogSample d)
          (hagree : ∀ x ∈ V b, ω₁ x = ω₂ x) : ω₁ ∈ E b ↔ ω₂ ∈ E b := by
        revert hagree; refine Fin.cases ?_ (fun j ↦ ?_) b
        · intro hagree; dsimp only [E, V, Fin.cases_zero] at hagree ⊢
          have hfilt : blockFilter d N u₀' ω₁ = blockFilter d N u₀' ω₂ := by
            ext v; simp only [mem_blockFilter]; refine and_congr_right fun hv ↦ ?_
            obtain ⟨_, hdep_v⟩ := strictTreeAncestor_of_mem_blockChildren hN1 hv
            refine orientedActivatedBy_dependsOn_ancestors u₀' v fun z hz ↦ hagree z ?_
            have hlt := depth_lt_of_strictTreeAncestor hz.2; exact ⟨hz.1, by omega⟩
          simp only [Set.mem_ofPred_eq, hfilt]
        · intro hagree; dsimp only [E, V, Fin.cases_succ] at hagree ⊢
          exact hkept_dep m (eS j).1 ω₁ ω₂ hagree
      have hinter_S :
          ({ω | blockFilter d N u₀' ω = S} ∩ ⋂ v ∈ S, {ω | keptIter d N ω v (m + 1) = ∅}) =
            ⋂ b : Fin (S.card + 1), E b := by
        ext ω; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ b ↦ Fin.cases h1 (fun j ↦ h2 (eS j).1 (eS j).2) b, fun hall ↦
          ⟨hall 0, fun v hv ↦ by simpa [E, eS] using hall (eS.symm ⟨v, hv⟩).succ⟩⟩
      rw [hinter_S, measureReal_iInter_disjoint_vertexSets p (S.card + 1) V E hV_disj
        (fun b ↦ Fin.cases (measurableSet_blockFilter_eq d N u₀' S)
          (fun j ↦ hkept_meas (m + 1) (eS j).1) b) hE_dep,
        Fin.prod_univ_succ]; congr 1
      have hprod_v :
          (∏ j : Fin S.card, (frogMeasure d p).real (E j.succ)) =
            ∏ _ : Fin S.card, (TauCeti.Probability.pgf id μOff)^[m + 1] 0 :=
        Finset.prod_congr rfl fun j _ ↦ hchild (eS j).1 (hS_sub (eS j).2)
      rw [hprod_v, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnonroot_ext : ∀ (i : ℕ) {u : RegularTreeBranch d} (hu : u ≠ .base),
      (frogMeasure d p).real {ω | keptIter d N ω u i = ∅} =
        (TauCeti.Probability.pgf id μOff)^[i] 0 := by
    intro i; induction i with
    | zero => intro u _; simp [keptIter]
    | succ i ih =>
      intro u hu
      rw [hdecomp i u fun v hv ↦ by
        obtain ⟨hstr, _⟩ := strictTreeAncestor_of_mem_blockChildren hN1 hv
        exact ih fun hvb ↦ by
          subst hvb
          cases u with
          | base => exact (hu rfl).elim
          | branch j l => exact not_isTreeAncestor_branch_base j l hstr.1]
      have hgroup :
          (∑ S ∈ (blockChildren d N u).powerset,
              (frogMeasure d p).real {ω | blockFilter d N u ω = S} *
                ((TauCeti.Probability.pgf id μOff)^[i] 0) ^ S.card) =
            ∑ k ∈ Finset.range (d ^ N + 1),
              ((frogMeasure d p).map (offFn u)).real {k} *
                ((TauCeti.Probability.pgf id μOff)^[i] 0) ^ k := by
        have hfiber := Finset.sum_fiberwise_of_maps_to
          (s := (blockChildren d N u).powerset) (t := Finset.range (d ^ N + 1)) (g := Finset.card)
          (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans_eq
              (card_blockChildren hN1 u))))
          (fun S ↦ (frogMeasure d p).real {ω | blockFilter d N u ω = S} *
            ((TauCeti.Probability.pgf id μOff)^[i] 0) ^ S.card)
        rw [← hfiber]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : (∑ S ∈ (blockChildren d N u).powerset with S.card = k,
            (frogMeasure d p).real {ω | blockFilter d N u ω = S} *
              ((TauCeti.Probability.pgf id μOff)^[i] 0) ^ S.card) =
            (∑ S ∈ (blockChildren d N u).powerset with S.card = k,
              (frogMeasure d p).real {ω | blockFilter d N u ω = S}) *
              ((TauCeti.Probability.pgf id μOff)^[i] 0) ^ k := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
        rw [h1, ← measureReal_blockFilter_pred p u (fun S ↦ S.card = k)]; congr 1
        rw [measureReal_def, measureReal_def,
          Measure.map_apply (hoff_meas u) (measurableSet_singleton k)]; rfl
      rw [hgroup, hnonroot_law hu, Function.iterate_succ_apply',
        TauCeti.Probability.pgf_eq_tsum μOff
          (by have hm := ProbabilityTheory.iterate_pgf_zero_mem_Icc μOff i
              exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)]
      symm; refine tsum_eq_sum fun k hk ↦ ?_; simp only [Finset.mem_range, not_lt] at hk
      have h0 : μOff {k} = 0 := by
        rw [Measure.map_apply (hoff_meas u₀) (measurableSet_singleton k)]
        have hemp : offFn u₀ ⁻¹' {k} = ∅ := by
          ext ω; simp only [offFn, Set.mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false]
          have hle := (Finset.card_le_card (blockFilter_subset u₀ ω)).trans_eq
            (card_blockChildren hN1 u₀); omega
        rw [hemp, measure_empty]
      simp [Measure.real, h0]
  let q := ProbabilityTheory.gwExtinctionProb μOff
  let qBase : ℝ := ∑ S ∈ (blockChildren d N .base).powerset,
    (frogMeasure d p).real {ω | blockFilter d N .base ω = S} * q ^ S.card
  have hbase_le (i : ℕ) :
      (frogMeasure d p).real {ω | keptIter d N ω .base (i + 1) = ∅} ≤ qBase := by
    rw [hdecomp i .base fun v hv ↦ hnonroot_ext i fun hvb ↦ by
      rw [hvb] at hv; simp [blockChildren] at hv]
    refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hm := ProbabilityTheory.iterate_pgf_zero_mem_Icc μOff i
    have hle_q : (TauCeti.Probability.pgf id μOff)^[i] 0 ≤ q := by
      dsimp only [q]; rw [ProbabilityTheory.gwExtinctionProb_def]
      exact le_ciSup (f := fun n ↦ (TauCeti.Probability.pgf id μOff)^[n] 0) ⟨1, by
        rintro _ ⟨n, rfl⟩; exact (ProbabilityTheory.iterate_pgf_zero_mem_Icc μOff n).2⟩ i
    exact pow_le_pow_left₀ hm.1 hle_q S.card
  have hpart_one :
      ∑ S ∈ (blockChildren d N .base).powerset,
        (frogMeasure d p).real {ω | blockFilter d N .base ω = S} = 1 := by
    simpa [measureReal_blockFilter_pred p .base (fun _ ↦ True), probReal_univ] using
      (measureReal_blockFilter_pred p .base (fun _ ↦ True)).symm
  have hqBase_lt1 : qBase < 1 := by
    have hq_nn : 0 ≤ q := (ProbabilityTheory.gwExtinctionProb_mem_Icc μOff).1
    have hsum_card := sum_blockFilter_card_eq hd1 hN1 p .base
    have hex_S : ∃ S ∈ (blockChildren d N .base).powerset,
        0 < (frogMeasure d p).real {ω | blockFilter d N .base ω = S} ∧ 1 ≤ S.card := by
      by_contra hall; push Not at hall
      have h0 : ∑ S ∈ (blockChildren d N .base).powerset,
          (frogMeasure d p).real {ω | blockFilter d N .base ω = S} * (S.card : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := frogMeasure d p)
          (s := {ω | blockFilter d N .base ω = S})) with hp0 | hp_pos
        · simp [← hp0]
        · have hlt1 := hall S hS hp_pos; have hcard0 : S.card = 0 := by omega
          simp [hcard0]
      linarith
    rcases hex_S with ⟨S₀, hS₀_mem, hS₀_pos, hS₀_card⟩
    have hstrict :
        ∑ S ∈ (blockChildren d N .base).powerset,
          (frogMeasure d p).real {ω | blockFilter d N .base ω = S} * q ^ S.card <
        ∑ S ∈ (blockChildren d N .base).powerset,
          (frogMeasure d p).real {ω | blockFilter d N .base ω = S} * 1 :=
      Finset.sum_lt_sum
        (fun S _ ↦ mul_le_mul_of_nonneg_left (pow_le_one₀ hq_nn hq_lt1.le) measureReal_nonneg)
        ⟨S₀, hS₀_mem, mul_lt_mul_of_pos_left (pow_lt_one₀ hq_nn hq_lt1 (by omega)) hS₀_pos⟩
    simp only [mul_one, hpart_one] at hstrict; exact hstrict
  let SurvN (i : ℕ) : Set (FrogSample d) := {ω | (keptIter d N ω .base (i + 1)).Nonempty}
  have hSurvN_sub : (⋂ i : ℕ, SurvN i) ⊆ OrientedFrogSurvives d := by
    intro ω hω; simp only [SurvN, mem_iInter, mem_ofPred_eq] at hω; intro hfin
    let D := hfin.toFinset.sup RegularTreeBranch.depth
    obtain ⟨w, hw⟩ := hω D
    obtain ⟨hori_w, _, hdep_w⟩ := mem_keptIter_props hN1 ω .base (D + 1) hw
    have hle_D : w.depth ≤ D := Finset.le_sup (f := RegularTreeBranch.depth)
      (hfin.mem_toFinset.mpr hori_w)
    have hge_D : D + 1 ≤ w.depth := by
      rw [hdep_w, RegularTreeBranch.depth_base, zero_add]
      exact Nat.le_mul_of_pos_right (D + 1) (by omega)
    omega
  have hSurvN_meas (i : ℕ) : MeasurableSet (SurvN i) := by
    have hcompl : (SurvN i)ᶜ = {ω | keptIter d N ω .base (i + 1) = ∅} := by
      ext ω; simp [SurvN, Finset.nonempty_iff_ne_empty]
    rw [← MeasurableSet.compl_iff, hcompl]; exact hkept_meas (i + 1) .base
  have hSurvN_anti : Antitone SurvN := by
    intro a b hab ω hω
    induction hab with
    | refl => exact hω
    | @step m _ ih =>
      apply ih; obtain ⟨w, hw⟩ := hω; simp only [SurvN, mem_ofPred_eq] at hw ⊢; rw [keptIter] at hw
      rcases Finset.mem_biUnion.mp hw with ⟨x, hx, _⟩; exact ⟨x, hx⟩
  have hSurvN_ge (i : ℕ) : 1 - qBase ≤ (frogMeasure d p).real (SurvN i) := by
    have hcompl : (SurvN i)ᶜ = {ω | keptIter d N ω .base (i + 1) = ∅} := by
      ext ω; simp [SurvN, Finset.nonempty_iff_ne_empty]
    have hle_compl : (frogMeasure d p).real (SurvN i)ᶜ ≤ qBase := by rw [hcompl]; exact hbase_le i
    rw [measureReal_compl_eq_one_sub (frogMeasure d p) (hSurvN_meas i)] at hle_compl; linarith
  have htend_inter := (ENNReal.tendsto_toReal (measure_ne_top (frogMeasure d p) _)).comp
    (tendsto_measure_iInter_atTop (fun i ↦ (hSurvN_meas i).nullMeasurableSet) hSurvN_anti
      ⟨0, measure_ne_top _ _⟩)
  have hpos_inter : 0 < (frogMeasure d p).real (⋂ i : ℕ, SurvN i) := by
    rw [measureReal_def]
    exact lt_of_lt_of_le (sub_pos.mpr hqBase_lt1) (ge_of_tendsto' htend_inter hSurvN_ge)
  exact hpos_inter.trans_le (measureReal_mono hSurvN_sub (measure_ne_top _ _))

end PhaseImplications

end Papers.arxiv_2206_13695
