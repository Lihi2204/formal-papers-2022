module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_17150.OnlineModel

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2203_17150.SamplePathBounds

/-!
# Stochastic Expected Regret and Capacity Constraint Violation Guarantees

This module establishes Borel measurability and Bochner integrability of canonical closed-loop
routing trajectories and proves the stochastic expectation bounds on cumulative regret and `L²`
capacity constraint violation for `algGradientDescent` under i.i.d. user origin-destination pairs
and values of time from Section 4.3 and Appendix A of Jalota, Gopalakrishnan, Azizan, Johari, and
Pavone, *Online Learning for Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.measurable_edgeFlow_canonicalEqChoice`,
  `Papers.arxiv_2203_17150.measurable_systemCost_canonicalEqChoice`,
  `Papers.arxiv_2203_17150.measurable_offlineOptCost`: Borel measurability of canonical
  equilibrium edge flows, induced system cost, and offline optimal system cost.
* `Papers.arxiv_2203_17150.aemeasurable_algGradientDescent_of_measurable_selector`: closed-loop
  measurability for any measurable state-dependent equilibrium selector.
* `Papers.arxiv_2203_17150.expectedRegret_le_of_nonneg_tolls`: generic expectation-level dual
  regret bound for nonnegative toll processes.
* `Papers.arxiv_2203_17150.algGradientDescent_expectedRegret_le`,
  `Papers.arxiv_2203_17150.algGradientDescent_expectedViolation_le`: step-size-parametrized
  `O(γ T)` expected regret and `O(γ⁻¹ E[‖τ^(T)‖₂])` expected constraint violation bounds for
  arbitrary measurable equilibrium selectors.
* `Papers.arxiv_2203_17150.algGradientDescent_sqrt_regret_and_violation`: `O(√T)` expected
  cumulative regret and expected `L²` capacity constraint violation under i.i.d. user trip
  attributes with step size `γ = 1 / √T` for arbitrary measurable equilibrium selectors.

## Source correspondence

Formalizes Section 4.3 and Appendix A of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Appendix A.1 (Lemma 1): `expectedRegret_le_of_nonneg_tolls`.
* Appendix A.2 (Lemma 2): `algGradientDescent_expectedRegret_le`.
* Appendix A.3 (Lemma 3): `algGradientDescent_expectedViolation_le`.
* Section 4.3 (Theorem 2) and Appendix A.4: `algGradientDescent_sqrt_regret_and_violation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### Measurability and integrability of canonical closed-loop trajectories -/

section MeasurabilityAndIntegrability

private lemma measurable_assignment_apply {V : Type*} {Q : V → V → Type*} {a b : V} (e : Q a b) :
    Measurable (fun τ : TauCeti.Assignment Q ℝ ↦ τ e) :=
  (measurable_pi_apply e).comp ((measurable_pi_apply b).comp (measurable_pi_apply a))

private lemma measurable_assignment_mk {V : Type*} {Q : V → V → Type*}
    {α : Type*} [MeasurableSpace α] (g : α → TauCeti.Assignment Q ℝ)
    (hg : ∀ a b : V, ∀ e : Q a b, Measurable (fun x ↦ g x e)) : Measurable g :=
  measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
    measurable_pi_iff.mpr fun e ↦ hg a b e

private lemma measurable_walkCost {V : Type*} {Q : V → V → Type*}
    {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    Measurable (fun τ : TauCeti.Assignment Q ℝ ↦ TauCeti.walkCost τ p) := by
  induction p with
  | nil => simp [measurable_const]
  | cons p e ih => simp only [TauCeti.walkCost_cons]; exact ih.add (measurable_assignment_apply e)

private lemma measurable_pathCost {V : Type*} {Q : V → V → Type*}
    (l : TauCeti.Assignment Q ℝ) {s t : V} (P : TauCeti.SimplePath Q s t) :
    Measurable (fun q : ℝ × TauCeti.Assignment Q ℝ ↦ pathCost l q.2 q.1 P) := by
  simp only [pathCost_def]
  exact (measurable_fst.mul measurable_const).add ((measurable_walkCost P.1).comp measurable_snd)

private lemma measurableSet_isEquilibrium_binary {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q)
    {U : Type*} [Finite U] (lam : U → ℝ) (od_t : U → V × V) (b : BinaryAlloc V Q U od_t) :
    MeasurableSet {p : (U → ℝ) × TauCeti.Assignment Q ℝ |
      IsEquilibrium N.latency od_t p.1 lam p.2
        (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2} := by
  classical
  let f := (decodeBinaryAlloc b).1
  let f₀ := (decodeBinaryAlloc b).2
  have heq_set :
      {p : (U → ℝ) × TauCeti.Assignment Q ℝ | IsEquilibrium N.latency od_t p.1 lam p.2 f f₀} =
      {p : (U → ℝ) × TauCeti.Assignment Q ℝ | IsBinaryFlow od_t f f₀} ∩
      ({p : (U → ℝ) × TauCeti.Assignment Q ℝ | IsUnitSumFlow od_t f f₀} ∩
      ((⋂ u : U, ⋂ P : TauCeti.SimplePath Q (od_t u).1 (od_t u).2,
        {p : (U → ℝ) × TauCeti.Assignment Q ℝ | f u P = 1}ᶜ ∪
        ((⋂ P' : TauCeti.SimplePath Q (od_t u).1 (od_t u).2,
          {p : (U → ℝ) × TauCeti.Assignment Q ℝ |
            pathCost N.latency p.2 (p.1 u) P ≤ pathCost N.latency p.2 (p.1 u) P'}) ∩
         {p : (U → ℝ) × TauCeti.Assignment Q ℝ |
           pathCost N.latency p.2 (p.1 u) P ≤ lam u})) ∩
      (⋂ u : U, {p : (U → ℝ) × TauCeti.Assignment Q ℝ | f₀ u = 1}ᶜ ∪
        (⋂ P' : TauCeti.SimplePath Q (od_t u).1 (od_t u).2,
          {p : (U → ℝ) × TauCeti.Assignment Q ℝ |
            lam u ≤ pathCost N.latency p.2 (p.1 u) P'})))) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    rw [isEquilibrium_iff]
    simp only [le_minUserCost_iff, imp_iff_not_or, le_rfl, and_true, f, f₀]
  rw [heq_set]
  have hcost : ∀ (u : U) (P : TauCeti.SimplePath Q (od_t u).1 (od_t u).2),
      Measurable (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
        pathCost N.latency p.2 (p.1 u) P) := fun u P ↦
    (measurable_pathCost N.latency P).comp
      (Measurable.prodMk ((measurable_pi_apply u).comp measurable_fst) measurable_snd)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun P ↦
      (MeasurableSet.const _).compl.union ((MeasurableSet.iInter fun P' ↦
        measurableSet_le (hcost u P) (hcost u P')).inter
        (measurableSet_le (hcost u P) measurable_const))).inter
      (MeasurableSet.iInter fun u ↦ (MeasurableSet.const _).compl.union
        (MeasurableSet.iInter fun P' ↦ measurableSet_le measurable_const (hcost u P')))))

private lemma measurable_find?_getD_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (l : List β) (p : β → α → Bool) (hp : ∀ b, MeasurableSet {x | p b x = true})
    (F : β → α → γ) (hF : ∀ b, Measurable (F b)) (d : β) :
    Measurable (fun x ↦ F ((l.find? (fun b ↦ p b x)).getD d) x) := by
  induction l with
  | nil => simpa using hF d
  | cons b l' ih =>
    have hite : (fun x ↦ F (((b :: l').find? (fun b' ↦ p b' x)).getD d) x) =
        fun x ↦ if p b x = true then F b x else F ((l'.find? (fun b' ↦ p b' x)).getD d) x := by
      funext x; rw [List.find?_cons]; cases p b x <;> rfl
    rw [hite]; exact Measurable.ite (hp b) (hF b) ih

private lemma measurable_prod_discrete_left {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ a, Measurable (fun b ↦ f (a, b))) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b ↦ f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hf a hs)

private lemma measurable_finset_inf' {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun x ↦ s.inf' hs (fun i ↦ F i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i s hi hs' ih =>
    have hcons :
        (fun x ↦ (Finset.cons i s hi).inf' (Finset.cons_nonempty hi) (fun j ↦ F j x)) =
        fun x ↦ min (F i x) (s.inf' hs' (fun j ↦ F j x)) := by
      funext x; exact Finset.inf'_cons hs' (f := fun j ↦ F j x)
    rw [hcons]
    exact (hF i (Finset.mem_cons_self i s)).min (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

section MeasurableCanon

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ) (od_t : U → V × V)

omit [Fintype U] in
private lemma measurable_map_canonicalEqChoice [Finite U] {γ : Type*} [MeasurableSpace γ]
    (F : PathFlow V Q U od_t × (U → ℝ) → (U → ℝ) × TauCeti.Assignment Q ℝ → γ)
    (hF : ∀ q, Measurable (F q)) :
    Measurable (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
      F (canonicalEqChoice N lam od_t p.1 p.2).1 p) := by
  classical
  have hval : (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
      F (canonicalEqChoice N lam od_t p.1 p.2).1 p) =
      fun p ↦ F (decodeBinaryAlloc (((binaryAllocList V Q U od_t).find? (fun b ↦
        decide (IsEquilibrium N.latency od_t p.1 lam p.2
          (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2))).getD
        (fun _ _ ↦ false, fun _ ↦ false))) p := by
    funext p
    rw [canonicalEqChoice_val_eq N lam od_t p.1 p.2]
  rw [hval]
  refine measurable_find?_getD_map (α := (U → ℝ) × TauCeti.Assignment Q ℝ)
    (binaryAllocList V Q U od_t) _ (fun b ↦ ?_)
    (fun b p ↦ F (decodeBinaryAlloc b) p) (fun b ↦ hF (decodeBinaryAlloc b)) _
  simpa [decide_eq_true_eq] using measurableSet_isEquilibrium_binary N lam od_t b

/-- For any fixed O-D assignment `od_t`, the aggregate edge flow induced by `canonicalEqChoice` is
measurable in `(v_t, τ_t)`. -/
theorem measurable_edgeFlow_canonicalEqChoice :
    Measurable (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
      edgeFlow (canonicalEqChoice N lam od_t p.1 p.2).1.1) :=
  measurable_map_canonicalEqChoice N lam od_t (fun q _ ↦ edgeFlow q.1) fun _ ↦ measurable_const

/-- For any fixed O-D assignment `od_t`, the system cost induced by `canonicalEqChoice` is
measurable in `(v_t, τ_t)`. -/
theorem measurable_systemCost_canonicalEqChoice :
    Measurable (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
      systemCost N.latency p.1 lam
        (canonicalEqChoice N lam od_t p.1 p.2).1.1
        (canonicalEqChoice N lam od_t p.1 p.2).1.2) := by
  refine measurable_map_canonicalEqChoice N lam od_t
    (fun q p ↦ systemCost N.latency p.1 lam q.1 q.2) fun q ↦ ?_
  simp only [systemCost_def]
  exact Finset.measurable_sum Finset.univ fun u _ ↦
    (((measurable_pi_apply u).comp measurable_fst).mul measurable_const).add measurable_const

end MeasurableCanon

/-- For any fixed O-D assignment `od_t`, `offlineOptCost N lam od_t` is Borel measurable in the
value-of-time vector `v_t : U → ℝ`. -/
theorem measurable_offlineOptCost {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] (N : RoadNetwork V Q)
    {U : Type*} [Fintype U] (lam : U → ℝ) (od_t : U → V × V) :
    Measurable (fun v_t : U → ℝ ↦ offlineOptCost N lam od_t v_t) := by
  classical
  let F : Fintype (BinaryAlloc V Q U od_t) := Fintype.ofFinite _
  let feas : Finset (BinaryAlloc V Q U od_t) :=
    (@Finset.univ (BinaryAlloc V Q U od_t) F).filter
      (fun b ↦ decide (IsIPFeasible N od_t (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2))
  have hfeas_ne : feas.Nonempty := by
    obtain ⟨f, f₀, hfeas⟩ := exists_isIPFeasible N od_t
    obtain ⟨b, hb⟩ := exists_binaryAlloc_eq hfeas.to_isBinaryFlow
    exact ⟨b, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ F b,
      decide_eq_true (by simpa [hb] using hfeas)⟩⟩
  have hopt_eq : (fun v_t : U → ℝ ↦ offlineOptCost N lam od_t v_t) = fun v_t ↦
      feas.inf' hfeas_ne fun b ↦
        systemCost N.latency v_t lam (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2 := by
    funext v_t
    refine le_antisymm (Finset.le_inf' hfeas_ne _ fun b hb ↦
      offlineOptCost_le (of_decide_eq_true (Finset.mem_filter.mp hb).2)) ?_
    have hspec := offlineOptCost_spec N lam od_t v_t
    obtain ⟨b, hb⟩ := exists_binaryAlloc_eq hspec.to_isIPFeasible.to_isBinaryFlow
    have hb_mem : b ∈ feas := Finset.mem_filter.mpr ⟨@Finset.mem_univ _ F b,
      decide_eq_true (by simpa [hb] using hspec.to_isIPFeasible)⟩
    exact (Finset.inf'_le _ hb_mem).trans_eq (by rw [offlineOptCost_def]; simp [hb])
  rw [hopt_eq]
  refine measurable_finset_inf' feas hfeas_ne _ fun b _ ↦ ?_
  simp only [systemCost_def]
  exact Finset.measurable_sum Finset.univ fun u _ ↦
    ((measurable_pi_apply u).mul measurable_const).add measurable_const

private lemma integrable_finset_sum' {ι Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma aemeasurable_assignment_sum {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (g : ∀ ⦃a b : V⦄, Q a b → Ω → ℝ) (hg : ∀ ⦃a b : V⦄ (e : Q a b), AEMeasurable (g e) P) :
    AEMeasurable (fun ω ↦ ∑ a : V, ∑ b : V, ∑ e : Q a b, g e ω) P :=
  Finset.aemeasurable_fun_sum _ fun _ _ ↦
    Finset.aemeasurable_fun_sum _ fun _ _ ↦ Finset.aemeasurable_fun_sum _ fun e _ ↦ hg e

/-- For any state-dependent equilibrium selector `eqSel` whose induced edge flow and system cost
are Borel measurable in `(v_t, τ_t)`, the closed-loop toll, edge-flow, and system-cost
trajectories generated by `algGradientDescent` are almost-everywhere measurable. -/
theorem aemeasurable_algGradientDescent_of_measurable_selector
    {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ) (γ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (hmeas : ∀ t, AEMeasurable (fun ω ↦ (od t ω, v t ω)) P)
    (eqSel : ℕ → ∀ (od_t : U → V × V) (v_t : U → ℝ) (τ_t : TauCeti.Assignment Q ℝ),
      {p : PathFlow V Q U od_t × (U → ℝ) // IsEquilibrium N.latency od_t v_t lam τ_t p.1 p.2})
    (heq_flow : ∀ t od_t, Measurable (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
      edgeFlow (eqSel t od_t p.1 p.2).1.1))
    (heq_sys : ∀ t od_t, Measurable (fun p : (U → ℝ) × TauCeti.Assignment Q ℝ ↦
      systemCost N.latency p.1 lam (eqSel t od_t p.1 p.2).1.1 (eqSel t od_t p.1 p.2).1.2)) :
    let π := algGradientDescent N.capacity γ
    let eqC := fun ω t τ_t ↦ eqSel t (od t ω) (v t ω) τ_t
    (∀ t, AEMeasurable (fun ω ↦
      policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t) P) ∧
    (∀ t, AEMeasurable (fun ω ↦
      policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t) P) ∧
    (∀ t, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
      (policyPathFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t)
      (policyOutsideFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t)) P) := by
  intro π eqC
  have hstepEdge : ∀ t, Measurable (fun q : (U → V × V) × ((U → ℝ) × TauCeti.Assignment Q ℝ) ↦
      edgeFlow (eqSel t q.1 q.2.1 q.2.2).1.1) :=
    fun t ↦ measurable_prod_discrete_left (heq_flow t)
  have hstepSys : ∀ t, Measurable (fun q : (U → V × V) × ((U → ℝ) × TauCeti.Assignment Q ℝ) ↦
      systemCost N.latency q.2.1 lam (eqSel t q.1 q.2.1 q.2.2).1.1
        (eqSel t q.1 q.2.1 q.2.2).1.2) :=
    fun t ↦ measurable_prod_discrete_left (heq_sys t)
  have hgdStep : Measurable (fun p : TauCeti.Assignment Q ℝ × TauCeti.Assignment Q ℝ ↦
      (fun _ _ e ↦ max (p.1 e - γ * (N.capacity e - p.2 e)) 0 : TauCeti.Assignment Q ℝ)) :=
    measurable_assignment_mk _ fun a b e ↦
      ((measurable_assignment_apply e).comp measurable_fst |>.sub
        (measurable_const.mul (measurable_const.sub
          ((measurable_assignment_apply e).comp measurable_snd)))).max measurable_const
  have hτx : ∀ t,
      AEMeasurable (fun ω ↦ policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t) P ∧
      AEMeasurable (fun ω ↦
        policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t) P := by
    intro t; induction t with
    | zero =>
      have hτ0 : AEMeasurable
          (fun ω ↦ policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) 0) P :=
        aemeasurable_const.congr (Filter.Eventually.of_forall fun ω ↦
          (algGradientDescent_policyToll_zero N lam γ _ _ (eqC ω)).symm)
      exact ⟨hτ0, ((hstepEdge 0).comp_aemeasurable
        ((hmeas 0).fst.prodMk ((hmeas 0).snd.prodMk hτ0))).congr (Filter.Eventually.of_forall
          fun ω ↦ (policyEdgeFlow_def N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) 0).symm)⟩
    | succ t ih =>
      have hτsucc : AEMeasurable
          (fun ω ↦ policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) (t + 1)) P :=
        (hgdStep.comp_aemeasurable (ih.1.prodMk ih.2)).congr (Filter.Eventually.of_forall fun ω ↦ by
          ext a b e; exact (algGradientDescent_policyToll_succ N lam γ _ _ (eqC ω) t e).symm)
      exact ⟨hτsucc, ((hstepEdge (t + 1)).comp_aemeasurable
        ((hmeas (t + 1)).fst.prodMk ((hmeas (t + 1)).snd.prodMk hτsucc))).congr
        (Filter.Eventually.of_forall fun ω ↦
          (policyEdgeFlow_def N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) (t + 1)).symm)⟩
  refine ⟨fun t ↦ (hτx t).1, fun t ↦ (hτx t).2, fun t ↦ ?_⟩
  exact (hstepSys t).comp_aemeasurable
    ((hmeas t).fst.prodMk ((hmeas t).snd.prodMk (hτx t).1))

/-- Specialization of `aemeasurable_algGradientDescent_of_measurable_selector` to
`canonicalEqChoice`. -/
theorem aemeasurable_algGradientDescent_canonicalEqChoice
    {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ) (γ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (hmeas : ∀ t, AEMeasurable (fun ω ↦ (od t ω, v t ω)) P) :
    let π := algGradientDescent N.capacity γ
    let eqC := fun ω t τ_t ↦ canonicalEqChoice N lam (od t ω) (v t ω) τ_t
    (∀ t, AEMeasurable (fun ω ↦
      policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t) P) ∧
    (∀ t, AEMeasurable (fun ω ↦
      policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t) P) ∧
    (∀ t, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
      (policyPathFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t)
      (policyOutsideFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqC ω) t)) P) :=
  aemeasurable_algGradientDescent_of_measurable_selector N lam γ P od v hmeas
    (fun _ od_t v_t τ_t ↦ canonicalEqChoice N lam od_t v_t τ_t)
    (fun _ od_t ↦ measurable_edgeFlow_canonicalEqChoice N lam od_t)
    (fun _ od_t ↦ measurable_systemCost_canonicalEqChoice N lam od_t)

private lemma aestronglyMeasurable_violation_of_aemeasurable {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (x : ℕ → Ω → TauCeti.Assignment Q ℝ) (T : ℕ) (hx : ∀ t < T, AEMeasurable (x t) P) :
    MeasureTheory.AEStronglyMeasurable (fun ω ↦ pathwiseViolation N (fun t ↦ x t ω) T) P := by
  have heq : (fun ω ↦ pathwiseViolation N (fun t ↦ x t ω) T) = fun ω ↦
      √(∑ a : V, ∑ b : V, ∑ e : Q a b,
        (max (∑ t ∈ Finset.range T, (x t ω e - N.capacity e)) 0) ^ 2) := by
    funext ω; rw [pathwiseViolation_def, assignmentL2Norm_def]; simp only [cumViolationVec_apply]
  rw [heq]
  exact (AEMeasurable.sqrt (aemeasurable_assignment_sum _ fun a b e ↦
    (AEMeasurable.max (Finset.aemeasurable_fun_sum _ fun t ht ↦
      ((measurable_assignment_apply e).comp_aemeasurable (hx t (Finset.mem_range.mp ht))).sub
        aemeasurable_const) aemeasurable_const).pow_const 2)).aestronglyMeasurable

private lemma aemeasurable_policyToll_of_aemeasurable_edgeFlow {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q)
    {U : Type*} [Finite U] (lam : U → ℝ) (γ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hx : ∀ t < T, AEMeasurable (fun ω ↦ policyEdgeFlow N lam (algGradientDescent N.capacity γ)
      (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t) P) :
    ∀ k ≤ T, AEMeasurable (fun ω ↦ policyToll N lam (algGradientDescent N.capacity γ)
      (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) k) P := by
  let π := algGradientDescent N.capacity γ
  have hgdStep : Measurable (fun p : TauCeti.Assignment Q ℝ × TauCeti.Assignment Q ℝ ↦
      (fun _ _ e ↦ max (p.1 e - γ * (N.capacity e - p.2 e)) 0 : TauCeti.Assignment Q ℝ)) :=
    measurable_assignment_mk _ fun a b e ↦
      ((measurable_assignment_apply e).comp measurable_fst |>.sub
        (measurable_const.mul (measurable_const.sub
          ((measurable_assignment_apply e).comp measurable_snd)))).max measurable_const
  intro k hk
  induction k with
  | zero =>
    exact aemeasurable_const.congr (Filter.Eventually.of_forall fun ω ↦
      (algGradientDescent_policyToll_zero N lam γ _ _ (eqChoice ω)).symm)
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    exact (hgdStep.comp_aemeasurable ((ih hk_le).prodMk (hx k hk))).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        ext a b e
        exact (algGradientDescent_policyToll_succ N lam γ _ _ (eqChoice ω) k e).symm)

private lemma integrable_regret_of_aemeasurable {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ) (γ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (od t ω, v t ω)) (fun ω ↦ (od 0 ω, v 0 ω)) P P)
    (hv_nonneg : ∀ t u ω, 0 ≤ v t ω u)
    (hv_int : ∀ u, MeasureTheory.Integrable (fun ω ↦ v 0 ω u) P)
    (hlam_nonneg : ∀ u, 0 ≤ lam u)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hmeas_sys : ∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
      (policyPathFlow N lam (algGradientDescent N.capacity γ)
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)
      (policyOutsideFlow N lam (algGradientDescent N.capacity γ)
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)) P) :
    let π := algGradientDescent N.capacity γ
    let f := fun t ω ↦ policyPathFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
    let f₀ := fun t ω ↦ policyOutsideFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
    MeasureTheory.Integrable (fun ω ↦ pathwiseRegret N lam (fun t ↦ od t ω) (fun t ↦ v t ω)
      (fun t ↦ f t ω) (fun t ↦ f₀ t ω) T) P := by
  intro π f f₀
  have hmeas : ∀ t, AEMeasurable (fun ω ↦ (od t ω, v t ω)) P :=
    fun t ↦ (hident t).aemeasurable_fst
  have hoptMeas : Measurable (fun q : (U → V × V) × (U → ℝ) ↦ offlineOptCost N lam q.1 q.2) :=
    measurable_prod_discrete_left (measurable_offlineOptCost N lam)
  rw [show (fun ω ↦ pathwiseRegret N lam (fun t ↦ od t ω) (fun t ↦ v t ω)
      (fun t ↦ f t ω) (fun t ↦ f₀ t ω) T) = fun ω ↦ ∑ t ∈ Finset.range T,
      (systemCost N.latency (v t ω) lam (f t ω) (f₀ t ω) -
        offlineOptCost N lam (od t ω) (v t ω)) by
    funext ω; exact pathwiseRegret_def N lam _ _ _ _ T]
  refine integrable_finset_sum' _ _ fun t ht ↦ ?_
  have haes := (hmeas_sys t (Finset.mem_range.mp ht)).aestronglyMeasurable.sub
    (hoptMeas.comp_aemeasurable (hmeas t)).aestronglyMeasurable
  have hbound_int : MeasureTheory.Integrable
      (fun ω ↦ (∑ u : U, (v t ω u * maxPathLatency N + lam u)) + ∑ u : U, lam u) P :=
    (integrable_finset_sum' _ _ fun u _ ↦
      ((((hident t).comp ((measurable_pi_apply u).comp measurable_snd)).symm.integrable_snd
        (hv_int u)).mul_const _).add (MeasureTheory.integrable_const _)).add
      (MeasureTheory.integrable_const _)
  refine MeasureTheory.Integrable.mono' hbound_int haes (Filter.Eventually.of_forall fun ω ↦ ?_)
  have heq := policy_isEquilibrium N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add
    (abs_systemCost_le N heq.to_isUnitSumFlow heq.to_isBinaryFlow.nonneg
      heq.to_isBinaryFlow.outside_nonneg (fun u ↦ hv_nonneg t u ω) hlam_nonneg)
    (abs_offlineOptCost_le N (od t ω) (fun u ↦ hv_nonneg t u ω) hlam_nonneg))

private lemma integrable_violation_of_aemeasurable {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {U : Type*} [Finite U] (lam : U → ℝ) (γ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hmeas_flow : ∀ t < T, AEMeasurable (fun ω ↦ policyEdgeFlow N lam
      (algGradientDescent N.capacity γ) (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t) P) :
    let π := algGradientDescent N.capacity γ
    let x := fun t ω ↦ policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
    MeasureTheory.Integrable (fun ω ↦ pathwiseViolation N (fun t ↦ x t ω) T) P := by
  intro π x
  let _ : Fintype U := Fintype.ofFinite U
  refine MeasureTheory.Integrable.of_bound
    (aestronglyMeasurable_violation_of_aemeasurable N x T hmeas_flow)
    ((edgeCard V Q : ℝ) * ((T : ℝ) * (Fintype.card U : ℝ)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pathwiseViolation_nonneg N _ T), pathwiseViolation_def]
  refine assignmentL2Norm_le_card_mul _ (by positivity)
    (fun a b e ↦ cumViolationVec_nonneg N _ T e) fun a b e ↦ ?_
  rw [cumViolationVec_apply]
  refine max_le ?_ (by positivity)
  calc ∑ t ∈ Finset.range T, (x t ω e - N.capacity e)
      ≤ ∑ _t ∈ Finset.range T, (Fintype.card U : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        have hxle := policyEdgeFlow_le_card N lam π
          (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t e
        linarith [N.capacity_nonneg e]
    _ = (T : ℝ) * (Fintype.card U : ℝ) := by simp

end MeasurabilityAndIntegrability

/-! ### Stochastic expected regret and constraint violation bounds -/

section StochasticBounds

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} (lam : U → ℝ)
  {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)

/-- Generic expectation-level dual regret bound: under any measure `P`, for any
nonnegative toll process `τ` and equilibrium flows `(f, f₀)` with integrable regret and dual
pairing, `expectedRegret` is bounded above by `E[∑ t < T, ⟨τ^(t), c - x^t⟩]`. -/
theorem expectedRegret_le_of_nonneg_tolls [Fintype U]
    (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ) (τ : ℕ → Ω → TauCeti.Assignment Q ℝ)
    (f : ∀ t ω, PathFlow V Q U (od t ω)) (f₀ : ℕ → Ω → U → ℝ)
    (hτ : ∀ t ω ⦃a b : V⦄ (e : Q a b), 0 ≤ τ t ω e)
    (heq : ∀ t ω, IsEquilibrium N.latency (od t ω) (v t ω) lam (τ t ω) (f t ω) (f₀ t ω)) (T : ℕ)
    (hint_reg : MeasureTheory.Integrable (fun ω ↦ pathwiseRegret N lam
      (fun t ↦ od t ω) (fun t ↦ v t ω) (fun t ↦ f t ω) (fun t ↦ f₀ t ω) T) P)
    (hint_rhs : MeasureTheory.Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      TauCeti.assignmentCost (τ t ω) (N.capacity - edgeFlow (f t ω))) P) :
    expectedRegret N lam P od v f f₀ T ≤ ∫ ω, ∑ t ∈ Finset.range T,
      TauCeti.assignmentCost (τ t ω) (N.capacity - edgeFlow (f t ω)) ∂P := by
  rw [expectedRegret_def]
  exact MeasureTheory.integral_mono hint_reg hint_rhs fun ω ↦
    pathwiseRegret_le_of_nonneg_tolls N lam (fun t ↦ od t ω) (fun t ↦ v t ω)
      (fun t ↦ τ t ω) (fun t ↦ f t ω) (fun t ↦ f₀ t ω) (fun t ↦ hτ t ω) (fun t ↦ heq t ω) T

omit [Fintype V] [∀ a b, Fintype (Q a b)] P in
private lemma toll_linear_bound [Fintype V] [∀ a b, Fintype (Q a b)]
    [Fintype U] (γ : ℝ) (hγ : 0 ≤ γ) (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) {a b : V} (e : Q a b) :
    policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice t e ≤
      (t : ℝ) * (γ * (Fintype.card U : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [algGradientDescent_policyToll_succ N lam γ od v eqChoice t e]
    have hxle := policyEdgeFlow_le_card N lam (algGradientDescent N.capacity γ) od v eqChoice t e
    have hcap := N.capacity_nonneg e
    have hsub : policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice t e -
        γ * (N.capacity e -
          policyEdgeFlow N lam (algGradientDescent N.capacity γ) od v eqChoice t e) ≤
        ((t + 1 : ℕ) : ℝ) * (γ * (Fintype.card U : ℝ)) := by push_cast; nlinarith [ih]
    exact max_le hsub (by positivity)

private lemma integrable_toll_norm [Finite U] (γ : ℝ) (hγ : 0 < γ)
    [MeasureTheory.IsProbabilityMeasure P] (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hτ_meas : AEMeasurable (fun ω ↦ policyToll N lam (algGradientDescent N.capacity γ)
      (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T) P) :
    MeasureTheory.Integrable (fun ω ↦ γ⁻¹ * assignmentL2Norm
      (policyToll N lam (algGradientDescent N.capacity γ) (fun s ↦ od s ω) (fun s ↦ v s ω)
        (eqChoice ω) T)) P := by
  let _ : Fintype U := Fintype.ofFinite U
  let π := algGradientDescent N.capacity γ
  have hnorm_aes : MeasureTheory.AEStronglyMeasurable (fun ω ↦ γ⁻¹ * assignmentL2Norm
      (policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T)) P := by
    have heq : (fun ω ↦ γ⁻¹ * assignmentL2Norm
        (policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T)) =
        fun ω ↦ γ⁻¹ * √(∑ a : V, ∑ b : V, ∑ e : Q a b,
          (policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T e) ^ 2) := by
      funext ω; rw [assignmentL2Norm_def]
    rw [heq]
    refine AEMeasurable.aestronglyMeasurable (aemeasurable_const.mul (AEMeasurable.sqrt
      (aemeasurable_assignment_sum _ fun a b e ↦ ?_)))
    exact ((measurable_assignment_apply e).comp_aemeasurable hτ_meas).pow_const 2
  refine MeasureTheory.Integrable.of_bound hnorm_aes
    (γ⁻¹ * ((edgeCard V Q : ℝ) * ((T : ℝ) * (γ * (Fintype.card U : ℝ)))))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr hγ).le (assignmentL2Norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (assignmentL2Norm_le_card_mul _ (by positivity)
    (fun a b e ↦ policyToll_nonneg N lam (isNonnegTollPolicy_algGradientDescent N.capacity γ)
      (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T e)
    (fun a b e ↦ toll_linear_bound N lam γ hγ.le
      (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T e)) (inv_pos.mpr hγ).le

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For i.i.d. `(od_t, v_t)` with nonnegative values of time and integrable `v_0`, the expected
cumulative regret of `algGradientDescent N.capacity γ` (`γ > 0`) under any measurable equilibrium
selector `eqChoice` is at most `γ * T * (|E| * (max c_e + |U|)² / 2)`. -/
theorem algGradientDescent_expectedRegret_le [Fintype U] (γ : ℝ) (hγ : 0 < γ)
    (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (od t ω, v t ω)) P)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (od t ω, v t ω)) (fun ω ↦ (od 0 ω, v 0 ω)) P P)
    (hv_nonneg : ∀ t u ω, 0 ≤ v t ω u)
    (hv_int : ∀ u, MeasureTheory.Integrable (fun ω ↦ v 0 ω u) P)
    (hlam_nonneg : ∀ u, 0 ≤ lam u)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hmeas_sys : ∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
      (policyPathFlow N lam (algGradientDescent N.capacity γ)
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)
      (policyOutsideFlow N lam (algGradientDescent N.capacity γ)
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)) P) :
    let π := algGradientDescent N.capacity γ
    expectedRegret N lam P od v
        (fun t ω ↦ policyPathFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)
        (fun t ω ↦ policyOutsideFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)
        T ≤
      γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + Fintype.card U) ^ 2 / 2) := by
  intro π
  have _ : MeasureTheory.IsProbabilityMeasure P := hindep.iIndep.isProbabilityMeasure
  have hint_reg := integrable_regret_of_aemeasurable
    N lam γ P od v hident hv_nonneg hv_int hlam_nonneg eqChoice T hmeas_sys
  rw [expectedRegret_def]
  exact (MeasureTheory.integral_mono hint_reg (MeasureTheory.integrable_const _) fun ω ↦
    algGradientDescent_pathwiseRegret_le N lam γ hγ
      (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T).trans_eq
    (by simp [MeasureTheory.integral_const])

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Under any probability measure `P` and any equilibrium selector `eqChoice` inducing
almost-everywhere measurable closed-loop edge flows, the expected cumulative constraint violation
of `algGradientDescent N.capacity γ` (`γ > 0`) is at most `γ⁻¹ * E[assignmentL2Norm (τ^(T))]`. -/
theorem algGradientDescent_expectedViolation_le [Finite U] (γ : ℝ) (hγ : 0 < γ)
    [MeasureTheory.IsProbabilityMeasure P] (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hmeas_flow : ∀ t < T, AEMeasurable (fun ω ↦ policyEdgeFlow N lam
      (algGradientDescent N.capacity γ) (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t) P) :
    let π := algGradientDescent N.capacity γ
    expectedViolation N P
        (fun t ω ↦ policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t) T ≤
      γ⁻¹ * ∫ ω, assignmentL2Norm
        (policyToll N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T) ∂P := by
  intro π
  have hτ_meas := aemeasurable_policyToll_of_aemeasurable_edgeFlow
    N lam γ P od v eqChoice T hmeas_flow T le_rfl
  have hpw := fun ω ↦ algGradientDescent_pathwiseViolation_le N lam γ hγ
    (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) T
  have hnorm_int := integrable_toll_norm N lam P γ hγ od v eqChoice T hτ_meas
  have hvio_int : MeasureTheory.Integrable (fun ω ↦ pathwiseViolation N
      (fun t ↦ policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t) T) P :=
    MeasureTheory.Integrable.mono' hnorm_int
      (aestronglyMeasurable_violation_of_aemeasurable N _ T hmeas_flow)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pathwiseViolation_nonneg N _ T)]; exact hpw ω)
  rw [expectedViolation_def, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono hvio_int hnorm_int hpw

/-- Suppose user O-D pairs and nonnegative values of time `(od_t, v_t)` are drawn i.i.d. across
periods `t` under measure `P`, with integrable initial values of time `v_0` and nonnegative
outside-option costs `lam`. Then for any horizon `T : ℕ` and any equilibrium selector `eqChoice`
whose closed-loop system costs and aggregate edge flows are almost-everywhere measurable,
`algGradientDescent` with step size `γ = 1 / √T` achieves both expected cumulative regret `O(√T)`
and expected `L²` cumulative capacity constraint violation `O(√T)`. -/
theorem algGradientDescent_sqrt_regret_and_violation [Fintype U]
    (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (od t ω, v t ω)) P)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (od t ω, v t ω)) (fun ω ↦ (od 0 ω, v 0 ω)) P P)
    (hv_nonneg : ∀ t u ω, 0 ≤ v t ω u)
    (hv_int : ∀ u, MeasureTheory.Integrable (fun ω ↦ v 0 ω u) P)
    (hlam_nonneg : ∀ u, 0 ≤ lam u)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ)
    (hmeas_sys : ∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
      (policyPathFlow N lam (algGradientDescent N.capacity (1 / √(T : ℝ)))
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)
      (policyOutsideFlow N lam (algGradientDescent N.capacity (1 / √(T : ℝ)))
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t)) P)
    (hmeas_flow : ∀ t < T, AEMeasurable (fun ω ↦ policyEdgeFlow N lam
      (algGradientDescent N.capacity (1 / √(T : ℝ)))
        (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t) P) :
    let γ : ℝ := 1 / √(T : ℝ)
    let π := algGradientDescent N.capacity γ
    let f := fun t ω ↦ policyPathFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
    let f₀ := fun t ω ↦ policyOutsideFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
    let x := fun t ω ↦ policyEdgeFlow N lam π (fun s ↦ od s ω) (fun s ↦ v s ω) (eqChoice ω) t
    expectedRegret N lam P od v f f₀ T ≤
      ((edgeCard V Q : ℝ) * (Fintype.card U + maxEdgeCapacity N) ^ 2 / 2) * √(T : ℝ) ∧
    expectedViolation N P x T ≤
      (edgeCard V Q : ℝ) * (maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U) * √(T : ℝ) := by
  intro γ π f f₀ x
  have _ : MeasureTheory.IsProbabilityMeasure P := hindep.iIndep.isProbabilityMeasure
  have hint_reg := integrable_regret_of_aemeasurable
    N lam γ P od v hident hv_nonneg hv_int hlam_nonneg eqChoice T hmeas_sys
  have hint_vio := integrable_violation_of_aemeasurable
    N lam γ P od v eqChoice T hmeas_flow
  have hpw := fun ω ↦ algGradientDescent_pathwise_sqrt_bounds N lam
    (fun s ↦ od s ω) (fun s ↦ v s ω) (fun t u ↦ hv_nonneg t u ω) hlam_nonneg (eqChoice ω) T
  refine ⟨?_, ?_⟩
  · rw [expectedRegret_def]
    exact (MeasureTheory.integral_mono hint_reg (MeasureTheory.integrable_const _)
      fun ω ↦ (hpw ω).1).trans_eq (by simp [MeasureTheory.integral_const])
  · rw [expectedViolation_def]
    exact (MeasureTheory.integral_mono hint_vio (MeasureTheory.integrable_const _)
      fun ω ↦ (hpw ω).2).trans_eq (by simp [MeasureTheory.integral_const])

end StochasticBounds

end Papers.arxiv_2203_17150
